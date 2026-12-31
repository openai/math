module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Checker.ExecVerifyDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Codec.Rectangle
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity

/-!
# Finite nets with time panels

Arrays encode regular fields on the whole time cylinder, including decaying
fields (impulse responses). The mesh is the reciprocal of the array radius;
fitting is much more accurate than the mesh. Arbitrary bounded arrays decode
into a uniform prior class.

For impulse fields we encode locally in time, blending adjacent decoded
panels by a fixed smooth step. In particular the priors on the decoded
fields do not lose rate to any large-time rescaling.

* `Codec.Panel`: smooth local interpolation across panels (and estimates in
  rectangular gauges), modes to handle both periodic and decaying fields,
  and combining this with the array codec from `Codec.Rectangle`.
* `Cell.render`: produces fields from arrays. Consults only indices in a box
  of radius `d.n` for the current dial. Keys are real numbers restricted to
  the unit box; the panel arrays will be formed from these with a fixed gain
  and a sparse bias from rational data.
* `Cell.Lit`: the target is regular enough, the chosen cartridge (gain/bias)
  allows fitting its recording, and the tail beyond `d.n` is small if using
  decaying mode. See Vq–Vs.
* This implies high regularity bounds for both target and render, small error
  if the gain is small, and high accuracy on a ball (`Lit.plays`, `Lit.emits`,
  `Lit.all_keys`, `Lit.ball`). Accuracy uses interpolation between a strong
  truncation error bound on values and the regularity estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Codec.Panel

open Set Gauge Micro

variable {m j : ℕ} {r : ℝ}

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Gauge E}

theorem whole (hp : p.Valid) {f : ℝ → E} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x, p.cube j (Icc (x-δ) (x+δ)) f r) :
    p.cube j univ f r := by
  induction j generalizing f r δ with
  | zero =>
    exact cube_zero_iff.mpr ⟨(h 0).1, fun x _ =>
      cube_apply (h x) ⟨sub_le_self _ hδ.le, le_add_of_nonneg_right hδ.le⟩⟩
  | succ j ih =>
    have h0 := ih hδ (fun x => cube_of_le (h x) (Nat.le_succ _))
    refine cube_succ_iff.mpr ⟨⟨h0.1, fun x => cube_apply h0⟩, fun a t ht ha => ?_⟩
    let d := min 1 (δ/2)
    have hd : 0 < d := lt_min one_pos (half_pos hδ)
    obtain ⟨n, hn⟩ := exists_nat_gt (t / d)
    have hn0 := (div_pos ht.1 hd).trans hn
    have hnd : t / n ≤ d := (div_le_iff₀' hn0).mpr ((div_lt_iff₀ hd).mp hn).le
    let b := a / n
    have hb : ‖b‖ ≤ t / n := by
      dsimp only [b]
      rw [norm_div, Real.norm_of_nonneg hn0.le]
      exact div_le_div_of_nonneg_right ha hn0.le
    have small : p.cube j univ (fun y => f (y+b) - f y) (r*(t/n)) := by
      refine ih (half_pos hδ) fun x => cube_mono (cube_delta (h x) (div_pos ht.1 hn0)
        (hnd.trans (min_le_left ..)) hb) fun y hy => ?_
      have hb' : |b| ≤ δ/2 := hb.trans (hnd.trans (min_le_right ..))
      rcases abs_le.mp hb' with ⟨b1,b2⟩
      exact ⟨⟨by linarith only [hy.1, hδ], by linarith only [hy.2, hδ]⟩,
        ⟨by linarith only [hy.1,b1], by linarith only [hy.2,b2]⟩⟩
    have many (k : ℕ) :
        p.cube j univ (fun y => f (y+k*b) - f y) (k*(r*(t/n))) := by
      induction k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, add_zero, sub_self]
        exact (hp.cube ..).zero
      | succ k hk =>
        rw [Nat.cast_succ, add_mul _ _ (r*(t/n)), one_mul]
        refine cube_congr ((hp.cube ..).add hk
          (cube_translate (a := k*b) small fun _ _ => mem_univ _)) fun y _ => ?_
        rw [Pi.add_apply, add_comm, sub_add_sub_cancel, add_mul, one_mul, add_assoc]
    have hn' := many n
    rw [show (n:ℝ)*b = a from mul_div_cancel₀ _ hn0.ne', mul_left_comm,
      mul_div_cancel₀ _ hn0.ne'] at hn'
    exact cube_mono hn' (subset_univ _)

end

def shade (t : ℝ) := Real.smoothTransition (2*t-1/2)

def mask (t : ℝ) := shade (t+2) - shade (t-1)

theorem shade_zero {t : ℝ} (h : t ≤ 1/4) : shade t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [h])

theorem shade_one {t : ℝ} (h : 3/4 ≤ t) : shade t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [h])

private theorem shade_cd (j : ℕ) : ContDiff ℝ j shade :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem shade_bound (j : ℕ) : ∃ C, ofNorm.cube j univ shade C := by
  let K := Icc (-4 : ℝ) 4
  have hc : IsCompact K := isCompact_Icc
  have hcont : Continuous (fun t => fun k : Fin (j+1) => iteratedFDeriv ℝ k.val shade t) :=
    continuous_pi fun k => (shade_cd k.val).continuous_iteratedFDeriv le_rfl
  obtain ⟨c,hc⟩ := hc.exists_bound_of_continuousOn hcont.continuousOn
  let C := max 1 c
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left ..)
  have hK : ofNorm.cube j K shade C := by
    refine cube_ofNorm_iff.mpr ⟨hC, ?_⟩
    have hu : UniqueDiffOn ℝ K := uniqueDiffOn_Icc (by norm_num)
    rw [show (fun _ : ℕ => C) = fun k => C * 1^k by simp]
    apply Ultra.axBound_of_contDiffOn (convex_Icc ..) hu (shade_cd j).contDiffOn
    intro k hk x hx
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (shade_cd k).contDiffAt hx]
    exact (norm_le_pi_norm _ (⟨k, by omega⟩ : Fin (j+1))).trans
      ((hc x hx).trans (le_max_right ..))
  refine ⟨C, whole ofNorm_valid one_pos fun x => ?_⟩
  rcases lt_or_ge x (-2) with hx|hx
  · exact cube_congr ((ofNorm_valid.cube ..).zero_of_nonneg hC) fun t ht =>
      (shade_zero (by linarith only [hx,ht.2])).symm
  rcases le_or_gt x 2 with hx'|hx'
  · exact cube_mono hK (Icc_subset_Icc (by linarith only [hx]) (by linarith only [hx']))
  · have h1 : ofNorm (1:ℝ) C := (norm_one (α := ℝ)).le.trans (le_max_left ..)
    exact cube_congr (ofNorm_valid.cube_const h1) fun t ht =>
      (shade_one (by linarith only [hx',ht.1])).symm

def toll (j : ℕ) := (shade_bound j).choose

theorem cube_shade (j : ℕ) : ofNorm.cube j univ shade (toll j) :=
  (shade_bound j).choose_spec

def fee (j : ℕ) := 1 + 2^j * (toll j + toll j)

theorem fee_pos (j : ℕ) : 0 < fee j := by
  have := (cube_shade j).1
  unfold fee
  positivity

private theorem mask_cut {t : ℝ} (h : t ≤ -2 ∨ 2 ≤ t) : mask t = 0 := by
  rcases h with h|h
  · rw [mask, shade_zero (by linarith only [h]), shade_zero (by linarith only [h]), sub_self]
  · rw [mask, shade_one (by linarith only [h]), shade_one (by linarith only [h]), sub_self]

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {p : Gauge E}

def roll : ℝ → ℝ := toIcoMod (show 0 < (8:ℝ) by norm_num) (-4)

/-- Periodize a cropped panel. -/
def patch (i : ℤ) (f : ℝ → E) (t : ℝ) := mask (roll t) • f (roll t + i)

theorem patch_per (i : ℤ) (f : ℝ → E) : Function.Periodic (patch i f) 8 := by
  intro t
  rw [patch, patch, show roll (t+8) = roll t from toIcoMod_periodic ..]

private theorem patch_eq (i : ℤ) (f : ℝ → E) {t : ℝ} (ht : t ∈ Icc (-5) 5) :
    patch i f t = mask t • f (t+i) := by
  have hit {x : ℝ} (ha : -4 ≤ x) (hb : x < 4) :
      patch i f x = mask x • f (x+i) := by
    have hx : roll x = x :=
      (toIcoMod_eq_iff _).mpr ⟨⟨ha, by linarith only [hb]⟩, 0, by simp⟩
    rw [patch, hx]
  rcases lt_or_ge t (-4) with h|h
  · rw [← patch_per i f t, hit (by linarith only [ht.1]) (by linarith only [h]),
      mask_cut (.inr (by linarith only [ht.1])), mask_cut (.inl (by linarith only [h])),
      zero_smul, zero_smul]
  rcases lt_or_ge t 4 with g|g
  · exact hit h g
  rw [← (patch_per i f).neg t, hit (by linarith only [g]) (by linarith only [ht.2]),
    mask_cut (.inl (by linarith only [ht.2])), mask_cut (.inr (by linarith only [g])),
    zero_smul, zero_smul]

theorem patch_hit (i : ℤ) (f : ℝ → E) {t : ℝ} (ht : |t| ≤ 1) : patch i f t = f (t+i) := by
  obtain ⟨h,g⟩ := abs_le.mp ht
  rw [patch_eq i f ⟨by linarith only [h], by linarith only [g]⟩, mask,
    shade_one (by linarith only [h]), shade_zero (by linarith only [g]), sub_zero, one_smul]

theorem cube_patch (hp : p.Valid) (i : ℤ) {f : ℝ → E} (hf : p.cube j univ f r) :
    p.cube j univ (patch i f) (fee j * r) := by
  have hm : ofNorm.cube j univ mask (toll j + toll j) :=
    (ofNorm_valid.cube ..).sub
      (cube_translate (a := 2) (cube_shade j) fun _ _ => mem_univ _)
      (cube_translate (a := -1) (cube_shade j) fun _ _ => mem_univ _)
  have hw : p.cube j univ (fun t => mask t • f (t+i)) (fee j*r) := by
    apply (hp.cube ..).mono (modulate_cube hp (fun c _ _ h => hp.smul c h) hm
      (cube_translate hf (fun _ _ => mem_univ _)))
    rw [fee, add_mul 1, one_mul, mul_assoc]
    exact le_add_of_nonneg_left hf.1
  refine whole hp one_pos fun x => ?_
  have hx : roll x ∈ Ico (-4) (-4+8) := toIcoMod_mem_Ico ..
  have hp8 : 0 < (8:ℝ) := by norm_num
  let n := toIcoDiv hp8 (-4) x
  have he : roll x + n • (8:ℝ) = x := toIcoMod_add_toIcoDiv_zsmul ..
  refine cube_congr (cube_translate (a := -(n • (8:ℝ))) hw (fun _ _ => mem_univ _))
    fun t ht => ?_
  rw [← patch_eq i f ⟨by linarith only [he,hx.1,ht.1], by linarith only [he,hx.2,ht.2]⟩]
  exact ((patch_per i f).zsmul n).neg t

def link (g : ℤ → ℝ → E) (i : ℤ) (t : ℝ) : E :=
  g i t + shade (t-i) • (g (i+1) t - g i t)

/-- Blend adjacent panels given as functions of absolute time. -/
def join : (ℤ → ℝ → E) →ₗ[ℝ] (ℝ → E) where
  toFun g t := link g ⌊t⌋ t
  map_add' g h := by
    funext t
    simp only [link, Pi.add_apply]
    rw [add_sub_add_comm, smul_add, add_add_add_comm]
  map_smul' c g := by
    funext t
    simp only [link, Pi.smul_apply, RingHom.id_apply]
    rw [← smul_sub, smul_comm, smul_add]

theorem join_apply (g : ℤ → ℝ → E) (t : ℝ) :
    join g t = link g ⌊t⌋ t := rfl

private theorem linked (g : ℤ → ℝ → E) {i : ℤ} {t : ℝ} (h : |t-i| ≤ 1/4) :
    link g (i-1) t = link g i t := by
  rcases abs_le.mp h with ⟨a,b⟩
  rw [link, link, sub_add_cancel, Int.cast_sub, Int.cast_one, shade_zero b, zero_smul,
    shade_one (by linarith only [a]), one_smul, add_sub_cancel, add_zero]

/-- Formula requiring only an approximate floor. -/
theorem join_link (g : ℤ → ℝ → E) {i : ℤ} {t : ℝ} (h : t-i ∈ Icc (-(1/4)) (5/4)) :
    join g t = link g i t := by
  rw [join_apply]
  rcases lt_or_ge t i with hi|hi
  · have he : ⌊t⌋ = i-1 := Int.floor_eq_iff.mpr (by
      push_cast
      exact ⟨by linarith only [h.1], by linarith only [hi]⟩)
    rw [he]
    exact linked g (abs_le.mpr ⟨h.1, by linarith only [hi]⟩)
  rcases lt_or_ge t ((i:ℝ)+1) with hj|hj
  · rw [Int.floor_eq_iff.mpr ⟨hi,hj⟩]
  have he : ⌊t⌋ = i+1 := Int.floor_eq_iff.mpr (by
    push_cast
    exact ⟨hj, by linarith only [h.2]⟩)
  have hh : |t-((i+1:ℤ):ℝ)| ≤ 1/4 := by
    push_cast
    exact abs_le.mpr ⟨by linarith only [hj], by linarith only [h.2]⟩
  rw [he, ← linked g hh, add_sub_cancel_right]

theorem cube_join (hp : p.Valid) {g : ℤ → ℝ → E} (hg : ∀ i, p.cube j univ (g i) r) :
    p.cube j univ (join g) (fee j * r) := by
  have h (i : ℤ) : p.cube j univ (link g i) (fee j * r) := by
    have w := modulate_cube hp (fun c _ _ h => hp.smul c h)
      (cube_translate (a := -(i:ℝ)) (cube_shade j) fun _ _ => mem_univ _)
      ((hp.cube ..).sub (hg (i+1)) (hg i))
    rw [show fee j * r = r + 2^j * (toll j * (r+r)) by unfold fee; ring]
    exact (hp.cube ..).add (hg i) w
  refine whole hp (δ := 1/4) (by norm_num) fun x => ?_
  refine cube_congr (cube_mono (h ⌊x⌋) (subset_univ _)) fun t ht => ?_
  exact (join_link g ⟨by linarith only [ht.1, Int.floor_le x],
    by linarith only [ht.2, Int.lt_floor_add_one x]⟩).symm

end

/-! ## Periodic and whole-line modes -/

inductive Mode
  | loop (period : ℝ)
  | run

def Mode.span : Mode → ℝ
  | .loop P => P
  | .run => 8

abbrev Tape (ι : Type*) := ℤ → ι → Wave → ℂ

variable {E : Type*} {M : Mode} {ι : Type*}

def Pattern (M : Mode) (f : Ground E) : Prop :=
  (∀ t, TPer (f t)) ∧ (∀ P, M = .loop P → Function.Periodic f P)

section

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

def Mode.cell (M : Mode) (f : Ground E) (i : ℤ) : Ground E :=
  match M with
  | .loop _ => f
  | .run => fun t => patch i f (t - i)

def Mode.unit (M : Mode) (f : Ground E) (i : ℤ) : Ground E :=
  stretch M.span (M.cell f i)

theorem fee_one (j : ℕ) : 1 ≤ fee j := by
  have := (cube_shade j).1
  exact le_add_of_nonneg_right (by positivity)

theorem unit_rect {f : Ground E} (h : rect m j f r) (M : Mode) (i : ℤ) :
    rect m j (M.unit f i) (boost M.span j * (fee j * r)) := by
  apply stretch_rect
  cases M with
  | loop _ => exact (rect_valid ..).mono h (le_mul_of_one_le_left h.1 (fee_one j))
  | run =>
    exact cube_translate (a := -(i:ℝ)) (cube_patch (ofNorm_valid.cube ..) i h)
      fun _ _ => mem_univ _

theorem unit_per {f : Ground E} (h : Pattern M f) (i : ℤ) :
    TPer (M.unit f i).uncurry := by
  have hp : Function.Periodic (M.cell f i) M.span := by
    cases M with
    | loop P => exact h.2 P rfl
    | run =>
      intro t
      change patch i f (t + 8 - i) = patch i f (t-i)
      rw [add_sub_right_comm, patch_per i f _]
  refine (tper_uncurry _).mpr ⟨?_, ?_⟩
  · intro t
    change M.cell f i (_ * M.span) = M.cell f i _
    rw [add_mul, one_mul, hp]
  · intro t
    change TPer (M.cell f i (t * M.span))
    cases M with
    | loop P => exact h.1 _
    | run =>
      intro x k
      simp only [Mode.cell, patch, Pi.smul_apply, h.1 _ x k]

def Mode.merge : Mode → (ℤ → Ground E) →ₗ[ℝ] Ground E
  | .loop _ => LinearMap.proj 0
  | .run => join

theorem merge_rect {g : ℤ → Ground E} (h : ∀ i, rect m j (g i) r) (M : Mode) :
    rect m j (M.merge g) (fee j * r) := by
  cases M with
  | loop _ => exact (rect_valid ..).mono (h 0) (le_mul_of_one_le_left (h 0).1 (fee_one j))
  | run => exact cube_join (ofNorm_valid.cube ..) h

theorem merge_pattern {g : ℤ → Ground E} (h : ∀ i, Pattern M (g i)) :
    Pattern M (M.merge g) := by
  cases M with
  | loop _ => exact h 0
  | run =>
    refine ⟨fun t x k => ?_, by simp⟩
    change join g t _ = join g t _
    simp only [join_apply, link, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, (h _).1 t x k]

theorem join_error {g : ℤ → Ground E} {y : E} {t : ℝ} {x : V 3}
    (h : ∀ i : ℤ, |t-i| ≤ 1 → ‖g i t x - y‖ ≤ r) : ‖join g t x - y‖ ≤ r := by
  let a := g ⌊t⌋ t x
  let b := g (⌊t⌋+1) t x
  let s := shade (t - ⌊t⌋)
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : 0 ≤ 1-s := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have ha : ‖a-y‖ ≤ r := h _ (abs_le.mpr
    ⟨by linarith only [Int.floor_le t], by linarith only [Int.lt_floor_add_one t]⟩)
  have hb : ‖b-y‖ ≤ r := h _ (abs_le.mpr
    ⟨by push_cast; linarith only [Int.floor_le t],
      by push_cast; linarith only [Int.lt_floor_add_one t]⟩)
  change ‖a + s • (b-a) - y‖ ≤ r
  rw [show a + s • (b-a) - y = (1-s) • (a-y) + s • (b-y) by
    simp only [sub_smul, one_smul, smul_sub]
    abel]
  apply (norm_add_le ..).trans
  rw [norm_smul, Real.norm_of_nonneg hs1, norm_smul, Real.norm_of_nonneg hs0]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha hs1) (mul_le_mul_of_nonneg_left hb hs0)).trans
    (le_of_eq (by ring))

end

/-! ## Record/render -/

variable {p q : ℕ} [Fintype ι]

def small (a : Tape ι) (r : ℝ) := ∀ i, Arrays.small (a i) r

def Mode.capture (M : Mode) (p q : ℕ) (f : Ground (ι → ℝ)) : Tape ι :=
  fun i => Arrays.record p q (M.unit f i)

structure Source (M : Mode) (p q : ℕ) (f : Ground (ι → ℝ)) (r : ℝ) : Prop where
  per : Pattern M f
  time : rect 0 p f r
  space : rect q 0 f r
  mix : rect 1 1 f r

def Mode.K (M : Mode) (p q : ℕ) :=
  2^q * max (boost M.span p * fee p) (boost M.span 0 * fee 0)

variable {f : Ground (ι → ℝ)} {a : Tape ι}

theorem Source.capture (hs : Source M p q f r) (hle : p ≤ q) :
    small (M.capture p q f) (M.K p q * r) := by
  intro i
  rw [Mode.K, mul_assoc]
  have hc := rect_continuous (unit_rect hs.mix M i) le_rfl le_rfl
  apply Arrays.record_small hc (unit_per hs.per i) hle
  · apply (rect_valid ..).mono (unit_rect hs.space M i)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) hs.mix.1
  · apply (rect_valid ..).mono (unit_rect hs.time M i)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left ..) hs.mix.1

def Mode.tile (M : Mode) (p q n : ℕ) (i : ℤ) : Tape ι →ₗ[ℝ] Ground (ι → ℝ) :=
  if |i| ≤ n then stretch (M.span)⁻¹ ∘ₗ Arrays.play p q n ∘ₗ LinearMap.proj i else 0

def Mode.render (M : Mode) (p q n : ℕ) : Tape ι →ₗ[ℝ] Ground (ι → ℝ) :=
  M.merge ∘ₗ LinearMap.pi (M.tile p q n)

def Mode.C (M : Mode) (m j : ℕ) :=
  fee j * (boost M.span⁻¹ j * (base^(m+j) * Arrays.fee))

variable {n : ℕ} {i : ℤ}

omit [Fintype ι] in
theorem tile_in (hi : |i| ≤ n) :
    M.tile p q n i a = stretch M.span⁻¹ (Arrays.play p q n (a i)) := by
  rw [Mode.tile, ite_eq_left hi]; rfl

omit [Fintype ι] in
theorem tile_out (hi : ¬ |i| ≤ n) : M.tile p q n i a = 0 := by
  rw [Mode.tile, ite_eq_right hi]; rfl

theorem render_rect (ha : small a r) (paid : Arrays.Paid p q m j) (M : Mode) (n : ℕ) :
    rect m j (M.render p q n a) (M.C m j * r) := by
  simp only [Mode.C, mul_assoc]
  change rect _ _ (M.merge (fun i => M.tile p q n i a)) _
  apply merge_rect
  intro i
  by_cases hi : |i| ≤ n
  · rw [tile_in hi]
    exact stretch_rect (Arrays.play_rect (ha i) paid n) _
  rw [tile_out hi]
  exact (rect_valid ..).zero_of_nonneg
    (mul_nonneg (zero_le_one.trans (boost_one ..))
      (mul_nonneg (pow_nonneg (zero_le_one.trans base_one) _)
        (mul_nonneg Arrays.fee_nonneg (ha i).1)))

theorem render_pattern (hM : M.span ≠ 0) : Pattern M (M.render p q n a) := by
  change Pattern M (M.merge (fun i => M.tile p q n i a))
  apply merge_pattern
  intro i
  by_cases hi : |i| ≤ n
  · rw [tile_in hi]
    have hp := (tper_uncurry _).mp (Arrays.play_per p q n (a i))
    refine ⟨fun t => hp.2 _, ?_⟩
    rintro P rfl t
    rw [stretch_apply, stretch_apply, add_mul,
      show P * (Mode.loop P).span⁻¹ = 1 from mul_inv_cancel₀ hM]
    exact hp.1 _
  rw [tile_out hi]
  exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem render_run_zero {t : ℝ} (ht : (n:ℝ)+1 < |t|) :
    Mode.run.render p q n a t = 0 := by
  change join _ t = _
  have hi (i : ℤ) (h : |t-i| ≤ 1) : ¬ |i| ≤ n := by
    intro he
    have he' : |(i:ℝ)| ≤ (n:ℝ) := by exact_mod_cast he
    apply ht.not_ge
    simpa only [add_sub_cancel] using
      ((abs_add_le (i:ℝ) (t-i)).trans (add_le_add he' h))
  have hf := Int.floor_le t
  have hg := Int.lt_floor_add_one t
  rw [join_apply, link]
  simp only [LinearMap.pi_apply]
  rw [tile_out (hi ⌊t⌋ (abs_le.mpr
    ⟨by linarith only [hf], by linarith only [hg]⟩)), tile_out (hi (⌊t⌋+1) (abs_le.mpr
    ⟨by push_cast; linarith only [hf], by push_cast; linarith only [hg]⟩))]
  simp

theorem render_error {d : ℕ} {s : ℝ} (hM : M.span ≠ 0)
    (hs : Source M p q f r) (hle : p ≤ q) (hd : d+6 ≤ p)
    (he : Arrays.fee * ((M.K p q * r) / ((n:ℝ)+1)^d) ≤ s)
    (t : ℝ) (x : V 3) (tail : M = .run → (n:ℝ) ≤ |t| → ‖f t x‖ ≤ s) :
    ‖M.render p q n (M.capture p q f) t x - f t x‖ ≤ s := by
  have local_bound (i : ℤ) (hi : |i| ≤ n) :
      ‖M.tile p q n i (M.capture p q f) t x - M.cell f i t x‖ ≤ s := by
    have h := Arrays.play_error (rect_continuous (unit_rect hs.mix M i) le_rfl le_rfl)
      (unit_per hs.per i) (hs.capture hle i) hle
      (show 0+0+d+6 ≤ p by omega) n
    rw [add_zero, pow_zero, one_mul] at h
    have ht := cube_apply (cube_apply h (mem_univ (t * M.span⁻¹))) (mem_univ x)
    simp only [Pi.sub_apply, Mode.unit, stretch_apply, inv_mul_cancel_right₀ hM] at ht
    rw [tile_in hi]
    exact le_trans ht he
  cases M with
  | loop P => exact local_bound 0 (by simp)
  | run =>
    change ‖join (fun i => Mode.run.tile p q n i _) t x - f t x‖ ≤ s
    refine join_error (fun i ht => ?_)
    by_cases hi : |i| ≤ n
    · have h := local_bound i hi
      simp only [Mode.cell, patch_hit i f ht, sub_add_cancel] at h
      exact h
    rw [tile_out hi, Pi.zero_apply, Pi.zero_apply, zero_sub, norm_neg]
    have hi' : (n:ℝ)+1 ≤ |(i:ℝ)| := by
      exact_mod_cast show (n:ℤ)+1 ≤ |i| by omega
    have h := abs_sub_le (i:ℝ) t 0
    rw [sub_zero, sub_zero, abs_sub_comm (i:ℝ)] at h
    exact tail rfl (by linarith only [ht,hi',h])

/-! ## Biases

To enforce a prior neighborhood by simple array bounds, we bias arrays by
rough encodings of the center. They need only finite rational tables.
-/

theorem capture_sub (M : Mode) (p q) (f g : Ground (ι → ℝ)) :
    M.capture p q (f-g) = M.capture p q f - M.capture p q g := by
  funext i
  rw [Pi.sub_apply, Mode.capture, Mode.capture, Mode.capture, ← map_sub,
    Mode.unit, Mode.unit, Mode.unit, ← map_sub]
  have he : M.cell (f-g) i = M.cell f i - M.cell g i := by
    cases M with
    | loop _ => rfl
    | run => funext t; simp only [Mode.cell, patch, Pi.sub_apply, smul_sub]
  rw [he]

structure Bias (ι : Type*) where
  table : ι → Wave → ℚ × ℚ
  fin (i : ι) : (Function.support (table i)).Finite

def ink (z : ℚ × ℚ) : ℂ := ⟨z.1, z.2⟩

def Bias.tape (b : Bias ι) : Tape ι := fun _ j k => ink (b.table j k)

open Filter

private theorem fades {c : Wave → ℂ} (h : Energy m j c r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in cofinite, wt m j k * ‖c k‖ ≤ ε :=
  ((summable_of_sum_le (fun _ => sq_nonneg _) h).tendsto_cofinite_zero.eventually
    (ge_mem_nhds (pow_pos hε 2))).mono fun _ h => le_of_sq_le_sq h hε.le

theorem ink_zero : ink 0 = 0 := Complex.ext (Rat.cast_zero) (Rat.cast_zero)

private theorem ink_near (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d, (‖z‖ ≤ ε → d = 0) ∧ ‖z - ink d‖ ≤ ε := by
  by_cases hz : ‖z‖ ≤ ε
  · exact ⟨0, fun _ => rfl, by rwa [ink_zero, sub_zero]⟩
  obtain ⟨s,hs⟩ := exists_rat_near z.re (half_pos hε)
  obtain ⟨t,ht⟩ := exists_rat_near z.im (half_pos hε)
  exact ⟨(s,t), fun h => (hz h).elim, (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add hs.le ht.le).trans (add_halves ε).le)⟩

theorem Source.bias {P} (hs : Source (.loop P) p q f r) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Bias ι, small ((Mode.loop P).capture p q f - b.tape) ε := by
  let M := Mode.loop P
  let y := M.unit f 0
  let c := Arrays.record p q y
  have he (l : ι) : ∀ᶠ k in cofinite, ‖c l k‖ ≤ ε := by
    have hc := rect_continuous (unit_rect hs.mix M 0) le_rfl le_rfl
    have hp := unit_per hs.per 0
    have hx := lift_energy hc hp (unit_rect hs.space M 0) l
    have ht := lift_energy hc hp (unit_rect hs.time M 0) l
    filter_upwards [fades hx hε, fades ht hε] with k hx ht
    change ‖Arrays.cost p q k • lift y l k‖ ≤ ε
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Arrays.cost_pos ..), Arrays.cost]
    rw [wt, pow_zero, mul_one] at hx
    rw [wt, pow_zero, one_mul] at ht
    rcases le_total (rt k ^ p) (rx k ^ q) with h|h
    · rw [max_eq_left h]
      exact hx
    rw [max_eq_right h]
    exact ht
  choose d hz hd using fun l k => ink_near (c l k) hε
  have fin (l : ι) : (Function.support (d l)).Finite :=
    show ∀ᶠ k in cofinite, d l k = 0 from
      (he l).mono fun k h => hz l k h
  exact ⟨⟨d,fin⟩, fun _ => ⟨hε.le, fun l k => hd l k⟩⟩

theorem render_congr {b : Tape ι} (h : ∀ i : ℤ, |i| ≤ n →
    ∀ l k, k ∈ box n → a i l k = b i l k) :
    M.render p q n a = M.render p q n b := by
  change M.merge (fun i => M.tile p q n i a) = M.merge (fun i => M.tile p q n i b)
  refine congrArg M.merge (funext fun i => ?_)
  by_cases hi : |i| ≤ n
  · have he : Arrays.cut n (a i) = Arrays.cut n (b i) := by
      funext l k
      rw [Arrays.cut_apply, Arrays.cut_apply]
      split
      · exact h i hi l k ‹_›
      · rfl
    simp only [tile_in hi, Arrays.play, LinearMap.comp_apply, he]
  rw [tile_out hi, tile_out hi]

end Codec.Panel
end

namespace Checker
open scoped Ultra.UPar

open Set Filter Ultra Ground Feas Codec Codec.Panel

/-! ## The building block

A single cell of the decoder produces a ground field (with any of our
finite-dimensional component spaces). The `Keys` are real arrays (in the
search they will be filled in with rational values); only entries in a finite
box are consulted. A `Cart` contains a fixed bias and range.

We allow two choices of regularity budget on space Fourier modes.
-/

abbrev Keys (ι : Type) := ι → ℤ → Wave → ℝ

/-- Bound (also used on key differences). -/
def holds {ι : Type} (x : Keys ι) (R : ℝ) :=
  ∀ l i k, |x l i k| ≤ R

lemma holds.sub {ι : Type} {x y : Keys ι} {R S : ℝ} (h : holds x R) (g : holds y S) :
    holds (x-y) (R+S) :=
  fun l i k => (abs_sub ..).trans (add_le_add (h l i k) (g l i k))

abbrev Lines (E : Type) [Coords E] := Coords.Index E × Bool

structure Cart (E : Type) [Coords E] where
  bias : Bias (Coords.Index E)
  gain : ℚ
  pos : 0 < (gain : ℝ)

namespace Cart

variable {E : Type} [Coords E]

abbrev radius (b : Cart E) : ℝ := b.gain

def send (b : Cart E) (x : Keys (Lines E)) : Tape (Coords.Index E) :=
  b.bias.tape + b.radius • fun i l k => ⟨x (l,false) i k, x (l,true) i k⟩

def capture (b : Cart E) (v : Tape (Coords.Index E)) : Keys (Lines E) :=
  let w := b.radius⁻¹ • (v - b.bias.tape)
  fun l i k => if l.2 then (w i l.1 k).im else (w i l.1 k).re

lemma back (b : Cart E) (v : Tape (Coords.Index E)) :
    b.send (b.capture v) = v := by
  change _ + b.radius • (b.radius⁻¹ • (v - _)) = v
  rw [smul_inv_smul₀ b.pos.ne', add_sub_cancel]

lemma valid (b : Cart E) {v : Tape (Coords.Index E)}
    (hv : small (v - b.bias.tape) b.radius) :
    holds (b.capture v) 1 := by
  let w := b.radius⁻¹ • (v - b.bias.tape)
  have h (i l k) : ‖w i l k‖ ≤ 1 := by
    rw [show w i l k = b.radius⁻¹ • (v - b.bias.tape) i l k from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr b.pos.le), inv_mul_le_iff₀ b.pos, mul_one]
    exact (hv i).2 l k
  rintro ⟨l,_|_⟩ i k
  · exact (Complex.abs_re_le_norm _).trans (h i l k)
  · exact (Complex.abs_im_le_norm _).trans (h i l k)

lemma diff (b : Cart E) {x y : Keys (Lines E)} {R : ℝ}
    (hr : 0 ≤ R) (h : holds (x-y) R) :
    small (b.send x - b.send y) (b.radius * (2*R)) := by
  rw [send, send, add_sub_add_left_eq_sub, ← smul_sub]
  refine fun i => ⟨mul_nonneg b.pos.le (by positivity), fun l k => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, norm_smul, Real.norm_of_nonneg b.pos.le]
  refine mul_le_mul_of_nonneg_left ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) b.pos.le
  rw [two_mul]
  exact add_le_add (h (l,false) i k) (h (l,true) i k)

end Cart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [CoordSpace E]

local instance : Fintype (Coords.Index E) := Fintype.ofFinite _

namespace Interlace

def outL : E →ₗ[ℝ] (Coords.Index E → ℝ) where
  toFun := Coords.get
  map_add' u v := funext (CoordSpace.add u v)
  map_smul' r u := funext (CoordSpace.smul r u)

lemma forward (u : E) : ‖outL u‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr (CoordSpace.le u)

lemma reverse (u : E) : ‖u‖ ≤ 2 * ‖outL u‖ :=
  CoordSpace.bound _ _ (norm_nonneg _) (norm_le_pi_norm (outL u))

def both : E ≃ₗ[ℝ] (Coords.Index E → ℝ) :=
  LinearEquiv.ofBijective outL ⟨(injective_iff_map_eq_zero _).mpr (fun u h =>
    norm_le_zero_iff.mp ((reverse u).trans_eq (by rw [h,norm_zero,mul_zero]))),
    fun y => (CoordSpace.surj y).imp (fun _ => funext)⟩

def out : Ground E →ₗ[ℝ] Ground (Coords.Index E → ℝ) :=
  ((outL (E := E)).compLeft _).compLeft _

def backL : (Coords.Index E → ℝ) →L[ℝ] E :=
  both.symm.toLinearMap.mkContinuous 2 (fun u =>
    (reverse (both.symm u)).trans_eq (congrArg (fun x => 2 * ‖x‖) (both.apply_symm_apply u)))

lemma backL_bound : ‖backL (E := E)‖ ≤ 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _

def back : Ground (Coords.Index E → ℝ) →ₗ[ℝ] Ground E :=
  (backL.toLinearMap.compLeft _).compLeft _

lemma get_back (g : Ground (Coords.Index E → ℝ)) (t x) :
    Coords.get (back g t x) = g t x :=
  both.apply_symm_apply _

end Interlace

lemma pattern_sub {G : Type} [AddCommGroup G] {M : Mode} {f g : Ground G}
    (hf : Pattern M f) (hg : Pattern M g) :
    Pattern M (f-g) :=
  ⟨fun t x k => congrArg₂ (·-·) (hf.1 t x k) (hg.1 t x k),
    fun P h t => congrArg₂ (·-·) (hf.2 P h t) (hg.2 P h t)⟩

lemma pattern_map {G H : Type} {M : Mode} {f : Ground G}
    (hf : Pattern M f) (m : G → H) :
    Pattern M (fun t x => m (f t x)) :=
  ⟨fun t x k => congrArg m (hf.1 t x k),
    fun P h t => funext fun x => congrArg m (congrFun (hf.2 P h t) x)⟩

structure Cell (θ : Turf) where
  place : Mode
  /-- Extra spatial prior. -/
  plus : Bool

variable {θ : Turf}

namespace Cell

open Interlace

variable (c : Cell θ)

abbrev depth (θ : Turf) := bar θ 840

def width := if c.plus then boost θ 9 else depth θ

def valid := θ.Valid ∧ c.place.span ≠ 0

lemma depth_le (h : c.valid) : depth θ ≤ c.width := by
  unfold width depth
  split
  · upar at h.1.tower
  · exact le_rfl

structure Suitable (f : Ground E) (R : ℝ) : Prop where
  pattern : Pattern c.place f
  iso : Iso (depth θ) univ f R
  space : c.plus → Rg (boost θ 9) 0 univ f R

def record (f : Ground E) : Codec.Panel.Tape (Coords.Index E) :=
  c.place.capture (depth θ) c.width (out f)

def fits (f : Ground E) (b : Cart E) :=
  small (c.record f - b.bias.tape) b.radius

def best (f : Ground E) (b : Cart E) := b.capture (c.record f)

def project (d : Dial θ) : Codec.Panel.Tape (Coords.Index E) →ₗ[ℝ] Ground E :=
  back ∘ₗ c.place.render (depth θ) c.width d.n

def render (d : Dial θ) (b : Cart E) (x : Keys (Lines E)) : Ground E :=
  c.project d (b.send x)

theorem render_get (d : Dial θ) (b : Cart E) (x : Keys (Lines E)) (t z) :
    Coords.get (c.render d b x t z) =
    c.place.render (depth θ) c.width d.n (b.send x) t z :=
  get_back ..

theorem compatible (d : Dial θ) (b : Cart E) {x y : Keys (Lines E)}
    (h : ∀ l (i : ℤ) k, |i| ≤ d.n → k ∈ Codec.box d.n → x l i k = y l i k) :
    c.render d b x = c.render d b y := by
  refine congrArg Interlace.back (Panel.render_congr fun i hi l k hk => ?_)
  simp only [Cart.send, Pi.add_apply, Pi.smul_apply, h _ i k hi hk]

variable {c} {f : Ground E} {R : ℝ} {b : Cart E}

lemma best_held (h : c.fits f b) : holds (c.best f b) 1 := b.valid h

lemma source (hc : c.valid) (hf : c.Suitable f R) :
    Source c.place (depth θ) c.width (out f) R := by
  have w {m j} (h : rect m j f R) : rect m j (out f) R :=
    rect_map (f := f) (outL (E := E)).toAddMonoidHom forward h
  refine ⟨pattern_map hf.pattern Coords.get, w (Iso_rg hf.iso (by simp)), w ?_,
    w (Iso_rg hf.iso (by unfold depth; upar at hc.1.tower))⟩
  unfold width
  split
  · exact hf.space ‹_›
  · exact Iso_rg hf.iso (by simp)

abbrev readCost (c : Cell θ) := c.place.K (depth θ) c.width

lemma record_small (hc : c.valid) (hf : c.Suitable f R) :
    small (c.record f) (c.readCost * R) :=
  (source hc hf).capture (depth_le c hc)

/-- A fixed cartridge suffices if no restriction on its radius. -/
lemma all_cartridge (hc : c.valid) (R : ℝ) :
    ∃ b : Cart E, ∀ f, c.Suitable f R → c.fits f b := by
  obtain ⟨q, hq⟩ := exists_rat_gt (max 0 (c.readCost * R))
  let blank : Bias (Coords.Index E) := ⟨fun _ => 0,fun _ => by simp⟩
  have hp := lt_of_le_of_lt (le_max_left ..) hq
  refine ⟨⟨blank,q,hp⟩, fun f hf => ?_⟩
  change small (c.record f - blank.tape) (q : ℝ)
  have zero : blank.tape = 0 := funext fun _ => funext fun _ => funext fun _ => ink_zero
  rw [zero, sub_zero]
  exact fun i => ⟨hp.le, fun l k =>
    ((record_small hc hf i).2 l k).trans ((le_max_right ..).trans hq.le)⟩

def periodic (θ : Turf) (P : ℝ) (b : Bool) : Cell θ := ⟨.loop P, b⟩

/-- For the ordinary periodic search about a fixed center we can choose
a cartridge as narrow as requested. -/
lemma narrow_cartridge {P : ℝ} {plus : Bool} (hc : (periodic θ P plus).valid)
    (hf : (periodic θ P plus).Suitable f R) (q : ℚ) (hq : 0 < (q : ℝ)) :
    ∃ b : Cart E, b.radius = q ∧ ∃ δ > 0, ∀ g,
      (periodic θ P plus).Suitable (g-f) δ → (periodic θ P plus).fits g b := by

  let c := periodic θ P plus
  obtain ⟨b,hb⟩ := Source.bias (P := P) (source hc hf) (half_pos hq)
  have km : 0 < max 1 c.readCost := lt_of_lt_of_le one_pos (le_max_left ..)
  let δ := (q/2:ℝ) / max 1 c.readCost
  have hd : 0 < δ := div_pos (half_pos hq) km
  have gain : c.readCost * δ ≤ q/2 :=
    (mul_le_mul_of_nonneg_right (le_max_right 1 _) hd.le).trans
      (mul_div_cancel₀ _ km.ne').le
  refine ⟨⟨b,q,hq⟩,rfl,δ,hd,fun g hg => ?_⟩
  have hs := record_small hc hg
  have e : c.record (g-f) = c.record g - c.record f := by
    rw [record, map_sub, capture_sub]; rfl
  rw [e] at hs
  change small (c.record g - b.tape) (q:ℝ)
  rw [← sub_add_sub_cancel _ (c.record f) b.tape]
  exact fun i => ⟨hq.le, fun l k =>
    (norm_add_le ..).trans ((add_le_add (((hs i).2 l k).trans gain) ((hb i).2 l k)).trans
      (add_halves _).le)⟩

variable {w : Codec.Panel.Tape (Coords.Index E)} {m j : ℕ}

lemma project_pattern (hc : c.valid) (d : Dial θ) :
    Pattern c.place (c.project d w) :=
  pattern_map (render_pattern hc.2) Interlace.backL

lemma project_cropped (h : c.place = .run) (d : Dial θ) (t : ℝ)
    (ht : (d.n:ℝ)+1 < |t|) :
    c.project d w t = 0 := by
  funext x
  change backL (c.place.render _ _ _ w t x) = 0
  rw [h, render_run_zero ht, Pi.zero_apply, map_zero]

lemma project_rect (d : Dial θ) (hw : small w R)
    (h : Arrays.Paid (depth θ) c.width m j) :
    Rg m j univ (c.project d w) (2 * (c.place.C m j * R)) := by
  have a := render_rect hw h c.place d.n
  exact Rg_valid.mono (RgOn_clm a backL)
    (mul_le_mul_of_nonneg_right backL_bound a.1)

lemma error (hc : c.valid) (hf : c.Suitable f R) (d : Dial θ)
    (t : ℝ) (x : V 3) {S : ℝ}
    (he : Arrays.fee * (c.readCost * R) * d.fee 40000 ≤ S)
    (tail : c.place = .run → (d.n:ℝ) ≤ |t| → ‖f t x‖ ≤ S) :
    ‖c.project d (c.record f) t x - f t x‖ ≤ 2*S := by
  refine (Interlace.reverse _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [map_sub]
  change ‖Coords.get (back (_ : Ground _) t x) - _‖ ≤ _
  rw [get_back]

  refine render_error (d := digits θ * 40000) hc.2 (source hc hf)
    (depth_le c hc) (by unfold depth; upar at hc.1.tower) ?_ t x
    (fun hp ht => (forward _).trans (tail hp ht))
  rw [pow_mul, div_eq_mul_inv, ← inv_pow, ← mul_assoc, ← Real.rpow_natCast, Nat.cast_ofNat]
  exact he

open scoped Topology

lemma tendsto (hc : c.valid) (hf : c.Suitable f R) :
    Tendsto (fun n => c.project ⟨n⟩ (c.record f)) atTop (𝓝 f) := by
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht' : Tendsto (fun n => (Dial.mk (θ := θ) n).tick) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (digits_pos hc.1).ne').comp ht).inv_tendsto_atTop
  have hr : Tendsto (fun n =>
      2*(Arrays.fee * (c.readCost * R) * (Dial.mk (θ := θ) n).fee 40000)) atTop (𝓝 0) := by
    have h := ht'.rpow_const (p := 40000) (.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at h
    exact ((h.const_mul _).const_mul _).mono_right (by simp)
  refine tendsto_pi_nhds.mpr fun t => tendsto_pi_nhds.mpr fun x =>
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hr)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |t|)]
    with n hn
  rw [dist_eq_norm]
  exact error hc hf _ t x le_rfl (fun _ h => (hn.not_ge h).elim)

lemma record_rect (hc : c.valid) (hf : c.Suitable f R)
    (h : Arrays.Paid (depth θ) c.width m j) :
    Rg m j univ f (2 * (c.place.C m j * (c.readCost * R))) := by
  have cl (T) : IsClosed {u : Ground E | Rg m j univ u T} :=

    Gauge.isClosed_cube fun _ => Gauge.isClosed_cube fun _ =>
      isClosed_le continuous_norm continuous_const
  exact (cl _).mem_of_tendsto (tendsto hc hf) (.of_forall fun _ =>
    project_rect _ (record_small hc hf) h)

end Cell

/-! ## Grid quality on the verification scales -/

namespace Cell

abbrev active (θ : Turf) := bar θ 830

structure Playing (c : Cell θ) (f : Hy (Ground E)) (R : Hy ℝ) : Prop where
  pattern : Ev (Pattern c.place f)
  iso : f ≲g[Iso (active θ) univ] R
  space : c.plus → f ≲g[Rg (boost θ 8 + 1) 2 univ] R

structure Lit (c : Cell θ) (d : Hy (Dial θ)) (b : Hy (Cart E)) (f : Hy (Ground E)) :
    Prop where
  valid : c.valid
  source : ∃ R : ℝ, Ev (c.Suitable f R)
  fit : Ev (c.fits f b)
  radius : b.radius ≲ 1
  tail : ∃ z : Hy ℝ, z ≲ d.fee 40000 ∧
    Ev (c.place = .run → ∀ t : ℝ, (d.n:ℝ) ≤ |t| → ∀ x, ‖f t x‖ ≤ z)

variable {c : Cell θ}
  {f : Hy (Ground E)} {R : Hy ℝ}
  {d : Hy (Dial θ)} {b : Hy (Cart E)}

omit [Coords E] [CoordSpace E] in
lemma Playing.of_rect (hc : c.valid) (hp : Ev (Pattern c.place f))
    (h : ∀ m j : ℕ, Arrays.Paid (depth θ) c.width m j →
      f ≲g[Rg m j univ] R) :
    c.Playing f R := by
  refine ⟨hp,?_,fun plus => h _ _ ?_⟩
  · rw [← IsoOn_univ]
    refine GBound.isoOn_of_rg fun m j hm =>
      h m j (Arrays.paid (depth_le c hc) ?_)
    rw [hm]
    unfold active depth
    upar at hc.1.tower
  · rw [width, ite_eq_left plus]
    unfold depth
    exact Arrays.paid_extra (by upar at hc.1.tower) (by upar at hc.1.tower)

lemma Playing.project (hc : c.valid)
    {a : Hy (Codec.Panel.Tape (Coords.Index E))}
    {z : Hy ℝ} (ha : Ev (small a z)) (hz : z ≲ R) :
    c.Playing (c.project d a) R :=
  .of_rect hc (.of_forall (project_pattern hc d)) fun _ _ h =>
    (GBound.of_ball (ha.mono (fun hw => project_rect d hw h))).trans_base
      ((hz.const_mul _).const_mul _)

namespace Lit

variable (hf : c.Lit d b f)
include hf

lemma plays : c.Playing f 1 := by
  obtain ⟨z,hz⟩ := hf.source
  exact .of_rect hf.valid (hz.mono (·.pattern)) fun _ _ h =>
    (GBound.of_ball (hz.mono (fun hs => record_rect hf.valid hs h))).trans_base
      (.const _)

lemma held : Ev (holds (c.best f b) 1) :=
  hf.fit.mono fun h => best_held h

lemma accurate :
    c.render d b (c.best f b) - f ≲g[Iso (bar θ 810) univ] d.fee 400 := by
  obtain ⟨z,hz⟩ := hf.source
  simp only [render,best,Cart.back]
  have hr : c.Playing (c.project d (c.record f)) 1 :=
    .project hf.valid (hz.mono (fun hs => record_small hf.valid hs)) (.const _)
  have hi := Iso_valid.evValid.sub hr.iso hf.plays.iso
  refine fee_iso_blend (t := 0.98) (a := 40000) (b := 0) (n := active θ)
    ?_ (by simpa only [Dial.zero] using hi)
    (by norm_num) (by unfold active; upar at hf.valid.1.tower) (by norm_num)

  obtain ⟨w,hw,tail⟩ := hf.tail
  let e : Hy ℝ := Arrays.fee * (c.readCost * z) * d.fee 40000
  have he : e ≲ d.fee 40000 := Bound.const_mul _ (.refl _)
  refine (GBound.of_ball ((hz.and tail).mono ?_)).trans_base
    ((he.abs.add hw.abs).const_mul 2)
  rintro i ⟨hs,ht⟩
  exact Gauge.cube_zero_iff.mpr ⟨by positivity,
    fun _ _ => error hf.valid hs d _ _
      (show e ≤ _ from (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      fun g h => (ht g _ h _).trans ((le_abs_self _).trans
        (le_add_of_nonneg_left (abs_nonneg _)))⟩

variable {x : Hy (Keys (Lines E))}

lemma emits (hx : Ev (holds x 1)) :
    c.Playing (c.render d b x) 1 := by
  obtain ⟨z,hz⟩ := hf.source
  have hbr : b.radius * (2 * (1+1)) ≲ 1 := by
    simpa only [one_mul] using hf.radius.mul (.const (2*(1+1)))
  refine .project hf.valid ((hx.and (hf.held.and hz)).mono ?_)
    (hbr.add (.const (c.readCost*z)))
  rintro i ⟨hi,hb,hs⟩
  have h := b.diff (by norm_num) (hi.sub hb)
  rw [best,b.back] at h
  rw [← sub_add_cancel (b.send x) (c.record f)]
  have k := record_small hf.valid hs
  exact fun j => ⟨add_nonneg (h j).1 (k j).1, fun l a =>
    (norm_add_le ..).trans (add_le_add ((h j).2 l a) ((k j).2 l a))⟩

private lemma distance {z : Hy ℝ} (hz : Ev (0 ≤ z))
    (hx : Ev (holds (x - c.best f b) z))
    (hb : b.radius * (2 * z) ≲ R) (he : d.fee 400 ≲ R) :
    c.render d b x - f ≲g[Iso (bar θ 810) univ] R := by
  rw [show (fun [UIdx] => c.render d b x - f) = (fun [UIdx] =>
    (c.project d (b.send x - b.send (c.best f b))) +
    (c.render d b (c.best f b) - f)) by simp only [map_sub, render, sub_add_sub_cancel]]
  refine Iso_valid.evValid.add ?_ (hf.accurate.trans_base he)
  refine GBound.iso_of_le
    (Playing.project hf.valid ((hz.and hx).mono (fun h => b.diff h.1 h.2)) hb).iso ?_
  unfold active
  upar at hf.valid.1.tower

/-- Excellent accuracy for an absolute neighborhood about the best keys. -/
lemma ball (hx : Ev (holds (x - c.best f b) (d.fee 400))) :
    c.render d b x - f ≲g[Iso (bar θ 810) univ] d.fee 400 :=
  distance hf (.of_forall (d.pos _).le) hx (by
    simpa only [one_mul] using hf.radius.mul ((Bound.refl (d.fee 400)).const_mul 2)) (.refl _)

/-- All keys give results close to the target if the gain is small. -/
lemma all_keys (hx : Ev (holds x 1)) :
    c.render d b x - f ≲g[Iso (bar θ 810) univ] b.radius + d.fee 400 := by
  refine distance hf (z := 1+1) (.of_forall (by norm_num)) ((hx.and hf.held).mono
    fun h => h.1.sub h.2) ?_ ?_

  · have h : b.radius ≲ b.radius + d.fee 400 :=
      .of_le (.of_forall b.pos.le) (.of_forall (le_add_of_nonneg_right (d.pos _).le))
    simpa only [mul_one] using h.mul (.const (2*(1+1)))
  · exact .of_le (.of_forall (d.pos _).le) (.of_forall (le_add_of_nonneg_left b.pos.le))

end Lit

end Cell

end Checker

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
