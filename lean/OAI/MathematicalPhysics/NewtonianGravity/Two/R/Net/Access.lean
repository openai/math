module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.R.Net.Pump
public import OAI.MathematicalPhysics.NewtonianGravity.Two.R.Cone
import OAI.MathematicalPhysics.NewtonianGravity.Superpose

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.R.Net

open Filter Pair
open scoped Topology FastNormed

/-- A successful forward step from x', with precision improved from p^7
to p^14 in scaled units. Write σ for the pair (scale, spin/scale) and r
for the ratio of the new scale to the old. -/
def Hit (R : Reln) (σ : Pair) (r : ℝ) (y : Pair) (p : ℝ) (x' : Pair) : Prop :=
  ∃ y', dist y' y ≤ p ^ 14 ∧ R (σ.1 * σ.2) (σ.1 • x') ((σ.1 * r) • y')

/-- The single step for repeated expansion. -/
def Boost (R : Reln) (h b : ℝ) (e : Pair) : Prop :=
  ∀ (σ : Pair), dist σ 0 ≤ h ^ 8 → ∀ r, dist r b ≤ h ^ 8 →
    ∀ y, dist y e ≤ h ^ 8 → ∀ p ∈ Set.Icc 0 h,
    ∃ x, dist x e ≤ h ^ 8 ∧ ∀ x', dist x' x ≤ p ^ 7 → Hit R σ r y p x'

structure Gear (R : Reln) (w : Pair) (A : End) (h : ℝ) : Prop where
  has : Has R A
  dominant : Dominant A
  expanding : 1 < lam A
  proj_ne : proj A w ≠ 0
  pos : 0 < h
  small : h < 1
  boost : Boost R h (lam A) (proj A w)

/-! ## Estimates with a small parameter -/

open Asymptotics

variable {ι : Type} {l : Filter ι} {q : ι → ℝ} {n m : ℕ}

structure Tiny (l : Filter ι) (q : ι → ℝ) : Prop where
  tendsto : Tendsto q l (𝓝 0)
  nonneg : ∀ᶠ i in l, 0 ≤ q i

lemma Tiny.pow (hq : Tiny l q) (hn : n ≠ 0) :
    Tendsto (fun i => q i ^ n) l (𝓝 0) := by
  simpa only [zero_pow hn] using hq.tendsto.pow n

section

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
variable {a : X} {x x' : ι → X} {b : Y} {y y' : ι → Y}

/-- A perturbation of order q^n, with common limit a. -/
structure Shift (l : Filter ι) (q : ι → ℝ) (n : ℕ) (a : X) (x x' : ι → X) : Prop where
  src : Tendsto x l (𝓝 a)
  dst : Tendsto x' l (𝓝 a)
  est : (fun i => x' i - x i) =O[l] (fun i => q i ^ n)

namespace Shift

lemma refl (h : Tendsto x l (𝓝 a)) : Shift l q n a x x :=
  ⟨h, h, by simp only [sub_self]; exact isBigO_zero ..⟩

lemma prod (hx : Shift l q n a x x') (hy : Shift l q n b y y') :
    Shift l q n (a, b) (fun i => (x i, y i)) (fun i => (x' i, y' i)) :=
  ⟨hx.src.prodMk_nhds hy.src, hx.dst.prodMk_nhds hy.dst, hx.est.prod_left hy.est⟩

lemma congr {a' : X} {u : ι → X} (hx : Shift l q n a x x')
    (ha : a = a') (hu : x =ᶠ[l] u) : Shift l q n a' u x' := by
  subst a'
  exact ⟨hx.src.congr' hu, hx.dst, hx.est.congr' (EventuallyEq.rfl.sub hu) .rfl⟩

lemma of_bound (hq : Tiny l q) (hn : n ≠ 0) (hx : Tendsto x l (𝓝 a))
    {C : ℝ} (h : ∀ᶠ i in l, dist (x' i) (x i) ≤ C * q i ^ n) :
    Shift l q n a x x' := by
  have he : (fun i => x' i - x i) =O[l] (fun i => q i ^ n) := by
    refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [h, hq.nonneg] with i hi hq
    rwa [← dist_eq_norm, Real.norm_of_nonneg (pow_nonneg hq _)]
  refine ⟨hx, ?_, he⟩
  simpa only [sub_add_cancel, zero_add] using (he.trans_tendsto (hq.pow hn)).add hx

lemma of_le (hq : Tiny l q) (hn : n ≠ 0) (hx : Tendsto x l (𝓝 a))
    (h : ∀ᶠ i in l, dist (x' i) (x i) ≤ q i ^ n) : Shift l q n a x x' :=
  of_bound hq hn hx (C := 1) (by simpa only [one_mul])

lemma bound' (hx : Shift l q n a x x') (hq : Tiny l q) (hm : m < n)
    {C : ℝ} (hC : 0 < C) : ∀ᶠ i in l, dist (x' i) (x i) ≤ C * q i ^ m := by
  have he := hx.est.trans_isLittleO ((isLittleO_pow_pow hm).comp_tendsto hq.tendsto)
  filter_upwards [he.bound hC, hq.nonneg] with i hi hq
  rwa [Function.comp_apply, ← dist_eq_norm, Real.norm_of_nonneg (pow_nonneg hq _)] at hi

lemma bound (hx : Shift l q n a x x') (hq : Tiny l q) (hm : m < n) :
    ∀ᶠ i in l, dist (x' i) (x i) ≤ q i ^ m := by
  simpa only [one_mul] using hx.bound' hq hm zero_lt_one

lemma weaken (hx : Shift l q n a x x') (hq : Tiny l q) (hm : m < n) :
    Shift l q m a x x' :=
  ⟨hx.src, hx.dst, hx.est.trans ((isLittleO_pow_pow hm).comp_tendsto hq.tendsto).isBigO⟩

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]

lemma map (hx : Shift l q n a x x') {f : X → Y} (hf : ContDiffAt ℝ 1 f a) :
    Shift l q n (f a) (fun i => f (x i)) (fun i => f (x' i)) := by
  refine ⟨hf.continuousAt.tendsto.comp hx.src, hf.continuousAt.tendsto.comp hx.dst,
    IsBigO.trans ?_ hx.est⟩
  obtain ⟨C, s, hs, hlip⟩ := hf.exists_lipschitzOnWith
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hx.src hs, hx.dst hs] with i hi hi'
  exact hlip.norm_sub_le hi' hi

/-- Implicit function estimate: move a parameter x and a target y,
then adjust the solution z, staying within the same order. -/
lemma solve [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {c : Z} {z : ι → Z}
    (hx : Shift l q n a x x') (hy : Shift l q n b y y') (hz : Tendsto z l (𝓝 c))
    (f : X × Z → Y) (hf : ContDiffAt ℝ 1 f (a, c)) (hb : f (a, c) = b)
    (hi : (fderiv ℝ (fun t => f (a, t)) c).IsInvertible)
    (h : ∀ᶠ i in l, f (x i, z i) = y i) :
    ∃ z', Shift l q n c z z' ∧ ∀ᶠ i in l, f (x' i, z' i) = y' i := by
  let g (p : (X × Y) × Z) := f (p.1.1, p.2) - p.1.2
  have hg : ContDiffAt ℝ 1 g ((a, b), c) :=
    (hf.comp ((a, b), c) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have hgi : (fderiv ℝ (fun t => g ((a, b), t)) c).IsInvertible := by
    change (fderiv ℝ (fun t => f (a, t) - b) c).IsInvertible
    rwa [fderiv_sub_const (f := fun t => f (a, t))]
  obtain ⟨σ, h0, hσ, he, hu⟩ := exists_implicit hg one_ne_zero (sub_eq_zero.mpr hb) hgi
  have hp := hx.prod hy
  refine ⟨_, (hp.map hσ).congr h0 ?_, (hp.dst.eventually he).mono fun _ => sub_eq_zero.mp⟩
  filter_upwards [h, (hp.src.prodMk_nhds hz).eventually hu] with i he hu
  exact hu.mp (sub_eq_zero.mpr he)

end Shift

end

/-! ## Rounding -/

def diag (r : ℝ) : Pair := (r, r)

def snap (c : Pair) : Pair :=
  if c = 0 then 0 else ((Wind.rounded c.1).1, (Wind.rounded c.2).1)

def cost : ℝ := 2 ^ (5 / 2 : ℝ)

lemma snap_coord {r a : ℝ} (hr : 0 < r) (ha : dist a (r ^ 2) ≤ (1 / 2) * r ^ 2) :
    0 < a ∧ ticks (Wind.rounded a).1 ∧ dist (Wind.rounded a).1 a ≤ cost * r ^ 5 := by
  rw [Real.dist_eq, abs_le] at ha
  have hp : 0 < a := by linear_combination ha.1 + (pow_pos hr 2) / 2
  have hle : a ≤ 2 * r ^ 2 := by linear_combination ha.2 + (sq_nonneg r) / 2
  refine ⟨hp, ticks_fst (Wind.rounded_mesh hp), (Wind.rounded_est hp).1.trans ?_⟩
  apply (Real.rpow_le_rpow hp.le hle (by norm_num : (0 : ℝ) ≤ 5 / 2)).trans
  rw [Real.mul_rpow zero_le_two (sq_nonneg _), ← Real.rpow_natCast_mul hr.le,
    show (↑(2 : ℕ) : ℝ) * (5 / 2) = ↑(5 : ℕ) by norm_num, Real.rpow_natCast]
  exact le_rfl

lemma snap_est {r : ℝ} {c : Pair} (hr : 0 ≤ r)
    (h : dist c (diag (r ^ 2)) ≤ (1 / 2) * r ^ 2) :
    tickPair (snap c) ∧ dist (snap c) c ≤ cost * r ^ 5 := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    rw [zero_pow (by decide), mul_zero, dist_le_zero] at h
    change c = 0 at h
    rw [h, snap, ite_eq_left rfl, dist_self, zero_pow (by decide), mul_zero]
    exact ⟨.inl rfl, le_rfl⟩
  · rw [Prod.dist_eq, max_le_iff] at h
    obtain ⟨hne, h₁, hh₁⟩ := snap_coord hp h.1
    obtain ⟨-, h₂, hh₂⟩ := snap_coord hp h.2
    rw [snap, ite_eq_right (fun he => hne.ne' (congrArg Prod.fst he)), Prod.dist_eq]
    exact ⟨.inr ⟨h₁, h₂⟩, max_le hh₁ hh₂⟩

/-- Rounding cost at a setting near q^(2m) is of order q^(5m).
This includes the zero case. -/
lemma round_knob (m : ℕ) (hm : m ≠ 0) (hn : m * 2 < n)
    {c : ι → Pair} (hq : Tiny l q)
    (hc : Shift l q n 0 (fun i => diag (q i ^ (m * 2))) c) :
    ∃ c', Shift l q (m * 5) 0 c c' ∧ ∀ᶠ i in l, tickPair (c' i) := by
  have h : ∀ᶠ i in l, tickPair (snap (c i)) ∧
      dist (snap (c i)) (c i) ≤ cost * q i ^ (m * 5) := by
    filter_upwards [hc.bound' hq hn (half_pos zero_lt_one), hq.nonneg] with i hi hq
    rw [pow_mul] at hi ⊢
    exact snap_est (pow_nonneg hq _) hi
  rw [eventually_and] at h
  exact ⟨_, Shift.of_bound hq (mul_ne_zero hm (by decide)) hc.dst h.2, h.1⟩

/-! ## The single step -/

abbrev Family := Pair × Pair → End

abbrev Op₂ := Raw (Pair × Pair)

/-- Local data of an operation at its expanding eigenvector. -/
structure Interior (R : Reln) (F : Op₂) (b : ℝ) (e : Pair) : Prop where
  ne : b ≠ 0
  smooth : ContDiffAt ℝ 1 F (0, 0, e)
  fixed : F (0, 0, e) = b • e
  coarse : (fderiv ℝ (fun c => F ((c, 0), 0, e)) 0).IsInvertible
  fine : (fderiv ℝ (fun d => F ((0, d), 0, e)) 0).IsInvertible
  input : (fderiv ℝ (fun x => F (0, 0, x)) e).IsInvertible
  step : ∀ᶠ z in 𝓝 ((0 : Pair × Pair), (0 : Pair), e), tickBoth z.1 →
    R (z.2.1.1 * z.2.1.2) (z.2.1.1 • z.2.2) (z.2.1.1 • F z)

variable {R : Reln} {w : Pair} {H : Family} {F : Op₂} {b : ℝ} {e : Pair}

lemma makeInterior (hp : Pump w H) (hF : Model R tickBoth H F) :
    Interior R F (lam (H 0)) (proj (H 0) w) := by
  unfold Model at hF
  let e := proj (H 0) w
  have h0 := hF.self_of_nhds e
  have key {g : Pair → Pair × Pair} (hg : Tendsto g (𝓝 0) (𝓝 0))
      (ha : Active (fun c => H (g c)) e) :
      (fderiv ℝ (fun c => F (g c, 0, e)) 0).IsInvertible := by
    have he : (fun c => F (g c, 0, e)) =ᶠ[𝓝 0] (fun c => H (g c) e) :=
      (hg.eventually hF).mono fun _ hc => (hc e).at_zero
    rw [he.fderiv_eq]
    exact (isInvertible_iff _).mpr ha
  refine ⟨(zero_lt_one.trans hp.expanding).ne', h0.smooth,
    h0.at_zero.trans (hp.dominant.eigen w),
    key (tendsto_id.prodMk_nhds tendsto_const_nhds) hp.coarse,
    key (tendsto_const_nhds.prodMk_nhds tendsto_id) hp.fine, ?_, h0.step⟩
  have he : (fun x => F (0, 0, x)) = ⇑(H 0) :=
    funext fun x => (hF.self_of_nhds x).at_zero
  rw [he, (H 0).hasFDerivAt.fderiv]
  exact (isInvertible_iff _).mpr hp.nonsingular

/-- To prove a statement uniformly it is enough to prove it on any net
of test points (assuming one such net). -/
lemma uniform {α : Type} {P Q : ι → α → Prop}
    (a : ι → α) (ha : ∀ᶠ i in l, P i (a i))
    (h : ∀ f : ι → α, (∀ᶠ i in l, P i (f i)) → ∀ᶠ i in l, Q i (f i)) :
    ∀ᶠ i in l, ∀ x, P i x → Q i x := by
  classical
  let f i := if h : ∃ x, P i x ∧ ¬ Q i x then h.choose else a i
  have hf : ∀ᶠ i in l, P i (f i) := by
    filter_upwards [ha] with i hi
    unfold f
    split
    · rename_i h; exact h.choose_spec.1
    · exact hi
  filter_upwards [h f hf] with i hi x hx
  by_contra hn
  have hn' : ∃ x, P i x ∧ ¬ Q i x := ⟨x, hx, hn⟩
  rw [show f i = _ from dite_eq_left hn'] at hi
  exact hn'.choose_spec.2 hi

lemma Tiny.diag (hq : Tiny l q) (hn : n ≠ 0) :
    Tendsto (fun i => diag (q i ^ n)) l (𝓝 0) :=
  (hq.pow hn).prodMk_nhds (hq.pow hn)

lemma uniform_shift {X : Type} [NormedAddCommGroup X] {a : X} {u : ι → X}
    {P : ι → X → Prop}
    (hq : Tiny l q) (hu : Tendsto u l (𝓝 a))
    (h : ∀ x, Shift l q 6 a u x → ∀ᶠ i in l, P i (x i)) :
    ∀ᶠ i in l, ∀ x, dist x (u i) ≤ q i ^ 8 → P i x := by
  apply uniform u
  · filter_upwards [hq.nonneg] with i hi
    rw [dist_self]
    exact pow_nonneg hi _
  intro x hx
  exact h x ((Shift.of_le hq (by decide) hu hx).weaken hq (by decide))

lemma precision {p : ι → ℝ} (hq : Tiny l q) (hp : ∀ᶠ i in l, p i ∈ Set.Icc 0 (q i)) :
    Tiny l p ∧ Shift l q 6 (0 : Pair) (fun _ => 0) (fun i => diag (p i ^ 6)) := by
  obtain ⟨hn, hl⟩ := eventually_and.mp hp
  refine ⟨⟨squeeze_zero' hn hl hq.tendsto, hn⟩, ?_⟩
  have h : Shift l q 6 0 (fun _ => 0) (fun i => p i ^ 6) := by
    refine Shift.of_le hq (by decide) tendsto_const_nhds ?_
    filter_upwards [hp] with i hi
    rw [dist_zero_right, Real.norm_of_nonneg (pow_nonneg hi.1 _)]
    exact pow_le_pow_left₀ hi.1 hi.2 _
  exact h.prod h

namespace Interior

variable (hf : Interior R F b e)
include hf

/-- The second stage: correct for a possible input error of size p^7
by moving the fine knob, then round. We have planned for the fine knob
to be at p^6, so rounding costs only order p^15. -/
lemma finish {r p : ι → ℝ} {σ y x c : ι → Pair}
    (hr : Tendsto r l (𝓝 b)) (hp : Tiny l p) (hσ : Tendsto σ l (𝓝 0))
    (hy : Tendsto y l (𝓝 e)) (hx : Tendsto x l (𝓝 e))
    (hc : Tendsto c l (𝓝 0)) (hct : ∀ᶠ i in l, tickPair (c i))
    (he : ∀ᶠ i in l, F ((c i, diag (p i ^ 6)), σ i, x i) = r i • y i) :
    ∀ᶠ i in l, ∀ x', dist x' (x i) ≤ p i ^ 7 → Hit R (σ i) (r i) (y i) (p i) x' := by
  apply uniform x
  · filter_upwards [hp.nonneg] with i hi
    rw [dist_self]
    exact pow_nonneg hi _
  intro x' hx'
  have hmove := Shift.of_le hp (by decide) hx hx'
  obtain ⟨d, hd, he'⟩ :=
    ((Shift.refl hc).prod ((Shift.refl hσ).prod hmove)).solve
      (.refl (hr.smul hy)) (hp.diag (n := 6) (by decide))
      (fun z => F ((z.1.1, z.2), z.1.2))
      (ContDiffAt.fun_comp (g := F) _ hf.smooth
        ((contDiffAt_fst.fst.prodMk contDiffAt_snd).prodMk contDiffAt_fst.snd))
      hf.fixed hf.fine he
  obtain ⟨d', hround, hdt⟩ := round_knob 3 (by decide) (by decide) hp hd

  have hz := ((Shift.refl hc).prod hround).prod (Shift.refl (hσ.prodMk_nhds hmove.dst))
  have hfz := (hz.map hf.smooth).congr hf.fixed he'
  have hy' := ((Shift.refl hr).prod hfz).map (f := fun z => z.1⁻¹ • z.2)
    ((contDiffAt_fst.inv hf.ne).smul contDiffAt_snd)

  filter_upwards [hz.dst.eventually hf.step, hct, hdt, hr.eventually_ne hf.ne,
    hy'.bound hp (show 14 < 3 * 5 by decide)] with i hstep hc hd hr hy
  rw [inv_smul_smul₀ hr] at hy
  refine ⟨_, hy, ?_⟩
  rw [mul_smul, smul_inv_smul₀ hr]
  exact hstep ⟨hc, hd⟩

/-- Work as h tends to zero. Nominally our coarse knob is set at h^4,
fine at zero, and we have a corresponding expanding eigenpair (r₀, y₀).
We allow the ratio r and target y to move slightly from here. -/
lemma boost {h r₀ : ι → ℝ} {y₀ : ι → Pair} (hh : Tiny l h)
    (hr₀ : Tendsto r₀ l (𝓝 b)) (hy₀ : Tendsto y₀ l (𝓝 e))
    (he : ∀ᶠ i in l, F ((diag (h i ^ 4), 0), 0, y₀ i) = r₀ i • y₀ i) :
    ∀ᶠ i in l, Boost R (h i) (r₀ i) (y₀ i) := by
  unfold Boost
  refine uniform_shift hh tendsto_const_nhds fun σ hσ =>
    uniform_shift hh hr₀ fun r hr =>
      uniform_shift hh hy₀ fun y hy =>
        uniform h (hh.nonneg.mono (fun _ hi => ⟨hi, le_rfl⟩)) fun p hp => ?_
  obtain ⟨hp, hd⟩ := precision hh hp
  have ht := (hr.prod hy).map (f := fun z => z.1 • z.2) (contDiffAt_fst.smul contDiffAt_snd)

  -- Move the coarse knob to attain the target from y₀, with fine set at p^6.
  obtain ⟨c, hc, he₁⟩ := (hd.prod (hσ.prod (.refl hy₀))).solve
    ht (hh.diag (n := 4) (by decide))
    (fun z => F ((z.2, z.1.1), z.1.2))
    (ContDiffAt.fun_comp (g := F) _ hf.smooth
      ((contDiffAt_snd.prodMk contDiffAt_fst.fst).prodMk contDiffAt_fst.snd))
    hf.fixed hf.coarse he

  -- Round the coarse knob and move the input x to compensate,
  -- at order h^10.
  obtain ⟨c', hround, hct⟩ := round_knob 2 (by decide) (by decide) hh hc
  obtain ⟨x, hx, he₂⟩ := ((hround.prod (.refl hd.dst)).prod (.refl hσ.dst)).solve
    (.refl ht.dst) hy₀
    (fun z => F (z.1.1, z.1.2, z.2))
    (ContDiffAt.fun_comp (g := F) _ hf.smooth
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd)))
    hf.fixed hf.input he₁

  filter_upwards [hx.bound hh (show 8 < 2 * 5 by decide),
    hf.finish hr.dst hp hσ.dst hy.dst hx.dst hround.dst hct he₂] with i hx hh
  exact ⟨_, hx, hh⟩

end Interior

lemma knob_seq :
    ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, 0 < h i ∧ tickPair (diag (h i ^ 4)) := by
  let q i := (Wind.mesh i).1
  have hq : Tendsto q atTop (𝓝 0) :=
    continuousAt_fst.tendsto.comp Wind.tendsto_mesh
  refine ⟨fun i => √(√(q i)), by simpa only [Real.sqrt_zero] using hq.sqrt.sqrt, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with i hi
  have hm := Wind.isMesh_mesh hi
  have hp : 0 < q i := hm.fst_pos
  rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hp.le]
  have ht := ticks_fst hm
  exact ⟨Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hp), .inr ⟨ht, ht⟩⟩

/-- An expanding operation equipped for scale-by-scale control. -/
theorem Supply.gear (s : Supply R) (hw : w ≠ 0) :
    ∃ A h, Gear R w A h := by
  obtain ⟨H, hop, hp⟩ := s.pump hw
  obtain ⟨h, hh, ht⟩ := knob_seq
  let knob i := (diag (h i ^ 4), (0 : Pair))
  have htiny : Tiny atTop h := ⟨hh, ht.mono fun _ hi => hi.1.le⟩
  have hk : Tendsto knob atTop (𝓝 0) :=
    (htiny.diag (by decide)).prodMk_nhds tendsto_const_nhds
  let A i := H (knob i)
  have ha : Tendsto A atTop (𝓝 (H 0)) := hop.smooth.continuousAt.tendsto.comp hk
  have hd := ha.eventually hp.dominant.eventually
  have hr := lam_cont.continuousAt.tendsto.comp ha
  have hy := (hp.dominant.proj_cont w).tendsto.comp ha
  have hb : ∀ᶠ i in atTop, Boost R (h i) (lam (A i)) (proj (A i) w) := by
    obtain ⟨F, hf⟩ := hop
    refine (makeInterior hp hf).boost htiny hr hy ?_
    filter_upwards [hd, hk.eventually hf] with i hd hv
    exact (hv _).at_zero.trans (hd.eigen w)
  have hg : ∀ᶠ i in atTop, Gear R w (A i) (h i) := by
    filter_upwards [ht, hk.eventually hop.freeze, hd, hr.eventually_const_lt hp.expanding,
      hy.eventually_ne hp.proj_ne, hh.eventually_lt_const zero_lt_one, hb]
      with i ht hv hd he hne hsmall hb
    exact ⟨hv ⟨ht.2, .inl rfl⟩, hd, he, hne, ht.1, hsmall, hb⟩
  obtain ⟨i, hi⟩ := hg.exists
  exact ⟨_, _, hi⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.R.Net

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.R.Net

open Filter Pair Set
open scoped Topology FastNormed

/-! ## Iterating -/

/-- Allowed scale ratios, multiplied, eventually cover. Indeed one can
just repeat the same ratio, using the overlap of powers of intervals. -/
lemma cover_ratio {lo hi : ℝ} (hl : 1 < lo) (hh : lo < hi)
    {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ t in atTop, ∃ n, P n ∧ ∃ r ∈ Icc lo hi, r ^ n = t := by
  have hp := zero_lt_one.trans hl
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hp).mpr hh)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (h.and (ht.eventually (eventually_ge_atTop lo)))
  filter_upwards [eventually_ge_atTop (lo ^ m)] with t ht
  obtain ⟨n, hn, hu⟩ := exists_nat_pow_near ((one_le_pow₀ hl.le).trans ht) hl
  have hmn : m ≤ n := by
    by_contra! he
    exact (ht.trans_lt hu).not_ge (pow_le_pow_right₀ hl.le he)
  obtain ⟨hn', hle⟩ := hm n hmn
  refine ⟨n, hn', intermediate_value_Icc hh.le
    (continuous_id.pow n).continuousOn ⟨hn, hu.le.trans ?_⟩⟩
  rw [div_pow, le_div_iff₀ (pow_pos hp n), ← pow_succ'] at hle
  exact hle

def acc (p : ℝ) (n : ℕ) := p ^ (2 ^ n : ℕ)

lemma acc_step (p : ℝ) (n : ℕ) : acc p (n + 1) = acc p n ^ 2 := by
  rw [acc, acc, pow_succ, pow_mul]

lemma acc_in {p h : ℝ} (hp : p ∈ Icc 0 h) (hh : h < 1) (n : ℕ) :
    acc p n ∈ Icc 0 h :=
  ⟨pow_nonneg hp.1 _, (pow_le_of_le_one hp.1 (hp.2.trans hh.le)
    (pow_ne_zero _ (by decide))).trans hp.2⟩

/-- Accuracy beats any geometric rate. -/
lemma acc_decay {p : ℝ} (hp : 0 < p) (hp' : p < 1) (c : ℝ) :
    Tendsto (fun n => acc p n * c ^ n) atTop (𝓝 0) := by
  have ht : Tendsto (acc p) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hp').comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  have hu := (ht.mul_const c).norm
  rw [zero_mul, norm_zero] at hu
  refine (summable_of_ratio_norm_eventually_le hp' ?_).tendsto_atTop_zero
  filter_upwards [hu.eventually_lt_const hp] with n hn
  rw [acc_step, pow_two, pow_succ', mul_mul_mul_comm, norm_mul]
  exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)

/-- If scale a (times a constant) gets expanded n times up to a fixed t,
the accuracy beats any power of a. -/
lemma acc_fast {p t c : ℝ} (hp : 0 < p) (hp' : p < 1) (ht : 0 < t)
    (hc : 0 < c) (b : ℝ) (D : ℕ) :
    ∀ᶠ n in atTop, ∀ (a r : ℝ), 0 < r → r ≤ b → a * c * r ^ n = t →
      acc p n ^ 7 < a ^ D := by
  have hu := (acc_decay (pow_pos hp 7) (pow_lt_one₀ hp.le hp' (by decide))
    (b ^ D)).mul_const (c ^ D)
  rw [zero_mul] at hu
  filter_upwards [hu.eventually_lt_const (pow_pos ht D)] with n hn a r hr hr' he
  rw [← mul_lt_mul_iff_left₀ (pow_pos (mul_pos hc (pow_pos hr n)) D),
    ← mul_pow, ← mul_assoc, he]
  apply lt_of_le_of_lt _ hn
  rw [acc, acc, pow_right_comm p _ 7, pow_right_comm b,
    mul_right_comm _ _ (c ^ D), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hc.le (pow_nonneg hr.le _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hr' _) hc.le) _)
    (pow_nonneg (pow_nonneg hp.le _) _)

/-- We have a net at scale s, with error p^7 in those units. -/
def Thick (e : Pair) (h s p : ℝ) (U : Pair → Prop) : Prop :=
  ∀ x, dist x e ≤ h ^ 8 → ∃ x', dist x' x ≤ p ^ 7 ∧ U (s • x')

variable {R : Reln} {w : Pair} {A : End} {h : ℝ} {ι : Type} {l : Filter ι}

namespace Gear

variable (g : Gear R w A h)
include g

lemma rad : 0 < h ^ 8 := pow_pos g.pos _

/-- Select number of steps and scale ratio. -/
lemma plan {s : ι → ℝ} {t : ℝ} (hs : Tendsto s l (𝓝[>] 0)) (ht : 0 < t)
    {P : ℕ → Prop} (hp : ∀ᶠ n in atTop, P n) :
    ∀ᶠ i in l, ∃ n, P n ∧ ∃ r ∈ Icc (lam A) (lam A + h ^ 8), s i * r ^ n = t := by
  have hc := cover_ratio g.expanding (lt_add_of_pos_right _ g.rad) hp
  filter_upwards [(hs.inv_tendsto_nhdsGT_zero.const_mul_atTop ht).eventually hc,
    hs.eventually self_mem_nhdsWithin] with i hi hs
  obtain ⟨n, hn, r, hr, he⟩ := hi
  change 0 < s i at hs
  refine ⟨n, hn, r, hr, ?_⟩
  rw [he, Pi.inv_apply, mul_left_comm, mul_inv_cancel₀ hs.ne', mul_one]

/-- Propagate a net in any set U of accessible centers (for a fixed spin). -/
lemma march {j s p r t : ℝ} {n : ℕ} {U : Pair → Prop}
    (hj : 0 < j) (hs : 0 < s) (hjs : j / s ≤ h ^ 8) (hp : p ∈ Icc 0 h)
    (hU : ∀ x y, U x → R j x y → U y) (hinit : Thick (proj A w) h s p U)
    (hr : r ∈ Icc (lam A) (lam A + h ^ 8))
    (he : s * r ^ n = t) (ht : t ≤ h ^ 8) :
    Thick (proj A w) h t (acc p n) U := by
  have hr1 := (g.expanding.trans_le hr.1).le
  have hd : dist r (lam A) ≤ h ^ 8 := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    exact sub_le_iff_le_add'.mpr hr.2
  induction n generalizing t with
  | zero =>
    rw [← he, pow_zero, mul_one, acc, pow_zero, pow_one]
    exact hinit
  | succ n ih =>
    let u := s * r ^ n
    have huu : u * r = t := by rw [← he, pow_succ, ← mul_assoc]
    have hsu : s ≤ u := le_mul_of_one_le_right hs.le (one_le_pow₀ hr1)
    have hu := hs.trans_le hsu
    have hu' : u ≤ h ^ 8 :=
      le_trans (le_mul_of_one_le_right hu.le hr1) (huu.trans_le ht)
    have hσ : dist (u, j / u) 0 ≤ h ^ 8 := by
      rw [dist_zero_right, Prod.norm_def, Real.norm_of_nonneg hu.le,
        Real.norm_of_nonneg (div_pos hj hu).le]
      exact max_le hu' ((div_le_div_of_nonneg_left hj.le hs hsu).trans hjs)
    intro y hy
    obtain ⟨x, hx, hit⟩ := g.boost _ hσ r hd y hy _ (acc_in hp g.small n)
    obtain ⟨x', hx', hreach⟩ := ih rfl hu' x hx
    obtain ⟨y', hy', hrel⟩ := hit x' hx'
    change R (u * (j / u)) (u • x') ((u * r) • y') at hrel
    rw [huu, mul_div_cancel₀ _ hu.ne'] at hrel
    rw [acc_step]
    exact ⟨y', by rw [← pow_mul]; exact hy', hU _ _ hreach hrel⟩

/-! ## Seeding the iterations -/

lemma rad_small : h ^ 8 < 1 := pow_lt_one₀ g.pos.le g.small (by decide)

variable (hr : Composes R)
include hr

/-- Exact access from a ball of radius O(j). Start at a large multiple
of the spin scale and propagate with zero error. -/
lemma from_ball {j : ι → ℝ} (hj : Tendsto j l (𝓝[>] 0)) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Ioc 0 (h ^ 8), ∀ᶠ i in l,
      ∀ y, dist (t⁻¹ • y) (proj A w) ≤ h ^ 8 →
        ∃ v, ‖v‖ < K * j i ∧ R (j i) v y := by
  let K := (‖proj A w‖ + 1) / h ^ 8
  refine ⟨K, div_pos (by positivity) g.rad, ?_⟩
  let s i := j i / h ^ 8
  obtain ⟨hj, hjpos⟩ := tendsto_nhdsWithin_iff.mp hj
  have hs : Tendsto s l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [zero_div] using hj.div_const (h ^ 8), hjpos.mono fun _ hi => div_pos hi g.rad⟩
  intro t ht
  filter_upwards [hjpos, g.plan hs ht.1 (eventually_true _)] with i hj hplan
  obtain ⟨n, -, r, hr', he⟩ := hplan
  change 0 < j i at hj
  have hs : 0 < s i := div_pos hj g.rad
  let U y := ∃ v, ‖v‖ < K * j i ∧ R (j i) v y
  have hU (x y) (hx : U x) (hxy : R (j i) x y) : U y := by
    obtain ⟨v, hv, h⟩ := hx
    exact ⟨v, hv, hr.trans h hxy⟩
  have hinit : Thick (proj A w) h (s i) 0 U := by
    intro x hx
    refine ⟨x, by rw [dist_self, zero_pow (by decide)], _, ?_, hr.refl ..⟩
    have hK : K * j i = s i * (‖proj A w‖ + 1) := by
      unfold K s; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm _ (j i)]
    rw [norm_smul, Real.norm_of_nonneg hs.le, hK, mul_lt_mul_iff_right₀ hs]
    apply (norm_le_norm_add_norm_sub' x (proj A w)).trans_lt
    rw [← dist_eq_norm]
    exact add_lt_add_right (hx.trans_lt g.rad_small) _
  have hjs : j i / s i ≤ h ^ 8 := by
    unfold s
    rw [div_le_iff₀ hs, mul_div_cancel₀ _ g.rad.ne']
  intro y hy
  obtain ⟨z, hz, hz'⟩ :=
    g.march hj hs hjs ⟨le_rfl, g.pos.le⟩ hU hinit hr' he ht.2 _ hy
  rw [acc, zero_pow (pow_ne_zero _ (by decide)), zero_pow (by decide), dist_le_zero] at hz
  rwa [hz, smul_inv_smul₀ ht.1.ne'] at hz'

variable {a j : ι → ℝ} {x : ι → Pair}
variable (ha : Tendsto a l (𝓝[>] 0)) (hj : Tendsto (fun i => j i / a i) l (𝓝 0))
  (hx : Tendsto x l (𝓝 w))
include ha hj hx

/-- Seed from one starting point. Taking a large (but fixed) power
of the matrix, we arrive close to the expanding eigenvector in scaled
units. That one arrival suffices as a crude net for the whole ball. -/
lemma seed :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l,
      Thick (proj A w) h (a i * c) h (R (j i) (a i • x i)) := by
  have hd : 0 < h ^ 7 - h ^ 8 :=
    sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ g.pos g.small (by decide))
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp (g.dominant.limit w) _ hd).exists
  let c := lam A ^ k
  have hc : 0 < c := pow_pos (zero_lt_one.trans g.expanding) k
  refine ⟨c, hc, ?_⟩
  obtain ⟨F, hf⟩ := g.has.pow hr k
  unfold Model at hf
  have hv := hf.self_of_nhds w
  obtain ⟨ha, ha'⟩ := tendsto_nhdsWithin_iff.mp ha
  let p i := ((0 : Pair), (a i, j i / a i), x i)
  have hp : Tendsto p l (𝓝 (0, 0, w)) :=
    tendsto_const_nhds.prodMk_nhds ((ha.prodMk_nhds hj).prodMk_nhds hx)
  have ht := hv.smooth.continuousAt.tendsto.comp hp
  rw [hv.at_zero] at ht
  have ht' := ((ht.const_smul c⁻¹).dist (tendsto_const_nhds (x := proj A w))).eventually_lt_const hk
  filter_upwards [ha', hp.eventually hv.step, ht'] with i ha hstep hi y hy
  refine ⟨c⁻¹ • F (p i), (dist_triangle_right _ _ (proj A w)).trans ?_, ?_⟩
  · exact (add_le_add hi.le hy).trans_eq (sub_add_cancel ..)
  · have hstep' : R (a i * (j i / a i)) (a i • x i) (a i • F (p i)) := hstep trivial
    change 0 < a i at ha
    rw [mul_div_cancel₀ _ ha.ne'] at hstep'
    rwa [mul_smul, smul_inv_smul₀ hc.ne']

/-- Propagate to arbitrary power accuracy. -/
lemma from_point {d : ℕ} (hb : ∀ᶠ i in l, a i ^ d ≤ j i)
    {t : ℝ} (ht : t ∈ Ioc 0 (h ^ 8)) (N : ℕ) :
    ∀ᶠ i in l, ∀ y, dist (t⁻¹ • y) (proj A w) ≤ h ^ 8 →
      ∃ z, dist z y < j i ^ N ∧ R (j i) (a i • x i) z := by
  obtain ⟨c, hc, hinit⟩ := g.seed hr ha hj hx
  obtain ⟨ha, ha'⟩ := tendsto_nhdsWithin_iff.mp ha
  have hs : Tendsto (fun i => a i * c) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_mul] using ha.mul_const c,
      ha'.mono (fun _ hi => mul_pos hi hc)⟩
  have hjs : Tendsto (fun i => j i / (a i * c)) l (𝓝 0) := by
    simpa only [zero_div, div_div] using hj.div_const c
  have hp := g.plan hs ht.1
    (acc_fast g.pos g.small ht.1 hc (lam A + h ^ 8) (d * N))
  filter_upwards [ha', hb, hinit, hjs.eventually_lt_const g.rad, hp]
    with i ha hb hinit hjs hp y hy
  change 0 < a i at ha
  obtain ⟨n, hn, r, hr', he⟩ := hp
  have hj := (pow_pos ha d).trans_le hb
  obtain ⟨z, hz, hz'⟩ := g.march hj (mul_pos ha hc) hjs.le ⟨g.pos.le, le_rfl⟩
    (fun _ _ => hr.trans) hinit hr' he ht.2 _ hy
  refine ⟨t • z, ?_, hz'⟩
  have hf := hn _ _ (zero_lt_one.trans (g.expanding.trans_le hr'.1)) hr'.2 he
  rw [pow_mul] at hf
  have hj' := hf.trans_le (pow_le_pow_left₀ (pow_pos ha _).le hb N)
  rw [← smul_inv_smul₀ ht.1.ne' y, dist_smul₀, Real.norm_of_nonneg ht.1.le]
  exact (mul_le_of_le_one_left dist_nonneg (ht.2.trans g.rad_small.le)).trans_lt
    (hz.trans_lt hj')

end Gear

/-! ## Access -/

/-- It suffices to prove the property as a positive scale tends to zero,
uniformly near one direction. -/
public lemma find_cone {e : Pair} (he : e ≠ 0) {P : Pair → Prop}
    (hp : ∀ᶠ z in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 e, P (z.1 • z.2)) :
    ∃ C, IsCone C ∧ ∀ y ∈ C, P y := by
  refine ⟨interior {y | P y}, ⟨isOpen_interior, e, he, ?_⟩, fun _ hy => interior_subset hy⟩
  obtain ⟨a, ha, b, hb, hab⟩ := eventually_prod_iff.mp hp
  refine eventually_prod_iff.mpr ⟨_, ha.and self_mem_nhdsWithin, _, hb.eventually_nhds, ?_⟩
  intro t ht x hx
  have hn : 0 < t := ht.2
  apply mem_interior_iff_mem_nhds.mpr
  have hu : Tendsto (fun y => t⁻¹ • y) (𝓝 (t • x)) (𝓝 x) := by
    simpa only [id_eq, inv_smul_smul₀ hn.ne'] using
      (tendsto_id (x := 𝓝 (t • x))).const_smul t⁻¹
  filter_upwards [hu.eventually hx] with y hy
  have h : P (t • t⁻¹ • y) := hab ht.1 hy
  rwa [smul_inv_smul₀ hn.ne'] at h

/-- Exact and approximate access for the relay. -/
public theorem Supply.access (s : Supply R) : Access R := by
  intro ι l j a x w d ha hp hj hx hw
  obtain ⟨A, h, g⟩ := s.gear hw
  obtain ⟨ha', hb⟩ := eventually_and.mp hp
  have hj' : Tendsto j l (𝓝[>] 0) := by
    have ht := ha.mul hj
    rw [mul_zero] at ht
    exact tendsto_nhdsWithin_iff.mpr
      ⟨ht.congr' (ha'.mono (fun i hi => mul_div_cancel₀ (j i) hi.ne')),
        hp.mono (fun _ hi => (pow_pos hi.1 d).trans_le hi.2)⟩
  obtain ⟨K, hk, hball⟩ := g.from_ball s.toComposes hj'
  let e := proj A w
  have cone : ∃ C, IsCone C ∧ ∀ y ∈ C, ∃ t ∈ Ioc 0 (h ^ 8), dist (t⁻¹ • y) e < h ^ 8 := by
    apply find_cone g.proj_ne
    refine eventually_prod_iff.mpr ⟨fun t => t ∈ Ioc 0 (h ^ 8), Ioc_mem_nhdsGT g.rad,
      fun y => dist y e < h ^ 8, Metric.ball_mem_nhds e g.rad, ?_⟩
    exact fun {t} ht {y} hy => ⟨t, ht, by simpa only [inv_smul_smul₀ ht.1.ne']⟩
  obtain ⟨C, hc, hc'⟩ := cone
  refine ⟨C, hc, K, hk, ?_⟩
  intro y hy N
  obtain ⟨t, ht, hy'⟩ := hc' y hy
  have hu := g.from_point s.toComposes (tendsto_nhdsWithin_iff.mpr ⟨ha, ha'⟩) hj hx hb ht N
  have hv : ∀ᶠ z in 𝓝 y, dist (t⁻¹ • z) e < h ^ 8 :=
    ((tendsto_id.const_smul t⁻¹).dist tendsto_const_nhds).eventually_lt_const hy'
  refine eventually_prod_iff.mpr ⟨_, (hball t ht).and hu, _, hv, ?_⟩
  exact fun {_} hi {_} hz => ⟨hi.1 _ hz.le, hi.2 _ hz.le⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.R.Net
