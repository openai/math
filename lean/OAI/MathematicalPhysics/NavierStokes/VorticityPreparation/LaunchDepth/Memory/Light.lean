module

public import OAI.Analysis.AsymptoticField.FrequencyBand
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.SubstitutionCriterionForShades
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Screen

/-!
# Spectrum on a twist circle

For the sparse law, we work directly with cyclic Fourier coefficients
(`pcf`) of NI functions. We'll impose that active frequencies belong
to an additive monoid (no bounds on the coefficients are needed).
This gives a `Shade`, since in particular we have a diagonal principle
for functions of two variables.

For a function with known period and disc width the frequencies must
also be multiples with a norm bound. This will allow digit descriptions
of all frequencies used in the sparse law.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth.Memory

open Set Filter Analysis.AsymptoticField
open Function
open scoped FastCol

variable [Scale]

/-- Shade on period-one NI functions, controlling only spectral support. -/
def radio (U : AddSubmonoid 𝓡) : Shade 𝓡 where
  fit f _ := ChordBandR U f
  mono h _ := h
  zero _ := ChordBandR.const _
  const := ChordBandR.const
  add := ChordBandR.add
  mul := ChordBandR.mul
  closed := ChordBandR.closed
  ci h n _ := ChordBandR.ci n h
  isum h n _ := ChordBandR.isum n h

section
variable {f : 𝓡 → 𝓡} {k : 𝓡}

private abbrev Active (g : 𝓡 → 𝓡) (j : 𝓡) := Overtone (fun x => (g x : 𝓒)) j

private theorem Active.period (h : Active f k) (hf : NearlyInternal f) (hp : Periodic f 1)
    {d} (hd : Periodic f d) : k * d ∈ cInt := by
  have eq := pcf_translate (P := 1) hf.ofReal (fun x => by simp only [hp x]) h.int d
  have inv (t) : f (d + t) = f t := by rw [add_comm, hd]
  simp_rw [inv] at eq
  have one : cchar 1 k d = 1 := mul_right_cancel₀ h.ne (eq.symm.trans (one_mul _).symm)
  rwa [cchar, div_one, mul_assoc, wave_two_pi_mul_eq_one] at one

theorem notch {U : AddSubmonoid 𝓡} {p : Hyper ℕ}
    (avoid : ∀ k ∈ U, k ∈ cInt → k / p.colNat ∈ cInt → k = 0) :
    Notch (radio U) p where
  mono h _ := h
  kill {f w} h hp x := by
    change ChordBandR U f at h
    let g y := (f y : 𝓒)
    have gn : NearlyInternal g := h.ni
    have gp : Periodic g 1 := h.periodic
    suffices e : (fun y => g (x + y)) = g by
      exact (algebraMap 𝓡 𝓒).injective (by simpa only [add_zero] using congrFun e 0)
    refine eq_of_pcf (gn.after ((NearlyInternalOn.const x).add .id)) gn
      (fun y => by rw [← add_assoc, gp]) gp zero_lt_one (fun k hk => ?_)
    rw [pcf_translate gn gp hk]
    by_cases hz : pcf 1 g k = 0
    · rw [hz, mul_zero]
    · have ha : Active f k := ⟨hk, hz⟩
      rw [avoid k (h.has ha) hk (by
        rw [div_eq_mul_inv]; exact ha.period h.ni_real h.periodic_real hp)]
      simp

end

/-!
## Light spectrum

A frequency is *light* if for every rational ε > 0 it can be expressed as a
finite sum of winding powers times digits, with total digit bandwidth
cost ε.

This light spectrum contains the active frequencies of memory
outputs in all our twist tests. It is not yet the spectrum used for the notch,
since it would contain every possible subpower grid count.
-/

open Asymptotic.Wind

/-- Expression by winding powers with digit bandwidth costs. -/
inductive Paid (s : Single) : ℚ → 𝓡 → Prop
  | digit {t} (fit : s.fits t) {j : 𝓡} (int : j ∈ cInt)
      {q : ℚ} (pos : 0 < q) (band : ‖j‖ < Real.exp q) :
      Paid s q (s.len t * j)
  | add {i j p q} : Paid s p i → Paid s q j → Paid s (p + q) (i + j)

def light (s : Single) : AddSubmonoid 𝓡 where
  carrier := {k | ∀ q, 0 < q → Paid s q k}
  zero_mem' q h := by
    simpa only [mul_zero] using Paid.digit s.fits_zero cInt.zero_mem h
      (by rw [norm_zero]; exact Real.exp_pos _)
  add_mem' hi hj q h := by
    rw [← add_halves q]
    exact Paid.add (hi _ (half_pos h)) (hj _ (half_pos h))

variable {A : ℝ} {s : Single} {M : Memory}

theorem Paid.int {q k} (h : Paid s q k) : k ∈ cInt := by
  induction h with
  | digit fit int => exact cInt.mul_mem (s.len_int fit) int
  | add _ _ ih jh => exact cInt.add_mem ih jh

theorem light_int {k} (h : k ∈ light s) : k ∈ cInt := (h 1 zero_lt_one).int

private theorem unit_period {t} (fit : s.fits t)
    {f : 𝓡 → 𝓡} (hn : NearlyInternal f) (hp : Periodic f (s.len t)⁻¹) : Periodic f 1 := by
  simpa only [mul_inv_cancel₀ (s.len_pos fit).ne'] using periodic_cInt hn hp (s.len_int fit)

private theorem one_digit {t} (fit : s.fits t) {d : 𝓡} (hd : d ≠ 0)
    {f : 𝓡 → 𝓡} (hn : NearlyInternal f) (hp : Periodic f (s.len t)⁻¹)
    (plot : ∀ x, BDisc (fun z => f (x + (s.len t * d)⁻¹ * z)) A)
    {q : ℚ} (pos : 0 < q) (cheap : ‖d‖ < Real.exp q)
    {k} (ha : Active f k) : Paid s q k := by
  have per := unit_period fit hn hp
  have band : ‖k‖ * ‖(s.len t * d)⁻¹‖ ≤ 1 := by
    rw [← norm_mul]
    by_contra! hi
    refine ha.ne (pcf_cutoff_disc hn.ofReal
      (fun x => by simp only [per x]) (A := A) (fun x => ?_) ha.int hi)
    simp_rw [mul_comm _ (s.len t * d)⁻¹]
    exact (plot x).contract (Algebra.linearMap 𝓡 𝓒) fun x => (norm_algebraMap' 𝓒 x).le
  rw [mul_inv, norm_mul, ← mul_assoc, norm_inv d, ← div_eq_mul_inv,
    div_le_one (norm_pos_iff.mpr hd), ← norm_mul] at band
  have ek : k = s.len t * (k * (s.len t)⁻¹) := by
    rw [mul_left_comm, mul_inv_cancel₀ (s.len_pos fit).ne', mul_one]
  rw [ek]
  exact Paid.digit fit (ha.period hn per hp) pos (band.trans_lt cheap)

private theorem hear_single {t} (fit : s.fits t) (b : 𝓡) {f : 𝓡 → 𝓡}
    (hn : NearlyInternal f) (hp : Periodic f 1)
    (hd : ∀ x, BDisc (fun z => f (x + z)) A) :
    ChordBandR (light s) (fun x => f (b + s.len t * x)) := by
  let g x := f (b + s.len t * x)
  have ni : NearlyInternal g := by unfold g; fun_prop
  have per : Periodic g (s.len t)⁻¹ := by
    intro x
    unfold g
    rw [mul_add, mul_inv_cancel₀ (s.len_pos fit).ne', ← add_assoc, hp]
  refine ChordBandR.of_has ni (unit_period fit ni per) (fun ha q hq =>
    one_digit (A := A) fit one_ne_zero ni per ?_ hq
      (by rw [norm_one, Real.one_lt_exp_iff]; positivity) ha)
  intro x
  unfold g
  simp only [mul_one, mul_add, mul_inv_cancel_left₀ (s.len_pos fit).ne', ← add_assoc]
  exact hd _

private theorem hear_ripple (l) {r} (fr : s.fits r) (t) (b : 𝓡)
    {f : 𝓡 → 𝓡} (hn : NearlyInternal f) (hp : Periodic f 1)
    (hd : ∀ x, BDisc (fun z => f (x + z)) A) :
    ChordBandR (light s) (fun x => f (b + s.ripple l r x t)) := by
  unfold Single.ripple
  split
  next h => exact hear_single ((fr.mono h.2.le).sub _) b hn hp hd
  exact ChordBandR.const _

private theorem varies_id (x : 𝓡) : Varies (fun z => x + z) 1 :=
  (.add (.const x zero_le_one) (.of_disc BDisc.id))

/-- Scalar criterion for movement in a radio: check the spectrum
under all fixed tests; for varying tests then use the diagonal rule. -/
private theorem hear_moves {U : AddSubmonoid 𝓡} {g : 𝓡 → 𝓡}
    (hn : NearlyInternal g) (hb : ∀ i, ‖g i‖ ≤ 1)
    (h : ∀ φ, NearlyInternal φ → ∀ {B}, Plays φ B → ChordBandR U (fun x => φ (g x))) :
    Moves (radio U) ⊤ g where
  ni := hn
  norm := hb
  test f fn fd ft :=
    ChordBandR.diag (F := fun x y => f x (g y))
      (fn.after (NearlyInternalOn.id.fst.prod (hn.after NearlyInternalOn.id.snd)))
      (fun y => ft _ (.const _) (fun _ => hb y) (.const _))
      (fun x => h _ (fn.after ((NearlyInternalOn.const x).prod .id)) (fd x))

private theorem strum_ripple (l) {r} (fr : s.fits r) (t) (b : 𝓡) :
    Strums (radio (light s)) ⊤ (fun x => b + s.ripple l r x t) where
  ni := (NearlyInternalOn.const _).add
    (s.niOn_ripple (.const _) (.const _) (fun _ _ => fr) .id (.const _))
  test g gn gd gp gc := by
    rw [funext (fun i => gc.eq i 0)]
    exact hear_ripple l fr t b (gn.after ((NearlyInternalOn.const 0).prod .id)) (gp 0)
      (fun x => gd 0 _ (varies_id x))

theorem trig_light {t} (fit : s.fits t) {f : 𝓡 → 𝓡}
    (hf : Regular f) (hp : Periodic f (2 * cpi)) (hj : ∀ x, JetBound {v | ‖v‖ ≤ 1} f x 1) :
    ChordBandR (light s) (fun z => f (2 * cpi * (s.len t * z))) := by
  have disc := DiscMap.of_cjet (DiscRegion.univ_norm one_pos) hf (fun x _ => hj x)
  have h (x : 𝓡) : Varies (fun z => 2 * cpi * (x + z)) 1 := by
    simpa [norm_mul] using (varies_id x).smul (2 * cpi)
  simpa only [zero_add] using hear_single fit 0
    (hf.ni.after ((NearlyInternalOn.const _).mul .id))
    (fun x => by rw [mul_add, mul_one, hp])
    (fun x => disc_unit disc (h x))

/-! ## A song on a twist -/

/-- Data specifying a scalar memory under a twist (see `Jam.f`: a scalar
function of twist, given a mask). -/
structure Jam (M : Memory) where
  T : Tone
  k : Hyper ℕ
  fit : M.s.fits k
  l : Hyper ℕ
  r : Hyper ℕ
  fr : M.s.fits r
  θ : Lyre
  hn : NearlyInternal θ
  φ : Lyre
  hp : NearlyInternal φ
  ρ : 𝓡
  hr : ‖ρ‖ ≤ 1
  τ : 𝓡
  ht : ‖τ‖ ≤ 1
  a : Fin 2

namespace Jam
variable (J : Jam M)

private def angle (x : 𝓡) (t : Hyper ℕ) : 𝓡 := J.θ t + M.s.ripple J.l J.r x t

private def f (μ : Mask) (x : 𝓡) : 𝓡 := M.song J.T μ J.k (J.angle x) J.φ J.ρ J.τ J.a

private theorem joint : NearlyInternal (uncurry J.angle) :=
  (J.hn.after NearlyInternalOn.id.snd).add (M.s.niOn_ripple (.const _) (.const _) (fun _ _ => J.fr)
    NearlyInternalOn.id.fst NearlyInternalOn.id.snd)

private theorem ni (x) : NearlyInternal (J.angle x) :=
    J.joint.after ((NearlyInternalOn.const x).prod .id)

private theorem bound (μ x) : ‖J.f μ x‖ ≤ 1 :=
  (norm_le_pi_norm _ J.a).trans (M.norm_song J.T μ J.fit (J.ni x) J.hp J.hr J.ht)

private theorem heard (μ) : ChordBandR (light M.s) (J.f μ) := by
  refine M.song_fit J.T (sh := radio (light M.s)) (.const μ) J.fit J.joint J.hp J.hr J.ht J.a
    (fun t _ => ?_)
  let g z := M.note J.T (μ t) z (J.φ t) (M.fade J.k t) (M.pitch J.k t) J.ρ J.τ
  refine hear_ripple J.l J.fr t (J.θ t) (f := fun z => g z J.a)
    ((M.note_ni J.T (.const _) .id (.const _) (.const _) (.const _) (.const _) (.const _)).apply _)
    (fun z => congrFun (M.note_congr J.T
      (fun _ => ⟨by rw [add_sub_cancel_left]; exact cInt.one_mem, by simp⟩) ..) _)
    (fun x => (M.note_disc J.T (fun _ => ⟨varies_id x, .const _ zero_le_one⟩)
      (.const' (M.norm_fade _ t)) (.const' (M.norm_pitch J.fit t))
      (.const' J.hr) (.const' J.ht)).apply _)

private theorem split (μ u x) :
    J.f μ x = J.f (older μ u) x + J.f (recent μ u J.k) x :=
  congrFun (M.song_split J.T μ J.fit u (J.ni x) J.hp _ _) _

/-- Choose recent width of positive but cheap length exponent,
or include the whole song. -/
private theorem window (μ) {q : ℚ} (hq : 0 < q) :
    ∃ u ≤ J.k, ‖M.s.len (J.k - u)‖ < Real.exp q ∧
      ∃ R < 1, ∀ x, ‖J.f (older μ u) x‖ ≤ R := by
  obtain ⟨b, hb, cheap⟩ := exists_between (Real.one_lt_exp_iff.mpr (Rat.cast_pos.mpr hq))
  obtain ⟨d, fit, eq⟩ := M.s.exists_norm_len hb.le
  rcases le_total J.k d with le | le
  · refine ⟨0, zero_le, ?_, 0, zero_lt_one, fun x => (norm_le_pi_norm _ J.a).trans
      (M.norm_older J.T μ J.fit le_rfl (Or.inl rfl) (J.ni x) J.hp J.hr J.ht)⟩
    rw [tsub_zero]
    exact (M.s.norm_len_mono fit le).trans_lt (eq.trans_lt cheap)
  · have width := tsub_tsub_cancel_of_le le
    refine ⟨_, tsub_le_self, by rwa [width, eq], ‖M.s.wid d‖, ?_, fun x =>
      (norm_le_pi_norm _ J.a).trans
        (M.norm_older J.T μ J.fit (norm_nonneg _) (Or.inr (by rw [width]))
          (J.ni x) J.hp J.hr J.ht)⟩
    exact M.s.norm_wid_lt fit (eq.symm ▸ hb)

variable {u : Hyper ℕ} (le : u ≤ J.k)
include le

private theorem start_fit : M.s.fits (u - J.l) := (J.fit.mono le).sub _

private theorem period (μ) :
    Periodic (J.f (recent μ u J.k)) (M.s.len (u - J.l))⁻¹ := by
  intro x
  refine congrFun (M.song_congr J.T J.fit (fun t lt active => ⟨?_, by simp⟩) _ _) _
  have ut : u ≤ t := lt_or_ge t u |>.resolve_left fun h => active (recent_hides μ h _)
  unfold angle Single.ripple
  rw [add_sub_add_left_eq_sub]
  split
  · rw [mul_add, add_sub_cancel_left]
    have e := tsub_le_tsub_right ut J.l
    have fit := (J.fit.mono lt.le).sub J.l
    rw [M.s.len_split fit e, mul_inv_cancel_right₀ (M.s.len_pos (J.start_fit le)).ne']
    exact M.s.len_int (fit.sub _)
  · simp

private theorem recent_disc (μ x) :
    BDisc (fun z => J.f (recent μ u J.k)
      (x + (M.s.len (u - J.l) * M.s.len (J.k - u))⁻¹ * z)) 1 := by
  rw [← M.s.len_add (J.start_fit le) (J.fit.sub _)]
  let b := (u - J.l) + (J.k - u)
  have fb : M.s.fits b := (J.start_fit le).add (J.fit.sub _)
  refine (M.song_disc J.T J.fit (fun _ _ => ⟨J.ni _, J.hp⟩)
    (fun t lt _ => ⟨?_, .const _ zero_le_one⟩) (.const' J.hr) (.const' J.ht)).apply _
  unfold angle Single.ripple
  split
  · refine Varies.add (.const _ zero_le_one) ?_
    have e : t - J.l ≤ b := by unfold b; transfer n [lt]; omega
    have small : ‖M.s.len (t - J.l) * (M.s.len b)⁻¹‖ ≤ 1 := by
      rw [← div_eq_mul_inv, norm_div]
      exact div_le_one_of_le₀ (M.s.norm_len_mono fb e) (norm_nonneg _)
    simp_rw [mul_add, ← mul_assoc]
    exact Varies.add (.const _ zero_le_one) (.of_disc (disc_mul (.const' small) BDisc.id))
  · exact .const _ zero_le_one

omit le

/-- After postprocessing a scalar song, active frequencies still
have light cost. For each cost bound, split off a recent chunk
and separate its frequency from the older part's. -/
private theorem processed (μ) (φ : 𝓡 → 𝓡) (pn : NearlyInternal φ) (pd : Plays φ A) :
    ChordBandR (light M.s) (fun x => φ (J.f μ x)) := by
  refine ChordBandR.of_has (pn.after (J.heard μ).ni_real)
    (fun x => congrArg φ ((J.heard μ).periodic_real x)) ?_
  intro p hp q hq
  obtain ⟨u, le, cheap, R, small, bound⟩ := J.window μ (half_pos hq)
  let o := older μ u
  let c := recent μ u J.k
  let g x y := φ (J.f o x + J.f c y)
  have old := J.heard o
  have last := J.heard c
  have ng : NearlyInternal (uncurry g) :=
    pn.after ((old.ni_real.after NearlyInternalOn.id.fst).add
      (last.ni_real.after NearlyInternalOn.id.snd))
  have ha : Active (fun x => g x x) p := by
    rwa [show (fun x => g x x) = (fun x => φ (J.f μ x)) from
      funext fun x => congrArg φ (J.split μ u x).symm]
  obtain ⟨i, j, rfl, ⟨y, hy⟩, x, hx⟩ :=
    ha.diag (F := fun x y => (g x y : 𝓒)) ng.ofReal
      (fun x y => by simp only [g, last.periodic_real y])
  rw [← add_halves q]
  apply Paid.add
  · -- Old slice is light by open-disc substitution.
    have h : ChordBandR (light M.s) (fun x => g x y) :=
      (radio (light M.s)).compose (g := fun z => φ (z + J.f c y))
        (pd (BDisc.id.add_same (.const' (J.bound c y)))) old small bound
    exact h.has hy _ (half_pos hq)
  · -- Recent slice costs just half.
    exact one_digit (J.start_fit le) (M.s.len_pos (J.fit.sub u)).ne'
      (ng.after ((NearlyInternalOn.const x).prod .id))
      (fun y => congrArg (fun z => φ (J.f o x + z)) (J.period le μ y))
      (fun y => pd ((BDisc.const' (J.bound o x)).add_same (J.recent_disc le μ y)))
      (half_pos hq) cheap hx

private theorem moves (μ) : Moves (radio (light M.s)) ⊤ (J.f μ) :=
  hear_moves (J.heard μ).ni_real (J.bound μ) (fun _ hn _ hd => J.processed μ _ hn hd)

end Jam

/-- Input criterion for twist samples, for the oversized monoid. -/
theorem lineup_light (μ) {v : Visit} (fit : M.s.fits v.depth) (hn : NearlyInternal v.angle)
    (l) {r} (fr : M.s.fits r) :
    M.Lineup (radio (light M.s)) ⊤ (fun _ => μ)
      (fun z => v.turn (M.s.ripple l r z)) v.depth where
  time := ⟨v.time, fun _ => rfl⟩
  depth _ := rfl
  fit := fit
  song T k fk φ hp ρ τ hr ht := Moves.vec fun a =>
    Jam.moves (M := M) ⟨T, k, fk, l, r, fr, _, hn, φ, hp, ρ, hr, τ, ht, a⟩ μ
  endpt := strum_ripple l fr _ _

end VorticityPreparation.LaunchDepth.Memory

end

end OAI.MathematicalPhysics.NavierStokes
