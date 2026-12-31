module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.HeatAndShearStrokes
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Proof
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cycle.TruncatedKernel
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PocketCash
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.VectorCalculus.Pullback

/-!
# Producing primitive strokes

Implement heat and sine strokes of the effective cycle as reliable blocks.
`primitives` puts together motion synthesis, lenses, stroke activation
and the passive estimates.

* For heat we use the calibrated heating stroke. The comparison is a
  truncated Gaussian; between these we can compare to genuine heat,
  and the Gaussian estimate is localized so the error only pays a global
  sup in a negligible remainder.
* For sine we do **not** have an exact sine shear of the chamber; we
  have one approximately on local patches, and a stroke realizing this
  approximation exactly. At a given point we compare exact and model
  preimages, apply the small-noise shear bound to compare to a template
  at the exact one, then push to the final frame.
* In either case we need a precise exterior estimate with a near-contraction
  as coefficient. Here we are untouched by the sine map (mod periods),
  and use coarse noise control.
-/

open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Metric
open scoped Topology ContDiff

namespace VorticityPreparation.LocalizedVorticity.Cycle

open Lens Analysis.AsymptoticField
open scoped FastVector StrokePay

@[expose] public section

/-- A block reliably implements an input/output prescription. -/
structure Script (p : Cell) (r : Rig) (A : Set R3) (Q δ : ℝ)
    (spec : VF → VF → Prop) (B : Block) : Prop where
  reliable : B.Reliable p A r.work Q
  length : B.score.b - B.score.a ∈ Icc δ 1
  performs : B.score.Performs r.pay
  reach {f g} : WellField p.L f → B.Reach f g → spec f g

/-- Implementable in any admissible time slot. -/
def Executable (p : Cell) (r : Rig) (A : Set R3) (Q δ : ℝ)
    (spec : VF → VF → Prop) : Prop :=
  ∀ a b, b - a ∈ Icc δ 1 →
    ∃ B, Script p r A Q δ spec B ∧ B.score.a = a ∧ B.score.b = b

/-- The specification for a pure cycle operation `o`. The taper scale
`R` is still in **chamber** units (change units in `Primitive`).
Request budget `B`. -/
abbrev pulse (p : Cell) (R B : ℝ) (o : Op) (f g : VF) :=
  Primitive p.N p.E B (p.L / p.h) (R / p.h) (200 * (R / p.h))
    o (p.unpack 0 f) (p.unpack 0 g)

/-- All pure cycle operation requests can be implemented, within budget `Q`. -/
def Primitives (p : Cell) (r : Rig) (G Q : ℝ) : Prop :=
  ∀ ⦃R B o⦄, R ∈ Icc 1 Q → 300 * R ≤ r.scope → B ∈ Icc p.N Q → Op.Good B o →
    Executable p r (closedBall 0 (300 * R)) (B ^ 10) G⁻¹ (pulse p R B o)

end

/-- One request, after settling the scale arithmetic.
Order of sizes `N ≤ B ≤ G ≤ E ^ strokeTiny` in intended use:
pure cycle parameter, operation budget, rig budget (`scalePower g`),
and a tiny power of the cell parameter `E`. -/
structure Job where
  p : Cell
  r : Rig
  R : ℝ
  B : ℝ
  G : ℝ
  cash : StrokeCash p
  nSize : Trop.Trigger p.N (1 ≤ p.N ∧ 2 ≤ p.N ^ strokeCent ∧ p.N ≤ G)
  budget : Trop.Trigger B (10 ≤ B ∧ B ≤ G)
  big : Trop.Trigger G (1 ≤ G ∧ G ≤ p.E ^ strokeTiny)
  patch : Trop.Trigger R (1 ≤ R ∧ R ≤ G ∧ 100 * (300 * R) ≤ p.L)
  scope : 300 * R ≤ r.scope
  law : Stroke.Law p
  coarse : Passive.Law (Stroke.q0 p) (p.V ^ 20)
  passive : Passive.Law (p.N ^ (-0.0001 : ℝ)) (p.V ^ 20)
  gauss : KernelOK p.N
  tiny : TinyStrokeLaw p r G
  sine : ∀ s : Sine, s.Good B → ∃ f, s.Made G B R p.h f
  pay_cost : r.pay.P ∈ Icc 1 (p.E ^ strokeTiny)
  seat : r.scope ≤ r.seat
  heating : ∀ {a b}, b - a ∈ Icc G⁻¹ 1 → ∀ σ : ℝ, σ / p.h ∈ Icc G⁻¹ G →
    ∃ F, Heated p r (closedBall 0 (300 * R)) a b σ F

namespace Job

attribute [local instance] Job.cash

variable (j : Job)

attribute [local trop_rule] Job.nSize Job.budget Job.big Job.patch
attribute [local trop_rule] Cell.shearRad.eq_def Stroke.q0.eq_def

/-- Active region (chamber scale). -/
abbrev area := closedBall (0 : R3) (300 * j.R)

/-- Outer radius for interior estimates (cell scale). -/
abbrev size := 200 * (j.R / j.p.h)

/-- Region for exterior estimates (cell scale). -/
abbrev outer := Icc (0.9 * j.size) (0.95 * (j.p.L / j.p.h))

abbrev Can (o : Op) :=
  Executable j.p j.r j.area (j.B ^ 10) j.G⁻¹ (pulse j.p j.R j.B o)

variable {f g : VF} {M L : ℝ}

theorem sup_iff :
    SupLe (j.p.unpack 0 f) M ↔ SupLe f M :=
  Cell.supLe_unpack_iff (by pay)

theorem around {r s : ℝ} {y : R3}
    (h : ∀ x, ‖x - y‖ ≤ r → ‖j.p.unpack 0 f x‖ ≤ L)
    (hs : s ≤ j.p.h * r) :
    ∀ x ∈ closedBall (j.p.h • y) s, ‖f x‖ ≤ L := by
  intro x hx
  rw [mem_closedBall_iff_norm] at hx
  have h0 : j.p.h ≠ 0 := by pay
  have hh : ‖j.p.h⁻¹ • x - y‖ ≤ r := by
    rw [← inv_smul_smul₀ h0 y, ← smul_sub]
    exact le_of_mul_le_mul_left (by pay [hx.trans hs]) (by pay : 0 < j.p.h)
  simpa only [Cell.unpack_origin, smul_inv_smul₀ h0] using h _ hh

variable {S : Stroke} {k : Kind}

theorem reliable (hs : S.OK j.p k j.r.pay.P j.area j.r.work)
    (hc : ∀ x, ‖S.F.D S.b x‖ ≤ j.B ^ 5) :
    (S.block j.p k j.area).Reliable j.p j.area j.r.work (j.B ^ 10) := by
  rw [← mul_div_cancel₀ (j.B ^ 10) (by norm_num : (2 : ℝ) ≠ 0)]
  exact j.law.reliable hs (by pay) fun x => (hc x).trans (by pay)

theorem cost {D : Block}
    (hr : D.Reliable j.p j.area j.r.work (j.B ^ 10))
    (reach : D.Reach f g)
    (h : SupLe (j.p.unpack 0 f) M) :
    SupLe (j.p.unpack 0 g) (j.B ^ 10 * M) :=
  j.sup_iff.mpr (hr.stable reach (j.sup_iff.mp h))

/-- Common to heat and sine: away from the endpoint motion's support,
a near-maximum-principle bound (passive center estimate) applies literally. -/
theorem outside (hn : S.Noise j.p k j.area)
    (reach : (S.block j.p k j.area).Reach f g)
    (h : SupLe (j.p.unpack 0 f) M) (y)
    (he : S.F S.b =ᶠ[𝓝 (j.p.h • y)] id)
    (hl : ∀ x, ‖x - y‖ ≤ j.p.E⁻¹ * j.size → ‖j.p.unpack 0 f x‖ ≤ L) :
    ‖j.p.unpack 0 g y‖ ≤ (1 + j.p.E ^ (-0.001 : ℝ)) * L + negligible j.p.N * M := by
  obtain ⟨-, v, c, w, hp, hw, rfl, hg⟩ := reach
  rw [Cell.unpack_origin]
  dsimp only
  rw [← pullVec_id g, (eventuallyEq_pullVec he.symm continuousAt_id (f := g) (g := g)
    (by rfl)).self_of_nhds, ← hg]
  refine (j.coarse hp.setup hw).center
    (r := j.p.E⁻¹) (m := j.p.N ^ (0.035 : ℝ)) (by constructor <;> pay)
    (by constructor <;> pay) (Or.inl ?_) (j.around hl (by pay)) (j.sup_iff.mp h)
  exact fun t ht x _ => (hn.coarse t ht x).trans (by pay)

/-! ### Heat -/

theorem half_fee :
    Real.exp (-(2 * j.p.N ^ (0.035 : ℝ))) ≤ negligible j.p.N / 2 := by
  unfold negligible
  rw [two_mul, neg_add, Real.exp_add]
  have h : 2 ≤ Real.exp (j.p.N ^ (0.035 : ℝ)) :=
    (show (2 : ℝ) ≤ _ by pay).trans (Real.add_one_le_exp _)
  rw [Real.exp_neg]
  pay [h]

/-- Buffer in the active area for each interior point. -/
theorem buffer {y : R3} (hy : ‖y‖ ≤ 1.1 * j.size) :
    closedBall (j.p.h • y) j.R ⊆ j.area := by
  have hp : 0 < j.p.h := by pay
  apply closedBall_subset_closedBall'
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hp.le]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy hp.le)).trans ?_
  unfold size
  field_simp
  linarith only [j.patch.1]

/-- Error of the heat operation: compare both actual output and
truncated-kernel prediction to exact heat. -/
theorem heat_error {r : ℝ} (hr : r ∈ Icc j.B⁻¹ 1)
    (hh : Heated j.p j.r j.area S.a S.b (j.p.h * r) S.F)
    (hd : j.p.V ^ (-5 : ℝ) ≤ S.b - S.a)
    (hn : S.Noise j.p .heat j.area)
    (reach : (S.block j.p .heat j.area).Reach f g)
    (hw : WellField j.p.L f)
    (h : SupLe (j.p.unpack 0 f) M) (y) (hy : ‖y‖ ≤ 1.1 * j.size)
    (hl : ∀ x, ‖x - y‖ ≤ radius j.p.N * r → ‖j.p.unpack 0 f x‖ ≤ L) :
    ‖j.p.unpack 0 g y - filterK j.p.N r (j.p.unpack 0 f) y‖ ≤
      j.p.E ^ (-2.99 : ℝ) * L + negligible j.p.N * M := by
  have hf := j.sup_iff.mp h
  rw [Cell.unpack_origin, Cell.unpack_origin]
  have ht := j.gauss.trunc (by pay : 0 < j.p.h) (by pay [hr.1] : 0 < r)
    hw.smooth.continuous hf y
  -- Add calibration error and truncation error.
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add
    (hh.compare j.passive hn hd (by constructor <;> pay)
      (m := 2 * j.p.N ^ (0.035 : ℝ))
      (by constructor <;> pay) (by constructor <;> pay [hr.1, hr.2]) reach
      ((closedBall_subset_closedBall (by pay [hr.1, hr.2])).trans (j.buffer hy))
      (j.around hl (by unfold radius; pay [hr.1])) hf) ht).trans ?_)
  have hL := (norm_nonneg _).trans (hl y (by rw [sub_self, norm_zero]; unfold radius; pay [hr.1]))
  rw [add_assoc]
  refine add_le_add (by pay [hL]) ?_
  pay [h.nonneg, j.half_fee]

theorem exists_heat {r : ℝ} (hr : r ∈ Icc j.B⁻¹ 1) : j.Can (.heat r) := by
  intro a b time
  obtain ⟨F, hh⟩ := j.heating time (j.p.h * r) (by constructor <;> pay [hr.1, hr.2])
  let S : Stroke := ⟨a, b, F⟩
  change Heated _ _ _ S.a S.b _ S.F at hh
  have ok : S.OK j.p .heat j.r.pay.P j.area j.r.work :=
    hh.ok (closedBall_subset_closedBall (j.scope.trans j.seat)) j.pay_cost
      ⟨(show _ ≤ j.G⁻¹ by pay).trans time.1, time.2⟩
  have hn := j.law.noise ok
  have hc (x) : ‖fderiv ℝ (S.F S.b) x‖ ≤ j.B ^ 5 := by
    rw [hh.closed, fderiv_id]
    simpa using (show (1 : ℝ) ≤ j.B ^ 5 by pay)
  have rel := j.reliable ok hc
  refine ⟨_, ⟨rel, time, hh.play.performs, ?_⟩, rfl, rfl⟩
  intro f g hw reach
  exact {
    cost h := j.cost rel reach h
    outside h y _ := j.outside hn reach h y (by rw [hh.closed])
    heat e := by cases e; exact j.heat_error hr hh ok.duration.1 hn reach hw
    sine e := by cases e }

/-! ### Sine -/

theorem outer_norm {y : R3} (hy : ‖y‖ ∈ j.outer) (n) :
    20 * j.R < ‖j.p.h • y + perShift j.p.L n‖ := by
  have hp : 0 < j.p.h := by pay
  have hR : 0 < j.R := by pay
  by_cases hn : n = 0
  · rw [hn, perShift_zero, add_zero, norm_smul, Real.norm_of_nonneg hp.le]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hy.1 hp.le)
    field_simp
    linarith only [hR]
  · have hL : j.p.L ≤ ‖j.p.h • y‖ + ‖j.p.h • y + perShift j.p.L n‖ := by
      apply le_trans ((le_abs_self _).trans (norm_perShift_lower _ hn))
      simpa using norm_sub_le (j.p.h • y) (j.p.h • y + perShift j.p.L n)
    have hi : ‖j.p.h • y‖ ≤ 0.95 * j.p.L := by
      rw [norm_smul, Real.norm_of_nonneg hp.le]
      refine (mul_le_mul_of_nonneg_left hy.2 hp.le).trans (le_of_eq ?_)
      field_simp
    linarith only [hL, hi, hR, j.patch.2.2]

variable {s : Sine} {F : R3 ≃ R3}

abbrev Made (s : Sine) (F : R3 ≃ R3) := s.Made j.G j.B j.R j.p.h F
abbrev Does (F : R3 ≃ R3) (S : Stroke) :=
  DoesShear j.p j.r j.area F (j.B ^ 5) S.a S.b S

/-- On the exterior annulus every periodic translate clears the
synthesized map's support; hence the true endpoint map is locally stationary. -/
theorem exterior (hm : j.Made s F) (hd : j.Does F S) {y} (hy : ‖y‖ ∈ j.outer) :
    S.F S.b =ᶠ[𝓝 (j.p.h • y)] id := by
  obtain ⟨n, hn⟩ := exists_shift_mem_perBox (by pay : 0 < j.p.L) (j.p.h • y)
  have he : S.F S.b =ᶠ[𝓝 (j.p.h • y + perShift j.p.L n)] id :=
    (hd.endpoint _ hn).trans ((continuous_norm.continuousAt.eventually
      (lt_mem_nhds (j.outer_norm hy n))).mono fun x hx => hm.supp _ hx)
  filter_upwards [(continuousAt_id.add continuousAt_const).eventually he] with x hx
  exact add_right_cancel ((hd.ok.per.perShift S.b x n).symm.trans hx)

/-- Interior point `y`, true preimage `z`: can use active estimates at `z`,
then push forward to read output at `y`. -/
theorem preimage (hm : j.Made s F) (hd : j.Does F S) {y} (hy : ‖y‖ ≤ 1.1 * j.size)
    (z : R3) (hz : F (j.p.h • z) = j.p.h • y) (g : VF) :
    closedBall (j.p.h • z) (j.p.h * j.p.shearRad) ⊆ j.area ∧
    j.p.unpack 0 g y =
      ofRealMat ℂ (fderiv ℝ F (j.p.h • z))
        (j.p.unpack 0 (pullVec (S.F S.b) g) z) := by
  -- Stay in the active area with buffer, by the displacement bound.
  have hb : closedBall (j.p.h • z) (j.p.h * j.p.shearRad) ⊆ j.area := by
    refine (closedBall_subset_closedBall' ?_).trans (j.buffer hy)
    rw [dist_comm, dist_eq_norm_sub, ← hz]
    pay [hm.disp (j.p.h • z)]
  refine ⟨hb, ?_⟩
  have room : j.area ⊆ perBox j.p.L :=
    (closedBall_subset_ball (by linarith only [j.patch.1, j.patch.2.2])).trans
      (ball_subset_perBox _)
  have he := hd.endpoint _ (room (hb (mem_closedBall_self (by pay))))
  simp only [Cell.unpack_origin]
  rw [← he.fderiv_eq, ← hz, ← he.self_of_nhds]
  exact (S.F.map_pullVec ..).symm

variable {δ : ℝ} {Z : VF}

/-- Operate in labels and cell coordinates. If `f` fits template `Z`
near model preimage `z'`, label output `g` stays close to template
nearby (at the true preimage `z`). -/
theorem stationary {z z' : R3}
    (bounds : ShearBounds j.p j.area f g)
    (hf : SupLe (j.p.unpack 0 f) M)
    (ha : closedBall (j.p.h • z) (j.p.h * j.p.shearRad) ⊆ j.area)
    (hz : ‖z - z'‖ ≤ j.p.E ^ (-4 : ℝ))
    (hs : ContDiff ℝ ∞ Z)
    (hl : ∀ x, ‖x - z'‖ ≤ j.p.E ^ (-0.001 : ℝ) →
      JetBoundAt 2 1 1 Z x L ∧ ‖j.p.unpack 0 f x - Z x‖ ≤ δ) :
    ‖j.p.unpack 0 g z - Z z'‖ ≤
      2 * δ + j.p.E ^ (-2.995 : ℝ) * L + j.p.shearFee * M + L * ‖z - z'‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Z z) _).trans (add_le_add ?_ ?_)
  · refine bounds.stationary ?_ (j.sup_iff.mp hf) hs (fun y hy => hl y ?_)
    · rwa [zero_add]
    · rw [mem_closedBall_iff_norm] at hy
      exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (by pay [hy, hz])
  · have hj : JetBoundOn 2 1 1 Z (closedBall z' (j.p.E ^ (-0.001 : ℝ))) L :=
      fun x hx => (hl x (mem_closedBall_iff_norm.mp hx)).1
    exact hj.norm_sub_le_unit (by decide) (convex_closedBall ..)
      (mem_closedBall_iff_norm.mpr (by pay [hz])) (mem_closedBall_self (by pay))

theorem fee : j.B ^ 5 * j.p.shearFee ≤ negligible j.p.N := by
  have h : Real.log j.p.V + j.p.N ^ (0.035 : ℝ) ≤ j.p.E ^ (0.001 : ℝ) := by pay
  unfold Cell.shearFee negligible
  pay [lin% h, Real.exp_log (by pay : 0 < j.p.V)]

theorem sine_fee {e d : ℝ}
    (hd : d ≤ j.p.E ^ (-4 : ℝ)) (he : e ≤ j.p.E ^ (-4 : ℝ))
    (hm : 0 ≤ M) (hl : 0 ≤ L) (hδ : 0 ≤ δ) :
    j.B ^ 5 * (2 * δ + j.p.E ^ (-2.995 : ℝ) * L + j.p.shearFee * M + L * d)
      + e * L ≤
      j.B ^ 10 * δ + j.p.E ^ (-2.99 : ℝ) * L + negligible j.p.N * M := by
  have hb : 0 ≤ j.B ^ 5 := by pay
  have hc : j.B ^ 5 * (j.p.E ^ (-2.995 : ℝ) + d) + e ≤ j.p.E ^ (-2.99 : ℝ) := by
    refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hd) hb) he).trans ?_
    pay
  linear_combination L * hc + M * j.fee + δ * (by pay : j.B ^ 5 * 2 ≤ j.B ^ 10)

/-- Error of the sine operation. The model output is template `Z`
pushed by the elementary shear with mask frozen at reference point `x₀`. -/
theorem sine_error (hm : j.Made s F) (hd : j.Does F S)
    (reach : (S.block j.p .shear j.area).Reach f g)
    (h : SupLe (j.p.unpack 0 f) M) (y) (hy : ‖y‖ ≤ 1.1 * j.size)
    (x₀) (hx : ‖x₀ - y‖ ≤ j.p.E)
    (hs : ContDiff ℝ ∞ Z)
    (hl : ∀ x, ‖x - s.pre ((j.R / j.p.h)⁻¹ • x₀) y‖ ≤ j.p.E ^ (-0.001 : ℝ) →
      JetBoundAt 2 1 1 Z x L ∧ ‖j.p.unpack 0 f x - Z x‖ ≤ δ) :
    ‖j.p.unpack 0 g y - s.push ((j.R / j.p.h)⁻¹ • x₀) Z y‖ ≤
      j.B ^ 10 * δ + j.p.E ^ (-2.99 : ℝ) * L + negligible j.p.N * M := by
  -- `z`, `z'` are the true and model preimages. Put `J` for the true Jacobian at `z`.
  let z := j.p.h⁻¹ • F.symm (j.p.h • y)
  let z' := s.pre ((j.R / j.p.h)⁻¹ • x₀) y
  let J := ofRealMat ℂ (fderiv ℝ F (j.p.h • z))
  obtain ⟨ha, hg⟩ := j.preimage hm hd hy z (by
    simp only [z, smul_inv_smul₀ (by pay : j.p.h ≠ 0), Equiv.apply_symm_apply]) g
  have he : j.p.h * j.G * (1 + ‖y - x₀‖) ≤ j.p.E ^ (-4 : ℝ) := by
    rw [norm_sub_rev]
    pay [hx]
  -- Compare the preimages and the Jacobians.
  obtain ⟨hdist, herr⟩ := hm.proxy x₀ y
  have hz : ‖z - z'‖ ≤ j.p.E ^ (-4 : ℝ) := hdist.trans he
  obtain ⟨hj, hδ⟩ := hl z' (by dsimp only [z']; rw [sub_self, norm_zero]; pay)

  -- Insert true Jacobian applied to template at model preimage.
  refine (norm_sub_le_norm_sub_add_norm_sub _ (J (Z z')) _).trans <|
    le_trans (add_le_add ?_ ?_)
      (j.sine_fee hz he h.nonneg hj.nonneg ((norm_nonneg _).trans hδ))
  · -- Stationary estimate at true preimage, including cost of shifting template.
    unfold J
    rw [hg, ← map_sub]
    exact J.le_of_opNorm_le_of_le ((norm_ofRealMat _).le.trans (hm.jac _))
      (j.stationary (hd.bounds reach) h ha hz hs hl)
  · exact (herr Z).trans (mul_le_mul_of_nonneg_left hj.norm_le
      ((norm_nonneg _).trans hdist))

theorem exists_sine (hs : s.Good j.B) : j.Can (.sine s) := by
  obtain ⟨F, hm⟩ := j.sine s hs
  intro a b time
  obtain ⟨S, hd⟩ := j.tiny
    (by constructor <;> pay [hs.period.1, hs.period.2])
    ((show _ ≤ 300 * j.R by pay).trans j.scope)
    (by pay) le_rfl (by decide) hm.word
    (by pay) (Or.inr hm.jac) j.area (closedBall_subset_closedBall j.scope)
    (fun x _ => by rw [dist_eq_norm_sub]; exact (hm.disp x).trans (by pay))
    a b time
  obtain rfl := hd.left.symm
  obtain rfl := hd.right.symm
  have hn := j.law.noise hd.ok
  have rel := j.reliable hd.ok hd.stretch
  refine ⟨_, ⟨rel, time, hd.performs, ?_⟩, rfl, rfl⟩
  intro f g _ reach
  exact {
    cost h := j.cost rel reach h
    outside h y hy := j.outside hn reach h y (j.exterior hm hd hy)
    heat e := by cases e
    sine e _ _ _ h y hy x hx := by cases e; exact j.sine_error hm hd reach h y hy x hx }

theorem realizes {o} (ho : Op.Good j.B o) : j.Can o := by
  cases o with
  | heat => exact j.exists_heat ho
  | sine => exact j.exists_sine ho

end Job

/-! ### Obtaining the parameters -/

open Filter

/-- Both primitives available eventually along any rig scaling,
assuming cycle parameter `N` itself has a power lower bound. The final
operation budget is a root of the rig budget (`g/c` in exponent) to
pay for `make_sine`. -/
public theorem primitives [Stroke.Theory] [Passive.Theory] :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ [Scale] {p r g s b}, RigScale p r g s b →
      Grows (fun i => (p i).N) →
        Ev i, Primitives (p i) (r i) (scalePower g i) (scalePower (g / c) i) := by
  obtain ⟨c, hc, sine⟩ := make_sine
  have hc' : 1 ≤ (c : ℝ) := by exact_mod_cast hc
  refine ⟨c, hc', ?_⟩
  intro _ p r g s b hp grows
  have ht := grows.tendsto
  have hb := (tendsto_rpow_atTop (by unfold strokeCent; positivity : 0 < strokeCent)).comp ht

  filter_upwards [hp.numbers, hp.cash, hp.seat,
    hb.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop 10),
    Stroke.Theory.eventual p hp.toStrokeScale,
    hp.passive (by norm_num : (-0.001 : ℝ) < 0) 20,
    hp.passive_of grows (by norm_num : (-0.0001 : ℝ) < 0) 20,
    ht.eventually eventually_kernel,
    tinyStrokes hp, RigScale.heated hp] with
      i num cash seat big ten law coarse passive gauss tiny hot
  intro R B o hr scope hB ho
  have nw : 1 ≤ (p i).N := by pay [num.facts]
  have bc := ten.trans hB.1
  have hG := scalePower_mono (div_le_self hp.pos.le hc') i
  have hs : (r i).scope ≤ (r i).seat := by pay [seat]
  let j : Job := {
    p := p i
    r := r i
    R := R
    B := B
    G := scalePower g i
    cash := cash
    nSize := ⟨nw, big, by pay [num.facts]⟩
    budget := ⟨bc, hB.2.trans hG⟩
    big := by constructor <;> pay [num.facts]
    patch := ⟨hr.1, hr.2.trans hG,
      (mul_le_mul_of_nonneg_left
        (((scope.trans hs).trans num.good.work_min).trans num.good.support_min)
        (by norm_num)).trans num.good.room⟩
    scope := scope
    law := law
    coarse := coarse
    passive := passive
    gauss := gauss
    tiny := tiny
    sine := by
      intro s hs'
      have pow : scalePower (g / c) i ^ c = scalePower g i := by
        rw [← Pi.pow_apply, ← scalePower_mul_natCast, div_mul_cancel₀ _ (by positivity)]
      rw [← pow]
      refine sine ⟨bc, hB.2⟩ hr cash.h_pos ?_ hs'
      rw [pow]
      pay [num.facts]
    pay_cost := by constructor <;> pay [num.facts]
    seat := hs
    heating := by
      rw [scalePower_neg] at hot
      exact fun dur σ ht' => hot _ (closedBall_subset_closedBall scope) _ _ _ dur ht' }
  exact j.realizes ho

end VorticityPreparation.LocalizedVorticity.Cycle

end

end OAI.MathematicalPhysics.NavierStokes
