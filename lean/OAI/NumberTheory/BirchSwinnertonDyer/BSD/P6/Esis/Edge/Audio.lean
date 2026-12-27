module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Perforate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Store

/-!
# Hearing the Eisenstein coefficient
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open CategoryTheory BSD.Common BSD.Plate
open scoped BSD.Common.Analytic Real
open Polar Filter _root_.Topology Topology
open Complex (I)

variable {D t : ℕ} [NeZero D]

section
variable {X : Type} [TopologicalSpace X] {B : Scene X}
variable (b : Book D t B) (α : B.Form) (M : Label D)

/-- Coefficient measured in holomorphic coordinates. -/
def vol (y : HolPlane t) : ℂ :=
  Blade.eval (List.ofFn keys)
    ((Salon (HolPlane t)).pull B.toStage (b.ch M ∘ ofHol) α y)

omit [NeZero D] in
lemma vol_flat {x : Plane t} (hx : 0 < x.1.im) :
    vol b α M (toHol x) = Blade.eval (List.ofFn (stops x)) (b.pull M α x) := by
  have e :
      (flat t).pull (Salon (HolPlane t)).toStage toHol
        ((Salon (HolPlane t)).pull B.toStage (b.ch M ∘ ofHol) α) x =
      b.pull M α x := by
    refine ((toHol_iso hx).smooth.pull_pull (b.iso M (toHol x) hx).choose_spec.smooth α).trans ?_
    refine (flat t).pull_congr _ ?_ α
    filter_upwards [near_high hx] with y hy using congrArg (b.ch M) (ofHol_toHol hy)
  have stop :
      ((flat t).D (Salon (HolPlane t)).toStage toHol x) ∘ stops x = keys :=
    funext (stops_image x)
  erw [← e, Stage.pull_apply, Blade.eval_pull, List.map_ofFn, stop]
  rfl

end

namespace Family

variable {X : QP ℚ} {b : Book D t (X.scene here)}
variable (fam : Family X b) (a : Token D t)
variable (A : Store) (M : Label D) {z : ℂ} (hz : 0 < z.im)
variable {α} (ha : α ∈ A.ok X (t+1))

include ha hz

omit [NeZero D] in
lemma diff_vol :
    Differentiable ℂ (fun w => vol b α M (z,w)) := by
  intro w
  exact ((Blade.eval (List.ofFn (keys (t := t)))).toContinuousLinearMap.differentiableAt.comp _
    (A.analytic ha (b.iso M (z,w) hz).choose_spec.hol)).comp w
    ((differentiableAt_const _).prodMk differentiableAt_id)

omit [NeZero D] in
lemma continuous_fiber :
    Continuous (Y := Blade (Plane t)) (fun u => (b.pull M α (z,u) : Blade (Plane t))) := by
  refine continuous_iff_continuousAt.mpr (fun u => ?_)
  have hg := (b.good_pull M (x := (z,u)) hz).mpr (A.good ha _)
  exact hg.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)

/-- The chart coefficient of an extended coin is the mean of the signal. -/
theorem pull_mean (hc : aPull fam.enter α = fam.coin a)
    (G : Gradient a.h M (fam.W a.k M) z) (u) :
    b.pull M α (z,u) = (∫ x, a.signal G x) • dzw t z := by
  have e (v : Fiber t) (h : Bright M (positions v)) :
      vol b α M (toHol (z,v)) = a.signal G (positions v) := by
    rw [vol_flat b α M (x := (z,v)) hz, fam.pull_coin a G hz h hc,
        map_smul, dzw_stops, smul_eq_mul, mul_one]
  refine congrFun (Continuous.ext_on (dense_bright M)
    (continuous_fiber (b := b) A M hz ha) continuous_const ?_) u
  intro v h
  have w := a.liouville G hz _ (diff_vol (b := b) A M hz ha) e (toHol (z,v)).2
  exact (fam.pull_coin (x := (z,v)) a G hz h hc).trans
    (congrArg (· • dzw t z) ((e v h).symm.trans w))

/-- Rational normalization. -/
theorem pull_symbol (hc : aPull fam.enter α = fam.coin a) (u) :
    ∃ c, HasFlurry (crystal t a.h a.R M z) c ∧
      b.pull M ((-((t:ℚ)+1)⁻¹) • α) (z,u) =
        (c / (2*π*I)^(t+2)) • dzw t z := by
  obtain ⟨G⟩ := gradients_axis a.big (fam.frame a.k M) hz
  obtain ⟨c,hc1,hc2⟩ := a.crystal_signal G
  refine ⟨c,hc1,?_⟩
  rw [←Rat.cast_smul_eq_qsmul ℂ, map_smul, Pi.smul_apply,
      fam.pull_mean a A M hz ha hc G u, smul_smul, ← hc2]
  simp

end Family

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
