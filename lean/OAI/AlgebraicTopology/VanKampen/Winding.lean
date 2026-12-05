module

public import OAI.AlgebraicTopology.VanKampen.Functoriality
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Product
public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace OAI

@[expose] public section

/-!
# Cyclic covers, winding and the positive generator
-/
namespace AlgebraicTopology.VanKampen
noncomputable section
open MulOpposite (op unop)
open Set
open Multiplicative (ofAdd)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

abbrev MultiplicativeInt := Multiplicative ℤ
abbrev intGenerator : MultiplicativeInt := ofAdd 1

lemma anyPower (q : MultiplicativeInt) : q = intGenerator ^ q.toAdd := by
  refine (Multiplicative.toAdd.injective ?_)
  change _ = q.toAdd • (1 : ℤ)
  simp

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a : E} (ha : a ≠ 0)

def multipleIso : MultiplicativeInt ≃* Multiplicative (AddSubgroup.zmultiples a) :=
  AddEquiv.toMultiplicative (AddEquiv.ofBijective (AddMonoidHom.rangeRestrict
    (zmultiplesHom E a)) (by
    constructor
    · intro x y e
      have hh : x • a = y • a := congrArg Subtype.val e
      rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ] at hh
      exact_mod_cast smul_left_injective ℝ ha hh
    exact AddMonoidHom.rangeRestrict_surjective _))

variable {p : E → X} (hp : IsAddQuotientCoveringMap p (AddSubgroup.zmultiples a))

/-- Winding for an exponential-type cover, from the Mathlib classification by the covering
with simply connected domain. -/
def winding {x : X} (e : p ⁻¹' {x}) : Loops X x ≃* MultiplicativeInt :=
  (MulEquiv.op (hp.fundamentalGroupEquiv e)).trans
    ((MulEquiv.opOp _).symm.trans (multipleIso ha).symm)

variable {ha hp}
variable (e : p a = p 0) {x : X} (q0 : p 0 = x)

def oncePath (hf : Continuous p) : Path x x :=
  ((Path.segment (0 : E) a).map hf).cast q0.symm (e.trans q0).symm

include ha hp in
theorem winding_once : winding ha hp (⟨0, q0⟩ : p ⁻¹' {x})
    (toLoop (Path.Homotopic.Quotient.mk (oncePath e q0 hp.continuous))) = intGenerator := by
  let step : AddSubgroup.zmultiples a := ⟨a, AddSubgroup.mem_zmultiples a⟩
  let gamma := Path.Homotopic.Quotient.mk (oncePath e q0 hp.continuous)
  let beginP : p ⁻¹' {x} := ⟨0, q0⟩
  let endP : p ⁻¹' {x} := ⟨a, e.trans q0⟩
  have hmono : hp.isCoveringMap.monodromy gamma beginP = endP :=
    hp.isCoveringMap.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk (Path.segment (0 : E) a)) rfl
  have wind : hp.fundamentalGroupEquiv beginP (unop (toLoop gamma)) = op (ofAdd step) := by
    apply hp.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
    change a + 0 = (hp.isCoveringMap.monodromy gamma beginP).val
    rw [hmono, add_zero]
  apply (multipleIso ha).injective
  change multipleIso _ ((multipleIso ha).symm (unop (hp.fundamentalGroupEquiv beginP (unop (toLoop gamma))))) =
    multipleIso ha intGenerator
  rw [MulEquiv.apply_symm_apply, wind, MulOpposite.unop_op]
  change ofAdd step = ofAdd _
  congr
  apply Subtype.ext
  exact (one_zsmul a).symm
end

abbrev period := 2 * Real.pi
abbrev periodC : ℂ := 2 * (Real.pi : ℂ) * Complex.I
lemma positivePeriod : 0 < period := mul_pos zero_lt_two Real.pi_pos
lemma nonzeroPeriodC : periodC ≠ 0 := by unfold periodC; simp [Real.pi_ne_zero]

abbrev PuncturedPlane := {z : ℂ // z ≠ 0}
abbrev unitPoint : PuncturedPlane := ⟨1, one_ne_zero⟩
def expPunctured : ℂ → PuncturedPlane := fun z => ⟨Complex.exp z, z.exp_ne_zero⟩

lemma punctCover : IsAddQuotientCoveringMap expPunctured (AddSubgroup.zmultiples periodC) :=
  Complex.isAddQuotientCoveringMap_exp
lemma punctStart : expPunctured 0 = unitPoint := Subtype.ext Complex.exp_zero
lemma punctEnd : expPunctured periodC = expPunctured 0 := by
  apply Subtype.ext; change Complex.exp _ = Complex.exp _; simp [periodC]

def circleGen : Path (1 : Circle) 1 := oncePath (Circle.exp_two_pi.trans Circle.exp_zero.symm)
  Circle.exp_zero Circle.isCoveringMap_exp.continuous
def punctGen : Path unitPoint unitPoint := oncePath punctEnd punctStart punctCover.continuous

def circleIso : Loops Circle 1 ≃* MultiplicativeInt := winding positivePeriod.ne'
  Circle.isAddQuotientCoveringMap_exp ⟨0, Circle.exp_zero⟩
def punctIso : Loops PuncturedPlane unitPoint ≃* MultiplicativeInt :=
    winding nonzeroPeriodC punctCover ⟨0, punctStart⟩

theorem circle_positive : circleIso (toLoop (Path.Homotopic.Quotient.mk circleGen)) = intGenerator :=
  winding_once ..
theorem punct_positive : punctIso (toLoop (Path.Homotopic.Quotient.mk punctGen)) = intGenerator :=
  winding_once ..

/-! Products of based loops. -/
variable (x : X) (y : Y)

def pairMap : Loops (X × Y) (x, y) →* (Loops X x × Loops Y y) :=
   (mapLoops (X := X × Y) ContinuousMap.fst (x, y)).prod (mapLoops ContinuousMap.snd (x, y))

@[simp] lemma toPathClass_mapLoops {x} (f : C(X, Y)) (p) : toPathClass (mapLoops f x p) = (toPathClass p).map f := by simp [mapLoops]
lemma toPathClass_fst (p : Loops (X×Y) (x, y)) : toPathClass
    (pairMap x y p).1 = Path.Homotopic.projLeft (toPathClass p) :=
  toPathClass_mapLoops ..
lemma toPathClass_snd (p : Loops (X×Y) (x, y)) : toPathClass
    (pairMap x y p).2 = Path.Homotopic.projRight (toPathClass p) :=
  toPathClass_mapLoops ..

def prodLoop (p : Loops X x) (q : Loops Y y) : Loops (X×Y) (x, y) :=
  toLoop (Path.Homotopic.prod (toPathClass p) (toPathClass q))

@[simp] lemma pair_prodLoop (p q) : pairMap x y (prodLoop x y p q) = (p, q) :=
  Prod.ext (toPathClass_injective x (by rw [toPathClass_fst]; exact Path.Homotopic.projLeft_prod ..))
    (toPathClass_injective y (by rw [toPathClass_snd]; exact Path.Homotopic.projRight_prod ..))

@[simp] lemma prodLoop_pair (p : Loops (X×Y) (x, y)) : prodLoop x y (pairMap x y p).1 (pairMap x y p).2 = p := by
  apply toPathClass_injective
  rw [prodLoop, toPathClass_toLoop, toPathClass_fst, toPathClass_snd]; exact Path.Homotopic.prod_projLeft_projRight _

def pairIso : Loops (X × Y) (x, y) ≃* Loops X x × Loops Y y :=
  { pairMap x y with
    invFun p := prodLoop x y p.1 p.2
    left_inv := prodLoop_pair x y
    right_inv p := pair_prodLoop x y p.1 p.2 }

lemma prodLoop_toPath (p : Path x x) (q : Path y y) :
    prodLoop x y (toLoop (Path.Homotopic.Quotient.mk p)) (toLoop (Path.Homotopic.Quotient.mk q)) =
      toLoop (Path.Homotopic.Quotient.mk (p.prod q)) := by
  unfold prodLoop; rw [toPathClass_toLoop, toPathClass_toLoop]; rfl

end
end AlgebraicTopology.VanKampen

end

end OAI
