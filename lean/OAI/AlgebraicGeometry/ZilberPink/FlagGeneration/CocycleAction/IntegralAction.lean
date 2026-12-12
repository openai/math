module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.ActionMatrix
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.Exactness

/-!
# Extending integral cocycle actions to the profinite completion
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter _root_.Topology
open PeriodBounds MarkedSystems Matrix

local notation "qt" => algebraMap ℚ ℚ_[2]
local notation "qc" => algebraMap ℚ ℂ

-- rectangular maps
lemma sky_mul {n m l R S : Type} [Fintype m] [Ring R] [Ring S] (φ : R →+* S)
    (X : Matrix n m R) (Y : Matrix m l R) :
    (X * Y).map φ = X.map φ * Y.map φ :=
  Matrix.ext (φ.map_matrix_mul X Y)

lemma sky_one {n R S : Type} [DecidableEq n] [Ring R] [Ring S] (φ : R →+* S) :
    (1 : Matrix n n R).map φ = 1 := by simp

lemma sky_add {n m R S : Type} [Ring R] [Ring S] (φ : R →+* S)
    (X Y : Matrix n m R) :
    (X + Y).map φ = X.map φ + Y.map φ := by
  ext; simp

lemma sky_sub {n m R S : Type} [Ring R] [Ring S] (φ : R →+* S)
    (X Y : Matrix n m R) :
    (X - Y).map φ = X.map φ - Y.map φ := by
  ext; simp

lemma sky_stack {n m A R S : Type} (φ : R → S) (Z : A → Matrix n m R) :
    (stack Z).map φ = stack (fun a => (Z a).map φ) := rfl

variable {T H : Hall} {n A : Type}
  [DecidableEq n] [Fintype n] [DecidableEq A] [Fintype A]
  {f : Pass T H} {x : T.Mark}
  (e : Kb f x ≃* FreeGroup A) (V : Pair x n)

def arithmeticGenerator (a : A) : Ka f x := subSea f x (gen e a)

omit [DecidableEq A] [Fintype A] in
lemma sky_cob : (cob (gen e) V.b).map qt = cob (arithmeticGenerator e) V.a := by
  unfold cob
  rw [sky_stack]
  simp_rw [sky_sub,V.together]
  rw [sky_one]
  rfl

abbrev dB := CocycleRepresentation (gen e) V.b
abbrev dA := CocycleRepresentation (arithmeticGenerator e) V.a

structure IntegralActions where
  d : dB e V
  g : dA e V
  cont : Continuous g.rep
  same (j) : (d.rep j).map qt = g.rep (compareLoops x j)
  bWhole (j) : IntegralMatrix ℤ (d.rep j)
  aWhole (r) : IntegralMatrix ℤ_[2] (g.rep r)

namespace IntegralActions

variable (S : Sound f x A) (hV : V.IntegralPair)
include S hV

private lemma spread (d : dB e V) (L : Matrix n (A × n) ℚ)
    (h : L * cob (gen e) V.b = 1) :
    ∃ z : C(Ka f x, Matrix n (A × n) ℚ_[2]),
      ∀ k, (d.z k).map qt = z (subSea f x k) := by
  have wz := CocycleRepresentation.free_whole d hV.1
  obtain ⟨U,w⟩ := S.extend d.rep (d.rep_whole hV.1 wz)
  refine ⟨⟨fun r => L.map qt * (U r - 1),
    continuous_const.matrix_mul (U.continuous.sub continuous_const)⟩, fun k => ?_⟩
  change (d.z k).map qt = L.map qt * (U (subSea f x k) - 1)
  rw [w,d.rep_ker,sky_add, sky_one,add_sub_cancel_left,
    ←sky_mul,← Matrix.mul_assoc,h, Matrix.one_mul]

private lemma fox (d : dB e V) (L : Matrix n (A × n) ℚ)
    (h : L * cob (gen e) V.b = 1) :
    ∃ g : dA e V,
      Continuous g.z ∧ ∀ k, (d.z k).map qt = g.z (subSea f x k) := by
  obtain ⟨z,w⟩ := spread e V S hV d L h
  have rule (k l) : z (k*l) = z k + V.a k.val * z l := by
    induction k,l using S.dense.induction_on₂ with
    | hp =>
      exact isClosed_eq (z.continuous.comp continuous_mul)
        ((z.continuous.comp continuous_fst).add
          ((V.cont.comp (continuous_subtype_val.comp continuous_fst)).matrix_mul
            (z.continuous.comp continuous_snd)))
    | h k l =>
      rw [← map_mul, ← w, ← w, ← w, d.rule, sky_add, sky_mul,V.together]
      rfl
  let Z : CrossedCocycle (pa f x).toMonoidHom V.a (A × n) := ⟨z,rule⟩
  have hz (a) : Z.z (arithmeticGenerator e a) = proj n ℚ_[2] a :=
    (w _).symm.trans ((congrArg (Matrix.map · qt) (d.base a)).trans (proj_map ..))
  obtain ⟨g,r⟩ := CocycleRepresentation.finish e (subSea f x) (fun _ => rfl) hz S.dense V.cont z.continuous
  exact ⟨g, by rw [r]; exact z.continuous, by rw [r]; exact w⟩
lemma make (L : Matrix n (A × n) ℚ) (h : L * cob (gen e) V.b = 1) :
    Nonempty (IntegralActions e V) := by
  obtain ⟨d⟩ := CocycleRepresentation.free e V.b
  obtain ⟨g,c,w⟩ := fox e V S hV d L h
  have wz := CocycleRepresentation.free_whole d hV.1
  have wg (k) : IntegralMatrix ℤ_[2] (g.z k) := by
    induction k using S.dense.induction_on with
    | hp => exact IntegralMatrix.closed.preimage c
    | ih k => rw [← w]; exact (wz k).dyad
  refine ⟨d,g,g.cont V.cont c, fun j => ?_, d.rep_whole hV.1 wz, g.rep_whole hV.2 wg⟩
  rw [d.rep_apply,g.rep_apply,sky_stack]
  refine congrArg stack (funext (fun a => ?_))
  rw [sky_mul,V.together,w]
  refine congrArg (V.a (compareLoops x j) * g.z ·) (Subtype.ext ?_)
  change compareLoops x (j⁻¹ * _ * _) = _⁻¹ * _ * _
  rw [map_mul,map_mul,map_inv]
  rfl

end IntegralActions

lemma cob_regular (r : NoFixedVector f V) (v : n → ℂ)
    (h : (cob (gen e) V.b).map qc *ᵥ v = 0) : v = 0 := by
  obtain ⟨d⟩ := CocycleRepresentation.free e V.b
  refine r _ (fun k => ?_)
  have u : ((d.z k * cob (gen e) V.b).map qc) *ᵥ v = 0 := by
    rw [sky_mul,← mulVec_mulVec,h,mulVec_zero]
  rwa [d.cob_eq, sky_sub,sky_one, sub_mulVec, one_mulVec,sub_eq_zero] at u

lemma der_rough (r : NoFixedVector f V) (d : dB e V) (v : A × n → ℂ)
    (h : ∀ k : Kb f x, (d.rep k).map qc *ᵥ v = v) : v = 0 := by
  have key (k : Kb f x) : (d.z k).map qc *ᵥ v = 0 := by
    apply cob_regular e V r
    have g := h k
    rw [d.rep_ker,sky_add,sky_one,sky_mul,add_mulVec,one_mulVec,
      add_eq_left, ← mulVec_mulVec] at g
    exact g
  funext ⟨a,i⟩
  have z := key (gen e a)
  rw [d.base,proj_map] at z
  rw [← proj_vec v,z]; rfl
