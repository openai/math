module

public import OAI.NumberTheory.Langlands.ED.Physical.Cardinal

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}

def ilabel : Labels := ⟨⟨Complex.I,0⟩,by simp [Label.Unit]⟩

local notation "x" => axis true
local notation "y" => axis false

/-- Test the normalization of i by applying the i-vs-tangent
prescription to each test rank polynomial at zero (at these
two ordered rows). -/
def Tangent (s : Scalar R) (p : Tests R) : Prop :=
  ∀ q, edge (Complex.I • x) y (p q).rk 0 =
    shot x y (pair s (p ilabel) (p q)).rk

variable {p : Tests R} (arm : Armada s p)
include arm

lemma tshot (q : Labels) :
    shot x y (pair s (p ilabel) (p q)).rk = 2 * q.val.z.im := by
  have b (j) : (beam p j).back ∈ bank p := Or.inr ⟨_,rfl⟩
  have h := arm.cycles (.more (.one (b ilabel)) (b q))
  unfold shot
  rw [show edge (leftRow x) (rightRow y) = edge (rightRow y) (leftRow x) from
    funext fun P => by unfold edge; rw [add_comm]]
  refine h.trans ?_
  change ((-2 * (conj q.val.z*conj Complex.I - (-q.val.w)*conj (-0)).re : ℝ) : ℂ) = _
  simp

variable [PencilExtension.{0}] (v : s.Valid)
include v

lemma tangent_re (q : Labels) :
    (dxy x y (p q).rk 0).re = q.val.z.re := by
  have k : beam p q ∈ bank p := Or.inl ⟨_,rfl⟩
  have h := arm.cycles (.one k)
  change - (dxy x y (p q).rk 0 + dxy y x (p q).rk 0) =
    ((-2 * q.val.z.re : ℝ) : ℂ) at h
  rw [← ((arm.test q).loaded v).real.conj_dxy (star_zero _) x y] at h
  have i := congrArg Complex.re h
  simp at i; linarith

lemma tangent_im (q : Labels) :
    edge (Complex.I • x) y (p q).rk 0 = shot x y (pair s (p ilabel) (p q)).rk ↔
      (dxy x y (p q).rk 0).im = q.val.z.im := by
  have j := (arm.test q).loaded v
  have eq : edge (Complex.I • x) y (p q).rk 0 = 2 * (dxy x y (p q).rk 0).im := by
    rw [edge,Pi.neg_apply,Pi.add_apply,
      ← j.real.conj_dxy (star_zero _) (Complex.I • x),
      j.rect.dxy_smul_left, Pi.smul_apply, smul_eq_mul]
    apply Complex.ext <;> simp
    ring
  rw [eq,tshot arm]
  simp

lemma tangent_criterion :
    Tangent s p ↔ Voyager s p := by
  constructor
  · intro t
    exact ⟨arm.test,arm.cycles,fun q => Complex.ext (tangent_re arm v q)
      ((tangent_im arm v q).mp (t q))⟩
  · exact fun h q => (tangent_im arm v q).mpr (congrArg Complex.im (h.norm q))

end OAI.NumberTheory.Langlands.ED.Physical
