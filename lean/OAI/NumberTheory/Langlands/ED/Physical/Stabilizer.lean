module

public import OAI.NumberTheory.Langlands.ED.Physical.Focus

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}
variable [Division.Laws] [PencilExtension.{0}]

/-- Test family without orientation normalization. -/
structure Armada (s : Scalar R) (t : Tests R) : Prop where
  test : ∀ q, Test s (t q)
  cycles : Cycles s (bank t)

def heading (s : Scalar R) (t : Tests R) (q : Labels) :=
  bearing s (t q)

/-- Metric and multiplication comparison on labels via test closures. -/
structure Preserves (f : Labels → Label) : Prop where
  metric (x y : Labels) :
    (f x * star (f y)).halo = (x.val * star y.val).halo
  triple (x y z : Labels) :
    (star (f x) * (f y * f z)).halo = (star x.val * (y.val * z.val)).halo

variable [R.Coherent] [AnomalyAPI]
variable (v : s.Valid)
variable {t : Tests R}
include v

theorem Armada.preserves (a : Armada s t) : Preserves (heading s t) := by
  let dg (q) := {beam t q with q := heading s t q}
  have d (q) : dg q ∈ Directed s := ⟨a.test q,rfl⟩
  have d' (q) := flip_directed v (d q)
  have b (q) : beam t q ∈ bank t := Or.inl ⟨_,rfl⟩
  have b' (q) : (beam t q).back ∈ bank t := Or.inr ⟨_,rfl⟩
  have k : Cycles s (Directed s) := directed_cycles v (fun _ => id)
  constructor
  · intro x y
    have h := k (.more (.one (d' y)) (d x))
    have g := a.cycles (.more (.one (b' y)) (b x))
    exact Complex.ofReal_injective (h.symm.trans g)
  · intro x y z
    have h := k (.more (.more (.one (d z)) (d y)) (d' x))
    have g := a.cycles (.more (.more (.one (b z)) (b y)) (b' x))
    exact Complex.ofReal_injective (h.symm.trans g)

end OAI.NumberTheory.Langlands.ED.Physical
