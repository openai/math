module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Rewind
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step

/-! # Sampled receipts -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT Supply Filter
open scoped Ac

variable {I J D ι : Type} {K : I → Type}

/-- A row sheet with possibly changed width. -/
@[instance_reducible]
def snip {N : J → Ac.{0}} (p : Sheet N D) (σ : I → J) (w : Col → ℚ) :
    Sheet (fun i => N (σ i)) D :=
  ⟨p.box.retake σ, ⟨w, p.tag.year ∘ σ, p.tag.yaw⟩⟩

variable {M : Machine J} (U : UFrame I) (σ : ∀ i, K i → J)
  (S : Desk M D ι) (T : ∀ i, Desk (M.retake (σ i)) D ι)

structure Holds (p : Sheet M.N D) (w : I → Col → ℚ) : Prop where
  flat : S.On p
  rows : ∀ᶠ i in U.f, (T i).On (snip p (σ i) (w i))

variable [Serre.Available.{0}]

structure Strand where
  E : AF S.read.heart.C (Heart.step U (fun i => (T i).read.heart)).C
  scales : E.Scales 1
  clasp {p w} : Holds U σ S T p w →
    Heart.Clasp E (S.read.obj p) (fun i => (T i).read.obj (snip p (σ i) (w i)))
  rel {p w q v} (hp : Holds U σ S T p w) (hq : Holds U σ S T q v) {f} :
    S.allow p q f →
    (∀ᶠ i in U.f, (T i).allow (snip p (σ i) (w i)) (snip q (σ i) (v i)) (f.retake (σ i))) →
    (clasp hp).Rel (clasp hq) (S.read.map p q f)
      (fun i => (T i).read.map _ _ (f.retake (σ i)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
