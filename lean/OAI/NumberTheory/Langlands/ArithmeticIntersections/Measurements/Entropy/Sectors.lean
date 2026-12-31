module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Certified

/-!
# Embedding sectors of literal K boards
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {L C : Type} [Finite L]

namespace Horiz

/-- Label the embedding sector picked by a sample. -/
def index (F : GField) (V : Venue) (p : Nat.Primes) (i : V.B.sample p) :=
  (V.B.emb p i).comp F.emb

lemma branch_eq {P : Palette} {p} {j k} (eq : index P.F V p j = index P.F V p k)
    (i g h') : P.emb V.cross p (i,j,g) = P.emb V.cross p (i,k,h') := by
  exact congrArg (fun e => ((algebraMap (QpBar p) (Cp p)).comp e).comp
    P.color.toRingEquiv.toRingHom) eq

lemma restrict {F G : GField} (h : F ≤ G) {p j k}
    (eq : index G V p j = index G V p k) :
    index F V p j = index F V p k := by
  ext x
  simpa [index] using DFunLike.congr_fun eq (GField.incl h x)

end Horiz

namespace Literal

open Horiz

lemma Rod.depends (r : Rod V C L) {p j k}
    (h : ∀ F ∈ V.fields, index F V p j = index F V p k)
    (i g g' σ) :
    r.board σ p (i,j,g) = r.board σ p (i,k,g') := by
  unfold board
  refine congrArg₂ (· ⊔ ·) rfl ?_
  induction r.flags with
  | nil => rfl
  | cons s _ ih =>
    rw [← Multiset.cons_coe,Multiset.map_cons,Multiset.sup_cons]
    refine congrArg₂ (· ⊔ ·) ?_ ih
    simp only [Pad.vert,Ordinary.Tent.raw,Pennant.tent]
    rw [branch_eq (h _ s.allowed) i g g']

lemma Quiver.depends (q : Quiver V C L) {p j k}
    (h : ∀ F ∈ V.fields, index F V p j = index F V p k)
    (i g g' σ) :
    q.board σ p (i,j,g) = q.board σ p (i,k,g') := by
  induction q using Multiset.induction with
  | empty => rfl
  | cons r _ ih =>
    simp only [board_cons]
    exact congrArg₂ (· ⊔ ·) (r.depends h ..) ih

lemma Quiver.ghost (q : Quiver V C L) (σ p i j g g') :
    q.board σ p (i,j,g) = q.board σ p (i,j,g') :=
  q.depends (fun _ _ => rfl) ..

lemma Bundle.depends (u : Bundle V) {p j k}
    (h : ∀ F ∈ V.fields, index F V p j = index F V p k)
    (i g g' ρ σ) :
    u.page ρ σ p (i,j,g) = u.page ρ σ p (i,k,g') := by
  simp only [page,Pad.vert,File.pad]
  rw [u.file.q.depends h i g g']

lemma Bundle.ghost (u : Bundle V) (ρ σ p i j g g') :
    u.page ρ σ p (i,j,g) = u.page ρ σ p (i,j,g') :=
  u.depends (fun _ _ => rfl) ..

end Literal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
