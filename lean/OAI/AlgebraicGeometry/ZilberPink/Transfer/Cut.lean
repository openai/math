module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.DegreeEstimates
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ

/-!
# Bounded-degree equations
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

namespace Family

open MvPolynomial
namespace Cut

variable {I J : Type} {X Y : Set (I → ℂ)} {d e : ℕ}

lemma mono (h : Cut X d) (le : d ≤ e) : Cut X e := by
  obtain ⟨P,hp,rfl⟩ := h; exact ⟨P,fun _ k => (hp _ k).trans le,rfl⟩

lemma inter (hx : Cut X d) (hy : Cut Y d) : Cut (X ∩ Y) d := by
  obtain ⟨P,hp,rfl⟩ := hx
  obtain ⟨Q,hq,rfl⟩ := hy
  refine ⟨P ∪ Q, fun p h => Or.elim h (hp p) (hq p), ?_⟩
  ext; simp [or_imp,forall_and]

lemma iInter {α : Type*} {s : α → Set (I → ℂ)} (h : ∀ i, Cut (s i) d) :
    Cut (⋂ i, s i) d := by
  choose P hp he using h
  refine ⟨⋃ i, P i, ?_, ?_⟩
  · intro p h
    obtain ⟨i,k⟩ := mem_iUnion.mp h
    exact hp i p k
  · ext x; simp [he]; exact forall_comm

lemma pull (h : Cut X d) (f : I → J) : Cut ((fun x => x ∘ f) ⁻¹' X) d := by
  obtain ⟨P,hp,rfl⟩ := h
  refine ⟨rename f '' P, ?_, ?_⟩
  · rintro _ ⟨p,h,rfl⟩; exact (totalDegree_rename_le ..).trans (hp p h)
  · ext x; simp [eval_rename]

lemma singleton (x : I → ℂ) : Cut {x} 1 := by
  refine ⟨range (fun i => MvPolynomial.X i - C (x i)), ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (totalDegree_sub ..).trans (by simp)
  · ext; simp [sub_eq_zero, funext_iff]

lemma empty : Cut (∅ : Set (I → ℂ)) d :=
  ⟨{1},by simp, by simp⟩

variable [Finite I]

lemma zc (h : Cut X d) : ZC X := by
  obtain ⟨P,-,rfl⟩ := h
  simpa [aeval_eq_eval] using zc_eqns (P := P) Morph.id

lemma exists_of_zc (h : ZC X) : ∃ d, Cut X d := by
  obtain ⟨P,rfl⟩ := h.equations Imm.id
  exact ⟨P.sup totalDegree,P,fun _ hp => Finset.le_sup hp, by simp [aeval_eq_eval]⟩
