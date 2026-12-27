module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellWindow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic

/-!
# Globalizing family bounds

A convenience for using `Locally` (see Promo).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Log BSD.Bound
variable {I J K : Type}

/-- A predicate on subfamilies, local for finite partitions.
We quantify over all reindexings of the family for convenience. -/
structure Regional (P : {J : Type} → (J → I) → Prop) : Prop where
  join {J K : Type} [Finite K] (f : J → I) (p : J → K) :
    (∀ k, P (fun j : {j // p j = k} => f j)) → P f

namespace Regional
variable {P Q : {J : Type} → (J → I) → Prop}

lemma comp (h : Regional P) (f : J → I) :
    Regional (fun g => P (f ∘ g)) where
  join g p := h.join (f ∘ g) p

lemma empty (h : Regional P) [IsEmpty J] (f : J → I) : P f :=
  h.join f (isEmptyElim : J → Empty) (fun k => k.elim)

/-- Reduce to nonempty index type and making a finite-valued
parameter constant. -/
lemma fix [Finite K] (h : Regional P) (p : I → K)
    (step : ∀ (J : Type) (f : J → I) [Nonempty J], ∀ k, (∀ j, p (f j) = k) → P f) :
    P id := by
  refine h.join id p fun k => ?_
  cases isEmpty_or_nonempty {j // p j = k} with
  | inl _ => exact h.empty _
  | inr _ => exact step _ _ k Subtype.property

lemma fix_of_range {X : Type*} (h : Regional P) (p : I → X) (hp : (Set.range p).Finite)
    (step : ∀ (J : Type) (f : J → I) [Nonempty J], ∀ k, (∀ j, p (f j) = k) → P f) :
    P id := by
  classical
  let := hp.fintype
  let e := Fintype.equivFin (Set.range p)
  refine h.fix (e ∘ Set.rangeFactorization p) fun J f _ k hx => step _ _ (e.symm k) fun j => ?_
  rw [← hx j, Function.comp_apply, Equiv.symm_apply_apply]
  rfl

lemma and (h : Regional P) (k : Regional Q) :
    Regional (fun f => P f ∧ Q f) where
  join f p e := ⟨h.join f p (fun i => (e i).1),k.join f p (fun i => (e i).2)⟩

lemma pointwise (p : I → Prop) :
    Regional (fun f => ∀ j, p (f j)) where
  join _ _ e j := e _ ⟨j,rfl⟩

lemma forall_const {X : Sort*} {P : X → {J : Type} → (J → I) → Prop}
    (h : ∀ x, Regional (P x)) :
    Regional (fun f => ∀ x, P x f) where
  join f p e x := (h x).join f p (fun k => e k x)

universe u
variable (X : I → Sort u)
variable {R : {J : Type} → (f : J → I) → (∀ j, X (f j)) → Prop}

/-- Quantify a field. -/
lemma all
    (h : ∀ {J : Type} (f : J → I) (x : ∀ j, X (f j)),
      Regional (fun g => R (f ∘ g) (fun k => x (g k)))) :
    Regional (fun f => ∀ x, R f x) where
  join f p e x := (h f x).join id p fun k => e k _

/-- Existential witnesses can be patched.
Use `apply Regional.witness (fun i => ...type of witness at i...)`.
 -/
lemma witness
    (h : ∀ {J : Type} (f : J → I) (x : ∀ j, X (f j)),
      Regional (fun g => R (f ∘ g) (fun k => x (g k)))) :
    Regional (fun f => ∃ x, R f x) where
  join {J K} _ f p e := by
    choose x hx using e
    let y (j : J) := x (p j) ⟨j,rfl⟩
    refine ⟨y,(h f y).join id p fun k => ?_⟩
    have eq : x k = fun j : {j // p j = k} => y j.val := by
      funext j
      obtain ⟨j,rfl⟩ := j
      rfl
    exact eq ▸ hx k

variable {A : Type*} [Ring A]

lemma good (L : Plot A) (b : Budget I) {m n : I → Log.Shape} (x : ∀ i, Matrix (m i) (n i) A) :
    Regional (fun f => L.Good (b.comp f) (fun j => x (f j))) where
  join _ p e := Plot.Good.cover (fun k => {j | p j = k}) (fun _ => ⟨_,rfl⟩) e

lemma tame (L : Plot A) (b : Budget I) (x : I → A) :
    Regional (fun f => L.Tame (b.comp f) (fun j => x (f j))) where
  join _ p e := Plot.Tame.cover (fun k => {j | p j = k}) (fun _ => ⟨_,rfl⟩) e

lemma fits (b : Budget I) (m : I → Log.Shape) :
    Regional (fun f => (b.comp f).Fits (fun j => m (f j))) where
  join _ p e := Budget.Fits.cover (fun k => {j | p j = k}) (fun _ => ⟨_,rfl⟩) e

end Regional

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
