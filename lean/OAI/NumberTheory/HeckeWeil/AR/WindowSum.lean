module
public import OAI.NumberTheory.HeckeWeil.AR.LatticeDefs

/-!
# Finite joins including zero

We use `ws` ("window sum") in a local lattice, where 0 is bottom of the window.
-/

@[expose] public section
namespace OAI.NumberTheory.HeckeWeil.AR

variable {α ι : Type*} [SemilatticeSup α] [Zero α]

/-- Window sum: finite join including zero, for use in pooled lattices. -/
def ws (s : Finset ι) (f : ι → α) : α :=
  s.fold (· ⊔ ·) 0 f

@[simp] lemma ws_empty (f : ι → α) : ws ∅ f = 0 :=
  Finset.fold_empty

lemma ws_insert [DecidableEq ι] {s : Finset ι} {i : ι} (h : i ∉ s) (f : ι → α) :
    ws (insert i s) f = f i ⊔ ws s f :=
  Finset.fold_insert h

lemma ws_le {s : Finset ι} {f : ι → α} {a : α} :
    ws s f ≤ a ↔ 0 ≤ a ∧ ∀ i ∈ s, f i ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [ws_insert h, sup_le_iff, ih, Finset.forall_mem_insert]
    exact and_left_comm

lemma ws_nonneg (s : Finset ι) (f : ι → α) : 0 ≤ ws s f :=
  (ws_le.mp (le_refl (ws s f))).1

lemma le_ws (f : ι → α) {s : Finset ι} {i : ι} (hi : i ∈ s) : f i ≤ ws s f :=
  (ws_le.mp (le_refl (ws s f))).2 i hi

end OAI.NumberTheory.HeckeWeil.AR
