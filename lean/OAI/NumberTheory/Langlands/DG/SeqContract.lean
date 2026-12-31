module

public import OAI.NumberTheory.Langlands.DG.SeqGo

/-!
# Linear equations detecting colimit zero: elementary lemmas
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

namespace seq

variable {D : DGCat}

abbrev Family (X : Diag seq D) (A : D.Obj) := ∀ i : ℕ, X.ob i ⟶ A

/-- `1 - shift` has trivial kernel and cokernel. -/
structure Contract (X : Diag seq D) (A : D.Obj) : Prop where
  eq_zero (f : Family X A) (hf : ∀ i, X.step i ≫ f (i+1) = f i) : ∀ i, f i = 0
  solve (a : Family X A) : ∃ f : Family X A, ∀ i, f i = a i + X.step i ≫ f (i+1)

variable {X : Diag seq D} {A : D.Obj}

open Category Preadditive

lemma Contract.unique (h : Contract X A) {a : Family X A} (f g : Family X A)
    (hf : ∀ i, f i = a i + X.step i ≫ f (i+1))
    (hg : ∀ i, g i = a i + X.step i ≫ g (i+1)) (i : ℕ) :
    f i = g i := by
  refine sub_eq_zero.mp (h.eq_zero (fun i => f i - g i) ?_ i)
  intro n
  rw [comp_sub,hf n,hg n,add_sub_add_left_eq_sub]

lemma Contract.of_subsingleton (h : ∀ i, Subsingleton (X.ob i ⟶ A)) : Contract X A where
  eq_zero _ _ _ := Subsingleton.elim _ _
  solve _ := ⟨fun _ => 0, fun _ => Subsingleton.elim _ _⟩

/-- Exhaustion criterion. The maps are only required to commute pointwise. -/
lemma Contract.exhaust (Y : ℕ → Diag seq D) (p : ∀ n, Y n ⟶ X)
    (u : ∀ n, Y n ⟶ Y (n+1))
    (hp : ∀ n i, atV (u n) i ≫ atV (p (n+1)) i = atV (p n) i)
    (hi : ∀ n, IsIso (atV (p n) n)) (hc : ∀ n, Contract (Y n) A) :
    Contract X A where
  eq_zero f hf i := by
    rw [← cancel_epi (atV (p i) i),Limits.comp_zero]
    exact (hc i).eq_zero (fun j => atV (p i) j ≫ f j) (by
      intro j; rw [naturality_assoc,hf]) i
  solve a := by
    choose g hg using fun n => (hc n).solve (fun i => atV (p n) i ≫ a i)
    have glue (n) : ∀ i, g n i = atV (u n) i ≫ g (n+1) i := by
      refine (hc n).unique _ (fun i => atV (u n) i ≫ g (n+1) i) (hg n) fun i => ?_
      rw [naturality_assoc,hg (n+1) i,comp_add,← assoc,hp]
    refine ⟨fun i => inv (atV (p i) i) ≫ g i i, fun i => ?_⟩
    rw [← cancel_epi (atV (p i) i),IsIso.hom_inv_id_assoc, hg i i, glue i (i+1), comp_add,
      ← naturality_assoc, ← hp i (i+1), assoc, IsIso.hom_inv_id_assoc]

/-- Every term vanishes after a finite transition. -/
def ProZero (X : Diag seq D) : Prop :=
  ∀ i, ∃ j, ∃ h : i ≤ j, X.go h = 0

namespace ProZero

variable {i j k : ℕ}

private def part (a : Family X A) (h : i ≤ j) : X.ob i ⟶ A :=
  Nat.leRec (motive := fun _ _ => X.ob i ⟶ A) 0 (fun {k} hk f => f + X.go hk ≫ a k) h

private theorem part_id (a : Family X A) (i : ℕ) : part a (le_refl i) = 0 :=
  Nat.leRec_self ..

private theorem part_succ (a : Family X A) (h : i ≤ j) :
    part a (Nat.le_succ_of_le h) = part a h + X.go h ≫ a j :=
  Nat.leRec_succ _ _ h

private theorem part_add (a : Family X A) (h : i ≤ j) (h' : j ≤ k) :
    part a (h.trans h') = part a h + X.go h ≫ part a h' := by
  induction h' with
  | refl => simp [part_id]
  | @step k hk ih =>
    rw [part_succ a (h.trans hk),part_succ a hk,ih,comp_add,X.go_go_assoc,add_assoc]

lemma contract (hx : ProZero X) (A : D.Obj) : Contract X A where
  eq_zero f hf i := by
    have aux {j} (h : i ≤ j) : X.go h ≫ f j = f i := by
      induction h with
      | refl => simp
      | @step j hj ih =>
        rw [← X.go_step hj,assoc,hf,ih]
    obtain ⟨j,h,e⟩ := hx i
    rw [← aux h,e,Limits.zero_comp]
  solve a := by
    choose j h e using hx
    have aux (i) {k} (l : j i ≤ k) :
        part a ((h i).trans l) = part a (h i) := by
      rw [part_add a (h i) l,e,Limits.zero_comp,add_zero]
    refine ⟨fun i => part a (h i), fun i => ?_⟩
    dsimp only
    rw [← aux i (le_max_left _ (j (i+1))),← aux (i+1) (le_max_right (j i) _),
      part_add a (Nat.le_succ i) ((h (i+1)).trans (le_max_right (j i) _)),
      part_succ a (le_refl i)]
    simp [part_id]

end ProZero

end seq
end OAI.NumberTheory.Langlands.DG
