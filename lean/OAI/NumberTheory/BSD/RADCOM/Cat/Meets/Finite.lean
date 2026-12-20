module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Meets
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

/-!
# Meets over finite sets in arbitrary sheets

`meets` is defined by a choice infimum in the global cut lattice.
Finite meets work without completeness (or length).
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

open Set
variable {C : Sheet} {ι : Sort*} [Finite ι]
  {x y : C.Cut} {f g : ι → C.Cut}

theorem isGLB_fin_cut {s : Set C.Cut} (h : s.Finite) (n : s.Nonempty) :
    IsGLB s (sInf s) :=
  Classical.epsilon_spec (show ∃ z, IsGLB s z from by
    rw [← h.coe_toFinset]
    exact ⟨_, Finset.isGLB_inf' (by simpa)⟩)

theorem isGLB_meets_fin (x : C.Cut) (f : ι → C.Cut) :
    IsGLB (insert x (range f)) (meets x f) :=
  isGLB_fin_cut ((finite_range f).insert _) (insert_nonempty ..)

theorem meets_fin_le_self (x : C.Cut) (f : ι → C.Cut) :
    meets x f ≤ x :=
  (isGLB_meets_fin x f).1 (mem_insert ..)

theorem meets_fin_le (x : C.Cut) (f : ι → C.Cut) (i : ι) :
    meets x f ≤ f i :=
  (isGLB_meets_fin x f).1 (Or.inr (mem_range_self ..))

theorem le_meets_fin (h : y ≤ x) (hf : ∀ i, y ≤ f i) :
    y ≤ meets x f :=
  (isGLB_meets_fin x f).2 (by rintro _ (rfl | ⟨i, rfl⟩); exact h; exact hf i)

theorem le_meets_fin_iff : y ≤ meets x f ↔ y ≤ x ∧ ∀ i, y ≤ f i :=
  ⟨fun h => ⟨h.trans (meets_fin_le_self ..), fun i => h.trans (meets_fin_le _ _ i)⟩,
   fun h => le_meets_fin h.1 h.2⟩

theorem meets_fin_mono (h : x ≤ y) (hf : ∀ i, f i ≤ g i) :
    meets x f ≤ meets y g :=
  le_meets_fin ((meets_fin_le_self x f).trans h) (fun i => (meets_fin_le x f i).trans (hf i))

end OAI.NumberTheory.BSD.RADCOM
