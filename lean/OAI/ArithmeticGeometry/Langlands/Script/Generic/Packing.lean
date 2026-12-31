module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Payload
public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Packing operations
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open scoped Ac

section Wrap
variable {C : Ac} [Tensor C] {I : Type} [Fintype I] {Y Z X : C}
variable (f : I → Mor X (Z ⊗ₒ Y))

theorem wrap_proj (i : I) :
    wrap f ≫ₐ Z ◁ₐ proj Y i = f i := by
  rw [wrap, Mor.sum_seq, Finset.sum_eq_single i]
  · simp [proj,tMap_seq_tMap]
  · intro j _ h
    simp [proj,tMap_seq_tMap,bipro.incl_proj_ne _ h]
    change _ ≫ₐ (tLeft Z).map 0 = _
    simp
  · simp

theorem wrap_eq [Abel C] {g : Mor X (Z ⊗ₒ Vec I Y)}
    (h : ∀ i, g ≫ₐ Z ◁ₐ proj Y i = f i) : wrap f = g := by
  apply ((tLeft Z).biproIso (fun _ : I => Y)).hom_monic.cancel.mp
  apply bipro.ext_in
  intro i
  rw [Mor.seq_assoc, Mor.seq_assoc, AF.biproIso_hom_proj]
  exact (wrap_proj f i).trans (h i).symm

end Wrap

variable {C : Ac.{0}} [Abel C] [Measured C] {X Y Z : C}

theorem leak_post (f : Mor X Y) (g : Mor Y Z)
    (A : Sb X) {B : Sb Y} {S : Sb Z} (h : B ≤ g.pull S) :
    leak (f ≫ₐ g) A S ≤ leak f A B := by
  apply Length.rk_le_of_ker_le
  intro x hx
  rw [Mor.mem_ker, Mor.seq_apply, Mor.seq_apply, Sb.proj_eq_zero] at hx ⊢
  rw [Mor.seq_apply]
  exact Mor.mem_pull.mp (h hx)

theorem leak_mono (f : Mor X Y) (A : Sb X) {B S : Sb Y} (h : B ≤ S) :
    leak f A S ≤ leak f A B := by
  simpa using leak_post f (aid Y) A (B := B) (S := S) (by simpa using h)

end OAI.ArithmeticGeometry.Langlands.Script.Generic
