module

public import OAI.NumberTheory.BSD.MRP.Mux
public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.Cat.Mat.Mask

/-!
# Multiplexing and masks
-/

public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} [C.Tensor] {S : Type} [Finite S]
variable (X : S → C.Obj) (Y : C.Obj)

/-- Applying one action on a subset of sectors. -/
lemma mux_mask (g : Y.End) (A : Set S) [DecidablePred (· ∈ A)] :
    mux X Y (fun s => if s ∈ A then g else 0) = maskHom X A ⊗ₕ g := by
  apply piTens_ext
  intro s
  rw [eval_mux, Hom.tens_comp_tens, Hom.id_comp]
  by_cases hs : s ∈ A
  · rw [ite_eq_left hs, show eval X s ∘ₒ maskHom X A = eval X s from
      Hom.ext (maskHom_apply_of_mem X hs)]
  · rw [ite_eq_right hs, show eval X s ∘ₒ maskHom X A = 0 from
      Hom.ext (maskHom_apply_of_notMem X hs), Hom.zero_tens, Hom.tens_zero]

/-- Expansion over fibers of a label. -/
lemma mux_sum_mask {ι : Type*} [Fintype ι] (π : S → ι) (f : ι → Y.End) :
    mux X Y (fun s => f (π s)) = ∑ i, maskHom X {s | π s = i} ⊗ₕ f i := by
  classical
  simp_rw [← mux_mask]
  rw [← map_sum]
  congr 1
  funext s
  simp

/-- A componentwise square lifts to a square after multiplexing. -/
lemma mux_sq {X X' : S → C.Obj} {Y Y' : C.Obj}
    (f : ∀ s, X s ⟶ₒ X' s) {t : S → Y.End} {b : S → Y'.End} {l r : Y ⟶ₒ Y'}
    (h : ∀ s, Sq l r (t s) (b s)) :
    Sq (Hom.piMap f ⊗ₕ l) (Hom.piMap f ⊗ₕ r) (mux X Y t) (mux X' Y' b) := by
  constructor
  apply piTens_ext
  intro s
  have key : eval X' s ⊗ₕ Y'.id ∘ₒ Hom.piMap f ⊗ₕ r =
      f s ⊗ₕ r ∘ₒ eval X s ⊗ₕ Y.id := by
    rw [Hom.tens_comp_tens, Hom.tens_comp_tens, Hom.id_comp, Hom.comp_id]
    rfl
  rw [← Hom.assoc, key, Hom.assoc, eval_mux, Hom.tens_comp_tens, (h s).w]
  rw [← Hom.assoc, eval_mux, Hom.tens_comp_tens]
  rfl

lemma commute_mux_piMap (t : S → Y.End) (f : ∀ s, (X s).End) :
    Commute (mux X Y t) (Hom.piMap f ⊗ₕ Y.id) :=
  (mux_sq f (fun s => Sq.vid (t s))).w.symm

lemma commute_mux_mask (t : S → Y.End) (A : Set S) :
    Commute (mux X Y t) (maskHom X A ⊗ₕ Y.id) := by
  classical
  rw [maskHom_eq_piMap]
  apply commute_mux_piMap

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
