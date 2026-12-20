module

public import OAI.NumberTheory.BSD.Cat.TensPi
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import Mathlib.Algebra.Ring.Pi

/-!
# Multiplexing

For a finite sector decomposition `C.pi X` one often extends the ambient object by
tensoring with an external factor, and acts on this factor depending on the sector.
`mux` (multiplex) combines these actions into one.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
variable {C : Stage} [C.Tensor] {S : Type}
variable (X : S → C.Obj) (Y : C.Obj)

section
variable [Finite S]

private def row (f : S → Y.End) : (C.pi X ⊗ₒ Y).End :=
  (piTens X Y).symm.hom ∘ₒ Hom.pi (fun s => eval X s ⊗ₕ f s)

private lemma eval_row (f : S → Y.End) (s : S) :
    eval X s ⊗ₕ Y.id ∘ₒ row X Y f = eval X s ⊗ₕ f s := by
  rw [row, ← Hom.assoc, eval_piTens_symm]; rfl

private lemma row_add (f g : S → Y.End) : row X Y (f + g) = row X Y f + row X Y g :=
  piTens_ext fun s => by rw [eval_row, Hom.comp_add, eval_row, eval_row]; exact Hom.tens_add ..

private lemma row_mul (f g : S → Y.End) :
    row X Y (f * g) = row X Y f ∘ₒ row X Y g := by
  apply piTens_ext
  intro s
  have : eval X s ⊗ₕ f s = (X s).id ⊗ₕ f s ∘ₒ eval X s ⊗ₕ Y.id := by
    rw [← Hom.tens_comp, Hom.id_comp, Hom.comp_id]
  rw [eval_row, ← Hom.assoc, eval_row, this, Hom.assoc, eval_row, ← Hom.tens_comp,
    Hom.id_comp]
  rfl

/-- Apply an external action depending on the sector. -/
def mux : (S → Y.End) →+* (C.pi X ⊗ₒ Y).End where
  toFun := row X Y
  map_add' := row_add X Y
  map_mul' := row_mul X Y
  map_one' := piTens_ext fun s => eval_row X Y 1 s
  map_zero' := by simpa using row_add X Y 0 0

lemma eval_mux (f : S → Y.End) (s : S) :
    eval X s ⊗ₕ Y.id ∘ₒ mux X Y f = eval X s ⊗ₕ f s :=
  eval_row X Y f s

lemma mux_single [DecidableEq S] (f : S → Y.End) (s : S) :
    mux X Y f ∘ₒ single X s ⊗ₕ Y.id = single X s ⊗ₕ f s := by
  apply piTens_ext
  intro t
  rw [← Hom.assoc, eval_mux, ← Hom.tens_comp, ← Hom.tens_comp, Hom.id_comp, Hom.comp_id]
  by_cases h : t = s
  · subst t; rfl
  have e : eval X t ∘ₒ single X s = 0 := Hom.ext (single_apply_of_ne h)
  have z (g : Y.End) : (0 : X s ⟶ₒ X t) ⊗ₕ g = 0 := by
    simpa using (Hom.add_tens (0 : X s ⟶ₒ X t) 0 g)
  rw [e, z, z]

lemma mux_const (g : Y.End) :
    mux X Y (fun _ => g) = (C.pi X).id ⊗ₕ g :=
  piTens_ext fun _ => by rw [eval_mux, ← Hom.tens_comp, Hom.id_comp, Hom.comp_id]

lemma piTens_mux (f : S → Y.End) :
    (piTens X Y).hom ∘ₒ mux X Y f =
      Hom.piMap (fun s => (X s).id ⊗ₕ f s) ∘ₒ (piTens X Y).hom := by
  apply Hom.ext
  intro x
  funext s
  change ((eval X s ⊗ₕ Y.id) ∘ₒ mux X Y f) x =
    ((X s).id ⊗ₕ f s ∘ₒ eval X s ⊗ₕ Y.id) x
  rw [eval_mux, ← Hom.tens_comp, Hom.id_comp, Hom.comp_id]

end

lemma mux_sum [Fintype S] [DecidableEq S] (f : S → Y.End) :
    mux X Y f = ∑ s, (single X s ∘ₒ eval X s) ⊗ₕ f s := by
  apply piTens_ext
  intro s
  rw [eval_mux, Hom.comp_sum, Fintype.sum_eq_single s]
  · rw [← Hom.tens_comp, Hom.id_comp, ← Hom.assoc,
      show eval X s ∘ₒ single X s = (X s).id from Hom.ext fun _ => single_apply_same ..,
      Hom.id_comp]
  · intro t h
    rw [← Hom.tens_comp, Hom.id_comp, ← Hom.assoc,
      show eval X s ∘ₒ single X t = 0 from Hom.ext (single_apply_of_ne h.symm), Hom.zero_comp]
    simpa using (Hom.add_tens (0 : C.pi X ⟶ₒ X s) 0 (f t))

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
