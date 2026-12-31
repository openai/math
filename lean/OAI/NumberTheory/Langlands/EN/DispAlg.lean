module

public import OAI.NumberTheory.Langlands.EN.CapBasic

/-!
# Displacement: products and sums

Algebraic rules for shear displacement and emission, including the rows,
columns and sum bounds of Paper 7 (`Wv:gates:caps`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {G : Geo K} {A D : Lab K} {B C : ALab K}

/-- Add two values pointwise. -/
def valueAdd (B : ALab K) (f g : Map A B.lab) : Map A B.lab :=
  ⟨_, f.isMap.add B g.isMap⟩

/-- Negate a value. -/
def valueNeg (B : ALab K) (f : Map A B.lab) : Map A B.lab :=
  ⟨_, f.isMap.neg B⟩

/-- Row value: sum on two inputs. -/
def valueRow (B : ALab K) (f : Map A B.lab) (g : Map D B.lab) : Map (A.prod D) B.lab :=
  valueAdd B (f.comp (.fst ..)) (g.comp (.snd ..))

@[simp] lemma valueAdd_apply (B : ALab K) (f g : Map A B.lab) (a : A) :
    valueAdd B f g a = (f a : B) + (g a : B) := rfl

@[simp] lemma valueNeg_apply (B : ALab K) (f : Map A B.lab) (a : A) :
    valueNeg B f a = -(f a : B) := rfl

@[simp] lemma valueRow_apply (B : ALab K) (f : Map A B.lab) (g : Map D B.lab) (x : A.prod D) :
    valueRow B f g x = (f x.1 : B) + (g x.2 : B) := rfl

lemma shear_add (B : ALab K) (f g : Map A B.lab) :
    shear B (valueAdd B f g) = (shear B f).trans (shear B g) :=
  Gate.ext fun x => Prod.ext rfl (add_assoc (x.2 : B) (f x.1) (g x.1)).symm

lemma shear_neg (B : ALab K) (f : Map A B.lab) :
    shear B (valueNeg B f) = (shear B f).symm :=
  Gate.ext fun _ => rfl

lemma shear_zero (B : ALab K) (A : Lab K) :
    shear B (.const A B.lab (0 : B)) = .refl _ :=
  Gate.ext fun x => Prod.ext rfl (add_zero (x.2 : B))

section

variable (B : ALab K) (f g : Map A B.lab) (x : State G A) (y : State G B.lab)

lemma disp_add_le : disp B (valueAdd B f g) x y ≤ disp B f x y + disp B g x y := by
  rw [disp, shear_add]
  exact displacement_trans_le ..

lemma disp_neg : disp B (valueNeg B f) x y = disp B f x y := by
  rw [disp, shear_neg, displacement_symm]
  rfl

lemma emit_zero : Emit B (.const A B.lab (0 : B)) x y := by rw [Emit, shear_zero, push_refl]

variable {B f g x y}

lemma Emit.add (hf : Emit B f x y) (hg : Emit B g x y) :
    Emit B (valueAdd B f g) x y := by
  rw [Emit, shear_add, push_trans, hf.eq, hg.eq]

lemma emit_neg_iff : Emit B (valueNeg B f) x y ↔ Emit B f x y := by
  rw [← disp_eq_zero, disp_neg, disp_eq_zero]

lemma Emit.neg (h : Emit B f x y) : Emit B (valueNeg B f) x y :=
  emit_neg_iff.mpr h

end

lemma disp_transport (B C : ALab K) (f : Map A B.lab) (g : Map D C.lab)
    (e : Gate A D) (i : Gate B.lab C.lab)
    (h : ∀ (a : A) (b : B), i (b + (f a : B)) = (i b : C) + (g (e a) : C))
    (x : State G A) (y : State G B.lab) :
    disp C g (push e x) (push i y) = disp B f x y :=
  Eq.symm <| ((Carries.of_push e x).prod (Carries.of_push i y)).displacement_eq
    (fun z => Prod.ext rfl (h z.1 z.2))

lemma Emit.transport {f : Map A B.lab} {x : State G A} {y : State G B.lab}
    (h : Emit B f x y) (C : ALab K) (g : Map D C.lab)
    (e : Gate A D) (i : Gate B.lab C.lab)
    (hi : ∀ (a : A) (b : B), i (b + (f a : B)) = (i b : C) + (g (e a) : C)) :
    Emit C g (push e x) (push i y) := by
  rw [← disp_eq_zero, disp_transport B C f g e i hi, h.disp_zero]

lemma disp_push (B : ALab K) (g : Map D B.lab) (e : Gate A D)
    (x : State G A) (y : State G B.lab) :
    disp B g (push e x) y = disp B (g.comp e.toMap) x y := by
  simpa only [push_refl] using disp_transport B B (g.comp e.toMap) g e (.refl _) (fun _ _ => rfl) x y

lemma emit_push_iff (B : ALab K) (g : Map D B.lab) (e : Gate A D)
    (x : State G A) (y : State G B.lab) :
    Emit B g (push e x) y ↔ Emit B (g.comp e.toMap) x y := by
  rw [← disp_eq_zero, disp_push, disp_eq_zero]

section Row

variable (B : ALab K) (f : Map A B.lab) (x : State G A) (y : State G B.lab) (z : State G D)

lemma disp_snd :
    disp B (f.comp (.snd D A)) (z ⊗ₑ x) y = disp B f x y := by
  rw [disp, disp, ← displacement_refl_prod (shear B f) z]
  exact (Carries.assoc z x y).displacement_eq fun _ => rfl

lemma disp_fst :
    disp B (f.comp (.fst A D)) (x ⊗ₑ z) y = disp B f x y := by
  rw [← push_swap, disp_push]
  exact disp_snd ..

lemma disp_row_le (g : Map D B.lab) :
    disp B (valueRow B f g) (x ⊗ₑ z) y ≤ disp B f x y + disp B g z y :=
  (disp_add_le ..).trans_eq (by rw [disp_fst, disp_snd])

lemma emit_snd_iff :
    Emit B (f.comp (.snd D A)) (z ⊗ₑ x) y ↔ Emit B f x y := by
  rw [← disp_eq_zero, disp_snd, disp_eq_zero]

lemma emit_fst_iff :
    Emit B (f.comp (.fst A D)) (x ⊗ₑ z) y ↔ Emit B f x y := by
  rw [← disp_eq_zero, disp_fst, disp_eq_zero]

variable {B f x y z}

lemma Emit.row {g : Map D B.lab} (h : Emit B f x y) (k : Emit B g z y) :
    Emit B (valueRow B f g) (x ⊗ₑ z) y :=
  ((emit_fst_iff ..).mpr h).add ((emit_snd_iff ..).mpr k)

end Row

section Column

variable (B C : ALab K) (f : Map A B.lab) (g : Map A C.lab)
variable (x : State G A) (y : State G B.lab) (z : State G C.lab)

lemma disp_inl :
    disp (B.prod C) (f.pair (.const A C.lab (0 : C))) x (y ⊗ₑ z) = disp B f x y := by
  rw [disp, disp, ← displacement_prod_refl (shear B f) _ z]
  exact (Carries.assoc x y z).symm.displacement_eq fun u => Prod.ext rfl (add_zero (u.2.2 : C))

lemma disp_inr :
    disp (B.prod C) ((Map.const A B.lab (0 : B)).pair g) x (y ⊗ₑ z) = disp C g x z := by
  rw [disp, disp, ← displacement_refl_prod (shear C g) y]
  exact (carries (push_swap12 x y z)).displacement_eq fun u => Prod.ext (add_zero (u.2.1 : B)) rfl

lemma disp_column_le :
    disp (B.prod C) (f.pair g) x (y ⊗ₑ z) ≤ disp B f x y + disp C g x z := by
  rw [← disp_inl B C f x y z, ← disp_inr B C g x y z]
  apply le_of_eq_of_le _ (disp_add_le ..)
  congr 1
  exact Map.ext fun a => Prod.ext (add_zero (f a : B)).symm (zero_add (g a : C)).symm

variable {B C f g x y z}

lemma Emit.column (h : Emit B f x y) (k : Emit C g x z) :
    Emit (B.prod C) (f.pair g) x (y ⊗ₑ z) := by
  rw [← disp_eq_zero]
  refine le_antisymm ((disp_column_le ..).trans ?_) (disp_nonneg ..)
  rw [h.disp_zero, k.disp_zero, add_zero]

end Column

section Prod

variable (B C : ALab K) (f : Map A B.lab) (g : Map D C.lab)
variable (x : State G A) (y : State G B.lab) (u : State G D) (v : State G C.lab)

lemma disp_prod_sq :
    disp (B.prod C) (f.prod g) (x ⊗ₑ u) (y ⊗ₑ v)^2 = disp B f x y^2 + disp C g u v^2 := by
  have h : disp (B.prod C) (f.prod g) (x ⊗ₑ u) (y ⊗ₑ v) =
      displacement ((shear B f).prod (shear C g)) ((x ⊗ₑ y) ⊗ₑ u ⊗ₑ v) :=
    (carries (push_shuffle x u y v)).displacement_eq fun _ => rfl
  rw [h, displacement, push_prod, dist_tens_sq]
  rfl

lemma emit_prod_iff :
    Emit (B.prod C) (f.prod g) (x ⊗ₑ u) (y ⊗ₑ v) ↔ Emit B f x y ∧ Emit C g u v := by
  rw [← disp_eq_zero, ← sq_eq_zero_iff, disp_prod_sq, add_eq_zero_iff_of_nonneg
    (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff, disp_eq_zero, disp_eq_zero]

variable {B C f g x y u v}

lemma Emit.prod (h : Emit B f x y) (k : Emit C g u v) :
    Emit (B.prod C) (f.prod g) (x ⊗ₑ u) (y ⊗ₑ v) :=
  (emit_prod_iff ..).mpr ⟨h,k⟩

end Prod

end OAI.NumberTheory.Langlands.EN
