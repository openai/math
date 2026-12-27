module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PMor.Absorb

/-!
# Relocating partial maps

Helpers for applying functors with given identifications of
source and target complexes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  {X Y Z X₁ Y₁ Z₁ X₂ Y₂ : CochainComplex C ℤ} {k : ℤ}

namespace PMor

variable (hX : X = X₁) (hY : Y = Y₁) (hZ : Z = Z₁)

/-- Cast source and target complexes by equalities. -/
def cast (f : PMor k X Y) : PMor k X₁ Y₁ :=
  _root_.cast (by rw [hX, hY]) f

@[simp] lemma cast_rfl (f : PMor k X Y) : f.cast rfl rfl = f := rfl

lemma heq_cast (f : PMor k X Y) : HEq f (f.cast hX hY) := by subst_vars; rfl

lemma cast_eq_iff (f : PMor k X Y) (g : PMor k X₁ Y₁) :
    f.cast hX hY = g ↔ HEq f g := by subst_vars; simp

@[simp] lemma cast_cast (hX₂ : X₁ = X₂) (hY₂ : Y₁ = Y₂) (f : PMor k X Y) :
    (f.cast hX hY).cast hX₂ hY₂ = f.cast (hX.trans hX₂) (hY.trans hY₂) := by subst_vars; rfl


lemma cast_comp (f : PMor k X Y) (g : PMor k Y Z) :
    (f.comp g).cast hX hZ = (f.cast hX hY).comp (g.cast hY hZ) := by subst_vars; rfl

lemma cast_f (f : PMor k X Y) (n) :
    (f.cast hX hY).f n =
      eqToHom (by rw [hX]) ≫ f.f n ≫ eqToHom (by rw [hY]) := by subst_vars; simp

lemma Delayed.cast [FDel C] {f : PMor k X Y} {a : ℝ} (hf : f.Delayed a) :
    (f.cast hX hY).Delayed a := by subst_vars; exact hf

lemma DelEq.cast [FDel C] {f g : PMor k X Y} {a : ℝ} (h : DelEq a f g) :
    DelEq a (f.cast hX hY) (g.cast hX hY) := by subst_vars; exact h

end PMor

/-! ## Carrying -/

variable (F : C ⥤ D) [F.Additive]

/-- Short notation for pushing a complex. -/
abbrev CImage (X : CochainComplex C ℤ) :=
  (F.mapHomologicalComplex _).obj X

lemma CImage_id (X : CochainComplex C ℤ) : CImage (𝟭 C) X = X := rfl

lemma CImage_comp (G : D ⥤ E) [G.Additive] (X : CochainComplex C ℤ) :
    CImage G (CImage F X) = CImage (F ⋙ G) X := rfl

lemma CImage_congr {F F' : C ⥤ D} [F.Additive] [F'.Additive]
    (e : F = F') (h : X = X₁) : CImage F X = CImage F' X₁ := by subst_vars; rfl


namespace PMor

variable {X' Y' Z' : CochainComplex D ℤ}
  (hX : CImage F X = X') (hY : CImage F Y = Y') (hZ : CImage F Z = Z')

/-- Push by `F`, then cast. -/
def carry (f : PMor k X Y) : PMor k X' Y' :=
  (f.map F).cast hX hY

lemma carry_rfl (f : PMor k X Y) : f.carry F rfl rfl = f.map F := rfl

lemma carry_comp (f : PMor k X Y) (g : PMor k Y Z) :
    (f.comp g).carry F hX hZ = (f.carry F hX hY).comp (g.carry F hY hZ) := by
  subst_vars
  exact map_comp F f g

lemma Delayed.carry [FDel C] [FDel D] [PreservesDel F] {f : PMor k X Y} {a : ℝ}
    (hf : f.Delayed a) : (f.carry F hX hY).Delayed a :=
  (hf.map F).cast _ _

lemma DelEq.carry [FDel C] [FDel D] [PreservesDel F] {f g : PMor k X Y} {a : ℝ}
    (h : DelEq a f g) : DelEq a (f.carry F hX hY) (g.carry F hX hY) :=
  (h.map F).cast _ _

lemma carry_congr (F' : C ⥤ D) [F'.Additive] (e : F = F')
    (hx : CImage F' X = X') (hy : CImage F' Y = Y') (f : PMor k X Y) :
    f.carry F hX hY = f.carry F' hx hy := by subst_vars; rfl


lemma carry_id (F : C ⥤ C) [F.Additive] (e : F = 𝟭 C)
    (hx : CImage F X = X) (hy : CImage F Y = Y) (f : PMor k X Y) :
    f.carry F hx hy = f := by subst_vars; rfl

section

variable (G : D ⥤ E) [G.Additive] {X'' Y'' : CochainComplex E ℤ}
  (hX' : CImage G X' = X'') (hY' : CImage G Y' = Y'')

lemma carry_trans (H : C ⥤ E) [H.Additive] (e : F ⋙ G = H)
    (hx : CImage H X = X'') (hy : CImage H Y = Y'')
    (f : PMor k X Y) :
    (f.carry F hX hY).carry G hX' hY' = f.carry H hx hy := by
  subst_vars; rfl

lemma carry_square
    {A : Type*} [Category* A] [Preadditive A]
    (U : C ⥤ A) (V : A ⥤ E) [U.Additive] [V.Additive]
    (e : F ⋙ G = U ⋙ V)
    {S T : CochainComplex A ℤ}
    (i : CImage U X = S) (j : CImage U Y = T)
    (l : CImage V S = X'') (m : CImage V T = Y'')
    (f : PMor k X Y) :
    (f.carry F hX hY).carry G hX' hY' = (f.carry U i j).carry V l m := by
  have hx : CImage (U ⋙ V) X = X'' := by rw [← CImage_comp, i, l]
  have hy : CImage (U ⋙ V) Y = Y'' := by rw [← CImage_comp, j, m]
  rw [carry_trans F _ _ G _ _ _ e hx hy, carry_trans U _ _ V _ _ _ rfl hx hy]

end

end PMor
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
