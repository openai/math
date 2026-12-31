module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.WireCases
public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.CutsShear
import OAI.NumberTheory.Langlands.PP.IsoMore

/-!
# Cylinders on the positive rows via isos, blocks, lattice
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open scoped Ac

variable {C : Ac} [Tensor C] [Rows C] [Rows.Regular C]

def distribR (A D B : Row C) :
    IsoA ((A + D) * B).obj (bip (A * B).obj (D * B).obj) :=
  (tRight B.obj).bipIso _ _

def distribL (A B D : Row C) :
    IsoA (A * (B + D)).obj (bip (A * B).obj (A * D).obj) :=
  (tLeft A.obj).bipIso _ _

/-- Positive row axioms. -/
structure RowCyl (P : PP C) where
  cyl (A B : Row C) : P.pred A.obj → P.pred (A * B).obj
  top (A B) : cyl A B ⊤ = ⊤
  bot (A B) : cyl A B ⊥ = ⊥
  sup (A B) (p q) : cyl A B (p ⊔ q) = cyl A B p ⊔ cyl A B q
  inf (A B) (p q) : cyl A B (p ⊓ q) = cyl A B p ⊓ cyl A B q
  iso {A B D E} (e : Row.Iso A D) (f : Row.Iso B E) (p) :
    P.map (e.hom ⊗ₐ f.hom) (cyl A B p) = cyl D E (P.map e.hom p)
  sum_left (A D B : Row C) (p q) :
    P.map (distribR A D B).hom (cyl (A + D) B (P.prod p q)) =
      P.prod (cyl A B p) (cyl D B q)
  sum_right (A B D : Row C) (p) :
    P.map (distribL A B D).hom (cyl A (B + D) p) =
      P.prod (cyl A B p) (cyl A D p)
  assoc (A B D : Row C) (p) :
    P.map (tAssoc A.obj B.obj D.obj).hom (cyl (A * B) D (cyl A B p)) =
      cyl A (B * D) p
  unit (A : Row C) (p) :
    P.map (tRUnit A.obj).hom (cyl A 1 p) = p

namespace RowCyl

variable {P : PP C} (L : RowCyl P) {X Y : C}

def cylX (X Y : C) : P.pred X → P.pred (X ⊗ₒ Y) :=
  wireCases X (fun _ _ _ => ⊥) fun A => wireCases Y (fun _ _ _ => ⊥) (L.cyl A)

@[simp] theorem cylX_obj (A B : Row C) : L.cylX A.obj B.obj = L.cyl A B := by
  simp [cylX]

open bip

private theorem shear_left (A D B : Row C) (f : Mor A.obj D.obj) (p) :
    P.map (distribR A D B).hom (L.cyl (A + D) B (P.map (shear f).hom p)) =
    P.map (shear (f ▷ₐ B.obj)).hom
      (P.map (distribR A D B).hom (L.cyl (A + D) B p)) := by
  have h : L.cyl (A + D) B (P.map (shear f).hom p) =
      P.map ((shear f).hom ▷ₐ B.obj) (L.cyl (A + D) B p) :=
    (L.iso (A := A + D) (D := A + D) ⟨shear f, .rfl⟩ (.refl B) p).symm
  rw [h, ← P.map_seq, ← P.map_seq]
  congr 1
  exact (tRight B.obj).bipIso_shear f

theorem map (A D B : Row C) (f : Mor A.obj D.obj) (p) :
    L.cyl D B (P.map f p) = P.map (f ▷ₐ B.obj) (L.cyl A B p) := by
  refine P.map_nat_of_shear P f (f ▷ₐ B.obj) (L.cyl A B) (L.cyl D B)
    (fun q => P.map _ (L.cyl (A + D) B q))
    (L.sum_left A D B) (L.shear_left A D B f) (L.bot D B) ?_ p
  intro _ _
  rw [L.sup, P.map_sup]

theorem pre (A D B : Row C) (f : Mor A.obj D.obj) (p) :
    L.cyl A B (P.pre f p) = P.pre (f ▷ₐ B.obj) (L.cyl D B p) := by
  refine P.pre_nat_of_shear P f (f ▷ₐ B.obj) (L.cyl A B) (L.cyl D B)
    (fun q => P.map _ (L.cyl (A + D) B q))
    (L.sum_left A D B) (L.shear_left A D B f) (L.top A B) ?_ p
  intro _ _
  rw [L.inf, P.map_hom_inf]

theorem natural (A B D : Row C) (f : Mor B.obj D.obj) (p) :
    P.map (A.obj ◁ₐ f) (L.cyl A B p) ≤ L.cyl A D p := by
  have g : P.map (A.obj ◁ₐ (shear f).hom) (L.cyl A (B + D) p) =
      L.cyl A (B + D) (P.map (aid A.obj) p) :=
    L.iso (B := B + D) (E := B + D) (.refl A) ⟨shear f, .rfl⟩ p
  rw [P.map_aid] at g
  have h : (A.obj ◁ₐ (shear f).hom) ≫ₐ (distribL A B D).hom =
      (distribL A B D).hom ≫ₐ (shear (A.obj ◁ₐ f)).hom :=
    (tLeft A.obj).bipIso_shear f
  rw [← P.shear_prod_eq_iff, ← L.sum_right, ← P.map_seq, ← h, P.map_seq, g]

omit [Tensor C] [Rows C] [Rows.Regular C] in
theorem pred_unique (P : PP C) (h : IsZeroA X) (p q : P.pred X) : p = q := by
  rw [← P.map_aid p, ← P.map_aid q, h, P.map_zero, P.map_zero]

theorem cylX_top (X Y : C) : L.cylX X Y ⊤ = ⊤ := by
  cases X using wireCases
  · exact pred_unique P (zeroTensor ‹_› Y) ..
  cases Y using wireCases
  · exact pred_unique P (tensorZero _ ‹_›) ..
  rw [cylX_obj, L.top]

theorem cylX_bot (X Y : C) : L.cylX X Y ⊥ = ⊥ := by
  cases X using wireCases
  · exact pred_unique P (zeroTensor ‹_› Y) ..
  cases Y using wireCases
  · exact pred_unique P (tensorZero _ ‹_›) ..
  rw [cylX_obj, L.bot]

/-- Extension to cylinders on all wires. -/
def tensorPP : TensorPP P.toRawPP where
  cyl Y {X} := L.cylX X Y
  cyl_top _ := L.cylX_top _ _
  cyl_bot _ := L.cylX_bot _ _
  cyl_sup Y {X} p q := by
    cases X using wireCases
    · exact pred_unique P (zeroTensor ‹_› Y) ..
    cases Y using wireCases
    · exact pred_unique P (tensorZero _ ‹_›) ..
    rw [cylX_obj, L.sup]
  cyl_inf Y {X} p q := by
    cases X using wireCases
    · exact pred_unique P (zeroTensor ‹_› Y) ..
    cases Y using wireCases
    · exact pred_unique P (tensorZero _ ‹_›) ..
    rw [cylX_obj, L.inf]
  cyl_map Y {X X'} f p := by
    cases X using wireCases
    · rw [pred_unique P ‹_› p ⊥, P.map_bot, L.cylX_bot, L.cylX_bot, P.map_bot]
    cases X' using wireCases
    · exact pred_unique P (zeroTensor ‹_› Y) ..
    cases Y using wireCases
    · exact pred_unique P (tensorZero _ ‹_›) ..
    rename_i A D B
    rw [cylX_obj, cylX_obj, L.map A D B]
  cyl_pre Y {X X'} f p := by
    cases X using wireCases
    · exact pred_unique P (zeroTensor ‹_› Y) ..
    cases X' using wireCases
    · rw [pred_unique P ‹_› p ⊤, P.pre_top, L.cylX_top, L.cylX_top, P.pre_top]
    cases Y using wireCases
    · exact pred_unique P (tensorZero _ ‹_›) ..
    rename_i A D B
    rw [cylX_obj, cylX_obj, L.pre A D B]
  cyl_nat {X Y Y'} f p := by
    cases X using wireCases
    · exact le_of_eq (pred_unique P (zeroTensor ‹_› Y') ..)
    cases Y using wireCases
    · rw [pred_unique P (tensorZero _ ‹_›) (L.cylX _ _ p) ⊥, P.map_bot]
      exact bot_le
    cases Y' using wireCases
    · exact le_of_eq (pred_unique P (tensorZero _ ‹_›) ..)
    rw [cylX_obj, cylX_obj]
    exact L.natural ..
  cyl_assoc {X} p Y Z := by
    cases X using wireCases
    · exact pred_unique P (zeroTensor ‹_› _) ..
    cases Y using wireCases
    · exact pred_unique P (tensorZero _ (zeroTensor ‹_› _)) ..
    cases Z using wireCases
    · exact pred_unique P (tensorZero _ (tensorZero _ ‹_›)) ..
    rename_i A B D
    erw [L.cylX_obj A B, L.cylX_obj (A * B) D, L.cylX_obj A (B * D)]
    exact L.assoc ..
  cyl_unit {X} p := by
    cases X using wireCases
    · exact pred_unique P ‹_› ..
    rename_i A
    erw [L.cylX_obj A 1]
    exact L.unit ..

theorem tensorPP_cyl (A B : Row C) (p : P.pred A.obj) :
    L.tensorPP.cyl B.obj p = L.cyl A B p := congrFun (L.cylX_obj A B) _

end RowCyl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
