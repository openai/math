module
public import OAI.NumberTheory.BSD.C06.XP.Via
public import OAI.NumberTheory.BSD.C06.XP.Geometry
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Defs
public import OAI.NumberTheory.BSD.C06.LexCut.RCut
public import OAI.NumberTheory.BSD.C12.BLex.XPDefs

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage
namespace OAI.NumberTheory.BSD
open AG

variable {S₁ S₂ T : LexChart}
variable {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X}

namespace LexMod.XP₂

variable {C : Stage}

private lemma post_iso {H : LexMod T C}
    (Z : H.Cut) (W V : T.Obj) (e : W.vb ≃ᵥ V.vb) :
    (H.map W V e.hom).map (Z.obj W) = Z.obj V := by
  apply le_antisymm (Z.map_le ..)
  intro z hz
  refine Obj.Hom.mem_map.mpr ⟨_, Z.map_mem V W e.inv hz, ?_⟩
  rw [← map_comp_apply, e.hom_inv, H.map_id]
  rfl

variable [C.Tensor]
variable {F : LexMod S₁ C} {G : LexMod S₂ C} {H : LexMod T C}
variable {x : XP₂ p q F G H}
variable {X : F.Cut} {Y : G.Cut} {Z : H.Cut}

lemma IsCut.via (h : x.IsCut X Y Z)
    (U : S₁.Obj) (V : S₂.Obj) (W : T.Obj)
    (e : W.vb ≃ᵥ splitVB₂ p q U.vb V.vb) :
    (x.via U V W e).hom.map (Z.obj W) = X.obj U ⊗ₛ Y.obj V := by
  rw [via_hom, Obj.Hom.comp_map, post_iso]
  exact h U V

lemma CutOK.via (h : x.CutOK) (X : F.Cut) (Y : G.Cut)
    (U : S₁.Obj) (V : S₂.Obj) (W : T.Obj)
    (e : W.vb ≃ᵥ splitVB₂ p q U.vb V.vb) :
    (x.via U V W e).hom.map ((x.cut X Y).obj W) = X.obj U ⊗ₛ Y.obj V :=
  (h.isCut X Y).via ..

end LexMod.XP₂

namespace BLex.XP₂

variable {A : AC} [A.Tensor]
variable {F : BLex S₁ A} {G : BLex S₂ A} {H : BLex T A}

/-- The operation on generic cuts works, and preserves rationality. -/
structure RCutOK (x : XP₂ p q F G H) : Prop where
  gen : x.gen.CutOK
  rational {X : F.gen.Cut} {Y : G.gen.Cut} :
    F.Rational X → G.Rational Y → H.Rational (x.gen.cut X Y)

namespace RCutOK

variable {x : XP₂ p q F G H} (ok : x.RCutOK)

/-- External product of rational cuts. Strict on underlying generic cuts. -/
@[implicit_reducible] def cut (X : F.RCut) (Y : G.RCut) : H.RCut :=
  ⟨x.gen.cut X.toCut Y.toCut, ok.rational X.isRational Y.isRational⟩

abbrev cyl (X : F.RCut) := ok.cut X ⊤
abbrev cyl' (Y : G.RCut) := ok.cut ⊤ Y

lemma cut_toCut (X : F.RCut) (Y : G.RCut) :
    (ok.cut X Y).toCut = x.gen.cut X.toCut Y.toCut := rfl

lemma cyl_toCut (X : F.RCut) : (ok.cyl X).toCut = x.gen.cyl X.toCut := rfl

lemma cyl'_toCut (Y : G.RCut) : (ok.cyl' Y).toCut = x.gen.cyl' Y.toCut := rfl

lemma map_cut (X : F.RCut) (Y : G.RCut) (U : S₁.Obj) (V : S₂.Obj) :
    (x.gen.iso U V).hom.map ((ok.cut X Y).on _) = X.obj U ⊗ₛ Y.obj V :=
  ok.gen.isCut ..

lemma cut_mono {X X' : F.RCut} {Y Y' : G.RCut} (hx : X ≤ X') (hy : Y ≤ Y') :
    ok.cut X Y ≤ ok.cut X' Y' := ok.gen.cut_mono hx hy

lemma cut_top : ok.cut ⊤ ⊤ = ⊤ := RCut.toCut_injective ok.gen.cut_top

lemma cut_bot_left (Y : G.RCut) : ok.cut ⊥ Y = ⊥ :=
  RCut.toCut_injective (ok.gen.cut_bot_left _)

lemma cut_bot_right (X : F.RCut) : ok.cut X ⊥ = ⊥ :=
  RCut.toCut_injective (ok.gen.cut_bot_right _)

lemma cut_inf (X X' : F.RCut) (Y Y' : G.RCut) :
    ok.cut (X ⊓ X') (Y ⊓ Y') = ok.cut X Y ⊓ ok.cut X' Y' :=
  RCut.toCut_injective (ok.gen.cut_inf ..)

lemma cut_eq_inf (X : F.RCut) (Y : G.RCut) :
    ok.cut X Y = ok.cyl X ⊓ ok.cyl' Y :=
  RCut.toCut_injective (ok.gen.cut_eq_inf ..)

lemma cyl_mono : Monotone ok.cyl := fun _ _ h => ok.cut_mono h le_rfl
lemma cyl'_mono : Monotone ok.cyl' := fun _ _ h => ok.cut_mono le_rfl h

lemma cyl_top : ok.cyl ⊤ = ⊤ := ok.cut_top
lemma cyl'_top : ok.cyl' ⊤ = ⊤ := ok.cut_top

lemma cyl_bot : ok.cyl ⊥ = ⊥ := ok.cut_bot_left _
lemma cyl'_bot : ok.cyl' ⊥ = ⊥ := ok.cut_bot_right _

lemma cyl_inf (X X' : F.RCut) : ok.cyl (X ⊓ X') = ok.cyl X ⊓ ok.cyl X' :=
  RCut.toCut_injective (ok.gen.cyl_inf ..)

lemma cyl'_inf (Y Y' : G.RCut) : ok.cyl' (Y ⊓ Y') = ok.cyl' Y ⊓ ok.cyl' Y' :=
  RCut.toCut_injective (ok.gen.cyl'_inf ..)

end RCutOK
end BLex.XP₂

/-- Existence interface for external products of cuts. -/
class LexCutXP : Prop where
  cutOK_of_product
    {S₁ S₂ T : LexChart} {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X}
    {C : Stage} [C.Tensor] [C.TensorFlat]
    {F : LexMod S₁ C} {G : LexMod S₂ C} {H : LexMod T C}
    (x : LexMod.XP₂ p q F G H)
    {K : Type} [CommRing K] [Over K T.X] [Over K S₁.X] [Over K S₂.X]
    (h : LexMod.ProductOK₂ K p q) :
    x.CutOK
  rcutOK_of_product
    {S₁ S₂ T : LexChart} {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X}
    {A : AC} [A.Tensor]
    {F : BLex S₁ A} {G : BLex S₂ A} {H : BLex T A}
    (x : BLex.XP₂ p q F G H)
    {K : Type} [CommRing K] [Over K T.X] [Over K S₁.X] [Over K S₂.X]
    (h : LexMod.ProductOK₂ K p q) :
    x.RCutOK

namespace LexMod.XP₂
export LexCutXP (cutOK_of_product)
end LexMod.XP₂

namespace BLex.XP₂
export LexCutXP (rcutOK_of_product)
end BLex.XP₂

end OAI.NumberTheory.BSD
