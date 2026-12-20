module
public import OAI.NumberTheory.BSD.C06.LexCut.XP.Core
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
import OAI.NumberTheory.BSD.C06.XP.Map
import OAI.NumberTheory.BSD.C06.XP.Density
import OAI.NumberTheory.BSD.C06.LexCut.Detect
import OAI.NumberTheory.BSD.C03.Grid.Basic

/-!
# External product of cuts

Proof of `OAI.NumberTheory.BSD.LexCutXP`. For binary geometries, external product
structure induces exterior structure also on cuts. For bundles,
this operation preserves rationality.

-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD.LexMod

variable {S₁ S₂ T : LexChart}
variable {p : AG.Hom T.X S₁.X} {q : AG.Hom T.X S₂.X}
variable {C : Stage} [C.Tensor] [C.TensorFlat]
variable {F : LexMod S₁ C} {G : LexMod S₂ C} {H : LexMod T C}

private lemma balanced_sub {K : Type} [CommRing K] [AG.Over K S₁.X] [AG.Over K S₂.X]
    (h : Balanced K F G) (X : F.Cut) (Y : G.Cut) :
    Balanced K X.sub Y.sub := by
  intro U V r
  rw [← Obj.Hom.cancel_left (Obj.Hom.tens_injective (X.incl_injective U) (Y.incl_injective V))]
  rw [Obj.Hom.tens_comp_tens, Obj.Hom.tens_comp_tens]
  rw [X.incl.naturality, Y.incl.naturality]
  have e := congrArg (fun f => f ∘ₒ (X.incl.app U ⊗ₕ Y.incl.app V)) (h U V r)
  rw [Obj.Hom.tens_comp_tens, Obj.Hom.tens_comp_tens] at e
  exact e

open AG

variable {K : Type} [CommRing K] [Over K T.X] [Over K S₁.X] [Over K S₂.X]

/-- Embed an external product of submodules as a cut. -/
private lemma embed [LexCogenAPI] (x : XP₂ p q F G H) (h : ProductOK₂ K p q)
    (X : F.Cut) (Y : G.Cut)
    {M : LexMod T C} (y : XP₂ p q X.sub Y.sub M)
    {i : M.Hom H} (hi : y.IsMap x X.incl Y.incl i) :
    ∃ Z, x.IsCut X Y Z := by
  have mono := (hi.injective_iff h.cogen).mpr fun U V =>
    Obj.Hom.tens_injective (X.incl_injective U) (Y.incl_injective V)
  refine ⟨i.range mono, ?_⟩
  intro U V
  change (x.iso U V).hom.map (i.on _).range = _
  rw [← Obj.Hom.range_comp, hi, Obj.Hom.range_comp, Obj.Iso.range_hom,
    Obj.Hom.map_top, Obj.Hom.range_tens, Cut.incl_app, Cut.incl_app,
    Obj.Cut.range_incl, Obj.Cut.range_incl]

private lemma rational {A : AC} [A.Tensor]
    {F : BLex S₁ A} {G : BLex S₂ A} {H : BLex T A}
    (x : BLex.XP₂ p q F G H) (h : ProductOK₂ K p q) (ok : x.gen.CutOK) :
    x.RCutOK := by
  refine ⟨ok, fun {X Y} hX hY => BLex.Rational.of_cogen (h.cogen.cogen S₁ S₂ T) ?_⟩
  rintro ⟨U, V⟩
  apply ((x.iso U V).hom.good_map_iff (x.iso U V).fiber.injective).mp
  change (F.obj U ⊗ᵦ G.obj V).Good
    ((x.gen.iso U V).hom.map ((x.gen.cut X Y).on _))
  rw [ok.isCut]
  exact (hX U).tens (hY V)

private lemma existsCut [LexCogenAPI] [XPAPI] (x : XP₂ p q F G H) (h : ProductOK₂ K p q) :
    x.CutOK := by
  refine ⟨fun X Y => x.isCut_of_exists ?_, fun e =>
    Cut.le_of_cogen (h.cogen.cogen S₁ S₂ T) (fun i => e i.1 i.2)⟩
  have bal := balanced_sub (x.balanced h.left h.right) X Y
  let y := (h.canXP_balanced bal (fun _ => Obj.flat _) (fun _ => Obj.flat _)).xp
  exact embed x h X Y y (y.isMap_map x h.dense X.incl Y.incl)

public theorem fillLexCutXP [LexCogenAPI] [XPAPI] : LexCutXP where
  cutOK_of_product x _ _ _ _ _ h := existsCut x h
  rcutOK_of_product x _ _ _ _ _ h := rational x h (existsCut x.gen h)

end OAI.NumberTheory.BSD.LexMod
