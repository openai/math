module

public import OAI.NumberTheory.BSD.C13.Realize.Transport
import OAI.NumberTheory.BSD.C12.BLex.BoxChange
import OAI.NumberTheory.BSD.C06.LexCut.Change

noncomputable section
namespace OAI.NumberTheory.BSD.C13.Realize
open RankCircuits.EC (Geo)
open ShaFiniteness Stage AG Function

variable {E : Geo} {A : AC}
  {J J' K L L' : Scope} {D : Width}

/-- Identify a module F with V at widths D+U in the frozen scope.
On valid widths this is a bundle isomorphism, natural for marks. -/
public structure Offset (V : BLex (widthChart E J) A) (F : BLex (widthChart E J') A)
    (D : Width) where
  iso {U W} (hu : GoodWidthIn J' U) (hw : W = D + U) :
    V.eval W ≅ᵦ F.eval U
  nat {U U' W W'} (hu : GoodWidthIn J' U) (hu' : GoodWidthIn J' U')
      (hw : W = D + U) (hw' : W' = D + U') {s} (hs : s ∈ marks E (U'-U)) :
    (iso hu' hw').hom ∘ᵦ V.act W W' s = F.act U U' s ∘ᵦ (iso hu hw).hom

private def freezeMap (sub : J' ⊆ J) (hD : GoodWidthIn J D) :=
  (WidthAffine.incl sub).plus hD

private theorem wt (sub : J' ⊆ J) (hD : GoodWidthIn J D)
    {U} (hu : GoodWidthIn J' U) : (freezeMap sub hD).wt U = D + U := by
  change pullW (projW J') U + D = _
  rw [hu.2.pullW_proj, add_comm]

variable {V : BLex (widthChart E J) A} {F : BLex (widthChart E J') A}

private theorem offsetIso [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI] [LexCogenAPI]
    (sub : J' ⊆ J) (hD : GoodWidthIn J D) (o : Offset V F D) :
    ∃ e : (V.change (freezeMap sub hD)).Iso F,
      e.eval 0 = o.iso .zero (wt sub hD .zero) := by
  let c := freezeMap sub hD
  let r U (hu : GoodWidthIn J' U) : (V.change c).eval U ≅ᵦ F.eval U :=
    o.iso hu (wt sub hD hu)
  have hr (U) (hu : GoodWidthIn J' U) (U') (hu' : GoodWidthIn J' U')
      (s) (hs : s ∈ marks E (U'-U)) :
      (r U' hu').hom ∘ᵦ (V.change c).act U U' s =
        F.act U U' s ∘ᵦ (r U hu).hom := by
    rw [V.change_act_of_proj c rfl]
    exact o.nat _ _ _ _ hs
  exact ⟨BLex.Iso.ofValid r hr, BLex.Iso.ofValid_eval r hr .zero⟩

open Obj AC

/-- Freeze at D, then transport a quotient `f` over the left factor.
The antecedent on the cut `X` is checked only at D and uses the
connection over zero. Conclusion at all unrestricted increments `U`. -/
public theorem freeze [A.Tensor]
    [MarkAPI] [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI]
    [LexMod.XPAPI] [LexMod.XPStageAPI] [LexCogenAPI]
    (p : FParts₂ J K L) (p' : FParts₂ J' K L') (j : J' ⊆ J) (l : L' ⊆ L)
    {G : BLex (widthChart E J') A} {R : BLex (widthChart E K) A}
    {H : BLex (widthChart E L) A} {Q : BLex (widthChart E L') A}
    (x : BLex.IsBox₂ V R H) (y : BLex.IsBox₂ G R Q)
    (hD : GoodWidthIn J D) (o : Offset V F D)
    (hF : F.Exact) (hG : G.Exact) (hR : R.Exact)
    (f : F.Hom G) (hf : ∀ T, GoodWidthIn J' T → Surjective (f.eval T).obj)
    (X : H.gen.Cut)
    (hX : (x.splitTo p D 0 D hD .zero (add_zero _).symm).fiber.hom.map (X.eval D) =
      ((o.iso .zero (add_zero _).symm).fiber.hom.comap (f.eval 0).fiber.ker) ⊗ₛ ⊤)
    {U} (hu : GoodWidthIn L' U) :
    Reads (H.eval (D+U)) (X.eval (D+U)) (Q.eval U) := by
  let c := freezeMap j hD
  have hd := hD.mono p.left
  let d := freezeMap l hd
  have a : c.IsAdd (.id K) d :=
    ⟨p', p, p'.add_proj.symm, (add_zero _).symm⟩
  obtain ⟨e, he⟩ := offsetIso j hD o
  have sur (T) (ht : GoodWidthIn J' T) :
      Surjective ((f.comp e.hom).eval T).obj :=
    (hf T ht).comp (e.eval T).obj.surjective
  rw [← wt l hd hu]
  refine transport p' (x.changeLeft a) y (e.exact_iff.mpr hF) hG hR
    (f.comp e.hom) sur (X.change d) ?_ hu
  -- Version with explicit equalities on widths, to avoid dependent casts.
  have ker {S W} (hs : GoodWidthIn J S) (h : S = D + 0) (hw : W = S + 0) :
      (x.splitTo p S 0 W hs .zero hw).fiber.hom.map (X.eval W) =
        ((o.iso .zero h).fiber.hom.comap (f.eval 0).fiber.ker) ⊗ₛ ⊤ := by
    have es := h.trans (add_zero _)
    have ew := hw.trans ((add_zero _).trans es)
    cases es; cases ew
    exact hX
  rw [x.changeLeft_splitTo a, BLex.Hom.comp_eval, BLex.Iso.hom_eval, he,
    Bundle.Hom.comp_fiber, Obj.Hom.ker_comp]
  exact ker _ (wt j hD .zero) _

end OAI.NumberTheory.BSD.C13.Realize
