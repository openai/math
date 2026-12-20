module
public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.C06.LexCut.Good
public import OAI.NumberTheory.BSD.C12.BLex.Split
public import OAI.NumberTheory.BSD.C06.XP.Stage
import OAI.NumberTheory.BSD.C12.BLex.XPMap
import OAI.NumberTheory.BSD.C12.BLex.XPProperties
import OAI.NumberTheory.BSD.C06.XP.BoxOK
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.C03.Strict
import OAI.NumberTheory.BSD.C06.Lex.SquareChain
import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.C06.XP.GridDefs

noncomputable section
namespace OAI.NumberTheory.BSD.C13.Realize
open RankCircuits.EC (Geo)
open ShaFiniteness Stage AG Function
open scoped ComplexOrder

variable {E : Geo} {J : Scope}

/-! ## Detecting bundle surjectivity -/

private theorem epi_of_split [MarkAPI] [EncodeAPI] [stage.GradeAPI]
    {C : Stage} {F H : LexMod (widthChart E J) C} {J₁ J₂ : Scope}
    (p : FParts₂ J₁ J₂ J) (f : F.Hom H) (h : H.Exact)
    (hf : ∀ U V, GoodWidthIn J₁ U → GoodWidthIn J₂ V → Surjective (f.eval (U+V)))
    {W} (hw : GoodWidthIn J W) : Surjective (f.eval W) := by
  -- Start at a negative split width.
  obtain ⟨_, ⟨u, hu, v, hv, rfl⟩, hle⟩ :=
    (p.addGrid (IsGrid.all _) (IsGrid.all _)).cofinal hw.neg
  have le : -u + -v ≤ W := by rw [← neg_add, neg_le]; exact hle
  change GoodWidthIn _ _ at hu hv
  -- Surjectivity propagates by PSD steps, since H has surjective pencil rows.
  refine SquareStep.chain (fun x y => Surjective (f.eval x) → Surjective (f.eval y))
    (p.addGoodWidthIn hu.neg hv.neg) hw le (fun _ _ _ d e => e ∘ d) ?_
    (hf _ _ hu.neg hv.neg)
  intro x d _ hd he z
  obtain ⟨s, hs, t, ht, pen⟩ := hd.pencil E
  have epi := (H.short_pencil (W := x-d) (h _) hd.good hd.good hs ht pen).2.2
  rw [sub_add_cancel] at epi
  obtain ⟨w, rfl⟩ := epi z
  obtain ⟨a, ha⟩ := he w.1
  obtain ⟨b, hb⟩ := he w.2
  refine ⟨F.act x (x+d) (-t) a + F.act x (x+d) s b, ?_⟩
  rw [map_add, Obj.Hom.desc_apply, ← ha, ← hb]
  simp only [← Obj.Hom.comp_apply, f.naturality_act]

open Obj AC HeckeWeil.AR

variable {A : AC}

/-- Quotient measurements. -/
public structure Reads (B : A.Bundle) (X : B.Cut) (D : A.Bundle) : Prop where
  rank : B.rank - len X = D.rank
  mass : B.mass - B.price X = D.mass

private theorem reads_ker {B D : A.Bundle} (f : B ⟶ᵦ D) (hf : Surjective f.obj) :
    Reads B f.fiber.ker D where
  rank := by
    have epi := (f.surjective_iff.mp hf).2
    have e := f.fiber.len_map ⊤
    rw [Hom.map_top, Hom.range_eq_top.mpr epi] at e
    simpa [gap, Bundle.rank] using e.symm
  mass := by
    obtain ⟨st,epi⟩ := f.surjective_iff.mp hf
    rw [st.mass_eq, Hom.range_eq_top.mpr epi, add_sub_cancel_left, Bundle.price_top]

variable [A.Tensor]

private theorem surj {B B' C D D' : A.Bundle} {f : B ⟶ᵦ B'} {g : D ⟶ᵦ D'}
    {s : D ≅ᵦ B ⊗ᵦ C} {t : D' ≅ᵦ B' ⊗ᵦ C}
    (e : t.hom ∘ᵦ g = (f ⊗ₕᵦ C.id) ∘ᵦ s.hom) (hf : Surjective f.obj) :
    Surjective g.obj := by
  have epi : Surjective (t.hom ∘ᵦ g).obj := by
    rw [e]
    exact (Hom.tens_id_surjective hf _).comp s.obj.surjective
  intro y
  obtain ⟨x, hx⟩ := epi (t.obj y)
  exact ⟨x, t.obj.injective hx⟩

private theorem cut {B B' C D D' : A.Bundle} {f : B ⟶ᵦ B'} {g : D ⟶ᵦ D'}
    {s : D ≅ᵦ B ⊗ᵦ C} {t : D' ≅ᵦ B' ⊗ᵦ C}
    (e : t.hom ∘ᵦ g = (f ⊗ₕᵦ C.id) ∘ᵦ s.hom)
    {X : D.Cut} (hX : s.fiber.hom.map X = f.fiber.ker ⊗ₛ ⊤) :
    X = g.fiber.ker := by
  have he : t.fiber.hom ∘ₒ g.fiber = (f.fiber ⊗ₕ C.fiber.id) ∘ₒ s.fiber.hom :=
    congrArg Bundle.Hom.fiber e
  rw [← Hom.comap_map_of_injective s.fiber.injective X, hX,
    ← Hom.ker_tens_id_of_flat _ C.fiber.flat, ← Hom.ker_comp, ← he, Hom.ker_comp,
    Hom.ker_eq_bot.mpr t.fiber.injective]
  rfl

/-- Given an epimorphism on the left factor, transport quotient measurements
through a box of exact factors. Kernel agreement need only be checked at zero.

Indeed on the projection tensored with identity:
* At split widths, surjectivity on bundles survives tensor.
  Thus at all widths by moving up from negative split widths.
* Kernel agrees generically with prescribed cut by split at zero, then exact
  detection.
-/
public theorem transport [MarkAPI] [EncodeAPI] [stage.GradeAPI] [stage.SetupAPI]
    [LexMod.XPAPI] [LexMod.XPStageAPI] [LexCogenAPI]
    {K L : Scope} (p : FParts₂ J K L)
    {F G : BLex (widthChart E J) A} {R : BLex (widthChart E K) A}
    {H Q : BLex (widthChart E L) A}
    (x : BLex.IsBox₂ F R H) (y : BLex.IsBox₂ G R Q)
    (hF : F.Exact) (hG : G.Exact) (hR : R.Exact)
    (f : F.Hom G) (hf : ∀ U, GoodWidthIn J U → Surjective (f.eval U).obj)
    (X : H.gen.Cut)
    (hX : (x.splitTo p 0 0 0 .zero .zero (add_zero _).symm).fiber.hom.map (X.eval 0) =
      (f.eval 0).fiber.ker ⊗ₛ ⊤)
    {W} (hW : GoodWidthIn L W) : Reads (H.eval W) (X.eval W) (Q.eval W) := by
  have h := x.exact (p.boxOK _) hF hR
  have k := y.exact (p.boxOK _) hG hR
  let g := x.map y f R.id
  have hg : x.IsMap y f R.id g := x.isMap_map y (p.boxDense _) _ _
  have e : X = g.gen.ker := by
    apply (h.gen.eq_iff_eval 0).mpr
    exact cut (hg.splitTo p 0 0 0 .zero .zero (add_zero _).symm) hX
  have epi : Surjective (g.eval W).obj :=
    epi_of_split p g.over k
      (fun U V hU hV => surj (hg.split p U V hU hV) (hf U hU)) hW
  rw [e]
  exact reads_ker (g.eval W) epi

end OAI.NumberTheory.BSD.C13.Realize
