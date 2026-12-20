module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGp
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom

/-!
# Cochains from points

For points of an algebraic group (or a subgroup), the map to
degree-zero cocycles of étale cochains.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence
open Cx

namespace AbSh

variable {S : Site} {T : Site}
attribute [local implicit_reducible] Sh.const

def coaug (F : AbSh S) : Cx.single 0 F.Sections ⟶ₖ (F.single 0).Rsections :=
  (F.single 0).intoRsections.comp (F.singleSections (Sh.const S Unit) 0)

lemma coaug_H (F : AbSh S) (x : F.Sections) :
    F.coaug.H 0 ((Cx.single.HEquiv 0 _).symm x) = F.hZero x := by
  rw [coaug, Cx.Hom.comp_H]; rfl

variable {F : AbSh S} {G : AbSh T}

def Arrow.onGlobal (f : F.Arrow G) : F.Sections →+ G.Sections :=
  f.onSection (.unit _ (Sh.const T Unit))

lemma Arrow.coaug (f : F.Arrow G) :
    (f.single 0).rg.comp F.coaug = G.coaug.comp (Cx.single.map 0 f.onGlobal) := by
  rw [AbSh.coaug, ← Cx.Hom.comp_assoc, ← CxSh.Arrow.intoRsections, Cx.Hom.comp_assoc,
    AbSh.coaug, Cx.Hom.comp_assoc]
  exact congrArg _ (f.singleSections (.unit _ (Sh.const T Unit)) 0)

variable {X : Type*} [AddCommGroup X] {Y : Type*} [AddCommGroup Y]

def coaugFrom (e : X →+ F.Sections) :
    Cx.single 0 X ⟶ₖ (F.single 0).Rsections :=
  F.coaug.comp (Cx.single.map 0 e)

lemma coaugFrom_H (e : X →+ F.Sections) (x : X) :
    (coaugFrom e).H 0 ((Cx.single.HEquiv 0 _).symm x) = F.hZero (e x) := by
  rw [coaugFrom, Cx.Hom.comp_H, AddMonoidHom.comp_apply, ← F.coaug_H,
    Cx.single.HEquiv_symm_apply, Cx.single.HEquiv_symm_apply,
    Cx.Hom.H_cl _ (by exact rfl)]
  rfl

lemma coaugFrom_natural (f : F.Arrow G)
    {e : X →+ F.Sections} {e' : Y →+ G.Sections} {g : X →+ Y}
    (h : ∀ x, f.onGlobal (e x) = e' (g x)) :
    (f.single 0).rg.comp (coaugFrom e) =
      (coaugFrom e').comp (Cx.single.map 0 g) := by
  rw [coaugFrom, coaugFrom, ← Cx.Hom.comp_assoc, Arrow.coaug, Cx.Hom.comp_assoc,
    Cx.Hom.comp_assoc, ← Cx.single.map_comp, ← Cx.single.map_comp,
    show f.onGlobal.comp e = e'.comp g from AddMonoidHom.ext h]

end AbSh

namespace AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {S X Y : Scheme} [IsLocallyNoetherian S] {s : X ⟶ S} {s' : Y ⟶ S}
variable (A B : AGp S)

lemma onGlobal_etSections_pull (f : Y ⟶ X) (h : f ≫ s = s') (a : Sec A s) :
    (A.etPull f h).onGlobal (A.etSections s a) =
      A.etSections s' (Sec.pull f h a) := by
  refine Sheets.Hom.ext (funext fun y => funext fun _ => pt.ext ?_)
  change (a.hom.pt (y.push f).locPoint).map _ = Scheme.Hom.pt (f ≫ a.hom) y.locPoint
  rw [← Scheme.pt.pt_map, OverPoint.locPoint_mapO, Scheme.pt.pt_comp]

variable {A B} in
lemma onGlobal_etSections_map (f : A ⟶ B) (a : Sec A s) :
    (f.et s).arrow.onGlobal (A.etSections s a) =
      B.etSections s (Sec.map f a) :=
  Sheets.Hom.ext (funext fun x => funext fun _ =>
    (Sec.atPt_map f x.locPoint rfl a).symm)

variable {R R' : Type} [CommRing R] [CommRing R'] {q : S.pt R} {q' : S.pt R'}

def ptSections (q : S.pt R) : A.pt q ≃+ (A.et q.hom).Sections :=
  Sec.ofPt.trans (A.etSections _)

lemma onGlobal_ptSections_pull (φ : R →+* R') (h : q.map φ = q') (a : A.pt q) :
    (A.etPull (Sp.map φ) (congrArg Scheme.pt.hom h)).onGlobal (A.ptSections q a) =
      A.ptSections q' (A.map φ h a) :=
  A.onGlobal_etSections_pull _ (congrArg Scheme.pt.hom h) (Sec.ofPt a)

variable {A B} in
lemma onGlobal_ptSections_map (f : A ⟶ B) (a : A.pt q) :
    (f.et q.hom).arrow.onGlobal (A.ptSections q a) =
      B.ptSections q (f.pt q a) := by
  -- Via section naturality (and the evaluation description of the induced morphism).
  refine (onGlobal_etSections_map f (Sec.ofPt a)).trans (congrArg (B.etSections _) ?_)
  refine Sec.toPt.injective ?_
  exact evalOver_asOver f (Sec.overEquiv (Sec.ofPt a)).toMul

def ptInc (D : AddSubgroup (A.pt q)) :
    Cx.single 0 D ⟶ₖ ((A.et q.hom).single 0).Rsections :=
  AbSh.coaugFrom ((A.ptSections q).toAddMonoidHom.comp D.subtype)

lemma ptInc_pull (φ : R →+* R') (h : q.map φ = q')
    {D : AddSubgroup (A.pt q)} {D' : AddSubgroup (A.pt q')} {g : D →+ D'}
    (hg : ∀ x : D, A.map φ h x = (g x).val) :
    ((A.etPull (Sp.map φ) (congrArg Scheme.pt.hom h)).single 0).rg.comp (A.ptInc D) =
      (A.ptInc D').comp (Cx.single.map 0 g) :=
  AbSh.coaugFrom_natural _ fun x =>
    (A.onGlobal_ptSections_pull φ h x).trans (congrArg _ (hg x))

variable {A B} in
lemma ptInc_map (f : A ⟶ B)
    {D : AddSubgroup (A.pt q)} {D' : AddSubgroup (B.pt q)} {g : D →+ D'}
    (hg : ∀ x : D, f.pt q x = (g x).val) :
    ((f.et q.hom).arrow.single 0).rg.comp (A.ptInc D) =
      (B.ptInc D').comp (Cx.single.map 0 g) :=
  AbSh.coaugFrom_natural _ fun x =>
    (onGlobal_ptSections_map f x.val).trans (congrArg _ (hg x))

end AGp
end OAI.NumberTheory.Transcendence
