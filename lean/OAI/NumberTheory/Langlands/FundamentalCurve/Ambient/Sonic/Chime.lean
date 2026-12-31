module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display.Global
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Sonic.RingOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lens
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.LensBuild

/-!
Tests realized along a topos equivalence; pairing functions with points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

namespace Sonic

open Function Opposite Limits

variable {k l : Type} [Field k] [Field l]
variable {D : Display k} {E : Display l}
variable {C : Type 2} [Category.{1} C]

variable {p : C ⥤ D.Sh}
variable {X Y : D.Test} {A B : C}

/-- Realization along p. -/
structure Chime (p : C ⥤ D.Sh) extends Lens D C where
  iso : toLens.observe ≅ p

theorem hasChime (p : C ⥤ D.Sh) [p.IsEquivalence] : Nonempty (Chime p) := by
  obtain ⟨L,⟨i⟩⟩ := exists_lens p.asEquivalence
  exact ⟨⟨L,i⟩⟩

namespace Chime
lemma sec_bij {A B : D.Sh} (f : A ⟶ B) [IsIso f] (X : D.Test) :
    Bijective (asec f.hom X) := ConcreteCategory.bijective_of_isIso (f.hom.app (op X))

variable (c : Chime p)

def point (f : c.obj X ⟶ A) : SAt (p.obj A).obj X :=
  asec (c.iso.hom.app A).hom _ f

lemma point_bij : Bijective (c.point (X := X) (A := A)) := by
  exact sec_bij (c.iso.hom.app A) X

lemma point_pre (s : X ⟶ Y) (f : c.obj Y ⟶ A) :
    c.point (c.map s ≫ f) = rsec _ s (c.point f) :=
  (rsec_asec _ _ _).symm

lemma point_post (f : c.obj X ⟶ A) (g : A ⟶ B) :
    c.point (f ≫ g) = asec (p.map g).hom _ (c.point f) :=
  congrArg (fun h : c.observe.obj A ⟶ p.obj B => asec h.hom X f) (c.iso.hom.naturality g)

lemma emit_bij (P : D.Sh) :
    Bijective (fun f : p.obj (c.obj X) ⟶ P => asec f.hom X (c.point (𝟙 _))) := by
  have := Functor.isEquivalence_of_iso c.iso
  let A := p.objPreimage P
  let i : p.obj A ≅ P := p.objObjPreimageIso P
  apply (Bijective.of_comp_iff _ ((i.homToEquiv).bijective.comp
    (show Bijective (p.map (X := c.obj X) (Y := A)) from
      ⟨p.map_injective,p.map_surjective⟩))).mp
  change Bijective (fun f => asec i.hom.hom X (asec (p.map f).hom _ (c.point _)))
  simp_rw [← c.point_post,Category.id_comp]
  exact (sec_bij i.hom X).comp c.point_bij

lemma val_bij [IsSite D] (X : D.Test) :
    Bijective (val (c.point (𝟙 (c.obj X)))) := by
  have g := c.emit_bij (X := X) (tone D)
  exact Equiv.ulift.bijective.comp (g.comp hum_bij)

variable [IsSite D] {T : DisplayMap D D} [IsSiteMap T] {F : C ⥤ C}
variable (r : Run p T F)

def ping (a : c.obj X ⟶ F.obj A) : SAt (p.obj A).obj (T.obj X) :=
  asec ((Iso.hom r).app A).hom X (c.point a)

def mate (a : c.obj X ⟶ F.obj A) : c.obj (T.obj X) ⟶ A :=
  (c.point_bij.2 (c.ping r a)).choose

lemma point_mate (a : c.obj X ⟶ F.obj A) :
    c.point (c.mate r a) = c.ping r a :=
  (c.point_bij.2 _).choose_spec

set_option backward.isDefEq.respectTransparency.types false in
lemma mate_bij : Bijective (c.mate r (X := X) (A := A)) := by
  rw [← Bijective.of_comp_iff' c.point_bij]
  simp only [Function.comp_def,c.point_mate]
  exact (sec_bij ((Iso.hom r).app A) X).comp c.point_bij

lemma mate_nat (a : c.obj X ⟶ F.obj A) (f : A ⟶ B) :
    c.mate r (a ≫ F.map f) = c.mate r a ≫ f := by
  apply c.point_bij.1
  rw [c.point_mate,c.point_post,c.point_mate,ping,ping,c.point_post]
  exact congrArg (fun h : p.obj (F.obj A) ⟶ T.restrictSh.obj (p.obj B) =>
    asec h.hom X (c.point a)) ((Iso.hom r).naturality f)

lemma val_start (a : c.obj X ⟶ F.obj A) (x : notes (p.obj A)) :
    val (c.point (c.mate r a)) x = val (c.point a) (r.start x) := by
  rw [c.point_mate]
  rfl

end Chime

lemma Chime.global (c : Chime p) (g : D.Global) (h : IsTerminal A) :
    Bijective (algebraMap k (notes (p.obj A))) := by
  rw [bijective_iff_existsUnique]
  intro a
  obtain ⟨t,ht,u⟩ := g (fun X => val (c.point (h.from _)) a) (by
    intro X Y f
    rw [← val_res,← c.point_pre,h.hom_ext (c.map f ≫ h.from _) (h.from _)])
  refine ⟨t,val_ext (fun {X} x => ?_),fun z e => u z ?_⟩
  · obtain ⟨f,rfl⟩ := c.point_bij.2 x
    rw [h.hom_ext f (h.from _),ht X,AlgHom.commutes]
  · intro X
    rw [← e,AlgHom.commutes]

lemma chime_scalars [HasTerminal C] {q : C ⥤ E.Sh}
    (c : Chime p) (d : Chime q) (w : Across p q)
    (g : D.Global) (g' : E.Global) :
    ∃ e : k ≃+* l, ∀ A x, w.ring A (algebraMap k _ x) = algebraMap l _ (e x) := by
  let s := RingEquiv.ofBijective _ (c.global g terminalIsTerminal)
  let t := RingEquiv.ofBijective _ (d.global g' terminalIsTerminal)
  let e := (s.trans (w.ring (⊤_ C))).trans t.symm
  refine ⟨e,fun A x => ?_⟩
  have he : w.ring (⊤_ C) (algebraMap k _ x) = algebraMap l _ (e x) :=
    (t.apply_symm_apply _).symm
  have := w.natural (terminal.from A) (algebraMap k _ x)
  rw [AlgHom.commutes,he,AlgHom.commutes] at this
  exact this
