module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGp
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Smooth
public import OAI.NumberTheory.Transcendence.Deep.Et.EtGen
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom

/-! More for the represented étale sheaf: generization, smooth surj, H⁰. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.AGp
open CategoryTheory _root_.AlgebraicGeometry OverPoint OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {S T X Y : Scheme.{0}} {A B : AGp S}

lemma smooth_strict_pt_surj (g : A ⟶ B)
    [Smooth g.alg.hom] [Surjective g.alg.hom]
    {R : Type} [CommRing R] [StrictHenselian R] (s : S.pt R) :
    Function.Surjective (g.pt s) := by
  intro b
  obtain ⟨a,h⟩ := Hensel.smooth_strict_pt_surj g.alg.hom b.val
  refine ⟨A.mkPt a ?_, pt.ext ((alg_val ..).symm.trans h)⟩
  rw [← g.alg.over, Scheme.pt.pt_comp, h, b.property]

lemma et_surjective (g : A ⟶ B)
    [Smooth g.alg.hom] [Surjective g.alg.hom]
    [IsLocallyNoetherian S] (s : X ⟶ S) (x : X.GeomPt) :
    Function.Surjective ((g.et s).app x) :=
  smooth_strict_pt_surj g _

lemma et_genPt (s : X ⟶ S) {x y : X.GeomPt} (g : (EtSite X).Gen x y) :
    (s.pt x.locPoint).map g.onO = s.pt y.locPoint :=
  Scheme.pt.ext (g.onLoc_locMap_assoc s)

variable (A) [IsLocallyNoetherian S] (s : X ⟶ S)

lemma et_gen {x y : X.GeomPt} (g : (EtSite X).Gen x y)
    (a : A.pt (s.pt x.locPoint)) :
    g.act (A.et s).sheets a = A.map _ (et_genPt s g) a := by
  obtain ⟨U,t,r,hr,rfl⟩ := (A.et s).sheets.exists_good (p := x) a
  rw [g.act_good hr]
  obtain ⟨b,h⟩ := hr
  rw [h,h]
  refine pt.ext (Scheme.pt.ext ?_)
  change (g.on t).span ≫ b.hom = g.onLoc ≫ t.span ≫ b.hom
  rw [← Category.assoc, g.onLoc_span]

/-- Sections as degree zero cohomology. -/
def etH0 : Sec A s ≃+ (A.et s).H 0 := (A.etSections s).trans (A.et s).hZero

attribute [local implicit_reducible] Sh.const

lemma etPull_H0 {s' : Y ⟶ S} (f : Y ⟶ X) (e : f ≫ s = s') (a : Sec A s) :
    (A.etPull f e).H 0 (A.etH0 s a) = A.etH0 s' (Sec.pull f e a) := by
  refine ((A.etPull f e).H_hZero (A.etSections s a)).trans
    (congrArg (A.et s').hZero (Sheets.Hom.ext (funext fun y => funext fun _ => ?_)))
  change A.map _ (etPullPt f e y) (Sec.atPt _ _ a) = Sec.atPt _ _ _
  rw [Sec.map_atPt, Sec.atPt_pull]
  exact pt.ext (congrArg a.hom.pt (y.locPoint_mapO f))

variable {A}

lemma et_H0 (f : A ⟶ B) (a : Sec A s) :
    (f.et s).H 0 (A.etH0 s a) = B.etH0 s (Sec.map f a) :=
  ((f.et s).H_hZero (A.etSections s a)).trans
    (congrArg (B.et s).hZero (Sheets.Hom.ext (funext fun x => funext fun _ =>
      (Sec.atPt_map f x.locPoint rfl a).symm)))

lemma etRel_H0 [IsLocallyNoetherian T] {t : X ⟶ T}
    {B : AGp T} {u : S ⟶ T} (f : HomRel A B u)
    (e : s ≫ u = t) (a : Sec A s) :
    (f.et e).H 0 (A.etH0 s a) = B.etH0 t (f.push e a) :=
  ((f.et e).H_hZero (A.etSections s a)).trans
    (congrArg (B.et t).hZero (Sheets.Hom.ext (funext fun x => funext fun _ =>
      (f.atPt_push e x.locPoint rfl a).symm)))

section

variable (A) {R R' : Type} [CommRing R] [CommRing R']

/-- Degree zero identification over affine. -/
def etH0Pt (s : S.pt R) : A.pt s ≃+ (A.et s.hom).H 0 :=
  Sec.ofPt.trans (A.etH0 s.hom)

lemma etPull_H0Pt {s : S.pt R} {s' : S.pt R'}
    (φ : R →+* R') (e : s.map φ = s') (a : A.pt s) :
    (A.etPull (Sp.map φ) (congrArg Scheme.pt.hom e)).H 0 (A.etH0Pt s a) =
      A.etH0Pt s' (A.map φ e a) :=
  A.etPull_H0 s.hom (Sp.map φ) (congrArg Scheme.pt.hom e) (Sec.ofPt a)

lemma et_H0Pt {s : S.pt R} (f : A ⟶ B) (a : A.pt s) :
    (f.et s.hom).H 0 (A.etH0Pt s a) = B.etH0Pt s (f.pt s a) :=
  (et_H0 s.hom f (Sec.ofPt a)).trans
    (congrArg (B.etH0 s.hom) (Sec.ext (congrArg Scheme.pt.hom (alg_val f a))))

end

end OAI.NumberTheory.Transcendence.AGp
