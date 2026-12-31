module

public import OAI.NumberTheory.Langlands.AG.WPChart
public import OAI.NumberTheory.Langlands.AG.WP.Pullback
import OAI.NumberTheory.Langlands.AG.QC.Spec
import OAI.NumberTheory.Langlands.AG.ImageCover
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.QC.QCLocus

/-! Closed immersion over affine base -/

public section

open OAI.NumberTheory.Langlands

noncomputable section
open _root_.CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.WP
open QC Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}
  {I : Type} [Finite I] (w : Weights I) {E : I → QC X}

private lemma surj_of_lift {f : X ⟶ Y}
    (h : ∀ (A : CommAlgCat.{0} k) [IsLocalRing A] (p : Y A),
      ∃ (B : CommAlgCat.{0} k) (φ : A ⟶ B), Function.Injective φ ∧ ∃ z, f.app z = Y.map φ p) :
    Function.Surjective (ptMap f) := by
  intro p
  induction p using Pt.inductionField with | point K x =>
    obtain ⟨B,φ,hφ,z,ez⟩ := h _ x
    have : Nontrivial B := hφ.nontrivial
    obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum B))
    exact ⟨point z q, by rw [ptMap_point,ez,point_map,Subsingleton.elim (primeMap φ q) ⊥]⟩

lemma surj_cover (d : Pivot E) : Function.Surjective (ptMap (d.cover w)) :=
  surj_of_lift fun _ _ => d.cover_of_local w

lemma mem_row_image (s : (forms w E).Sec) (q : (Row.openOf s).space.Pt) :
    ptMap (Row.openOf s).ι q ∈ Set.range (ptMap (embed w E)) ↔
      q ∈ Set.range (ptMap (normalized s).map) := by
  constructor
  · rintro ⟨p,h⟩
    induction p using inductionVec with | pt K x z hz =>
      have hu : IsUnit (z.eval w (s.eval x)) := by
        have hh : ptMap (embed w E) (point (z.pt hz) ⊥) ∈ (Row.sectionOf s).nonvanishing := by
          rw [h]
          exact (range_ptMap_onSet _).le ⟨q,rfl⟩
        let g : (ProjB.O1 _).Frame ((embed w E).app (z.pt hz)) := ⟨(z.frame hz).coeffL⟩
        rw [ptMap_point,Sec.point_mem_nonvanishing_frame _ g] at hh
        exact isUnit_iff_ne_zero.mpr hh
      obtain ⟨B,φ,hi,c,hc⟩ := extend_root hu.unit⁻¹.val _ w.posD
      have : Nontrivial B := hi.nontrivial
      have hv : IsUnit c :=
        (isUnit_pow_iff w.posD.ne').mp (hc.symm ▸ (Units.isUnit _).map φ.hom)
      let v := (z.map φ rfl).scale w c
      have e : v.eval w (s.eval _) = 1 := by
        rw [Vec.eval_scale,hc,← s.naturality (x := x) φ rfl,Vec.eval_map,← map_mul]
        rw [show _ * z.eval w (s.eval x) = 1 from hu.unit.inv_mul,map_one]
      obtain ⟨r⟩ := (inferInstance : Nonempty (PrimeSpectrum B))
      let y : (normalized s).Y B := ⟨⟨_,v⟩,e⟩
      refine ⟨point y r,(Row.openImm _).injective ?_⟩
      have hv' : v.Regular w := (normalized s).regular y
      have ep : v.pt hv' = (space w E).map φ (z.pt hz) := by
        rw [Vec.map_pt _ (y := X.map φ x) rfl]
        exact Vec.pt_scale _ hv
      rw [← h]
      change ptMap (embed w E) (point (v.pt hv') r) = _
      rw [ep,point_map,Subsingleton.elim (primeMap φ r) ⊥]
  · rintro ⟨p,rfl⟩
    cases p with | point A y r =>
      exact ⟨point (y.val.2.pt ((normalized s).regular y)) r,rfl⟩

lemma zariski [Zariski (Ambient w E)] : Zariski (space w E) := by
  refine Zariski.of_mono (embed w E) fun {A} y h => ?_
  have hl : (locus w E).LocalMem y :=
    h.mono (by rintro _ _ ⟨x,hx⟩; rw [← hx]; exact x.property)
  have hm : (locus w E).mem y := by
    intro B _ φ
    have := (hl.map φ).mem_of_localRing B (𝟙 _)
    rwa [Space.map_id] at this
  exact ⟨⟨_,hm⟩,rfl⟩

variable {R : CommAlgCat.{0} k} {E : I → QC (Spec R)}

private lemma detect {x : Spec R A} {M : QC (Spec R)} (f : M.obj x →ₗ[A] A)
    (a) (h : f a ≠ 0) : ∃ s : M.Sec, f (s.eval x) ≠ 0 := by
  contrapose! h
  induction a using (M.specMap_isBC x).inductionOn with
  | mem t => exact h (specSec t)
  | add _ _ ih ig => rw [map_add,ih,ig,add_zero]
  | smul _ _ ih => rw [map_smul,ih,smul_zero]

lemma Row.cover {M : QC (Spec R)} (p : (ProjB M).Pt) :
    ∃ s, p ∈ Set.range (ptMap (Row.openOf s).ι) := by
  induction p using Pt.inductionField with | point K y =>
    obtain ⟨g⟩ := Line.Frame.nonempty (ProjB.O1 M) y
    obtain ⟨a,ha⟩ := Grass.surjective_q_app y g.vec
    obtain ⟨s,hs⟩ := detect (g.coeffL.toLinearMap.comp ((Grass.q M 1).appL y)) a
      (by
        change g.coeff ((Grass.q M 1).app y a) ≠ 0
        rw [ha,g.coeff_vec]
        exact one_ne_zero)
    exact ⟨s,(range_ptMap_onSet (Row.sectionOf s).nonvanishing).ge
      ((Sec.point_mem_nonvanishing_frame _ g _).mpr hs)⟩

lemma chart_cover (p : (space w E).Pt) :
    ∃ d : Pivot E, p ∈ Set.range (ptMap (d.chart w).ι) := by
  induction p using inductionVec with | pt K x z hz =>
    have ex : ∃ d : Pivot E, IsUnit (d.coord z) := by
      rcases Vec.regular_iff.mp hz with h | ⟨i,a,h⟩
      · exact ⟨.u,h⟩
      · obtain ⟨s,hs⟩ := detect (z.v i) a h.ne_zero
        exact ⟨.v i s,isUnit_iff_ne_zero.mpr hs⟩
    obtain ⟨d,h⟩ := ex
    exact ⟨d, point (X := (d.chart w).space) ⟨_,(d.chart_mem w z hz).mpr h⟩ ⊥,rfl⟩

variable [Grass.API] [AmpleAPI] (h : ∀ i, (E i).IsBundle)
include h

lemma closed_range : IsClosed (Set.range (ptMap (embed w E))) := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun p hp => ?_)
  obtain ⟨s,q,rfl⟩ := Row.cover p
  have ho := ((normalized s).finite h).proper.universallyClosed.isClosed_range.isOpen_compl
  refine ⟨_, ?_,(Row.openImm s).isOpenMap _ ho, q, fun a => hp ((mem_row_image _ _ q).mpr a),rfl⟩
  rintro _ ⟨r,hr,rfl⟩ hp
  exact hr ((mem_row_image _ _ r).mp hp)

lemma closed_spec : ClosedImm (embed w E) := by
  have : IsScheme (Ambient w E) := Grass.scheme _ _
  have := zariski (E := E) w
  refine TargetLocal.of_image_closed ClosedImm (fun a => a)
    (relZariski _) (closed_range w h) fun p => ?_
  obtain ⟨d,q,rfl⟩ := chart_cover w p
  exact ⟨_,_,Row.openImm _,⟨_,((d.pb w).pt_comm q).symm⟩,
    BaseStable.factor ClosedImm (d.pb w) (d.laws w h).closed
      (pb.isPullback _ _) (𝟙 _) (Category.id_comp _)⟩

lemma flat_spec : Flat (π w E) := by
  refine Locally.of_local ((closed_spec w h).representable.comp (Grass.representable_π _ _))
    fun p => ?_
  obtain ⟨d,hd⟩ := chart_cover w p
  exact ⟨_, _,(Row.openImm _).base (d.pb w).flip, hd,(d.laws w h).flat⟩

lemma lfp_spec : LocallyFinitePresentation (π w E) := by
  refine Locally.of_local ((closed_spec w h).representable.comp (Grass.representable_π _ _))
    fun p => ?_
  obtain ⟨d,hd⟩ := chart_cover w p
  exact ⟨_, _,(Row.openImm _).base (d.pb w).flip, hd,
    (d.laws w h).lfp.comp (Row.smooth _ (bundle_forms w h)).locallyFinitePresentation⟩

end OAI.NumberTheory.Langlands.AG.WP

end

/-! Base change and global geometry -/

@[expose] public section
noncomputable section
open _root_.CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.WP
open QC Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}
  {I : Type} (w : Weights I) (E : I → QC X) (f : Y ⟶ X)

def coneBase : cone (pulled f E) ⟶ cone E where
  app z := ⟨_,vecBase f E z.1 z.2⟩
  naturality φ z := by
    symm
    refine (cone_map_eq_iff ..).mpr ⟨(f.naturality φ z.1).symm,?_⟩
    exact (Vec.map_eq_iff ..).mpr ⟨rfl, fun i a => Vec.map_v φ rfl z.2 i a⟩

lemma cone_pb : IsPullback (coneBase E f) (coneProj _) (coneProj _) f := by
  refine isPullback_of_app rfl ?_ ?_
  · rintro _ ⟨x,z⟩ ⟨x',z'⟩ h hx
    change x = x' at hx
    subst x'
    exact congrArg (Sigma.mk x) ((vecBase f E x).injective (eq_of_heq (Sigma.mk.inj h).2))
  · rintro _ ⟨x,z⟩ y e
    change x = f.app y at e
    subst x
    exact ⟨⟨y,(vecBase f E y).symm z⟩,rfl,rfl⟩

private lemma sub_pb {X' Y' : Space k} {a : X ⟶ Y} {b : X ⟶ X'} {c : Y ⟶ Y'} {d : X' ⟶ Y'}
    (sq : IsPullback a b c d) {S : Subsp X} {T : Subsp Y}
    (h : ∀ {A} (x : X A), S.mem x ↔ T.mem (a.app x)) :
    IsPullback (S.restrict T a (fun hx => (h _).mp hx)) (S.ι ≫ b) (T.ι ≫ c) d := by
  refine isPullback_of_app (show (S.ι ≫ a) ≫ c = _ from by rw [Category.assoc, sq.w, Category.assoc])
    (fun _ _ _ h₁ h₂ => Subtype.ext (sq.app_ext (congrArg Subtype.val h₁) h₂)) ?_
  intro _ y x' e
  obtain ⟨x,h₁,h₂⟩ := sq.exists_app y.val x' e
  exact ⟨⟨x,(h x).mpr (h₁.symm ▸ y.property)⟩,Subtype.ext h₁,h₂⟩

variable {E}

namespace Pivot

def pull : Pivot E → Pivot (pulled f E)
  | .u => .u
  | .v i s => .v i (s.pull f)

variable (d : Pivot E)

lemma coord_pull {y : Y A} (z : Vec (pulled f E) y) :
    (d.pull f).coord z = d.coord (vecBase f E y z) := by cases d <;> rfl

lemma slice_mem_pull (z : cone (pulled f E) A) :
    (d.pull f).slice.mem z ↔ d.slice.mem ((coneBase E f).app z) :=
  by
    change (d.pull f).coord z.2 = 1 ↔ _
    rw [coord_pull]
    rfl

def sliceBase := (d.pull f).slice.restrict d.slice (coneBase E f)
  (fun h => (d.slice_mem_pull f _).mp h)

lemma slice_pb : IsPullback (d.sliceBase f) ((d.pull f).slice.ι ≫ coneProj _)
    (d.slice.ι ≫ coneProj _) f := sub_pb (cone_pb E f) (d.slice_mem_pull f)

variable [Finite I]

lemma sec_eval_pull (z : space w (pulled f E) A) :
    ((d.pull f).sec w).eval z = (d.sec w).eval ((pullback w f E).app z) := by
  cases d <;> rfl

lemma chart_mem_pull (z : space w (pulled f E) A) :
    ((d.pull f).chart w).mem z ↔ (d.chart w).mem ((pullback w f E).app z) := by
  rw [chart,chart,Sec.away_mem_iff _ (line w _).isLine.isBundle,
    Sec.away_mem_iff _ (line w E).isLine.isBundle, sec_eval_pull]
  rfl

def chartBase := ((d.pull f).chart w).restrict (d.chart w) (pullback w f E)
  (fun h => (d.chart_mem_pull w f _).mp h)

lemma chart_pb : IsPullback (d.chartBase w f) (((d.pull f).chart w).ι ≫ π w _)
    ((d.chart w).ι ≫ π w _) f := sub_pb (WP.isPullback ..) (d.chart_mem_pull w f)

lemma cover_pb : IsPullback (d.sliceBase f) ((d.pull f).cover w) (d.cover w) (d.chartBase w f) :=
  by refine IsPullback.of_bot ?_ rfl (d.chart_pb w f); exact d.slice_pb f

end Pivot

variable [Finite I]

lemma embed_pb : IsPullback (pullback w f E) (embed w _) (embed w _) (ambBase w f E) :=
  IsPullback.of_bot (WP.isPullback ..) rfl (Grass.isPullback f (forms w E) 1)

lemma openImm_punctured : OpenImm (punctured w E).ι := by
  let g : (QC.pull (coneProj E)).obj (forms w E) ⟶ unit (cone E) :=
    QC.Hom.mk' (fun z => z.2.eval w) (by
      rintro _ _ z _ φ rfl a
      exact z.2.eval_map w φ rfl a)
  have h := (unit_isLine (cone E)).isBundle.isFinite
  have e : punctured w E = (cone E).onSet (surjLocus g) := by
    ext A z
    exact h.surj_iff g z
  rw [e]
  exact openImm_onSet (h.isOpen_surjLocus g)

lemma openImm_chart (d : Pivot E) : OpenImm (d.chart w).ι :=
  (Row.openImm _).base (d.pb w).flip

omit [Finite I] in
lemma bundle_pull (h : ∀ i, (E i).IsBundle) :
    ∀ i, (pulled f E i).IsBundle := fun i => (h i).pull f

variable [Grass.API] [AmpleAPI] (h : ∀ i, (E i).IsBundle)
include h

lemma closedImm : ClosedImm (embed w E) := by
  refine AffineWith.of_test fun {A} j => ?_
  let f := j ≫ Grass.π _ _
  have sq : IsPullback (ambBase w f E) _ _ f := Grass.isPullback f (forms w E) 1
  exact BaseStable.factor ClosedImm (embed_pb w f)
    (closed_spec w (bundle_pull f h)) (pb.isPullback _ _) _
    (sq.lift_fst j (𝟙 _) (Category.id_comp _).symm)

lemma finite_cover (d : Pivot E) : FiniteMap (d.cover w) := by
  refine AffineWith.of_test fun {A} j => ?_
  let f := j ≫ (d.chart w).ι ≫ π w E
  exact BaseStable.factor FiniteMap (d.cover_pb w f)
    ((d.pull f).laws w (bundle_pull f h)).finite (pb.isPullback _ _) _
    ((d.chart_pb w f).lift_fst j (𝟙 _) (Category.id_comp _).symm)

lemma chart_affine (d : Pivot E) : Affine ((d.chart w).ι ≫ π w E) :=
  ((closedImm w h).base (d.pb w)).affine.comp (Cut.row_affine h)

lemma proper_π : Proper (π w E) :=
  (closedImm w h).finiteMap.proper.comp (Grass.proper_π (bundle_forms w h).isFinite 1)

lemma repr_π : Representable (π w E) :=
  (closedImm w h).representable.comp (Grass.representable_π _ _)

lemma relAmple : RelAmple (π w E) (line w E) :=
  (ProjB.relAmple_O1 (bundle_forms w h).isFinite).pull (closedImm w h).affine.quasiAffine

lemma flat_π : Flat (π w E) := by
  refine ⟨repr_π w h, fun _ _ _ _ j sq => ?_⟩
  exact (BaseStable.factor _ (isPullback w j E)
    (flat_spec w (bundle_pull j h)) sq _ (Category.id_comp _)).onCharts

lemma fp_π : FinitePresentation (π w E) := by
  have p := proper_π w h
  refine ⟨⟨repr_π w h, fun _ _ _ _ j sq => ?_⟩,
    p.finiteType.quasiCompact, p.separated.quasiSeparated⟩
  exact (BaseStable.factor _ (isPullback w j E)
    (lfp_spec w (bundle_pull j h)) sq _ (Category.id_comp _)).onCharts

end OAI.NumberTheory.Langlands.AG.WP
