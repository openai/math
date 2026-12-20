module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Nis
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.PointSupport
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.StrictPush

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.AGpEtExtras
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Point

/-!
# Weil transfer of Sha

Weil restriction is direct image of the étale sheaf. Also the
Nisnevich-local classes correspond across a finite direct image.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace WeilRes

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  {f : Y ⟶ X} {R : AGp X} {G : AGp Y} (r : WeilRes f R G)
  {T U : Scheme.{0}} {s : T ⟶ X} {t : U ⟶ Y}

open OverPoint

@[implicit_reducible]
def etProj (g : U ⟶ T) (e : g ≫ s = t ≫ f) : (R.et s).Arrow (G.et t) where
  base := EtSite.map g
  app y := r.pt _ ((AGp.etPullPt g e y).trans (Scheme.pt.pt_comp ..))
  map := by
    -- As in AGp.etPull
    apply OverSite.from_pull
    intro A B i w h
    obtain ⟨a,rfl⟩ := (R.etSec s B).surjective h
    refine ⟨r.proj i (by rw [w.w_assoc,e,Category.assoc]) a, fun y l => ?_⟩
    apply Sec.ofPt.injective
    refine r.natural _ _ (a := (l.map w).span) (b := l.span) ?_ ?_ ?_ a
    · exact (l.map w).span_fac_assoc s
    · exact l.span_fac_assoc t
    · exact congrArg Scheme.pt.hom (l.spanPt_map w)


lemma etProj_H0 (g : U ⟶ T) (e : g ≫ s = t ≫ f) (a : Sec R s) :
    (r.etProj g e).H 0 (R.etH0 s a) = G.etH0 t (r.proj g e a) := by
  -- As in AGp.etPull_H0
  refine ((r.etProj g e).H_hZero (R.etSections s a)).trans
    (congrArg (G.et _).hZero (Sheets.Hom.ext (funext fun y => funext fun _ => ?_)))
  apply Sec.ofPt.injective
  exact r.natural _ _ (a := (y.push g).locMap) (b := y.locMap) rfl rfl
    (congrArg Scheme.pt.hom (y.locPoint_mapO g)) a

lemma etProj_pre (g : U ⟶ T) (e : g ≫ s = t ≫ f) {W : Scheme.{0}}
    (i : T ⟶ W) {s₀ : W ⟶ X} (p : i ≫ s₀ = s) :
    (r.etProj g e).comp (R.etPull i p) = r.etProj (g ≫ i) (by rw [Category.assoc,p,e]) := by
  refine AbSh.Arrow.ext (EtSite.map_comp ..).symm fun y => heq_of_eq (AddMonoidHom.ext fun a => ?_)

  exact (r.pt_map _ ((AGp.etPullPt g e y).trans (Scheme.pt.pt_comp ..))
    _ (AGp.etPullPt i p _) a).trans
    (DFunLike.congr_fun (r.pt_congr (y.mapO_comp g i).symm) a)

lemma etProj_post (g : U ⟶ T) (e : g ≫ s = t ≫ f) {W : Scheme.{0}}
    (j : W ⟶ U) {t₁ : W ⟶ Y} (p : j ≫ t = t₁) :
    (G.etPull j p).comp (r.etProj g e) =
      r.etProj (j ≫ g) (by rw [Category.assoc,e,← p,Category.assoc]) := by
  refine AbSh.Arrow.ext (EtSite.map_comp ..).symm fun y => heq_of_eq (AddMonoidHom.ext fun a => ?_)
  exact (r.map_pt _ ((AGp.etPullPt g e _).trans (Scheme.pt.pt_comp ..))
    _ (AGp.etPullPt j p y) a).trans
    (DFunLike.congr_fun (r.pt_congr (y.mapO_comp j g).symm) a)

@[implicit_reducible]
def etArrow := r.etProj f ((Category.comp_id _).trans (Category.id_comp _).symm)

lemma etArrow_isPush [QuasiCompact f] [QuasiSeparated f] [EtLocalBC.{0}] :
    r.etArrow.IsPush := by
  refine AbSh.Arrow.isPush_of_strictTest rfl fun x => ?_
  have sq := IsPullback.of_hasPullback f x.locMap
  have := StrictUniqueLift.base_change sq.flip
  refine ⟨_,_,_,sq,_,_, G.etPull _ (Category.comp_id _), R.etPull _ (Category.comp_id _),
    r.etProj _ sq.flip.w, G.etPull_bijective _ _, R.etPull_bijective _ _,
    rfl,rfl,rfl, ?_, .of_bijective ?_⟩


  · rw [etArrow, etProj_pre, etProj_post]
    congr 1
    exact sq.w.symm
  · rw [← (R.etH0 _).bijective.of_comp_iff, Function.comp_def, funext (r.etProj_H0 _ _)]
    exact (G.etH0 _).bijective.comp (r.bijective sq.flip)

end WeilRes

universe u

namespace Base
variable {B C : Base} {F : AbSh.{1,u} (EtSite B.X)} {G : AbSh (EtSite C.X)}
open EtSite

private lemma closedPt {C : Base} (v : C.V) : IsClosedImmersion v.pt.hom :=
  isClosed_singleton_iff_isClosedImmersion.mp v.closed

attribute [local instance] closedPt

lemma nis_vanishes_field {x : F.H 1} (h : x ∈ B.nis F)
    {k : Type} [Field k] (a : Sp k ⟶ B.X) [UniversallyClosed a] :
    (map a).Vanishes x := by
  let v : B.V := ⟨a default, by
    rw [← Set.image_singleton]; exact a.isClosedMap _ isClosed_singleton⟩

  obtain ⟨b,e⟩ := IsClosedImmersion.exists_lift_of_reduced a v.pt.hom (by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z default]
    exact ⟨default, B.X.fromSpecResidueField_apply v.x _⟩)
  rw [← e, map_comp]
  exact (mem_nis.mp h v).comp _

variable [EtIntegralBC.{u}] [EtCoherence] [SiteTower.Continuity.{1,1,0,u,u}]

lemma nis_vanishes_finite {x : F.H 1} (h : x ∈ B.nis F)
    {k : Type} [Field k] {Y : Scheme.{0}}
    (f : Y ⟶ Sp k) [IsFinite f]
    (a : Y ⟶ B.X) [UniversallyClosed a] :
    (map a).Vanishes x := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian Y := ⟨⟩
  have c (y : Y) : IsClosed ({y} : Set Y) :=
    isClosed_of_closure_subset fun _ hy =>
      (eq_of_specializes_lqf f (specializes_iff_mem_closure.mpr hy)
        (Subsingleton.elim ..)).symm

  refine PointSupport.detect _ (fun _ nc => False.elim (nc (c _))) _ fun y cy => ?_
  have := isClosed_singleton_iff_isClosedImmersion.mp cy
  apply Geom.Vanishes.arrow
  rw [Geom.pullAbArrow_base, ← map_comp]
  have hu : UniversallyClosed (Y.fromSpecResidueField y ≫ a) := inferInstance
  exact @nis_vanishes_field _ _ _ h _ _ _ hu

lemma nis_equiv_finite (f : B.X ⟶ C.X) [IsFinite f]
    {u : G.Arrow F} (e : u.base = map f) (hu : u.IsPush) :
    Nonempty (C.nis G ≃+ B.nis F) := by
  have b : Function.Bijective (u.H 1) := by
    have bd := AbSh.single.boundedBelow F 0
    exact (hu.single 0).qiso_rg bd (by rw [show (u.single 0).base = _ from e]
                                       exact EtIntegralBC.pushToR f bd) _
  refine subgroupEquiv (u.H 1) b.1 (fun x hx => mem_nis.mpr fun v => ?_)
    (fun y hy => ?_)
  · apply Geom.Vanishes.arrow
    rw [e, ← map_comp]
    exact nis_vanishes_field hx _
  · obtain ⟨x,rfl⟩ := b.2 y
    refine ⟨x,mem_nis.mpr fun v => ?_, rfl⟩
    apply (hu.vanishes_iff e
      (EtIntegralBC.push_bc (IsPullback.of_hasPullback f v.pt.hom) _) x).mp
    exact nis_vanishes_finite hy (pullback.snd ..) _

end Base

open EtSite

theorem sha_equiv_weil [Resolution.Available] [Spread.BasicFacts.{0}]
    [EtCoherence] [SiteTower.Continuity.{1,1,0,0,0}] [EtLocalBC.{0}]
    [SiteTower.Continuity.{1,1,0,1,1}] [EtIntegralBC.{1}] [EtLocalBC.{1}]
    {B C : Base} (f : BaseCover B C)
    (A : AGp (Sp B.K)) (R : AGp (Sp C.K)) (h : WeilRes (Sp.map f.map) R A) :
    Nonempty (C.Sha R ≃+ B.Sha A) := by
  have ha := (map B.η.hom).isPush_counitAbArrow (A.et (𝟙 _))
  have hr := (map C.η.hom).isPush_counitAbArrow (R.et (𝟙 _))
  have hg := h.etArrow_isPush.comp hr
  let g := h.etArrow.comp ((map C.η.hom).counitAbArrow (R.et (𝟙 _)))
  let u := ha.factor g (map f.hom)
    ((map_comp ..).symm.trans ((congrArg map f.cart.w.symm).trans (map_comp ..)))
  have hu : u.IsPush := (ha.comp_iff _).mp (by unfold u; rw [ha.comp_factor]; exact hg)
  obtain ⟨e⟩ := Base.nis_equiv_finite f.hom rfl hu
  obtain ⟨a⟩ := Base.sha_equiv_nis ha rfl
  obtain ⟨r⟩ := Base.sha_equiv_nis hr rfl
  exact ⟨r.symm.trans (e.trans a)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD
