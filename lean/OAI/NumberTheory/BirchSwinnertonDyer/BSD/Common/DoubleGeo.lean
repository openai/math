module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Double
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.OpenImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.NatHom.Tangent

/-!
# Geometry of the double cover

Finite flat double cover. On a curve over an algebraically closed field of
characteristic not two, if the defining section has simple zeros the cover
is smooth by comparison with the squaring map; if in addition there is at
least one zero then the cover is a curve.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BSD.Common


open Sch

namespace DoubleCover

variable {R S : Type} [CommRing R] [CommRing S]

abbrev A (R : Type) [CommRing R] := (GS.Ga R).space

def sqMap (R : Type) [CommRing R] : A R ⟶ A R where
  app _ x := x^2
  naturality i _ x := (map_pow i x _).symm

open Polynomial

private theorem probe_iso {a : R →+* S} (x : S)
    (h : ∀ {T : Type} [CommRing T] (b : R →+* T),
      Function.Bijective (fun i : (spec a).pt b => i.val x)) :
    IsIso ((A R).probe (f := a) x) := by
  have j : IsIso ((A R).ofPt (a := a) x) := (isIso_iff_app _).mpr h
  have := (isIso_scheme_iff _).mpr j
  rw [← probe_ofPt]
  infer_instance

variable (R)
private abbrev p : Polynomial R[X] := X ^ 2 - C X
private abbrev a : R[X] →+* AdjoinRoot (p R) := AdjoinRoot.of _
private abbrev t := AdjoinRoot.root (p R)


private theorem eq : t R ^ 2 = a R X := by
  apply sub_eq_zero.mp
  simpa [p] using AdjoinRoot.eval₂_root (p R)

private theorem sq_pattern (P : MorphismProperty Scheme.{0}) [P.RespectsIso]
    (hp : P (spMap (a R))) : P (sqMap R).scheme.left := by
  have : IsIso ((A R).probe (f := C) X) := probe_iso X (fun b =>
    (GS.Vector.ptEquiv b).symm.bijective)
  have : IsIso ((A R).probe (f := (a R).comp C) (t R)) := by
    apply probe_iso
    intro T _ b
    constructor
    · intro i j e
      refine Subtype.ext (AdjoinRoot.ringHom_ext (Polynomial.ringHom_ext
        (fun c => DFunLike.congr_fun (i.property.trans j.property.symm) c) ?_) e)
      change i.val (a R X) = j.val (a R X)
      rw [← eq, map_pow, map_pow]
      exact congrArg (· ^2) e
    · intro z
      have k : eval₂ (eval₂RingHom b (z^2)) z (p R) = 0 := by simp [p]
      refine ⟨⟨_,?_⟩,AdjoinRoot.lift_root k⟩
      ext c; exact (AdjoinRoot.lift_of (x := C c) k).trans (by simp)
  rw [← P.cancel_left_of_respectsIso ((A R).probe (f := (a R).comp C) (t R)),
    ← probe_app]
  change P ((A R).probe (f := (a R).comp C) (t R ^ 2))
  rw [eq, show a R X = ((A R).map (f := C) (a R) rfl X) from rfl,
    probe_map, P.cancel_right_of_respectsIso]
  exact hp


private def basis := (AdjoinRoot.powerBasis'
  (show (p R).Monic from monic_X_pow_sub_C _ (by decide))).basis

instance : IsFinite (sqMap R).scheme.left :=
  sq_pattern R (@IsFinite) ((IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr (Module.Finite.of_basis (basis R))))

instance : Flat (sqMap R).scheme.left :=
  have := Module.Free.of_basis (basis R)
  sq_pattern R (@Flat) (Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff (R := R[X]) (S := AdjoinRoot (p R)) |>.mpr inferInstance))

end DoubleCover

namespace LineBundle

open DoubleCover

variable {R : Type} [CommRing R] {X : Sch R} (L : LineBundle X) (s : (L * L).Section)

section

variable {z : L.Section} (h : z.IsFrame)


private def bottom : X ⟶ A R where
  app _ x := ((h.frame x).mul (h.frame x)).coord (s.app x)
  naturality i w x := by
    have a := ((L.map i w (x := x) rfl).tensor (L.map i w (x := x) rfl)).coord
      ((h.frame x).mul (h.frame x)) (s.app x)
    rw [LineMod.Trans.frame_tensor,h.frame_map] at a
    rw [← s.naturality i w rfl]
    exact a.symm

private def topMap : L.double s ⟶ A R where
  app _ x := (h.frame x.point).coord x.root.val
  naturality i w x := by
    have a := (L.map i w (x := x.point) rfl).coord (h.frame x.point) x.root.val
    rw [h.frame_map] at a
    exact a.symm

private theorem square : IsPullback (L.doubleProj s) (topMap L s h) (bottom L s h) (sqMap R) := by
  apply PtPullback.pb
  constructor
  · exact hom_ext (fun _ x => ((LineMod.Root.coord (h.frame x.point)) x.root).property.symm)
  · rintro S _ f ⟨x,u⟩ ⟨y,v⟩ e c
    change x = y at e; subst y
    exact congrArg _ (LineMod.Root.ext ((h.frame x).coord.injective c))
  · intro S _ f x t e
    obtain ⟨r,d⟩ := (LineMod.Root.coord (h.frame x)).surjective ⟨t,e.symm⟩
    exact ⟨⟨x,r⟩,rfl,congrArg Subtype.val d⟩

end


theorem double_property (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderBaseChange] [IsZariskiLocalAtTarget P]
    (hp : P (sqMap R).scheme.left) :
    P (L.doubleProj s).scheme.left := by
  obtain ⟨ι,c,h,e⟩ := L.exists_trivial_atlas
  let cover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion)
    ι _ (fun i => (c i).hom.scheme.left) (by
      intro p
      obtain ⟨i,hi⟩ := h p
      exact ⟨i, (c i).range_hom.ge hi⟩)
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := P) cover]
  intro i
  have d := (pb_scheme (L.doublePull_isPullback s (c i).hom)).flip
  change P (Limits.pullback.snd _ (c i).hom.scheme.left)
  rw [← P.cancel_left_of_respectsIso d.isoPullback.hom, d.isoPullback_hom_snd]
  obtain ⟨u⟩ := e i
  exact MorphismProperty.of_isPullback (pb_scheme (square _ _ u.frameSection_isFrame)).flip hp

instance : IsFinite (L.doubleProj s).scheme.left := L.double_property s _ inferInstance
instance : Flat (L.doubleProj s).scheme.left := L.double_property s _ inferInstance

instance {Y : Sch R} (u : Y ⟶ X) [IsOpenImmersion u.scheme.left] :
    IsOpenImmersion (L.doubleMap s u).scheme.left :=
  MorphismProperty.of_isPullback (pb_scheme (L.doublePull_isPullback s u)) inferInstance

end LineBundle

namespace DoubleCover

variable {K : Type} [Field K]
variable {X Y Z W : Sch K}

private theorem pb {p : X ⟶ Y} {q : X ⟶ Z} {u : Y ⟶ W} {v : Z ⟶ W}
    [SmoothOfRelativeDimension 1 Z.scheme.hom]
    [SmoothOfRelativeDimension 1 W.scheme.hom]
    (sq : IsPullback p q u v) (x : X.pts K)
    (hv : v.ramification (q.onPts K x) = 1) :
    ∃ U : X.OpenSub, U.contains x ∧ Etale (U.ι ≫ p).scheme.left := by
  obtain ⟨V,m,e⟩ := v.exists_etale_open _ hv
  refine ⟨V.pull q,m,?_⟩
  exact MorphismProperty.of_isPullback
    (pb_scheme ((V.restrict_square q).pb.paste_horiz sq)).flip e

private theorem pb_cases {p : X ⟶ Y} {q : X ⟶ Z} {u : Y ⟶ W} {v : Z ⟶ W}
    [SmoothOfRelativeDimension 1 Y.scheme.hom]
    [SmoothOfRelativeDimension 1 Z.scheme.hom]
    [SmoothOfRelativeDimension 1 W.scheme.hom]
    (sq : IsPullback p q u v) (x : X.pts K)
    (h : v.ramification (q.onPts K x) = 1 ∨ u.ramification (p.onPts K x) = 1) :
    ∃ (U : X.OpenSub) (m : U.contains x), SmoothOfRelativeDimension 1 U.obj.scheme.hom ∧
      (U.ι ≫ p).ramification ⟨x,m⟩ = v.ramification (q.onPts K x) := by
  rcases h with hv|hu
  · obtain ⟨U,m,e⟩ := pb sq x hv
    have := smooth_dim_etale (n := 1) (U.ι ≫ p)
    exact ⟨U,m,this,((U.ι ≫ p).ramification_of_etale _).trans hv.symm⟩
  obtain ⟨U,m,e⟩ := pb sq.flip x hu
  have := smooth_dim_etale (n := 1) (U.ι ≫ q)
  refine ⟨U,m,this,?_⟩
  have d : (U.ι ≫ p) ≫ u = (U.ι ≫ q) ≫ v := by simp [sq.w]
  have c := congrArg (fun f : U.obj ⟶ W => NatHom.ramification f ⟨x,m⟩) d
  rw [NatHom.ramification_comp_smooth,NatHom.ramification_comp_smooth _ v,
      NatHom.ramification_of_etale (U.ι ≫ q)] at c


  change u.ramification ((U.ι ≫ p).onPts K ⟨x,m⟩) = _ at hu
  rw [hu,mul_one,one_mul] at c
  exact c

attribute [local instance] smooth_ga

open PowerSeries

open Classical in
theorem sq_ram [NeZero (2:K)] (x : K) :
    (sqMap K).ramification x = if x = 0 then 2 else 1 := by
  let z : K⟦X⟧ := C x + PowerSeries.X
  have a : (A K).RegularArc z := by
    rw [← arcOrder_eq_one, arcOrder_ga]; simp [z]
  rw [(sqMap K).ramification_eq (a.param (show constantCoeff z = x by simp [z])),
      arcOrder_ga]
  change (z ^ 2 - C (constantCoeff (z ^ 2))).order = _
  have : z ^ 2 - C (constantCoeff (z ^ 2)) =
      PowerSeries.X * (C (2*x) + PowerSeries.X) := by
    simp [z,two_mul]; ring
  rw [this,order_mul,order_X]
  split
  · subst x; simp; norm_num
  · rename_i hx
    have : ¬1 ≤ order (C (2*x) + PowerSeries.X) := by
      rw [one_le_order_iff_constCoeff_eq_zero,map_add,constantCoeff_C,constantCoeff_X,add_zero]
      exact mul_ne_zero (NeZero.ne _) hx
    simp at this
    rw [map_mul,this,add_zero]

end DoubleCover

namespace LineBundle
open DoubleCover PowerSeries

variable {K : Type} [Field K] {X : Sch K}
variable (L : LineBundle X) (s : (L * L).Section)

theorem root_zero (y : (L.double s).pts K) :
    y.root.val = 0 ↔ s.app y.point = 0 := by
  conv_rhs => rw [← y.root.sq]
  exact not_iff_not.mp (((LineMod.ne_zero_tmul ..).trans (iff_of_eq (and_self _))).symm)

open Classical in
private def index (y : (L.double s).pts K) : ℕ∞ :=
  if y.root.val = 0 then 2 else 1

section
attribute [local instance] smooth_ga
variable [SmoothOfRelativeDimension 1 X.scheme.hom]

private theorem bottom_ram {z : L.Section} (h : z.IsFrame) (x : X.pts K)
    (hx : s.app x = 0) : (bottom L s h).ramification x = s.order x := by
  obtain ⟨p⟩ := X.nonempty_param x
  rw [NatHom.ramification_eq _ p, arcOrder_ga,
    s.order_param_smooth p ((h.frame p.arc).mul (h.frame p.arc))]
  have a : constantCoeff ((bottom L s h).onPts K⟦X⟧ p.arc) = 0 := by
    refine ((bottom L s h).center_app p.arc).trans ?_
    rw [p.center]
    change ((h.frame x).mul (h.frame x)).coord (s.app x) = _
    rw [hx,map_zero]
  rw [a,map_zero,sub_zero]; rfl




private theorem framed_local [NeZero (2:K)]
    (y : (L.double s).pts K) (hy : s.order y.point ≤ 1)
    {z : L.Section} (h : z.IsFrame) :
    ∃ (U : (L.double s).OpenSub) (m : U.contains y),
      SmoothOfRelativeDimension 1 U.obj.scheme.hom ∧
      (U.ι ≫ L.doubleProj s).ramification ⟨y,m⟩ = index L s y := by
  have hz : ((topMap L s h).onPts K y : K) = 0 ↔ y.root.val = 0 :=
    (h.frame y.point).coord.map_eq_zero_iff
  have e : (sqMap K).ramification ((topMap L s h).onPts K y) = index L s y := by
    rw [sq_ram,index]
    classical
    exact if_congr hz rfl rfl
  rw [← e]
  apply pb_cases (square L s h)
  rw [e,index]
  split
  · rename_i hr
    have hs := (L.root_zero s y).mp hr
    exact .inr ((bottom_ram L s h y.point hs).trans
      (le_antisymm hy (Section.one_le_order_iff.mpr hs)))
  · exact .inl rfl


private theorem double_local [NeZero (2:K)] (y : (L.double s).pts K)
    (hy : s.order y.point ≤ 1) :
    ∃ (V : Sch K) (i : V ⟶ L.double s) (x : V.pts K),
      i.onPts K x = y ∧ IsOpenImmersion i.scheme.left ∧
      SmoothOfRelativeDimension 1 V.scheme.hom ∧
      (i ≫ L.doubleProj s).ramification x = index L s y := by
  obtain ⟨_,c,a,t⟩ := L.exists_trivial_atlas
  obtain ⟨k,h⟩ := a.exists_contains y.point
  let j := (c k).hom
  obtain ⟨x,e⟩ : y.point ∈ Set.range (j.onPts K) := by
    exact ((c k).contains_iff_range _).mp h
  obtain ⟨v,hv,rfl⟩ := (PtPullback.of (L.doublePull_isPullback s j)).lift x y e
  have := smooth_dim_etale (n := 1) j
  obtain ⟨b⟩ := t k
  obtain ⟨U,m,sm,r⟩ := framed_local (L.pull j) (s.pull j) v (by
    rw [Section.order_pull_smooth,j.ramification_of_etale,mul_one]
    exact hy) b.frameSection_isFrame
  refine ⟨_,U.ι ≫ L.doubleMap s j,⟨v,m⟩,rfl,?_,sm,?_⟩
  · rw [scheme_comp,Over.comp_left]; infer_instance
  rw [Category.assoc, doubleMap_doubleProj, ← Category.assoc,
    NatHom.ramification_comp_smooth,j.ramification_of_etale,mul_one]
  exact r


theorem smooth_double [NeZero (2:K)] [IsAlgClosed K]
    (h : ∀ x, s.order x ≤ 1) :
    SmoothOfRelativeDimension 1 (L.double s).scheme.hom := by
  have := SmoothOfRelativeDimension.smooth 1 X.scheme.hom
  have : LocallyOfFiniteType (L.double s).scheme.hom := by
    rw [← Over.w (L.doubleProj s).scheme]; infer_instance
  choose V i x e o sm r using fun y => double_local L s y (h _)
  let cover := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) _ _
    (fun y => (i y).scheme.left) (by
      intro p
      have := LocallyOfFiniteType.jacobsonSpace (L.double s).scheme.hom
      obtain ⟨q,hq,k⟩ := nonempty_inter_closedPoints
        ((Set.singleton_nonempty p).imp (fun _ h => subset_closure h))
        isClosed_closure.isLocallyClosed
      rw [← range_support] at k
      obtain ⟨y,rfl⟩ := k
      exact ⟨y,(specializes_iff_mem_closure.mpr hq).mem_open
        (i y).scheme.left.isOpenEmbedding.isOpen_range
        ⟨_,(support_app _ _).symm.trans (congrArg _ (e y))⟩⟩)
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension _) cover]
  intro y
  change SmoothOfRelativeDimension 1 ((i y).scheme.left ≫ _)
  rw [Over.w]
  exact sm y


open Classical in
theorem ramification_double [NeZero (2:K)] [SmoothOfRelativeDimension 1 (L.double s).scheme.hom]
    (y : (L.double s).pts K) (hy : s.order y.point ≤ 1) :
    (L.doubleProj s).ramification y = if y.root.val = 0 then 2 else 1 := by
  obtain ⟨V,i,x,rfl,o,sm,r⟩ := double_local L s y hy
  rwa [NatHom.ramification_comp_smooth,i.ramification_of_etale,one_mul] at r

end


private theorem connected_unique [IsAlgClosed K] [LocallyOfFiniteType X.scheme.hom]
    [PreconnectedSpace X.scheme.left] {Y : Sch K} (f : Y ⟶ X) [IsProper f.scheme.left]
    [UniversallyOpen f.scheme.left] (x : X.pts K)
    (h : ∃! y, f.onPts K y = x) :
    ConnectedSpace Y.scheme.left := by
  obtain ⟨y,rfl,u⟩ := h
  have : LocallyOfFiniteType Y.scheme.hom := by rw [← Over.w f.scheme]; infer_instance
  have := LocallyOfFiniteType.jacobsonSpace Y.scheme.hom
  have a (C : Set Y.scheme.left) (hc : IsClopen C) (ne : C.Nonempty) :
      Y.support y ∈ C := by
    have b : IsClopen (f.scheme.left '' C) :=
      ⟨f.scheme.left.isClosedMap _ hc.1,f.scheme.left.isOpenMap _ hc.2⟩
    let p := X.support (f.onPts K y)
    obtain ⟨q,hq,e⟩ := (b.eq_univ (ne.image _)).ge (Set.mem_univ p)
    have cl : IsClosed {p} := range_support.le ⟨_,rfl⟩
    obtain ⟨z,⟨m,k⟩,c⟩ := nonempty_inter_closedPoints
      (show (C ∩ f.scheme.left ⁻¹' {p}).Nonempty from ⟨q,hq,e⟩)
      ((hc.1.inter (cl.preimage f.scheme.left.continuous)).isLocallyClosed)
    obtain ⟨z,rfl⟩ := range_support.ge c
    have := u z (support_inj_rational ((support_app ..).trans k))
    rwa [← this]
  have : PreconnectedSpace Y.scheme.left := by
    rw [preconnectedSpace_iff_clopen]
    intro C hc
    by_contra! h
    exact (a Cᶜ hc.compl (Set.nonempty_compl.mpr h.2)) (a C hc h.1)
  exact ⟨⟨Y.support y⟩⟩

theorem fiber_unique (x : X.pts K) (h : s.app x = 0) :
    ∃! y : (L.double s).pts K, y.point = x := by
  refine ⟨⟨x,⟨0,?_⟩⟩,rfl,?_⟩
  · simp [h,LineMod.tmul]
  · rintro ⟨z,r⟩ e
    change z = x at e
    subst z
    exact congrArg _ (LineMod.Root.ext ((L.root_zero s ⟨x,r⟩).mpr h))

attribute [local instance] integral_curve smooth_dim_curve proper_curve

theorem isCurve_double [X.IsCurve] [NeZero (2:K)] [IsAlgClosed K]
    (h : ∀ x, s.order x ≤ 1) (x : X.pts K) (hx : s.app x = 0) :
    (L.double s).IsCurve := by
  have := smooth_double L s h
  have pr : IsProper (L.double s).scheme.hom := by
    rw [← Over.w (L.doubleProj s).scheme]; infer_instance
  have := SmoothOfRelativeDimension.smooth 1 (L.double s).scheme.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.scheme.hom
  have := connected_unique (L.doubleProj s) x (fiber_unique L s x hx)
  have := SmoothIntegral.integral (L.double s).scheme.hom
  exact ⟨(L.double s).model,smooth_double L s h,pr,geomIntAC _⟩

end LineBundle
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
