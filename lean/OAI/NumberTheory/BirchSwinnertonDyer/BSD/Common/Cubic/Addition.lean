module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CubicLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Immersion

/-!
# Extension to global addition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
open AlgebraicGeometry CategoryTheory

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {K : Type} [Field K]

open Sch SmPoint

section Extension

variable {X Y Z : Sch R}

abbrev FieldRule (X Y : Sch R) :=
  ∀ {K : Type} [Field K] [DecidableEq K] (f : R →+* K), X.pt f → Y.pt f

def Realizes (g : X ⟶ Y) (F : FieldRule X Y) : Prop :=
  ∀ {K : Type} [Field K] [DecidableEq K] (f : R →+* K) (x : X.pt f), g.app f x = F f x

/-- Action on field points is algebraic if it can be lifted over local domains. -/
private theorem realize_of_local [AlgebraicGeometry.IsIntegral X.scheme.left]
    [LocallyOfFiniteType Y.scheme.hom] [IsSeparated Y.scheme.hom] (F : FieldRule X Y)
    (lift : ∀ {R' : Type} [CommRing R'] [IsDomain R'] [IsLocalRing R'] (a : R →+* R') (x : X.pt a),
      ∃ y : Y.pt a, ∀ {K : Type} [Field K] [DecidableEq K] (i : R' →+* K)
        {b : R →+* K} (e : i.comp a = b), Y.map i e y = F b (X.map i e x)) :
    ∃ g : X ⟶ Y, Realizes g F := by
  classical
  let z := F _ X.eta
  choose y hy using (fun p => lift _ (X.localPt p))
  have h (p) : Y.map (X.stalkFF p).toRingHom (X.stalkFF p).comp_algebraMap (y p) = z :=
    (hy p _ _).trans (congrArg (F _) (X.map_stalkFF p))
  obtain ⟨g,e⟩ := Sch.Rat.exists_hom (Y := Y) (X := X) (y := z) (fun p => ⟨_,h p⟩)
  refine ⟨g,?_⟩
  intro K _ _ f x
  let p := X.support x
  obtain ⟨i,c,k,-⟩ := Sch.exists_map_localPt_of_eq (show X.support x = p from rfl)
  have q : g.app _ (X.localPt p) = y p := by
    apply Y.map_injective_sep _ (X.stalkFF p).comp_algebraMap
    · rw [← g.naturality]
      exact (congrArg (g.app _) (X.map_stalkFF p)).trans (e.trans (h p).symm)
    · exact X.stalkFF_injective p
  rw [← k, g.naturality, q, hy]

theorem prod_smooth [Smooth X.scheme.hom] [Smooth Y.scheme.hom] :
    Smooth (X.prod Y).scheme.hom := by
  rw [← Over.w (prodFst X Y).scheme]
  have : Smooth (prodFst X Y).scheme.left := prodFst_prop _ inferInstance
  infer_instance

theorem prod_geom [Smooth X.scheme.hom] [Smooth Y.scheme.hom]
    [GeometricallyIntegral X.scheme.hom] [GeometricallyIntegral Y.scheme.hom] :
    GeometricallyIntegral (X.prod Y).scheme.hom := by
  rw [← Over.w (prodFst X Y).scheme]
  have : Smooth (prodFst X Y).scheme.left := prodFst_prop _ inferInstance
  have : GeometricallyIntegral (prodFst X Y).scheme.left := prodFst_prop _ inferInstance
  exact GS.geomInt_comp _ _

theorem domain_total (X : Sch R) [IsDomain R] [IsNoetherianRing R]
    [Smooth X.scheme.hom] [GeometricallyIntegral X.scheme.hom] :
    AlgebraicGeometry.IsIntegral X.scheme.left :=
  GeometricallyIntegral.isIntegral_of_isLocallyNoetherian X.scheme.hom

end Extension

attribute [local instance] prod_smooth prod_geom

section
variable [IsDomain R] [IsNoetherianRing R]

private theorem realize_desc {X Y Z : Sch R} [Smooth X.scheme.hom] [Smooth Z.scheme.hom]
    [GeometricallyIntegral X.scheme.hom] [GeometricallyIntegral Z.scheme.hom]
    [IsSeparated Y.scheme.hom] (F : FieldRule X Y)
    (nat : ∀ {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
      (f : R →+* K) (i : K →+* L) (x : X.pt f),
      Y.map i rfl (F f x) = F (i.comp f) (X.map i rfl x))
    (h : ∃ u : X.prod Z ⟶ Y, Realizes u (fun f p => F f p.1)) :
    ∃ u : X ⟶ Y, Realizes u F := by
  classical
  obtain ⟨u,r⟩ := h
  let P := (X.prod Z).prod Z
  let a : P ⟶ X.prod Z := prodFst ..
  let b := prodLift (a ≫ prodFst ..) (prodSnd (X.prod Z) Z)
  have e : a ≫ u = b ≫ u := by
    have : AlgebraicGeometry.IsIntegral P.scheme.left := domain_total _
    apply hom_ext_eta
    exact (r _ P.eta.1).trans (r _ (P.eta.1.1, P.eta.2)).symm
  have : Smooth (prodFst X Z).scheme.left := prodFst_prop _ inferInstance
  have : Surjective (prodFst X Z).scheme.left := prodFst_prop _ inferInstance
  have epi : FpqcEpi (prodFst X Z) := fpqcEpi_smooth (prodFst X Z)
  obtain ⟨v, hv⟩ := epi.desc u (by
    rintro S _ f ⟨x,z⟩ ⟨y,w⟩ (hxy : x = y)
    subst y
    exact congr($(e).app f ((x,z),w)))
  refine ⟨v,?_⟩
  intro K _ _ f x
  obtain ⟨S,_,j,hj,t,-⟩ := epi x
  have := hj.injective.nontrivial
  obtain ⟨m,_⟩ := Ideal.exists_maximal S
  let := Ideal.Quotient.field m
  let i := (Ideal.Quotient.mk m).comp j
  apply Y.map_injective_sep i.injective rfl
  rw [nat, ← v.naturality]
  let p : (X.prod Z).pt (i.comp f) := (X.map i rfl x, Z.map (Ideal.Quotient.mk m) rfl t.2)
  exact (congr($(hv).app (i.comp f) p)).trans (r _ p)

end

section

variable (W : WeierstrassCurve R)

/-- A cover supplying the auxiliary affine point. -/
@[instance_reducible] def auxiliary : (smSpace W).OpenSub where
  contains p := p.val.proj.InChart 2
  definesOpen := by
    let U := (OpenSub.ofHom (PS.incl R (2 : Fin 3))).pull (incl W ≫ embed W)
    exact ⟨U.opens, fun p => (PS.range_incl ..).symm.trans (U.contains_iff p)⟩

private theorem aux_nonempty (V : WeierstrassCurve K) :
    Nonempty (auxiliary V).obj.scheme.left := by
  -- xy is dense, regular locus nonempty
  have H : (regOpen V).opens.carrier.Nonempty := by
    exact ⟨infinity V, ((regOpen V).contains_local _).mp (Point.regular_origin _)⟩
  obtain ⟨z,e,d⟩ := (xy_dense V).inter_open_nonempty _ (regOpen V).opens.isOpen H
  obtain ⟨L,_,f,p,rfl⟩ := exists_support_field z
  have c := ((Plane.xy.chart V).contains_iff p).mpr d
  let q : (smSpace V).pt f := ⟨p, ((regOpen V).contains_local p).mpr e⟩
  exact ⟨(auxiliary V).obj.support (f := f) ⟨q,(Plane.xy.chart_contains V p).mp c⟩⟩

private theorem aux_int : GeometricallyIntegral (auxiliary W).obj.scheme.hom := by
  apply geomInt
  intro L _ f
  change AlgebraicGeometry.IsIntegral (auxiliary (W.map f)).obj.scheme.left
  have := aux_nonempty (W.map f)
  exact isIntegral_of_isOpenImmersion (auxiliary (W.map f)).ι.scheme.left

end

variable (W : WeierstrassCurve R)

def sumRule : FieldRule ((smSpace W).prod (smSpace W)) (smSpace W) :=
  fun _ p => interp _ (p.1.read + p.2.read)

def negRule : FieldRule (smSpace W) (smSpace W) :=
  fun _ p => interp _ (-p.read)

section

variable {L : Type} [Field L] [DecidableEq K] [DecidableEq L]

theorem map_interp [Algebra R K] [Algebra R L] (i : K →ₐ[R] L)
    (p : (W.toAffine.baseChange K).Point) :
    (smSpace W).map i.toRingHom i.comp_algebraMap (interp _ p) =
    interp _ (WeierstrassCurve.Affine.Point.map i p) := by
  cases p with
  | zero => exact map_origin _ (map_triangle W i.comp_algebraMap)
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    exact SmPoint.ext
      (Point.map_affine i.toRingHom (map_triangle W i.comp_algebraMap) x y h.1)

private theorem sumRule_nat (f : R →+* K) (i : K →+* L)
    (p : ((smSpace W).prod (smSpace W)).pt f) :
    (smSpace W).map i rfl (sumRule W f p) =
      sumRule W (i.comp f) (((smSpace W).prod (smSpace W)).map i rfl p) := by
  let := f.toAlgebra
  let := (i.comp f).toAlgebra
  let j : K →ₐ[R] L := { i with commutes' := fun _ => rfl }
  let g := WeierstrassCurve.Affine.Point.map (W' := W.toAffine) j
  have k (x : (smSpace W).pt f) :
      g x.read = ((smSpace W).map i rfl x).read :=
    (interp _).eq_symm_apply.mpr ((map_interp W j x.read).symm.trans (by
      exact congrArg ((smSpace W).map i rfl) ((interp _).apply_symm_apply x)))
  refine (map_interp W j _).trans (congrArg (interp _) ?_)
  exact (map_add g p.1.read p.2.read).trans (congrArg₂ _ (k _) (k _))

end

section

variable [IsDomain R] [IsNoetherianRing R]

theorem realize_neg : ∃ u, Realizes u (negRule W) := by
  refine realize_of_local (negRule W) ?_
  intro A _ _ _ a x
  obtain ⟨y,h⟩ := exists_neg x
  refine ⟨y,?_⟩
  intro K _ _ i b e
  subst b
  exact (interp _).symm_apply_eq.mp (h i)

theorem realize_sum : ∃ u, Realizes u (sumRule W) := by
  let Z := (auxiliary W).obj
  have : Smooth Z.scheme.hom := by
    rw [← Over.w (auxiliary W).ι.scheme]
    infer_instance
  have : GeometricallyIntegral Z.scheme.hom := aux_int W
  have := domain_total (((smSpace W).prod (smSpace W)).prod Z)
  refine realize_desc (Z := Z) _ (sumRule_nat W) (realize_of_local _ ?_)
  intro A _ _ _ a p
  obtain ⟨z,h⟩ := exists_sum p.2.val p.2.property p.1.1 p.1.2
  refine ⟨z,?_⟩
  intro K _ _ i b e
  subst b
  exact (interp _).symm_apply_eq.mp (h i)

end

structure Realization where
  add : (smSpace W).prod (smSpace W) ⟶ smSpace W
  neg : smSpace W ⟶ smSpace W
  hadd : Realizes add (sumRule W)
  hneg : Realizes neg (negRule W)

def realization [IsDomain R] [IsNoetherianRing R] : Realization W :=
  ⟨_, _, (realize_sum W).choose_spec, (realize_neg W).choose_spec⟩

namespace Realization

variable {W} (s : Realization W)

theorem add_read [DecidableEq K] (f : R →+* K) (x y : (smSpace W).pt f) :
    (s.add.app f (x,y)).read = x.read + y.read :=
  (interp _).symm_apply_eq.mpr (s.hadd f (x,y))

theorem neg_read (f : R →+* K) (x : (smSpace W).pt f) :
    (s.neg.app f x).read = -x.read := by
  classical
  exact (interp _).symm_apply_eq.mpr (s.hneg f x)

variable [IsDomain R] [IsNoetherianRing R]

def zero (W : WeierstrassCurve R) : smSpace W ⟶ smSpace W where
  app _ _ := .origin _
  naturality _ h _ := (map_origin _ (map_triangle W h)).symm

private theorem test {X : Sch R} [Smooth X.scheme.hom] [GeometricallyIntegral X.scheme.hom]
    (u v : X ⟶ smSpace W)
    (h : ∀ {K : Type} [Field K] [DecidableEq K] (f : R →+* K) (x : X.pt f),
      (u.app f x).read = (v.app f x).read) (f : R →+* S) (x : X.pt f) :
    u.app f x = v.app f x := by
  classical
  have := domain_total X
  rw [show u = v from hom_ext_eta (read_injective (h _ _))]

theorem zero_add (f : R →+* S) (x : (smSpace W).pt f) :
    s.add.app f (.origin _,x) = x := by
  refine test (prodLift (zero W) (𝟙 _) ≫ s.add) (𝟙 _) ?_ f x
  intro K _ _ g y
  exact (s.add_read _ (.origin _) y).trans (by rw [read_origin, _root_.zero_add]; rfl)

theorem neg_add (f : R →+* S) (x : (smSpace W).pt f) :
    s.add.app f (s.neg.app f x,x) = .origin _ := by
  refine test (prodLift s.neg (𝟙 _) ≫ s.add) (zero W) ?_ f x
  intro K _ _ g y
  exact (s.add_read _ (s.neg.app g y) y).trans (by rw [neg_read,neg_add_cancel]; exact read_origin.symm)

theorem comm (f : R →+* S) (x y : (smSpace W).pt f) :
    s.add.app f (x,y) = s.add.app f (y,x) := by
  refine test s.add (prodLift (prodSnd ..) (prodFst ..) ≫ s.add) ?_ f (x,y)
  intro K _ _ g p
  exact (s.add_read g p.1 p.2).trans ((add_comm ..).trans (s.add_read ..).symm)

theorem assoc (f : R →+* S) (x y z : (smSpace W).pt f) :
    s.add.app f (s.add.app f (x,y),z) = s.add.app f (x,s.add.app f (y,z)) := by
  let a := prodFst ((smSpace W).prod (smSpace W)) (smSpace W)
  let b := prodSnd ((smSpace W).prod (smSpace W)) (smSpace W)
  refine test (prodLift (a ≫ s.add) b ≫ s.add)
    (prodLift (a ≫ prodFst ..) (prodLift (a ≫ prodSnd ..) b ≫ s.add) ≫ s.add) ?_ f ((x,y),z)
  intro K _ _ g p
  change (s.add.app g (s.add.app g (p.1.1,p.1.2),p.2)).read =
    (s.add.app g (p.1.1,s.add.app g (p.1.2,p.2))).read
  rw [add_read, add_read, add_read, add_read, add_assoc]

@[instance_reducible] def group (f : R →+* S) : AddCommGroup ((smSpace W).pt f) :=
  letI : Zero ((smSpace W).pt f) := ⟨.origin _⟩
  letI : Add ((smSpace W).pt f) := ⟨fun x y => s.add.app f (x,y)⟩
  letI : Neg ((smSpace W).pt f) := ⟨s.neg.app f⟩
  { add_assoc := s.assoc f
    zero_add := s.zero_add f
    add_zero := fun x => (s.comm f x _).trans (s.zero_add f x)
    add_comm := s.comm f
    neg_add_cancel := s.neg_add f
    nsmul := nsmulRec
    zsmul := zsmulRec }

end Realization

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic
