module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.GenericFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineCharts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori

/-!
# Generic points in charts, rational functions and rational maps
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSD.Common

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

namespace Sch

set_option backward.isDefEq.respectTransparency false

variable {X Y : Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]

namespace AffChart

variable (c : X.AffChart) [Nontrivial c.S]

lemma toFF_ne_zero {s : c.S} (hs : s ≠ 0) : c.toFF s ≠ 0 := by
  rw [← map_zero c.toFF]
  exact c.toFF_injective.ne hs

lemma nontrivial_away {s : c.S} (hs : s ≠ 0) : Nontrivial (c.away s).S := by
  have : (c.away s).contains X.eta :=
    (c.contains_away_iff _ c.contains_eta).mpr
      (isUnit_iff_ne_zero.mpr (c.toFF_ne_zero hs))
  exact (c.away s).nontrivial (((c.away s).contains_iff _).mp this)

lemma range_toFF_mono {d : X.AffChart} [Nontrivial d.S] (h : d ≤ c) :
    Set.range c.toFF ⊆ Set.range d.toFF := by
  rintro _ ⟨s,rfl⟩
  rw [← toFF_res _ h]
  exact ⟨_,rfl⟩

lemma exists_away_range_toFF {ι : Type*} [Finite ι] (f : ι → X.ff) :
    ∃ (s : c.S), s ≠ 0 ∧ ∃ (_ : Nontrivial (c.away s).S),
      ∀ i, f i ∈ Set.range (c.away s).toFF := by
  let := c.toFF.toAlgebra
  have := c.isFractionRing
  obtain ⟨⟨s,hs⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors c.S) f
  have ne := mem_nonZeroDivisors_iff_ne_zero.mp hs
  have := c.nontrivial_away ne
  refine ⟨s,ne,this,fun i => ?_⟩
  obtain ⟨t,ht⟩ := h i
  change c.toFF t = c.toFF s * f i at ht
  have e := DFunLike.congr_fun (c.toFF_res (c.away_le s))
  have u : IsUnit (res (c.away_le s) s) := by
    rw [res_away]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s
  obtain ⟨z,hz⟩ := u.dvd (a := res (c.away_le s) t)
  refine ⟨z, mul_left_cancel₀ (c.toFF_ne_zero ne) ?_⟩
  rw [← ht, ← e, ← e, RingHom.comp_apply, RingHom.comp_apply, hz, map_mul]

lemma extends_pt [LocallyOfFiniteType Y.scheme.hom] (y : Y.pts X.ff) :
    ∃ s : c.S, s ≠ 0 ∧ ∃ (_ : Nontrivial (c.away s).S) (z : Y.pt (c.away s).a),
      Y.map _ (c.away s).toFF_a z = y := by
  obtain ⟨d,hd⟩ := Y.exists_affChart_contains y
  obtain ⟨y,rfl⟩ := (d.contains_iff_range y).mp hd
  obtain ⟨n,x,hx⟩ := exists_generates d.finiteType
  obtain ⟨s,hs,hne,e⟩ := c.exists_away_range_toFF (evalCoords x y)
  obtain ⟨z,rfl⟩ := (hx.mem_range_map _ (c.away s).toFF_a (c.away s).toFF_injective y).mpr e
  exact ⟨s,hs,hne,d.hom.app _ z,(d.hom.naturality _ _ _).symm⟩

lemma coord_eta (s : c.S) : c.coord s X.eta = c.toFF s :=
  c.coord_of_contains c.contains_eta _

variable [AlgebraicGeometry.IsIntegral Y.scheme.left] {c} {u : X ⟶ Y} {d : Y.AffChart}
  [Nontrivial d.S]

lemma MapsTo.toFF (h : c.MapsTo u d) [IsDominant u.scheme.left] (t : d.S) :
    u.ffMap (d.toFF t) = c.toFF (h.map t) := by
  rw [← coord_eta, ← coord_eta, ← h.coord c.contains_eta]
  have e := d.coord_map d.contains_eta _ u.ffMap.comp_algebraMap t
  have eq : Y.map _ u.ffMap.comp_algebraMap Y.eta = u.app _ X.eta := u.map_ffMap
  rw [eq] at e
  exact e.symm

lemma MapsTo.dominant_iff (h : c.MapsTo u d) :
    IsDominant u.scheme.left ↔ Function.Injective h.map := by
  constructor
  · intro hu s t e
    apply d.toFF_injective
    apply u.ffMap.injective
    change u.ffMap (d.toFF s) = u.ffMap (d.toFF t)
    rw [h.toFF, h.toFF, e]
  · intro inj
    rw [dominant_iff_generic_eta]
    change Y.Generic (u.app _ X.eta)
    rw [← c.map_toFF, u.naturality, ← h.app_pt, map_map, d.generic_map_pt_iff]
    intro t
    apply isUnit_iff_ne_zero.mpr
    rw [RingHom.comp_apply]
    apply c.toFF_ne_zero
    rw [← map_zero h.map]
    exact inj.ne (mem_nonZeroDivisors_iff_ne_zero.mp t.prop)

end AffChart

/-! ## Extension from generic point to nonempty open -/

namespace OpenSub

variable (P : X.OpenSub) (h : P.contains X.eta)

include h in
lemma nonempty_of_eta : Nonempty P.obj.scheme.left :=
  ⟨P.obj.support (f := algebraMap R X.ff) ⟨X.eta,h⟩⟩

lemma contains_eta_iff :
    P.contains X.eta ↔ Nonempty P.obj.scheme.left := by
  refine ⟨P.nonempty_of_eta, ?_⟩
  rintro ⟨p⟩
  rw [contains_local, support_eta, ← opensRange_ι]
  exact (genericPoint_specializes (P.ι.scheme.left p)).mem_open
    P.ι.scheme.left.opensRange.isOpen ⟨_,rfl⟩

lemma integral [Nonempty P.obj.scheme.left] : AlgebraicGeometry.IsIntegral P.obj.scheme.left :=
  isIntegral_of_isOpenImmersion P.ι.scheme.left

lemma dominant [Nonempty P.obj.scheme.left] : IsDominant P.ι.scheme.left := by
  have := P.integral
  exact (dominant_iff_generic _).mpr (genericPoint_eq_of_isOpenImmersion _)

lemma ext_eta [IsSeparated Y.scheme.hom] {u v : P.obj ⟶ Y}
    (e : u.onPts X.ff ⟨X.eta,h⟩ = v.onPts X.ff ⟨X.eta,h⟩) : u = v := by
  have := P.nonempty_of_eta h
  have := P.integral
  have := P.dominant
  apply Sch.hom_ext_eta
  have lift : P.obj.mapPts P.ι.ffMap ⟨X.eta,h⟩ = P.obj.eta :=
    Subtype.ext P.ι.map_ffMap
  rw [← lift, u.onPts_mapPts, v.onPts_mapPts, e]

lemma ext_app_eta [IsSeparated Y.scheme.hom] {Q : X.OpenSub} (k : Q.contains X.eta)
    {u : P.obj ⟶ Y} {v : Q.obj ⟶ Y}
    (e : u.onPts X.ff ⟨X.eta,h⟩ = v.onPts X.ff ⟨X.eta,k⟩)
    {f : R →+* S} (x : X.pt f) (hp : P.contains x) (hq : Q.contains x) :
    u.app f ⟨x,hp⟩ = v.app f ⟨x,hq⟩ := by
  have eq : inclusion inf_le_left ≫ u = inclusion inf_le_right ≫ v :=
    (P ⊓ Q).ext_eta ((contains_inf ..).mpr ⟨h,k⟩) e
  exact congr($(eq).app f ⟨x,(contains_inf ..).mpr ⟨hp,hq⟩⟩)

end OpenSub

lemma exists_extend_eta [LocallyOfFiniteType Y.scheme.hom] (y : Y.pts X.ff) :
    ∃ (P : X.OpenSub) (h : P.contains X.eta) (u : P.obj ⟶ Y),
      u.onPts X.ff ⟨X.eta,h⟩ = y := by
  obtain ⟨c,_⟩ := X.exists_affChart_nontrivial
  obtain ⟨s,-,_,z,e⟩ := c.extends_pt y
  generalize c.away s = d at *
  let P := OpenSub.ofHom d.hom
  let i := OpenSub.isoOfHom d.hom
  let t : (spec d.a).pts X.ff := ⟨d.toFF,d.toFF_a⟩
  have h : P.contains X.eta := ⟨t,d.map_toFF⟩
  have eq : i.hom.onPts X.ff t = ⟨X.eta,h⟩ := Subtype.ext d.map_toFF
  refine ⟨P,h,i.inv ≫ Y.ofPt z, ?_⟩
  rw [← eq]
  simp only [NatHom.onPts, ← comp_app, Iso.hom_inv_id_assoc]
  exact e

/-! ## Regular and rational functions -/

lemma eval_eta_injective : Function.Injective (X.eval X.eta) := by
  let eval (f : X.Func) : X ⟶ (GS.Ga R).space :=
    ⟨fun _ x => X.eval x f, fun i h x => eval_map_apply i h x f⟩
  intro f g h
  have : IsSeparated (GS.Ga R).space.scheme.hom :=
    inferInstanceAs (IsSeparated (GS.Ga R).scheme.hom)
  have e : eval f = eval g := hom_ext_eta h
  exact func_ext (fun {_} _ {a} x => congr($(e).app a x))

lemma eval_pullFun_eta (u : X ⟶ Y) [AlgebraicGeometry.IsIntegral Y.scheme.left]
    [IsDominant u.scheme.left] (f : Y.Func) :
    X.eval X.eta (u.pullFun f) = u.ffMap (Y.eval Y.eta f) := by
  have e : u.app _ X.eta = Y.map _ u.ffMap.comp_algebraMap Y.eta := u.map_ffMap.symm
  rw [eval_pullFun, e, eval_map_apply]
  rfl

lemma exists_regular (r : X.ff) :
    ∃ (P : X.OpenSub) (h : P.contains X.eta) (f : P.obj.Func),
      P.obj.eval (f := algebraMap R X.ff) ⟨X.eta,h⟩ f = r := by
  have : LocallyOfFiniteType (GS.Ga R).space.scheme.hom :=
    inferInstanceAs (LocallyOfFiniteType (GS.Ga R).scheme.hom)
  obtain ⟨P,h,u,e⟩ := exists_extend_eta (Y := (GS.Ga R).space) (X := X) r
  obtain ⟨f,hf⟩ := P.obj.exists_func (fun x => u.app _ x) (fun _ _ _ => u.naturality _ _ _)
  exact ⟨P,h,f,(hf _).trans e⟩

lemma OpenSub.eval_eta_injective (P : X.OpenSub) (h : P.contains X.eta) :
    Function.Injective (P.obj.eval (f := algebraMap R X.ff) ⟨X.eta,h⟩) := by
  have := P.nonempty_of_eta h
  have := P.integral
  have := P.dominant
  intro f g e
  apply Sch.eval_eta_injective
  have lift : P.obj.map _ P.ι.ffMap.comp_algebraMap ⟨X.eta,h⟩ = P.obj.eta :=
    Subtype.ext P.ι.map_ffMap
  rw [← lift, eval_map_apply, eval_map_apply, e]

lemma AffChart.toFF_eval (c : X.AffChart) [Nontrivial c.S] (f : X.Func) :
    c.toFF (X.eval c.pt f) = X.eval X.eta f := by
  rw [← c.map_toFF, eval_map_apply]

lemma AffChart.eval_injective (c : X.AffChart) [Nontrivial c.S] :
    Function.Injective (X.eval c.pt) := by
  intro f g e
  apply eval_eta_injective
  rw [← c.toFF_eval, ← c.toFF_eval, e]

lemma domain_func : IsDomain X.Func :=
  Function.Injective.isDomain (X.eval X.eta) eval_eta_injective

lemma isFractionRing_func [X.Aff] :
    letI := (X.eval X.eta).toAlgebra
    IsFractionRing X.Func X.ff := by
  have iso : IsIso (X.probe X.gpt) := by
    apply (prop_probe_iff (MorphismProperty.isomorphisms _) _).mpr
    apply (isIso_scheme_iff _).mpr
    apply (isIso_iff_app _).mpr
    intro S _ f
    constructor
    · rintro ⟨i,hi⟩ ⟨j,hj⟩ e
      have m : X.eval (X.map i hi X.gpt) = X.eval (X.map j hj X.gpt) := congrArg _ e
      rw [eval_map, eval_map, eval_gpt] at m
      exact Subtype.ext m
    · exact fun x => ⟨⟨_, eval_over x⟩, map_eval_gpt x⟩
  let c : X.AffChart := ⟨X.Func, algebraMap R X.Func, X.gpt, inferInstance⟩
  have : IsDomain c.S := domain_func
  have e : X.eval X.eta = c.toFF := by
    ext f
    rw [← c.toFF_eval]
    change c.toFF (X.eval X.gpt f) = _
    rw [eval_gpt]
    rfl
  rw [e]
  exact c.isFractionRing

namespace NatHom

variable [AlgebraicGeometry.IsIntegral Y.scheme.left]
  (u : X ⟶ Y) [IsDominant u.scheme.left]

lemma lift_eta_of_degree_one (h : u.genericDegree = 1) :
    ∃ x : X.pts Y.ff, u.onPts Y.ff x = Y.eta ∧ X.mapPts u.ffMap x = X.eta := by
  let e := AlgEquiv.ofBijective u.ffMap ((genericDegree_one_iff u).mp h)
  have l : e.symm.toAlgHom.comp u.ffMap = AlgHom.id _ _ :=
    AlgHom.ext (fun _ => e.symm_apply_apply _)
  have r : u.ffMap.comp e.symm.toAlgHom = AlgHom.id _ _ :=
    AlgHom.ext (fun _ => e.apply_symm_apply _)
  refine ⟨X.mapPts e.symm.toAlgHom X.eta,?_,?_⟩
  · rw [onPts_mapPts, ← u.map_ffMap, mapPts_mapPts, l, mapPts_id]
  · rw [mapPts_mapPts, r, mapPts_id]

lemma exists_iso_of_degree_one [IsSeparated X.scheme.hom] [IsSeparated Y.scheme.hom]
    [LocallyOfFiniteType X.scheme.hom] (h : u.genericDegree = 1) :
    ∃ P : Y.OpenSub, P.contains Y.eta ∧ IsIso (P.restrict u) := by
  obtain ⟨x,hx,he⟩ := u.lift_eta_of_degree_one h
  obtain ⟨P,hP,v,hv⟩ := exists_extend_eta x
  have i₁ : v ≫ u = P.ι := P.ext_eta hP (by
    change u.onPts _ (v.onPts _ _) = Y.eta
    rw [hv,hx])
  have m : u.app _ X.eta = Y.map _ u.ffMap.comp_algebraMap Y.eta := u.map_ffMap.symm
  have hp : (P.pull u).contains X.eta := by
    change P.contains (u.app _ X.eta)
    rw [m]
    exact P.contains_map hP _ _
  have i₂ : P.restrict u ≫ v = (P.pull u).ι := by
    apply (P.pull u).ext_eta hp
    have e : (P.restrict u).onPts X.ff ⟨X.eta,hp⟩ =
        P.obj.mapPts u.ffMap ⟨Y.eta,hP⟩ :=
      Subtype.ext m
    change v.onPts _ ((P.restrict u).onPts _ _) = X.eta
    rw [e,v.onPts_mapPts,hv,he]
  obtain ⟨t,tv,ti⟩ := (P.restrict_square u).pb.exists_lift v (𝟙 P.obj)
    (by rw [i₁,Category.id_comp])
  refine ⟨P,hP,⟨t,?_,ti⟩⟩
  rw [← cancel_mono (P.pull u).ι, Category.id_comp, Category.assoc, tv, i₂]

end NatHom

end Sch

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
