module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Differential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Congruence.Congruence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface.Focal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Wing

/-!
# A comparison criterion for the Lie lattice and Tamagawa number

Smooth separated finite-type group model M of an abelian variety over a local field.
If every point (even after enlarging the DVR with the same uniformizer)
is integral up to a base translate, we apply the tangent criterion from
`Focal`, for the map to the Néron model. Thus we have computed its Lie lattice,
and get an open immersion. If moreover M has geometrically connected
special fiber, its integral points give precisely the points reducing
into the neutral component; thus we can compute the Tamagawa number.

Compare [Wing](../../Comparator/Elliptic/Wing.lean) and
[Tamagawa](../../Comparator/Elliptic/Tamagawa.lean).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Surface
open CategoryTheory AlgebraicGeometry IsLocalRing Function Common

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

local notation "O" => LocalInt F
local notation "ι" => algebraMap (LocalInt F) F

/-- All points are integral up to a constant translate. -/
private def Replete (M : GS (LocalInt F)) : Prop :=
  ∀ (D L : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Algebra D L] [IsFractionRing D L] (f : O →+* D),
    (maximalIdeal O).map f = maximalIdeal D →
    ∀ g : F →+* L, ∀ h : g.comp ι = (algebraMap D L).comp f, ∀ x,
      ∃ z t, M.map (algebraMap D L) rfl z + M.map g h t = x

private lemma iso_lie {M N : GS O} [M.IsSmooth] [N.IsSmooth] [N.Separated]
    (hm : Replete M) (hn : Surjective (N.extend O F))
    (u : M ⟶ N) [IsIso (u.bc ι)] : Bijective u.lie := by
  constructor
  · intro x y h
    apply M.lieBaseChange_injective ι (IsFractionRing.injective O F)
    apply (GS.lieEquiv (asIso (u.bc ι))).injective
    change (u.bc ι).lie _ = (u.bc ι).lie _
    rw [u.lie_baseChange,u.lie_baseChange,h]
  apply lie_surjective
  intro D _ _ _ f hf he y
  suffices ∀ (L : Type) [Field L] [Algebra D L] [IsFractionRing D L],
      ∃ b, ∃ t : N.pt (.id _), u.app f b + N.map f rfl t = y from this (FractionRing D)
  intro L _ _ _
  let a := algebraMap D L
  have ha : Injective a := IsFractionRing.injective ..
  have hai : Injective (a.comp f) := ha.comp hf
  obtain ⟨g,h⟩ : ∃ g : F →+* L, g.comp ι = a.comp f := by
    refine ⟨IsFractionRing.lift hai, RingHom.ext (fun x =>
      (RingHom.comp_apply ..).trans (IsFractionRing.lift_algebraMap hai x))⟩
  have hs : Surjective (u.app (a.comp f)) := by
    rw [← h]; exact (GS.isoPt (asIso (u.bc ι)) g).surjective
  obtain ⟨x,hx⟩ := hs (N.map a rfl y)
  obtain ⟨z,t,rfl⟩ := hm D L f he g h x
  rw [map_add,u.naturality,u.naturality] at hx
  obtain ⟨s,hs⟩ := hn (u.app _ t)
  refine ⟨z,s,N.map_injective_sep ha rfl ?_⟩
  erw [map_add,N.map_map]
  change N.map ι rfl _ = _ at hs
  erw [← hs, N.map_map] at hx
  erw [← hx]
  exact congrArg (_ + ·) (N.map_apply_congr s h.symm)

private lemma index_comp {G H J : Type} [AddGroup G] [AddGroup H] [AddGroup J]
    (a : G →+ H) (b : H →+ J) (hb : Bijective b) :
    (b.comp a).range.index = a.range.index := by
  rw [AddMonoidHom.range_comp, ← AddSubgroup.index_comap_of_surjective _ hb.surjective,
    AddSubgroup.comap_map_eq_self_of_injective hb.injective]

open Comparator.Elliptic

private lemma special_index {M N : GS O} [M.IsSmooth] [M.FiniteType]
    [(M.bc (residue O)).GeomConnected] [N.IsSmooth] [N.FiniteType]
    (hn : Bijective (N.extend O F))
    (u : M ⟶ N) [IsIso (u.bc ι)] [IsOpenImmersion u.scheme.left] :
    ((N.bc (residue O)).neutralι.onPts (LocalRes F)).range.index =
    (M.extend O F).range.index := by
  let j := residue O
  have : IsOpenImmersion (u.bc j).scheme.left :=
    GS.prop_bc (@IsOpenImmersion) u inferInstance j
  obtain ⟨e,he⟩ := onto_neutral (u.bc j)
  let r : N.pts O →+ (N.bc j).pts (LocalRes F) := N.map j (g := j) rfl
  have hr : Surjective r := by
    obtain ⟨π,hπ⟩ := LocalFld.exists_uniformizer F
    have := isAdicComplete_principal_localInt π (by
      rintro h; rw [h,map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm)
      ((LocalFld.val_lt_one F).mp (by rw [hπ, ← WithZero.exp_zero,WithZero.exp_lt_exp]; decide))
    exact Neron.Congruence.residue_surjective _ π ((LocalFld.span_eq_maximalIdeal F).mpr hπ)
  have comm : (u.app ι).comp (M.extend O F) = (N.extend O F).comp (u.onPts O) :=
    AddMonoidHom.ext (fun x => u.naturality ι rfl x)
  have hu : Bijective (u.app ι) := (GS.isoPt (asIso (u.bc ι)) (.id _)).bijective
  rw [← AddSubgroup.index_comap_of_surjective _ hr, ← index_comp _ _ hu, comm,index_comp _ _ hn]
  exact congrArg AddSubgroup.index (AddSubgroup.ext (range_iff u j e he)).symm

private theorem Replete.compare {M : GS O} [M.IsSmooth] [M.FiniteType] [M.Separated]
    [(M.bc (residue O)).GeomConnected] (hm : Replete M)
    (A : AV F) (e : M.bc ι ≅ A.toGS) :
    A.localTamagawa = (M.extend O F).range.index ∧
    ∀ x, x ∈ A.localLie ↔ ∃ v, e.hom.lie (M.lieBaseChange ι v) = x := by
  let N := A.localNeron
  obtain ⟨u,hu⟩ := (A.localNeron_spec.ump_gs M inferInstance).surjective e.hom
  change u.bc ι ≫ N.generic = e.hom at hu
  have hn : Bijective (N.scheme.extend O F) :=
    ((GS.isoPt (asIso N.generic) (.id _)).bijective.of_comp_iff' _).mp
      A.localNeron_spec.bijective_points
  have : IsIso (u.bc ι ≫ N.generic) := by rw [hu]; infer_instance
  have : IsIso (u.bc ι) := IsIso.of_isIso_comp_right _ N.generic
  have hl := iso_lie hm hn.surjective u
  have := open_of_lie (IsFractionRing.injective O F) u hl
  refine ⟨special_index hn u, fun x => ?_⟩
  have comm (v) : N.lie (u.lie v) = e.hom.lie (M.lieBaseChange ι v) := by
    change N.generic.lie (N.scheme.lieBaseChange ι _) = _
    rw [← u.lie_baseChange, ← hu]
    rfl
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨v,rfl⟩ := hl.surjective y
    exact ⟨_,(comm _).symm⟩
  · rintro ⟨v,rfl⟩; exact ⟨_,comm _⟩

open Cubic Comparator.Elliptic.Y P6.Star

/-- Computed local Tamagawa number and Lie lattice. -/
@[expose] public def Fees (V : WeierstrassCurve F) [V.IsElliptic] (c : ℕ) : Prop :=
  (ec V).localTamagawa = c ∧ ∀ x, x ∈ (ec V).localLie ↔ ‖dt V x‖ ≤ 1

private theorem Replete.cubic (W : WeierstrassCurve O)
    [(W.map ι).IsElliptic] (hm : Replete (sm W)) :
    Fees (W.map ι) ((sm W).extend O F).range.index := by
  let V := W.map ι
  let e : (sm W).bc ι ≅ grp V := upgrade V
  obtain ⟨ht,h⟩ := hm.compare (ec V) e
  have ed : e.hom.lie (ds V) = dg V := by
    ext1
    change (upgrade V).hom.app _ (ds V).val = _
    rw [upgrade_hom]
    exact (on_ds V).unq (on_dg V)
  have ha (a : O) :
      dt V (e.hom.lie ((sm W).lieBaseChange ι (a • ds W))) = -ι a := by
    rw [map_smulₛₗ,ds_bc,map_smul,ed,map_smul,dt_dg,smul_eq_mul,mul_neg_one]
  refine ⟨ht,fun x => (h x).trans ?_⟩
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨a,rfl⟩ := exists_smul_ds W v
    erw [ha a,norm_neg]
    exact a.prop
  · intro hx
    let a : O := ⟨-dt V x, (norm_neg _).trans_le hx⟩
    exact ⟨a • ds W, (dt V).injective ((ha _).trans (neg_neg _))⟩

end BSD.P5.Surface


namespace BSD.P5.Surface
open Function IsLocalRing Common Cubic P6.Star

private lemma translate {L : Type} [Field L] {V : WeierstrassCurve L} [V.IsElliptic]
    {u v : L} (h : V = form u v) (P T : Point V) (hp : P ≠ 0)
    (ht : ∃ e, T = Point.affine u 0 e) (hn : P + T ≠ 0) :
    (x P - u) * (x (P + T) - u) = u * (u - v) := by
  subst V
  have ht0 : T ≠ 0 := by
    obtain ⟨e,rfl⟩ := ht
    rw [Point.zero_eq_origin]
    exact Point.affine_ne_origin _ _ e
  have tx : x T = u := by obtain ⟨e,rfl⟩ := ht; exact x_affine ..
  have ty : y T = 0 := by obtain ⟨e,rfl⟩ := ht; exact y_affine ..
  have hne : x P ≠ x T := by
    intro he
    apply hn
    rcases (x_eq_iff hp ht0).mp he with rfl|rfl
    · rw [dup_zero_iff ht0, ty]; simp [form]
    · exact neg_add_cancel _
  let m := (y P - y T) / (x P - x T)
  have hm : m * (x P - x T) = y P - y T := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  obtain ⟨_,ha,_⟩ := chord m hp ht0 hne hm
  rw [tx,ty,sub_zero] at hm
  rw [tx] at hne ha
  change x (P + T) = m^2 + 0*m - (-(u+v)) - x P - u at ha
  rw [ha]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  have he := (equation_form ..).mp (equation hp)
  rw [← hm] at he
  linear_combination he

private lemma double_root {k : Type} [Field k] {u a b : k} (hu : u ≠ 0)
    (e : (form u u).toAffine.Equation a b) :
    (form u u).toAffine.Nonsingular a b ↔ a ≠ u := by
  rw [WeierstrassCurve.Affine.nonsingular_iff',and_iff_right e]
  have eq := (equation_form ..).mp e
  have ed : 0 - (3*a^2 + 2*(-(u+u))*a + u*u) = -(a-u)*(3*a-u) := by ring
  simp only [form,ed,zero_mul,add_zero]
  constructor
  · rintro h rfl
    have : b = 0 := by simpa using eq
    simp [this] at h
  · intro h
    by_cases ha : 3*a-u=0
    · right
      have h₁ : a ≠ 0 := by rintro rfl; simp [hu] at ha
      have h₂ : (2:k) ≠ 0 := by intro h'; apply h; linear_combination ha - a*h'
      have hb := (show b^2 ≠ 0 from eq.symm ▸
        mul_ne_zero (mul_ne_zero h₁ (sub_ne_zero.mpr h)) (sub_ne_zero.mpr h))
      exact mul_ne_zero h₂ (by simpa using hb)
    · exact .inl (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h)) ha)

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "ι" => algebraMap R K

private lemma lifts (W : WeierstrassCurve R) :
    Bijective (fun Q : Point W => Q.map ι rfl) :=
  (space W).map_bijective_valuation (a := .id _) (b := ι) rfl

private lemma good (W : WeierstrassCurve R) [W.IsElliptic] :
    Surjective ((sm W).extend R K) := by
  intro P
  obtain ⟨Q,hQ⟩ := (lifts W).surjective P.val
  exact ⟨⟨Q,Point.regular_of_isElliptic Q⟩,SmPoint.ext hQ⟩

section Collision
variable {W : WeierstrassCurve R} {u v : R}
  (hw : W = form u v) (hu : IsUnit u) (he : maximalIdeal R = Ideal.span {u-v})

include hw hu he

private lemma regular {a b : R} (e : W.toAffine.Equation a b) :
    (Point.affine _ _ e).Regular ↔ ¬ u-v ∣ a-u := by
  have hh : W.map (residue R) = form (residue R u) (residue R u) := by
    have h : residue R u = residue R v := by
      rw [← sub_eq_zero, ← map_sub,residue_eq_zero_iff,he,Ideal.mem_span_singleton]
    rw [hw,map_form,h]
  rw [← Point.regular_map_iff _ _ hh,Point.map_affine,Point.regular_affine]
  refine (double_root ((hu.map _).ne_zero) ?_).trans ?_
  · rw [← hh]; exact e.map _
  · rw [Ne, ← sub_eq_zero, ← map_sub,residue_eq_zero_iff,he,Ideal.mem_span_singleton]

private lemma singular (P : (sm W).pts K)
    (hp : P ∉ ((sm W).extend R K).range) :
    P ≠ 0 ∧ ∃ c : R, x P.val - ι u = ι ((u-v)*c) := by
  refine ⟨?_,?_⟩
  · rintro rfl; exact hp (zero_mem _)
  obtain ⟨Q,hQ⟩ := (lifts W).surjective P.val
  change Q.map ι rfl = _ at hQ
  have hn : ¬ Q.Regular := fun h => hp ⟨⟨Q,h⟩,SmPoint.ext hQ⟩
  have : (Plane.xy.chart W).contains (f := .id _) Q := by
    rw [← (Plane.xy.chart W).contains_map_local_iff _ (residue R) rfl, Plane.xy_contains]
    refine (Point.cases_field _).resolve_left ?_
    intro h
    change Q.map (residue R) rfl = _ at h
    apply hn
    rw [← Point.regular_map_iff _ (residue R) rfl,h]
    exact Point.regular_origin _
  obtain ⟨a,b,e,rfl⟩ := (Plane.xy_contains ..).mp this
  change W.toAffine.Equation a b at e
  change ¬ (Point.affine _ _ e).Regular at hn
  rw [regular hw hu he,not_not] at hn
  obtain ⟨c,hc⟩ := hn
  refine ⟨c,?_⟩
  change (Point.affine _ _ e).map ι rfl = _ at hQ
  rw [← hQ,Point.map_affine,x_affine, ← map_sub,hc]

variable [(W.map (algebraMap R K)).IsElliptic]

omit hw hu he [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private lemma neZero {P : (sm W).pts K} (hp : P ≠ 0) : P.val ≠ 0 :=
  fun h => hp (SmPoint.ext (h.trans (val_zero_eq_zero _).symm))

private lemma coset (T : (sm W).pts K) (ht : ∃ e, T.val = Point.affine (ι u) 0 e) :
    ∀ P, P ∈ ((sm W).extend R K).range ∨
      P + T ∈ ((sm W).extend R K).range := by
  intro P
  by_contra! h
  obtain ⟨hp,c,hc⟩ := singular hw hu he P h.1
  obtain ⟨hq,d,hd⟩ := singular hw hu he (P+T) h.2
  have hadd : (P+T).val = P.val + T.val := val_add ..
  have hx := translate (hw ▸ map_form ..) P.val T.val (neZero hp) ht
    (by rw [← hadd]; exact neZero hq)
  rw [← hadd,hc,hd, ← map_sub, ← map_mul, ← map_mul] at hx
  have hi := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr he
  have hy : u = (u-v)*(c*d) := by
    apply mul_right_cancel₀ hi.ne_zero
    rw [← IsFractionRing.injective R K hx]
    ring
  exact hi.not_isUnit (isUnit_of_dvd_unit ⟨_,hy⟩ hu)

private lemma collision_index :
    ∃ T : (sm W).pts K, (∃ e, T.val = Point.affine (ι u) 0 e) ∧
      ((sm W).extend R K).range.index = 2 := by
  let Q : Point W := .affine u 0 (by rw [hw,equation_form]; simp)
  let T : (sm W).pts K := ⟨Q.map ι rfl,Point.regular_of_isElliptic _⟩
  have ht : ∃ e, T.val = Point.affine (ι u) 0 e := by
    rw [← map_zero ι]
    exact ⟨_,Point.map_affine ι rfl ..⟩
  have hn : T ∉ ((sm W).extend R K).range := by
    rintro ⟨P,hP⟩
    have hx : P.val = Q := (lifts W).injective (congrArg Subtype.val hP)
    have hQ : Q.Regular := hx ▸ P.prop
    exact (regular hw hu he _).mp hQ (by simp)
  refine ⟨T,ht,AddSubgroup.index_eq_two_iff.mpr ⟨T,fun P => ?_⟩⟩
  rw [xor_iff_not_iff, not_iff]
  constructor
  · exact (coset hw hu he T ht P).resolve_right
  · exact fun hp hq => hn (by simpa using sub_mem hq hp)

end Collision

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

public lemma fees_good (W : WeierstrassCurve (LocalInt F)) [W.IsElliptic] :
    Fees (W.map (algebraMap (LocalInt F) F)) 1 := by
  have rep : Replete (sm W) := by
    intro D L _ _ _ _ _ _ f _ g h P
    obtain ⟨z,hz⟩ := good (K := L) (W.map f) P
    exact ⟨z,0,by rw [map_zero,add_zero]; exact hz⟩
  have hi : ((sm W).extend (LocalInt F) F).range.index = 1 :=
    AddSubgroup.index_eq_one.mpr (AddMonoidHom.range_eq_top.mpr (good W))
  rw [← hi]
  exact Replete.cubic W rep

public lemma fees_collision (W : WeierstrassCurve (LocalInt F))
    [(W.map (algebraMap (LocalInt F) F)).IsElliptic] {u v : LocalInt F}
    (hw : W = form u v) (hu : IsUnit u)
    (he : maximalIdeal (LocalInt F) = Ideal.span {u-v}) :
    Fees (W.map (algebraMap (LocalInt F) F)) 2 := by
  obtain ⟨T,⟨e,ht⟩,hi⟩ := collision_index (K := F) hw hu he
  rw [← hi]
  apply Replete.cubic
  intro D L _ _ _ _ _ _ f hm g h P
  let Y := W.map f
  let i := algebraMap (LocalInt F) F
  let a := algebraMap D L
  have yh : (W.map i).map g = Y.map a := map_triangle W h
  have : (Y.map a).IsElliptic := yh ▸ (by infer_instance)
  have yw : Y = form (f u) (f v) := by rw [← map_form, ← hw]
  rw [he,Ideal.map_span,Set.image_singleton,map_sub] at hm
  let S : (sm Y).pts L := (sm W).map g h T
  have hs : ∃ d, S.val = Point.affine (a (f u)) 0 d := by
    change ∃ d, T.val.map g yh = _
    rw [ht]
    have hgu : g (i u) = a (f u) := DFunLike.congr_fun h u
    rw [← hgu, ← map_zero g]
    exact ⟨_,Point.map_affine g yh ..⟩
  rcases coset yw (hu.map f) hm.symm S hs P with ⟨z,hz⟩ | ⟨z,hz⟩
  · exact ⟨z,0,by rw [map_zero,add_zero]; exact hz⟩
  refine ⟨z,-T,?_⟩
  rw [map_neg, ← sub_eq_add_neg,sub_eq_iff_eq_add]
  exact hz

end BSD.P5.Surface

end OAI.NumberTheory.BirchSwinnertonDyer
