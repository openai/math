module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.DivisorMax
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Properties

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace ModelExtension

open CategoryTheory AlgebraicGeometry Sch
open scoped nonZeroDivisors

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
variable {X : Sch R} [AlgebraicGeometry.IsIntegral X.scheme.left]

/-- A version of the generic point over K. -/
structure Center (X : Sch R) [AlgebraicGeometry.IsIntegral X.scheme.left]
    (K : Type) [Field K] [Algebra R K] where
  base : K →+* X.ff
  w : algebraMap R X.ff = base.comp (algebraMap R K)
  point : (X.bc (algebraMap R K)).pt base
  match_pt : X.map (.id X.ff) w X.eta = point

namespace Center

variable (c : Center X K) {S : Type} [CommRing S] [IsFractionRing R K]

local notation "Y" => X.bc (algebraMap R K)

lemma through {f : K →+* S} [IsLocalRing S] (x : (Y).pt f) :
    ∃ (p : X.scheme.left) (j : X.stalk p →+* S)
      (h : j.comp (algebraMap R _) = f.comp (algebraMap R K)),
      X.map j h (X.localPt p) = x ∧
      ∃ (g : K →+* X.stalk p) (y : (Y).pt g)
        (hy : (X.stalkFF p).toRingHom.comp g = c.base) (hj : j.comp g = f),
        (Y).map _ hy y = c.point ∧ (Y).map j hj y = x := by
  let p := X.support (f := f.comp (algebraMap R K)) x
  obtain ⟨j,h,k,hj⟩ := exists_map_localPt_of_eq (show X.support _ = p from rfl)
  have unit (r : R⁰) : IsUnit (algebraMap R (X.stalk p) r) := by
    rw [← isUnit_map_iff j,← RingHom.comp_apply,h]
    exact (IsLocalization.map_units K r).map f
  let g : K →+* X.stalk p := IsLocalization.lift unit
  have w : algebraMap R _ = g.comp (algebraMap R K) := (IsLocalization.lift_comp _).symm
  refine ⟨p,j,h,k,g,X.map (.id _) w (X.localPt p),
    IsLocalization.ringHom_ext R⁰ (by
      rw [RingHom.comp_assoc,←w,←c.w]
      exact (X.stalkFF p).comp_algebraMap),
    IsLocalization.ringHom_ext R⁰ (by rw [RingHom.comp_assoc,←w,h]),?_,?_⟩
  · rw [← c.match_pt, ← X.map_stalkFF p]
    simp only [bc, mapPts, map_map, RingHom.comp_id]
    rfl
  · simpa only [bc,map_map,RingHom.comp_id] using! k

lemma hom_ext {Z : Sch K} [IsSeparated Z.scheme.hom]
    {u v : Y ⟶ Z} (h : u.app _ c.point = v.app _ c.point) : u = v := by
  apply Sch.hom_ext_local
  intro S _ _ f x
  obtain ⟨p,j,_,_,g,y,hy,hj,e,k⟩ := c.through x
  have a : u.app g y = v.app g y :=
    Z.map_injective_sep (i := (X.stalkFF p).toRingHom) (X.stalkFF_injective p) hy
      (by rw [←u.naturality,←v.naturality,e,h])
  rw [←k,u.naturality,v.naturality,a]

open LineBundle

variable {I : Type} [Finite I]

include c in
lemma picard [IsNoetherianRing R] [LocallyOfFiniteType X.scheme.hom]
    [∀ p, UniqueFactorizationMonoid (X.stalk p)]
    {L : LineBundle Y} {s : I → L.Section} (hs : Generated s) :
    ∃ M : LineBundle X, L.cl = (M.bc (algebraMap R K)).cl := by
  let α : (L.fiber c.point).Frame := Classical.ofNonempty
  let a i := α.coord ((s i).app c.point)
  have ha : ∃ i, a i ≠ 0 := by
    obtain ⟨i,h⟩ := hs.field c.point
    exact ⟨i,(map_ne_zero_iff _ α.coord.injective).mpr h⟩
  obtain ⟨M,t,β,he,optimal⟩ := optimal_sections a ha
  have ht : Generated (fun i => (t i).bc (algebraMap R K)) := by
    apply Generated.of_field
    intro F _ f x
    obtain ⟨p,j,h,k,g,y,hy,_,e,_⟩ := c.through x
    obtain ⟨i,hi⟩ := hs.exists_spansAt y
    have hi' : a i ≠ 0 := (map_ne_zero_iff _ α.coord.injective).mpr
      ((Section.spansAt_field ..).mp (hi.map _ hy e))
    refine ⟨i, (Section.spansAt_field ..).mp (?_ : (t i).SpansAt _)⟩
    apply Section.SpansAt.map _ _ h k
    apply ((t i).mem_basicOpen _).mp
    apply (OpenSub.contains_localPt _).mpr
    apply optimal p i hi'
    intro l
    obtain ⟨r,hr⟩ := hi ((s l).app y)
    refine ⟨r,(eq_div_iff hi').mpr ?_⟩
    have b := congrArg (L.map _ hy e) hr
    rw [LineMod.Trans.map_smul,Section.naturality,Section.naturality] at b
    have z := congrArg α.coord b
    rw [map_smul] at z
    exact z
  let U := M.map (.id _) c.w c.match_pt
  have eq : hs.toPS = ht.toPS := by
    apply c.hom_ext
    apply PS.Point.Coords.unique (hs.coords_toPS ⟨_,α⟩)
    have hc i : α.coord ((s i).app c.point) =
        (U.frame β).coord (((t i).bc (algebraMap R K)).app c.point) :=
      (he i).trans <| (U.coord β _).trans (congrArg _ ((t i).naturality _ _ _))
    change PS.Point.Coords _ (fun i => α.coord ((s i).app c.point))
    simp_rw [hc]
    exact ht.coords_toPS ⟨_,U.frame β⟩
  exact ⟨M,(cl_eq.mpr ⟨hs.iso⟩).symm.trans
    (eq.symm ▸ (cl_eq.mpr ⟨ht.iso⟩) : _ )⟩

lemma section_ext {L : LineBundle Y} {s t : L.Section}
    (h : s.app c.point = t.app c.point) : s = t := by
  apply Section.ext_local
  intro S _ _ f x
  obtain ⟨p,j,_,_,g,y,hy,hj,e,k⟩ := c.through x
  have a : s.app y = t.app y :=
    (L.map _ hy e).injective_of_injective (X.stalkFF_injective p)
      (by rw [s.naturality,t.naturality,h])
  rw [← s.naturality _ hj k,← t.naturality _ hj k,a]

variable {L : LineBundle X}

omit [IsFractionRing R K] in
include c in
lemma section_injective : Function.Injective (L.bcSection (algebraMap R K)) := by
  intro s t h
  apply Section.ext_eta
  apply (L.map (.id _) c.w c.match_pt).injective_of_injective (Function.injective_id)
  erw [s.naturality,t.naturality]
  exact congr($(h).app c.point)

private lemma clear_local (p : X.scheme.left)
    (s : (L.bc (algebraMap R K)).Section) (x : L.fiber X.eta)
    (hx : L.map (.id _) c.w c.match_pt x = s.app c.point) :
    ∃ r : R⁰, RegularAt (algebraMap R X.ff r • x) p := by
  let f := algebraMap R (X.stalk p)
  let M := R⁰.map f
  let i := algebraMap (X.stalk p) (Localization M)
  have h₁ (r : R⁰) : IsUnit ((i.comp f) r) :=
    IsLocalization.map_units (Localization M) (⟨f r,_,r.2,rfl⟩ : M)
  let g : K →+* Localization M := IsLocalization.lift h₁
  have hi : i.comp (algebraMap R _) = g.comp (algebraMap R K) :=
    (IsLocalization.lift_comp h₁).symm
  let b := (X.stalkFF p).toRingHom
  have e : b.comp f = c.base.comp (algebraMap R K) :=
    ((X.stalkFF p).comp_algebraMap).trans c.w
  have h₂ (m : M) : IsUnit (b m) := by
    obtain ⟨_,r,hr,rfl⟩ := m
    change IsUnit ((b.comp f) r)
    rw [e]; exact (IsLocalization.map_units K (⟨r,hr⟩ : R⁰)).map c.base
  let j : Localization M →+* X.ff := IsLocalization.lift h₂
  have ej : j.comp i = b := IsLocalization.lift_comp _
  have hj : j.comp g = c.base := IsLocalization.ringHom_ext R⁰ (by
    rw [RingHom.comp_assoc,←hi,←RingHom.comp_assoc,ej]; exact e)
  have hw : j.comp (g.comp (algebraMap R K)) = c.base.comp (algebraMap R K) := by
    rw [← RingHom.comp_assoc,hj]
  let y : (Y).pt g := X.map i hi (X.localPt p)
  have hy : X.map j hw y = c.point := by
    unfold y
    rw [X.map_map]
    simp only [ej]
    rw [← c.match_pt,← X.map_stalkFF p]
    exact (X.map_map _ (X.stalkFF p).comp_algebraMap (.id _) c.w _).symm
  let u : (L.fiber (X.localPt p)).Frame := Classical.ofNonempty
  let v := (L.map i hi (x := X.localPt p) rfl).frame u
  obtain ⟨⟨a,r⟩,h⟩ := IsLocalization.surj M (v.coord (s.app y))
  obtain ⟨_,r,hr,rfl⟩ := r
  have ha : L.map i hi (x := X.localPt p) rfl (a • u.val) = i (f r) • s.app y := by
    rw [LineMod.Trans.map_smul]
    apply (v.eq_coord_iff _ _).mp
    rw [map_smul,smul_eq_mul,mul_comm]
    exact h.symm
  have hk := congrArg (L.map j hw hy) ha
  rw [(L.map j hw hy).map_smul] at hk
  have hw' : j (i (f r)) = algebraMap R X.ff r :=
    (DFunLike.congr_fun ej (f r)).trans ((X.stalkFF p).commutes r)
  have ns : L.map j hw hy (s.app y) = s.app c.point := s.naturality j hj hy
  rw [hw',ns,L.map_map] at hk
  refine ⟨⟨r,hr⟩,a • u.val,(L.map (.id _) c.w c.match_pt).injective_of_injective
    Function.injective_id ?_⟩
  erw [LineMod.Trans.map_smul _ _ x,hx,germFF,L.map_map]
  exact (map_congr_ring ej.symm _).trans hk

include c in
lemma clear [QuasiCompact X.scheme.hom] (s : (L.bc (algebraMap R K)).Section) :
    ∃ r : R⁰, ∃ t, L.bcSection (algebraMap R K) t = algebraMap R K r • s := by
  let f := L.map (.id _) c.w c.match_pt
  obtain ⟨x,hx⟩ : ∃ x, f x = s.app c.point := by
    let u : L.RFrame := Classical.ofNonempty
    obtain ⟨a,h⟩ := (f.frame u).2 (s.app c.point)
    exact ⟨a • u.val, (f.map_smul _ _).trans h⟩
  have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
  obtain ⟨d,hd⟩ := isCompact_univ.elim_finite_subcover _
    (fun r : R⁰ => isOpen_regularAt (algebraMap R X.ff r • x))
    (fun p _ => Set.mem_iUnion.mpr (c.clear_local p s x hx))
  let r := ∏ a ∈ d, a
  have reg (p) : RegularAt (algebraMap R X.ff r • x) p := by
    obtain ⟨a,ha,y,hy⟩ := Set.mem_iUnion₂.mp (hd (Set.mem_univ p))
    obtain ⟨b,hb⟩ : a ∣ r := Finset.dvd_prod_of_mem id ha
    refine ⟨algebraMap R (X.stalk p) b • y, ?_⟩
    rw [LineMod.Trans.map_smul,hy,hb,mul_comm a,Submonoid.coe_mul,map_mul,mul_smul]
    exact congrArg (· • _) ((X.stalkFF p).commutes b)
  obtain ⟨t,ht⟩ := exists_section_iff.mpr reg
  refine ⟨r,t,c.section_ext ?_⟩
  rw [Section.smul_app]
  refine (t.naturality (.id _) c.w c.match_pt).symm.trans ?_
  erw [ht, f.map_smul,hx, RingHom.id_apply, c.w]
  rfl

end Center
end ModelExtension
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
