module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalSection
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.LineBaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

set_option autoImplicit false

namespace ModelExtension

open AlgebraicGeometry CategoryTheory IsLocalRing

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {π : R}

variable {X : Sch R}

/- A local point over R/π factors through a local domain, by smoothness. -/
omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma domain_factor [Smooth X.scheme.hom]
    {k S : Type} [Field k] [CommRing S] [IsLocalRing S]
    (a : R →+* k) (b : k →+* S) (ha : a π = 0)
    {f : R →+* S} (e : b.comp a = f) (x : X.pt f) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsLocalRing D) (g : R →+* D) (z : X.pt g)
      (i : D →+* S) (hi : i.comp g = f),
      X.map i hi z = x ∧ IsLocalHom i ∧ IsDomain D ∧ g π = 0 := by
  subst f
  have : Smooth (X.bc a).scheme.hom :=
    MorphismProperty.of_isPullback (P := @Smooth) (X.isPullback_bc a) inferInstance
  let p := (X.bc a).support (f := b) x
  obtain ⟨i,hi,m,h⟩ := Sch.exists_map_localPt_of_eq (X := X.bc a) (x := x) (p := p)
    (f := b) rfl
  refine ⟨_,_,inferInstance,(algebraMap k _).comp a,(X.bc a).localPt p,i,?_,m,h,
    (SmoothIntegral.normal_stalk (X.bc a).scheme.hom p).1, ?_⟩
  · rw [← RingHom.comp_assoc,hi]
  · rw [RingHom.comp_apply,ha,map_zero]

private lemma stalk_special [Smooth X.scheme.hom] (hp : Prime π) (p : X.scheme.left)
    (h : ¬ IsUnit (algebraMap R (X.stalk p) π)) :
    ∃ (k : Type) (_ : Field k) (i : X.stalk p →+* k),
      ∀ r, i r = 0 ↔ algebraMap R (X.stalk p) π ∣ r := by
  let P := Ideal.span {π}
  have : P.IsMaximal := ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp hp.ne_zero)
  let := Ideal.Quotient.field P
  have e : Ideal.Quotient.mk P π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr dvd_rfl)

  let J := Ideal.span {algebraMap R (X.stalk p) π}
  have hJ : J ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp h
  let q := Ideal.Quotient.mk J
  have : Nontrivial (_ ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
  have : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have : IsLocalRing (_ ⧸ J) := IsLocalRing.of_surjective q Ideal.Quotient.mk_surjective
  let f := q.comp (algebraMap R _)
  have : P ≤ RingHom.ker f := (Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl))
  obtain ⟨D,_,_,g,z,i,hi,iz,_,_,hz⟩ := domain_factor _ _ e
    (Ideal.Quotient.lift_comp_mk P f (fun _ h => this h)) (X.map q rfl (X.localPt p))
  have hzp : X.support z = p := by
    rw [← Sch.support_map i hi z, iz, Sch.support_map, Sch.support_localPt]
  obtain ⟨j,hj,m,-⟩ := Sch.exists_map_localPt_of_eq hzp
  rw [← m,X.map_map] at iz
  have eq := X.localPt_inj p iz
  refine ⟨FractionRing D,_,(algebraMap D _).comp j, fun r => ?_⟩
  rw [RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective D (FractionRing D))]
  constructor
  · intro hr
    have : q r = 0 := by rw [← eq,RingHom.comp_apply,hr,map_zero]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)
  · intro hr
    have := map_dvd j hr
    rw [← RingHom.comp_apply,hj,hz,zero_dvd_iff] at this
    exact this

open LineBundle

variable [AlgebraicGeometry.IsIntegral X.scheme.left] [Smooth X.scheme.hom]
  {L : LineBundle X}

/-- A section vanishing on the special fibre is divisible by π. -/
lemma vertical_divisible (hp : Prime π)
    (hne : algebraMap R X.ff π ≠ 0) (s : L.Section)
    (h : ∀ {k : Type} [Field k] {f : R →+* k}, f π = 0 →
      ∀ x : X.pt f, s.app x = 0) :
    ∃ t : L.Section, s = π • t := by
  let z := (algebraMap R X.ff π)⁻¹ • s.app X.eta
  have he : s.app X.eta = (algebraMap R X.ff π) • z := (smul_inv_smul₀ hne _).symm
  suffices ∀ p, RegularAt z p by
    obtain ⟨t,ht⟩ := exists_section_iff.mpr this
    exact ⟨t, Section.ext_eta (by rw [he,← ht]; rfl)⟩

  intro p
  let e : (L.fiber (X.localPt p)).Frame := Classical.ofNonempty
  let r := e.coord (s.app (X.localPt p))
  have : algebraMap R (X.stalk p) π ∣ r := by
    by_cases hu : IsUnit (algebraMap R (X.stalk p) π)
    · exact hu.dvd
    obtain ⟨k,_,i,hi⟩ := stalk_special hp p hu
    apply (hi r).mp
    unfold r
    rw [(L.map i rfl rfl).coord,s.naturality,
      h ((hi _).mpr dvd_rfl),map_zero]
  obtain ⟨a,ha⟩ := this
  rw [regularAt_iff_coord z e]
  refine ⟨a, ?_⟩
  have t := congrArg (rationalCoord e) ((s.germFF_app p).trans he)
  unfold r at ha
  rw [rationalCoord_germFF,map_smul,ha,map_mul,AlgHom.commutes] at t
  exact mul_left_cancel₀ hne t

variable {k : Type} [Field k] {f : R →+* k}

private lemma stalk_dvd (hp : Prime π) (hne : algebraMap R X.ff π ≠ 0)
    {p : X.scheme.left} (i : X.stalk p →+* k) [IsLocalHom i]
    (hi : i (algebraMap R (X.stalk p) π) = 0)
    {r : X.stalk p} (hr : i r = 0)
    {c : R} (hc : c ≠ 0) (hd : r ∣ algebraMap R (X.stalk p) c) :
    algebraMap R (X.stalk p) π ∣ r := by
  have hu : ¬ IsUnit (algebraMap R (X.stalk p) π) := fun h => (h.map i).ne_zero hi
  have hP : Prime (algebraMap R (X.stalk p) π) := by
    refine ⟨?_,hu,?_⟩
    · intro e
      exact hne (by rw [← (X.stalkFF p).commutes, e,map_zero])
    · obtain ⟨k',_,j,hj⟩ := stalk_special hp p hu
      simp [← hj]
  obtain ⟨n,d,h,rfl⟩ := WfDvdMonoid.max_power_factor hc hp.irreducible
  have h := ((hp.irreducible.coprime_iff_not_dvd.mpr h).map (algebraMap R (X.stalk p))).map i
  rw [hi,isCoprime_zero_left] at h
  rw [map_mul,map_pow,(isUnit_of_map_unit i _ h).dvd_mul_right,dvd_prime_pow hP] at hd
  obtain ⟨_ | m,-,he⟩ := hd
  · rw [_root_.pow_zero] at he
    exact ((he.isUnit_iff.mpr isUnit_one).map i).ne_zero hr |>.elim
  · exact dvd_trans (dvd_pow_self _ m.succ_ne_zero) he.symm.dvd

/-- Vertical zero sets spread to a neighbourhood in the fibre. Local-ring form. -/
private lemma spread_aux (hp : Prime π) (hne : algebraMap R X.ff π ≠ 0)
    (s : L.Section) (t : (L⁻¹).Section)
    {c : R} (hc : c ≠ 0) (ep : ∀ p : X.scheme.left, L.pair (X.localPt p)
      (t.app _) (s.app _) = algebraMap R (X.stalk p) c)
    {S : Type} [CommRing S] [IsLocalRing S] {g : R →+* S} (hg : g π = 0)
    (x : X.pt g) (i : S →+* k) [IsLocalHom i] (hi : i.comp g = f)
    (h : s.app (X.map i hi x) = 0) : s.app x = 0 := by
  let p := X.support x
  obtain ⟨j,hj,m,_⟩ := Sch.exists_map_localPt_of_eq (x := x) (p := p) rfl
  let e : (L.fiber (X.localPt p)).Frame := Classical.ofNonempty
  have hr : (i.comp j) (e.coord (s.app _)) = 0 := by
    rw [RingHom.comp_apply,(L.map j hj m).coord,s.naturality,(L.map i hi rfl).coord,
      s.naturality,h,map_zero]
  have hz : j (algebraMap R (X.stalk p) π) = 0 := (DFunLike.congr_fun hj _).trans hg
  have hd : algebraMap R (X.stalk p) π ∣ e.coord (s.app _) := by
    apply stalk_dvd hp hne (i.comp j) (by rw [RingHom.comp_apply,hz,map_zero]) hr hc
    refine ⟨L.pair (X.localPt p) (t.app _) e.val,?_⟩
    rw [← ep,← smul_eq_mul,← map_smul,e.coord_smul_val]
  have := map_dvd j hd
  rw [hz,zero_dvd_iff,(L.map j hj m).coord,s.naturality,
    map_eq_zero_iff _ (LinearEquiv.injective _)] at this
  exact this

/-- Vanishing of a vertical section propagates on integral tests in a special fibre. -/
lemma spread (hp : Prime π) (hne : algebraMap R X.ff π ≠ 0)
    (s : L.Section) (t : (L⁻¹).Section)
    {c : R} (hc : c ≠ 0) (ep : ∀ p : X.scheme.left, L.pair (X.localPt p)
      (t.app _) (s.app _) = algebraMap R (X.stalk p) c)
    (hf : f π = 0)
    {Y : Sch k} [AlgebraicGeometry.IsIntegral Y.scheme.left] (u : Y ⟶ X.bc f)
    (y : Y.pt (.id k)) (h : s.app (f := f) (u.app _ y) = 0) :
    ∀ z : Y.pt (.id k), s.app (f := f) (u.app _ z) = 0 := by
  suffices (s.bc f).pull u = 0 from fun z => congr($(this).app z)
  let p := Y.support y
  apply Section.ext_eta
  rw [← Section.germFF_app _ p]
  suffices ((s.bc f).pull u).app (Y.localPt p) = 0 by
    rw [this, map_zero]
    rfl
  obtain ⟨i,hi,m,_⟩ := Sch.exists_map_localPt_of_eq (x := y) (p := p) rfl
  change s.app (f := (algebraMap k _).comp f) (u.app _ (Y.localPt p)) = 0
  apply spread_aux hp hne s t hc ep (by rw [RingHom.comp_apply,hf,map_zero])
    _ i (f := f) (by rw [← RingHom.comp_assoc,hi]; rfl)
  change s.app (f := f) ((X.bc f).map i hi _) = 0
  rw [← u.naturality i hi (Y.localPt p), m]
  exact h

end ModelExtension
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
