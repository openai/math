module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Assembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data.Album
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Patch.Joint
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOSGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FormalBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalValuation

/-!
# Good primes and integral models

The two-window patch inductively removes one extraneous prime
at a time from the level of a projective abelian scheme.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
open AlgebraicGeometry CategoryTheory BSD BSD.Common IsLocalRing

variable {n m p : ℕ}

variable {A R : Type} [CommRing A] [CommRing R]

lemma base_ext (f g : Base n →+* R) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (n:ℤ)) (Subsingleton.elim _ _)

lemma base_map (h : IsUnit (n:R)) : Nonempty (Base n →+* R) :=
  ⟨IsLocalization.Away.lift (n:ℤ) (g := algebraMap ℤ R) (by simpa using h)⟩

lemma unit_level (h : n ∣ m) : IsUnit (n : Base m) := by
  have u : IsUnit (m : Base m) := IsUnit.of_mul_eq_one _ ((mul_comm ..).trans (slot_mul m))
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast h) u

lemma over (f : A →+* R) (g : ℤ →+* A) (h : ℤ →+* R) :
    spMap f ≫ spMap g = spMap h := by
  rw [← spMap_comp, Subsingleton.elim (f.comp g) h]

abbrev leg (n : ℕ) := algebraMap ℤ (Base n)

local instance leg_open (n : ℕ) : IsOpenImmersion (spMap (leg n)) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of ℤ) (n:ℤ)

lemma left (a : Base n →+* Base m) : IsOpenImmersion (spMap a) := by
  have : IsOpenImmersion (spMap a ≫ spMap (leg n)) := by
    rw [over a _ (leg m)]; infer_instance
  exact IsOpenImmersion.of_comp _ (spMap (leg n))

section

variable [hp : Fact p.Prime]
local notation "B" => LocalInt ℚ_[p]
local notation "d" => algebraMap B ℚ_[p]

lemma integer_approx (x : B) (r : ℝ) (hr : 0 < r) : ∃ a : ℤ, ‖d x - a‖ ≤ r := by
  obtain ⟨a,ha⟩ := Metric.denseRange_iff.mp (PadicInt.denseRange_intCast (p := p))
    (⟨_,x.2⟩ : ℤ_[p]) r hr
  rw [dist_eq_norm_sub, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_intCast] at ha
  exact ⟨a, ha.le⟩

lemma denominator (x : ℚ_[p]) :
    ∃ (k : ℕ) (y : B), d y = x * p^k := by
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).const_mul x).norm.eventually
    (gt_mem_nhds (show ‖x * 0‖ < 1 by simp)) |>.exists
  exact ⟨k,⟨_,hk.le⟩,rfl⟩

lemma pin : IsLocalization.Away (p:B) ℚ_[p] := by
  apply IsLocalization.Away.mk
  · rw [map_natCast,isUnit_iff_ne_zero]; exact Nat.cast_ne_zero.mpr hp.out.ne_zero
  · intro x
    obtain ⟨k,y,hy⟩ := denominator x
    exact ⟨k,y,by simpa using hy.symm⟩
  · intro x y h
    exact ⟨0,by rw [show x=y from Subtype.ext h]⟩

lemma balance (c : Base (n*p) →+* ℚ_[p]) : Patch.Balanced c d := by
  have un : IsUnit (p : Base (n*p)) := unit_level (dvd_mul_left p n)
  refine ⟨slot_injective c,fun x => ?_,?_⟩
  · obtain ⟨k,y,hy⟩ := denominator x
    have hp0 : ‖(p : ℚ_[p]) ^ k‖ > 0 :=
      norm_pos_iff.mpr (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    obtain ⟨a,ha⟩ := integer_approx y _ hp0
    obtain ⟨z,hz⟩ : (p : Base (n*p))^k ∣ ↑a := (un.pow k).dvd
    have e : (a : ℚ_[p]) = c z * p^k := by
      rw [mul_comm]
      simpa using congrArg c hz
    rw [e,hy,← sub_mul,norm_mul] at ha
    have h : ‖x - c z‖ ≤ 1 := le_of_mul_le_mul_right (by simpa using ha) hp0
    exact ⟨z,⟨_,h⟩,(add_sub_cancel ..).symm⟩
  · intro t ht
    have : d t ≠ 0 := fun e => ht (Subtype.ext e)
    obtain ⟨k,y,hy⟩ := denominator (d t)⁻¹
    refine ⟨(un.pow k).unit,y,?_⟩
    rw [map_mul,hy,mul_assoc,mul_comm ((p : ℚ_[p])^k),← mul_assoc,inv_mul_cancel₀ this]
    simp

variable (a : Base n →+* Base (n*p)) (b : Base n →+* LocalInt ℚ_[p])
variable (c : Base (n*p) →+* ℚ_[p])

open CommRingCat in
lemma pull :
    IsPullback (spMap c) (spMap d) (spMap a) (spMap b) := by
  suffices h : IsPushout (ofHom a) (ofHom b) (ofHom c) (ofHom d) from
    h.op.flip.map Scheme.Spec
  have := pin (p := p)
  apply IsPushout.mk' (hom_ext (base_ext _ _))
  · intro T f g _ e
    exact hom_ext (IsLocalization.ringHom_ext (Submonoid.powers (p:B)) (congr(($e).hom)))
  · intro T f g _
    have u : IsUnit (g.hom (p:B)) := by
      simpa using (unit_level (dvd_mul_left p n)).map f.hom
    exact ⟨ofHom (IsLocalization.Away.lift _ u),
      hom_ext (base_ext _ _),hom_ext (IsLocalization.Away.lift_comp _ u)⟩

lemma contains : (p:B) ∈ maximalIdeal B := by
  rw [LocalInt.mem_maximalIdeal_iff]
  change ‖d p‖ < 1
  rw [map_natCast]
  exact Padic.norm_p_lt_one

lemma complete : IsAdicComplete (maximalIdeal B) B := by
  let x := Submodule.IsPrincipal.generator (maximalIdeal B)
  have e : Ideal.span {x} = maximalIdeal B := Submodule.IsPrincipal.span_singleton_generator _
  have hx : x ∈ maximalIdeal B := e ▸ Ideal.mem_span_singleton_self _
  rw [← e]
  apply isAdicComplete_principal_localInt _ _ (LocalInt.mem_maximalIdeal_iff.mp hx)
  intro h
  have : x = 0 := Subtype.ext h
  rw [this,Ideal.span_singleton_eq_bot.mpr rfl] at e
  exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) (show (p:B) ∈ (⊥ : Ideal B) from e.symm ▸ contains)

open PrimeSpectrum

lemma spot (x : PrimeSpectrum ℤ) (hx : (p : ℤ) ∈ x.asIdeal) :
    Ideal.span {(p : ℤ)} = x.asIdeal :=
  let t := Nat.prime_iff_prime_int.mp hp.out
  (((Ideal.span_singleton_prime t.ne_zero).mpr t).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp t.ne_zero)).eq_of_le
    x.isPrime.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))

lemma range_leg (x : PrimeSpectrum ℤ) :
    x ∈ Set.range (PrimeSpectrum.comap (leg n)) ↔ (n : ℤ) ∉ x.asIdeal := by
  rw [leg,localization_away_comap_range _ (n : ℤ)]; rfl

lemma cover (x : PrimeSpectrum (Base n)) :
    x ∈ Set.range (spMap a) ∨ x ∈ Set.range (spMap b) := by
  let z := PrimeSpectrum.comap (leg n) x
  have inj : Function.Injective (spMap (leg n)) :=
    localization_comap_injective _ (Submonoid.powers (n:ℤ))
  by_cases h : (p : ℤ) ∈ z.asIdeal
  · let y : PrimeSpectrum B := ⟨maximalIdeal B,inferInstance⟩
    refine Or.inr ⟨y,inj ?_⟩
    rw [← Scheme.Hom.comp_apply, over b _ (algebraMap ℤ B)]
    exact PrimeSpectrum.ext ((spot _ (show algebraMap ℤ B p ∈ y.asIdeal by
      rw [map_natCast]; exact contains)).symm.trans (spot z h))
  · obtain ⟨y,hy⟩ := (range_leg (n := n*p) z).mpr (by
      rw [Nat.cast_mul]
      exact z.isPrime.mul_notMem ((range_leg z).mp ⟨x,rfl⟩) h)
    refine Or.inl ⟨y,inj ?_⟩
    rw [← Scheme.Hom.comp_apply, over a _ (leg (n*p))]
    exact hy

lemma square (hn : 0 < n) : Patch.Square a b c d := by
  have := left a
  have := base_domain hn
  have := base_principal (N := n)
  refine ⟨inferInstance,inferInstance,?_,?_, base_ext .., pull ..,cover a b⟩
  · rw [isSchemeTheoreticallyDominant_iff_isDominant]
    have := base_domain (Nat.mul_pos hn hp.out.pos)
    exact ⟨(spMap a).opensRange.2.dense (Set.range_nonempty _)⟩
  · let := b.toAlgebra
    have : Module.IsTorsionFree (Base n) B :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr
        (fun _ _ h => slot_injective ((d).comp b) (congrArg d h))
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (RingHom.flat_algebraMap_iff.mpr inferInstance)

variable {T : Target}

lemma restore (hn : 0 < n) (hnp : ¬ p ∣ n) (g : T.av.av.GoodAt (ratPlace ⟨p,hp.out⟩))
    (h : Regional (n*p) T) : Regional n T := by
  obtain ⟨G,hG,P,f,⟨e⟩⟩ := h
  let u := algebraMap ℚ ℚ_[p]
  let c := u.comp f
  let M := (T.av.av.bc u).localNeron
  have : IsProper M.scheme.scheme.hom := AV.Good.proper g
  let j : M.scheme.bc d ≅ G.bc c :=
    asIso M.generic ≪≫ ((GS.baseChange u).mapIso e).symm
  have k := of_generic (IsFractionRing.injective B ℚ_[p]) ((hG.bc c).of_iso j)
  obtain ⟨a⟩ := base_map (unit_level (dvd_mul_right n p))
  obtain ⟨b⟩ : Nonempty (Base n →+* B) := by
    apply base_map
    rw [LocalInt.isUnit_iff]
    change ‖d n‖ = 1
    rwa [map_natCast, Padic.norm_natCast_eq_one_iff, hp.out.coprime_iff_not_dvd]
  have := complete (p := p)
  have := base_domain (Nat.mul_pos hn hp.out.pos)
  have := base_principal (N := n*p)
  obtain ⟨J,hJ,pj,⟨i⟩⟩ := Patch.patch (square a b c hn) (balance c) j hG k P
  exact ⟨J,hJ,pj,f.comp a,⟨(GS.baseChange f).mapIso i ≪≫ e⟩⟩

end

variable {T : Target}

lemma invert (u : IsUnit (m : Base n)) (hn : 0 < n) (r : Regional m T) : Regional n T := by
  obtain ⟨a⟩ := base_map u
  obtain ⟨b⟩ := existsGeneric hn
  obtain ⟨G,h,⟨k,i,hi⟩,f,hf⟩ := r
  rw [base_ext f (b.comp a)] at hf
  refine ⟨G.bc a,h.bc a,⟨k,i.bc a,?_⟩,b,hf⟩
  exact Sch.prop_bc _ _ hi a

lemma cut_back (b : T.Bound n) (hm : 0 < m) (r : Regional (n*m) T) : Regional n T := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · rwa [hm1,mul_one] at r
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd hm1
    rw [mul_comm p k,← mul_assoc] at r
    have hk := Nat.pos_of_mul_pos_left hm
    apply ih k (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk) hk
    have hn := Nat.mul_pos b.1 hk
    by_cases h : p ∣ n*k
    · exact invert (by rw [Nat.cast_mul (n*k) p]; exact (unit_level dvd_rfl).mul (unit_level h)) hn r
    · have : Fact p.Prime := ⟨hp⟩
      apply restore hn h _ r
      rw [AV.goodAt_iff_degree,← T.degree_av, ← T.g_av]
      exact b.2 p hp (fun d => h (dvd_mul_of_dvd_left d _))

public theorem regional_of_bound (b : T.Bound n) : Regional n T := by
  obtain ⟨m,hm,_,r⟩ := exists_regional T
  exact cut_back b hm (invert (unit_level (dvd_mul_left m n)) (Nat.mul_pos b.1 hm) r)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Model.Data
