module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegXi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SurfMist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TranslationStamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegBezout
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Period

/-!
# Local labels

At a prime of the phase coefficient ring containing ξ[leg] and avoiding p,
an ultrafilter selects phases and one jump among the leg jumps on those
phases. This gives an algebraic label action at which the marker jump can
be read.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.LegTest

open CategoryTheory Filter _root_.MeasureTheory MeasureTheory
open SharedCat P2 P4 Common.Hodge Marker

variable {p : Nat.Primes}

public abbrev fixed : AInf p →+* Mist p := SimpleFunc.constRingHom _

public abbrev event (s : Set (Phase p)) : Mist p := (1 : Mist p).restrict s

public abbrev wave (j : ℤ) (b : TiltInt p) : Mist p :=
  fixed ((AInf.phi ^ j) (AInf.teich b))

@[expose] public def band {a b : ℝ} (h : a ≤ b) : NonemptyInterval ℝ :=
  ⟨⟨Real.exp a, Real.exp b⟩, Real.exp_le_exp.mpr h⟩

variable {T : Type*} [Ring T] {a b : ℝ}

/-- Label at a short physical-frequency interval I and jump index j. -/
public structure Label (a b : ℝ) (W : Mist p →+* T)
    (I : NonemptyInterval ℝ) (j : ℤ) (L : Qbar →+* T) : Prop where
  price : W (wave j (pFlat p)) = (p : T)
  unit : IsUnit (W (Mist.z p))
  comm (c : T) (hc : ∀ x, Commute c (W x)) (z) : Commute (L z) c
  read {e β : Mist p} {z}
    (h : ∀ q j, freqVal q j ∈ Set.Ico a b →
      (AInf.leg j (β q) : Cp p) = (AInf.leg j (e q) : Cp p) * q.readRep z) :
    W β = W e * L z
  tune {z} (hz : PInt p z) : ∃ s z',
    MeasurableSet s ∧
    (∀ q ∈ s, Real.exp (freqVal q j) ∈ I ∧ q.readRep z = (TiltInt.sharp z' : Cp p)) ∧
    W (wave j z') = L z ∧ W (event s) = 1

-- Choose a phase ultrafilter supporting all coefficients outside Q.
variable (Q : Ideal (Mist p)) [Q.IsPrime]

private lemma select :
    ∃ u : Ultrafilter (Phase p), ∀ x : Mist p, x ∉ Q → ∀ᶠ q in u, x q ≠ 0 := by
  let l : Filter (Phase p) := {
    sets := {s | ∃ x : Mist p, x ∉ Q ∧ ∀ q, x q ≠ 0 → q ∈ s}
    univ_sets := ⟨1, Ideal.IsPrime.one_notMem inferInstance, fun _ _ => trivial⟩
    sets_of_superset := by
      rintro _ _ ⟨x, h, h'⟩ k
      exact ⟨x, h, fun _ a => k (h' _ a)⟩
    inter_sets := by
      rintro _ _ ⟨x, h, h'⟩ ⟨y, k, k'⟩
      refine ⟨x*y, Q.primeCompl.mul_mem h k, fun q hq => ?_⟩
      exact ⟨h' _ (left_ne_zero_of_mul hq), k' _ (right_ne_zero_of_mul hq)⟩ }
  have : l.NeBot := by
    constructor
    intro h
    obtain ⟨x, hx, h'⟩ := (show ∅ ∈ l by rw [h]; trivial)
    have : x = 0 := SimpleFunc.ext fun q => not_not.mp (h' q)
    exact hx (this ▸ Q.zero_mem)
  exact ⟨Ultrafilter.of l, fun x hx => Ultrafilter.of_le l ⟨x, hx, fun _ h => h⟩⟩

variable (u : Ultrafilter (Phase p))
    (hq : ∀ x : Mist p, x ∉ Q → ∀ᶠ q in u, x q ≠ 0)
    (W : Mist p →+* T) (hu : ∀ x, x ∉ Q → IsUnit (W x))

private lemma pick {X : Type*} (f : Phase p → X) (h : (Set.range f).Finite) :
    ∃ x, ∀ᶠ q in u, f q = x := by
  have h' := Ultrafilter.finite_sUnion_mem_iff (f := u)
    (h.image (fun x => {q | f q = x}))
  obtain ⟨_, ⟨x, _, rfl⟩, hx⟩ := h'.mp (mem_of_superset univ_mem
    fun q _ => ⟨_, ⟨f q, ⟨_,rfl⟩, rfl⟩, rfl⟩)
  exact ⟨x,hx⟩

include hq

omit [Q.IsPrime] in
private lemma mem {x : Mist p} (hx : ∀ᶠ q in u, x q = 0) : x ∈ Q := by
  by_contra h
  obtain ⟨_,h,k⟩ := (hx.and (hq x h)).exists
  exact k h

include hu

private lemma congr {x y : Mist p} (h : ∀ᶠ q in u, x q = y q) : W x = W y := by
  let e := event {q | x q - y q = 0}
  have hs : MeasurableSet {q | x q - y q = 0} := (x-y).measurableSet_fiber 0
  have he : 1-e ∈ Q := mem Q u hq (by
    filter_upwards [h] with q hq'
    simp [e, event, SimpleFunc.restrict_apply _ hs, hq'])
  have en : e ∉ Q := fun k => Ideal.IsPrime.one_notMem inferInstance
    (show 1 ∈ Q by simpa using Q.add_mem he k)
  apply (hu e en).mul_left_cancel
  rw [← map_mul, ← map_mul]
  congr 1
  ext q
  by_cases h : (x-y) q = 0
  · rw [SimpleFunc.mul_apply, SimpleFunc.mul_apply,
      sub_eq_zero.mp (show x q - y q = 0 from h)]
  · change ¬ x q - y q = 0 at h
    simp [e, event, SimpleFunc.restrict_apply _ hs, h]

private lemma choose_leg (hab : a ≤ b)
    (hp : (p : Mist p) ∉ Q)
    (hqξ : Leg.xi p (Leg.band a b) ∈ Q)
    (hwξ : W (Leg.xi p (Leg.band a b)) = 0) :
    ∃ j, (∀ᶠ q : Phase p in u, freqVal q j ∈ Set.Ico a b) ∧
      W (fixed (AInf.xi p j)) = 0 := by
  obtain ⟨s, hs⟩ := pick u _ (freqs p a b).finite_range
  let c (j) := fixed (AInf.xi p j)
  have eq : ∀ᶠ q : Phase p in u,
      (∏ j ∈ s, c j) q = Leg.xi p (Leg.band a b) q := by
    filter_upwards [hs] with q h
    rw [Leg.xi_prod _ _ (s := s) (by rw [Leg.support_profile_band q hab,h])]
    unfold c
    rw [← map_prod]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [Leg.profile_band _ hab, h, _root_.ite_eq_left hi]
    simp
  have qprod : ∏ j ∈ s, c j ∈ Q := by
    rw [← sub_add_cancel (∏ j ∈ s, c j) (Leg.xi p (Leg.band a b))]
    refine Q.add_mem ?_ hqξ
    exact mem Q u hq (eq.mono fun _ h => sub_eq_zero.mpr h)
  obtain ⟨j,hj,hj'⟩ := Ideal.IsPrime.prod_mem_iff.mp qprod
  refine ⟨j, hs.mono (fun q h => (mem_freqs q).mp (h.symm ▸ hj)), ?_⟩
  have hne (k) (hk : k ∈ s.erase j) : c k ∉ Q := by
    intro hk'
    obtain ⟨r,t,eq'⟩ := Leg.xi_bezout_pair p (Finset.mem_erase.mp hk).1
    apply hp
    rw [← map_natCast fixed p.val, ← eq', map_add, map_mul, map_mul]
    exact Q.add_mem (Q.mul_mem_left _ hk') (Q.mul_mem_left _ hj')
  change W (c j) = 0
  apply (hu _ (Q.primeCompl.prod_mem hne)).mul_left_cancel
  rw [← map_mul, Finset.prod_erase_mul _ _ hj, congr Q u hq W hu eq, hwξ, mul_zero]

omit hq hu

private theorem cp_loc (p : Nat.Primes) :
    IsLocalization.Away (p : CpInt p) (Cp p) := by
  refine .mk _ ?_ ?_ ?_
  · rw [map_natCast]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast p.prop.ne_zero)
  · intro x
    rw [map_natCast]
    have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (LocalInt.norm_p_lt_one (Cp p) p.val)).const_mul x
    rw [mul_zero] at h
    obtain ⟨n, hn⟩ := (h.norm.eventually (gt_mem_nhds (by simp : ‖(0 : Cp p)‖ < 1))).exists
    exact ⟨n, ⟨_, hn.le⟩, rfl⟩
  · intro a b e
    exact ⟨0, by rw [show a=b from Subtype.ext e]⟩

private theorem extend (hp : IsUnit (W (p : Mist p))) {j}
    (hj : W (fixed (AInf.xi p j)) = 0) :
    ∃ R : Cp p →+* T, ∀ x, R (AInf.leg j x) = W (fixed x) := by
  let k : RingHom.ker (AInf.leg j) ≤ RingHom.ker (W.comp fixed) := by
    intro x hx
    obtain ⟨y, rfl⟩ := (AInf.leg_eq_zero j x).mp hx
    rw [RingHom.mem_ker, RingHom.comp_apply, map_mul, map_mul, hj, zero_mul]
  let f := RingHom.liftOfSurjective _ (AInf.leg_surjective p j) ⟨_, k⟩
  have ef (x) : f (AInf.leg j x) = W (fixed x) :=
    RingHom.liftOfSurjective_comp_apply _ _ _ _
  have hf : ∀ x : Submonoid.powers (p : CpInt p), IsUnit (f x) := by
    rintro ⟨_,n,rfl⟩
    simpa only [Subtype.coe_mk, map_pow, map_natCast] using hp.pow n
  have := cp_loc p
  obtain ⟨R,hR⟩ := Patch.Loc.exists_lift (S := Cp p) _ f hf
  exact ⟨R, fun x => (hR _).trans (ef x)⟩

private theorem read :
    ∃ r : Qbar →+* Cp p, ∀ x, ∀ᶠ q : Phase p in u, q.readRep x = r x := by
  have fin (x : Qbar) : (Set.range (fun q : Phase p => q.readRep x)).Finite := by
    let g := (algebraMap (PadicAlgCl p) (Cp p)) ∘ (ratPlace p).prolong
    apply ((PhasePlace.isLocallyConstant_apply x).range_finite.image g).subset
    rintro _ ⟨q,rfl⟩
    exact ⟨_, ⟨q.rep.g⁻¹,rfl⟩, rfl⟩
  choose r hr using fun x => pick u _ (fin x)
  refine ⟨{ toFun := r, map_zero' := ?_, map_one' := ?_, map_add' := ?_, map_mul' := ?_ }, hr⟩
  · obtain ⟨q,h⟩ := (hr 1).exists
    rw [← h, map_one]
  · intro x y
    obtain ⟨q,h,hx,hy⟩ := ((hr (x*y)).and ((hr x).and (hr y))).exists
    rw [← h, ← hx, ← hy, map_mul]
  · obtain ⟨q,h⟩ := (hr 0).exists
    rw [← h, map_zero]
  · intro x y
    obtain ⟨q,h,hx,hy⟩ := ((hr (x+y)).and ((hr x).and (hr y))).exists
    rw [← h, ← hx, ← hy, map_add]

private lemma narrow (h : a ≤ b) {j} (hj : ∀ᶠ q : Phase p in u, freqVal q j ∈ Set.Ico a b)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ I, I ≤ band h ∧ I.length ≤ ε ∧
      ∀ᶠ q : Phase p in u, Real.exp (freqVal q j) ∈ I := by
  let f (q : Phase p) := Real.exp (freqVal q j)
  have hf : ∀ᶠ q in u, f q ∈ Set.Icc (Real.exp a) (Real.exp b) :=
    hj.mono fun _ hq => ⟨Real.exp_le_exp.mpr hq.1, Real.exp_le_exp.mpr hq.2.le⟩
  obtain ⟨x,hx,hy⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr hf)
  let l := max (Real.exp a) (x - ε/2)
  let h' := min (Real.exp b) (x + ε/2)
  have lo : l ≤ x := max_le hx.1 (by linarith)
  have hi : x ≤ h' := le_min hx.2 (by linarith)
  refine ⟨⟨⟨l,h'⟩, lo.trans hi⟩, ⟨le_max_left .., min_le_left ..⟩, ?_, ?_⟩
  · change h' - l ≤ ε
    linarith [show _ ≤ l from le_max_right .., show h' ≤ _ from min_le_right ..]
  · have t : ∀ᶠ q in u, f q ∈ Set.Icc (x - ε/2) (x + ε/2) :=
      hy (Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [hf,t] with q h₁ h₂ using ⟨max_le h₁.1 h₂.1, le_min h₁.2 h₂.2⟩

private theorem leg_wave (j : ℤ) (z : TiltInt p) :
    AInf.leg j ((AInf.phi ^ j) (AInf.teich z)) = TiltInt.sharp z := by
  simp [AInf.leg_apply, zpow_neg, AInf.θ_teich]

private theorem leg_z_ne (j : ℤ) :
    (AInf.leg j (AInf.z p) : Cp p) ≠ 0 := by
  rw [AInf.leg_apply, AInf.phi_zpow_z, AInf.θ_zPow, map_ne_zero]
  intro h
  have e := valp_pPower p ((p : NNRat) ^ (-j))
  rw [h] at e
  simp at e

include hu

public lemma exists_label (hab : a ≤ b)
    (hp : (p : Mist p) ∉ Q)
    (hqξ : Leg.xi p (Leg.band a b) ∈ Q)
    (hwξ : W (Leg.xi p (Leg.band a b)) = 0)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ I, I ≤ band hab ∧ I.length ≤ ε ∧ ∃ j L, Label a b W I j L := by
  obtain ⟨u,hq⟩ := select Q
  obtain ⟨j,hj,hξ⟩ := choose_leg Q u hq W hu hab hp hqξ hwξ
  obtain ⟨I,le,len,he⟩ := narrow u hab hj pos
  obtain ⟨r,hr⟩ := read u
  obtain ⟨v,hv⟩ := extend W (hu _ hp) hξ
  refine ⟨I,le,len,j,v.comp r, ?_⟩
  constructor
  · rw [wave, ← hv, leg_wave, sharp_pFlat]
    simp
  · rw [show Mist.z p = fixed (AInf.z p) from rfl, ← hv]
    exact (isUnit_iff_ne_zero.mpr (leg_z_ne j)).map _
  · intro c hc z
    have := cp_loc p
    obtain ⟨n,t,ht⟩ := IsLocalization.Away.surj (p : CpInt p) (r z)
    obtain ⟨t,rfl⟩ := AInf.leg_surjective p j t
    rw [map_natCast] at ht
    have eq := congrArg v ht
    change _ = v (AInf.leg j t : Cp p) at eq
    rw [map_mul, map_pow, map_natCast, hv] at eq
    change Commute (v (r z)) c
    have unit : IsUnit ((p : T) ^ n) := by simpa only [map_natCast] using (hu _ hp).pow n
    apply unit.mul_right_cancel
    rw [mul_assoc, ((Nat.cast_commute p.val c).symm.pow_right n).eq, ← mul_assoc,
      mul_assoc c, eq]
    exact (hc _).symm.eq
  · intro e β z h
    obtain ⟨e',he'⟩ := pick u _ e.finite_range
    obtain ⟨b,hb⟩ := pick u _ β.finite_range
    have be : W β = W (fixed b) := congr Q u hq W hu hb
    have ee : W e = W (fixed e') := congr Q u hq W hu he'
    obtain ⟨q,h₁,h₂,h₃,h₄⟩ := (hb.and (he'.and (hj.and (hr z)))).exists
    rw [be,ee, ← hv, ← hv, RingHom.comp_apply, ← map_mul,
      ← h₁, ← h₂, ← h₄, h _ j h₃]
  · intro z hz
    have norm : ‖r z‖ ≤ 1 := by
      obtain ⟨q,h⟩ := (hr z).exists
      rw [← h, Phase.norm_readRep]
      exact hz _
    obtain ⟨t,ht⟩ := TiltInt.sharp_surjective (⟨r z,norm⟩ : CpInt p)
    let s := {q : Phase p | Real.exp (freqVal q j) ∈ I ∧ q.readRep z = r z}
    have ms : MeasurableSet s :=
      (measurableSet_Icc.preimage (measurable_const.sub Phase.measurable_time).exp).inter
        (Phase.measurableSet_readRep z {r z})
    refine ⟨s,t,ms,fun q h => ⟨h.1, by rw [h.2, ht]⟩, ?_, ?_⟩
    · rw [wave, ← hv, leg_wave, ht]; rfl
    · rw [← map_one W]
      apply congr Q u hq W hu
      filter_upwards [he.and (hr z)] with q h
      have : q ∈ s := h
      simp [event, SimpleFunc.restrict_apply _ ms, this]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.LegTest
