module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Rain
public import OAI.NumberTheory.Langlands.PNT.IdealTheorem
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows
import OAI.ArithmeticGeometry.Langlands.PlaceNorm
import OAI.NumberTheory.Langlands.FinPlace.Relative
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.PlacesFrobenius
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Supply by prime ideals

Elementary consequences of `IdealTheorem`; for degree one
we can get by with `PrimeTheorem`.


-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open _root_.Filter MeasureTheory _root_.NumberField Thin
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false

variable {F : GField}

namespace Clear

open ArithmeticGeometry.Langlands
open FinPlace
variable {p : Nat.Primes}

private lemma of_places
    (h : ∀ v : FinPlace F, v.p = p → v.q = p.val ∧ v.absRamIdx = 1) :
    Clear F p where
  uniform σ := by
    obtain ⟨v,hv⟩ := PlaceNorm.exists_place σ
    rw [← (h v (Subtype.ext hv.prime)).2]
    exact hv.uniform_exists
  residue σ x := by
    obtain ⟨v,hv⟩ := PlaceNorm.exists_place σ
    have Q := (h v (Subtype.ext hv.prime)).1

    let R := 𝓞 F ⧸ v.asIdeal
    have card : Nat.card R = p.val := Q
    let : Finite R := (Nat.card_pos_iff.mp (card.symm ▸ p.prop.pos)).2
    let := Fintype.ofFinite R
    let e := ZMod.ringEquivOfPrime R p.prop (by rwa [← Nat.card_eq_fintype_card])
    obtain ⟨i,hi⟩ := e.surjective (Ideal.Quotient.mk _ x)
    let n := (i.val : ℤ)
    have hx : x - (n : 𝓞 F) ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_intCast,sub_eq_zero,← hi]
      simpa [n] using map_natCast e i.val
    have norm : ‖(σ.comp (algebraMap (𝓞 F) F)) (x - (n : 𝓞 F))‖ < 1 := (hv.mem_iff _).mp hx
    rw [map_sub,map_intCast] at norm
    exact ⟨n,⟨by unfold n; positivity,by unfold n; exact_mod_cast i.val_lt⟩,norm⟩


lemma basic (hd : F.d = 1) : Clear F p := by
  apply of_places
  rintro v rfl
  change Module.finrank ℚ F = 1 at hd
  refine ⟨le_antisymm (by simpa [hd] using v.q_le_pow) v.p_le_q,
    le_antisymm ?_ v.absRamIdx_pos⟩
  rw [← absRamIdx_mul (K := ℚ) rfl, absRamIdx_rat, one_mul]
  have ge := Nat.le_mul_of_pos_right (ramIdx ℚ v) (inertiaDeg_pos ℚ v)
  refine ge.trans ?_
  rw [← hd, ← sum_ramIdx_mul_inertiaDeg F (v.restrict (algebraMap ℚ F))]
  let i : {w : FinPlace F // w.restrict (algebraMap ℚ F) = v.restrict (algebraMap ℚ F)} :=
    ⟨v,rfl⟩
  exact Finset.single_le_sum (f := fun i => ramIdx ℚ i.val * inertiaDeg ℚ i.val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma q_eq_peer {v w : FinPlace F} (he : v.p = w.p) : v.q = w.q := by
  have hr : v.restrict (algebraMap ℚ F) = w.restrict (algebraMap ℚ F) := by
    rw [restrict_rat, restrict_rat, he]
  obtain ⟨σ,e⟩ := exists_smul_eq hr
  rw [← q_pow_inertiaDeg hr,
      ← q_pow_inertiaDeg (w := w) (K := ℚ) rfl,
      ← e, inertiaDeg_smul]


private lemma bright (w : FinPlace F) (hw : w.q = w.p.val)
    (big : (NumberField.discr F).natAbs < w.p.val) :
    Clear F w.p := by
  apply of_places
  intro v he
  rw [q_eq_peer he, absRamIdx_eq]
  have nd : ¬ (w.p.val : ℤ) ∣ NumberField.discr F := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Nat.not_dvd_of_pos_of_lt
      (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)) big
  have un := (NumberField.not_dvd_discr_iff_forall_mem F (𝓞 F)
    (Nat.prime_iff_prime_int.mp w.p.prop)).mp nd v.asIdeal inferInstance
    (by rw [← he]; simpa using p_mem v)
  exact ⟨hw, Ideal.ramificationIdx_eq_one _ _⟩

end Clear


namespace Rain
open PNT

private lemma slice {X : Type} {S : Size X} {g : X → ℝ} (h : HasPNT S g 1)
    {a b k : ℝ} (ha : 0 < a) (hb : a < b) (hk : k < b-a) :
    ∀ᶠ t in atTop, ∃ s : Finset X,
      (∀ x ∈ s, (S.q x : ℝ) ∈ Set.Ioo (a*t) (b*t)) ∧
      k*t ≤ ∑ x ∈ s, S.L x * g x := by
  let band t := Set.Ioo (t+log a) (t+log b)
  have ten := (h.total_window (log a) (log b) band (fun t => .Ioo
    (by linarith [Real.log_lt_log ha hb]))).comp Real.tendsto_log_atTop
  rw [Real.exp_log ha,Real.exp_log (ha.trans hb),smul_eq_mul,mul_one] at ten
  filter_upwards [ten.eventually (eventually_ge_nhds hk),
    eventually_gt_atTop 0] with t k' ht
  simp only [Function.comp_apply,Real.exp_neg,Real.exp_log ht, smul_eq_mul] at k'
  refine ⟨S.window (band (log t)), fun x hx => ?_, ?_⟩
  · obtain ⟨lo,hi⟩ := (S.mem_window (s := band (log t)) bddAbove_Ioo).mp hx
    rw [← Real.exp_lt_exp,Real.exp_add,Real.exp_log ht,Real.exp_log ha,S.exp_L,
      mul_comm t] at lo
    rw [← Real.exp_lt_exp,Real.exp_add,Real.exp_log ht,Real.exp_log (ha.trans hb),S.exp_L,
      mul_comm t] at hi
    exact ⟨lo,hi⟩
  · rw [mul_comm k]
    exact (le_inv_mul_iff₀ ht).mp k'


lemma basic [PrimeTheorem] (hd : F.d = 1) : Rain F := by
  intro a b k ha hb hk
  rw [hd,Nat.cast_one,div_one] at hk
  filter_upwards [slice PrimeTheorem.asymptotic ha hb hk] with t ht
  obtain ⟨s,hs,k⟩ := ht
  exact ⟨s, fun p hp => ⟨Clear.basic hd,hs p hp⟩,by simpa using k⟩

open FinPlace

lemma all [IdealTheorem] (F : GField) : Rain F := by
  classical
  intro a b k ha hb hk
  have hd := degree_pos F
  rw [lt_div_iff₀ hd] at hk
  have h := slice (IdealTheorem.degree_one F) ha hb hk
  filter_upwards [h,eventually_gt_atTop ((NumberField.discr F).natAbs / a)] with t ht big
  obtain ⟨s,hs,k'⟩ := ht
  let R := s.filter (fun w => w.q = w.p.val)
  have g : k * F.d * t ≤ ∑ w ∈ R, log w.p.val := by
    refine k'.trans_eq ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    split
    · rename_i he
      change log w.q * _ = _
      rw [mul_one,he]
    · simp
  refine ⟨R.image FinPlace.p, fun p hp => ?_,?_⟩
  · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨ws,he⟩ := Finset.mem_filter.mp hw
    have inband : (w.p.val : ℝ) ∈ Set.Ioo (a*t) (b*t) := by rw [← he]; exact hs w ws
    rw [div_lt_iff₀' ha] at big
    exact ⟨Clear.bright w he (by exact_mod_cast big.trans inband.1),inband⟩
  · apply le_of_mul_le_mul_left _ hd
    rw [← mul_assoc,mul_comm _ k]
    refine g.trans ?_
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to
      (show ∀ w ∈ R, w.p ∈ R.image FinPlace.p from fun _ hw =>
        Finset.mem_image_of_mem _ hw)]
    refine Finset.sum_le_sum fun p _ => ?_
    let B := R.filter (fun w => w.p = p)
    have eq : (∑ w ∈ B, log w.p.val) = ∑ _w ∈ B, log p.val :=
      Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.mp hw).2])
    rw [eq,Finset.sum_const,nsmul_eq_mul]
    have sub : B ⊆ placesOver F p :=
      fun w hw => (mem_placesOver ..).mpr (Finset.mem_filter.mp hw).2
    have le : B.card ≤ F.d := (Finset.card_le_card sub).trans (card_placesOver_le F p)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le)
      (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le))

end Rain


end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
