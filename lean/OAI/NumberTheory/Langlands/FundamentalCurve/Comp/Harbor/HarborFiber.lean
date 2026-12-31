module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Harbor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Pressure.PinPressure
public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates
import OAI.NumberTheory.Langlands.FiberBand
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh

/-! Profiles with desired pennant date and consequent pin pressures. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Tower Tower.Level Multiplicative _root_.MeasureTheory Set

variable {B : Base} [B.Valid] {T : Tower B}

namespace Harbor

open MeasureTheory.Langlands

variable {L : T.Level} [L.CompactLaws] [Fintype L.K] {r : Nat.Primes} (u : Harbor L r)
variable {v : L.K → ℝ} {N : ℝ}

theorem get_manifest (hv : 0 ≤ v) (hs : ∑ i, v i = Nat.card L.K * N) :
    ∃ f : Profile L.K, f.mass = N ∧
      (∀ z, f z ≠ 0 → v (u.pennant (z • u.x)) ≠ 0) ∧
      ∀ y : L.CompactPt, y.label = some r → f.fiber u.x y = v (u.pennant y) := by
  have hm : Measurable v := measurable_of_countable _
  obtain ⟨b,hb⟩ := (finite_range v).bddAbove
  let l := TimeGroup.span (TimeGroup.stab L.K u.x)
  have hl : 0 < l := TimeGroup.span_pos _
  obtain ⟨f,hf⟩ := Profile.exists_onBand (G := L.K) u.x 0 l
    ((hm.comp u.continuous_pennant.measurable).div_const l) (fun _ => div_nonneg (hv _) hl.le)
    (fun _ => div_le_div_of_nonneg_right (hb ⟨_,rfl⟩) hl.le)
  have he y (hy : CompactPt.label y = some r) : f.fiber u.x y = v (u.pennant y) := by
    rw [Profile.fiber_onBand u.x.hasPeriod_stab 0
      (show TimeGroup.UnitBand _ l from ⟨1,by simp [l]⟩) (fun y => v (u.pennant y) / l) hf,
      indicator_of_mem (show y ∈ MulAction.orbit (TimeGroup L.K) u.x from u.exists_z hy)]
    exact mul_div_cancel₀ _ hl.ne'
  have supp (z) (hz : f z ≠ 0) (e : v (u.pennant (z • u.x)) = 0) : False :=
    hz (by rw [hf]; simp [e])
  refine ⟨f, ?_, supp, he⟩
  have hae : f.fiber u.x =ᵐ[L.compactLaw (some r)] (fun y => v (u.pennant y)) :=
    (L.ae_compactLaw _).mono he
  rw [← u.x.integral_fiber f, u.label, integral_congr_ae hae,
    ← integral_map u.continuous_pennant.measurable.aemeasurable hm.aestronglyMeasurable,
    u.map_pennant, integral_fintype]
  · simp only [haarProb_real_singleton, smul_eq_mul, ← Finset.mul_sum, hs]
    exact inv_mul_cancel_left₀ (Nat.cast_pos.mpr Nat.card_pos).ne' _
  · exact Integrable.of_finite

private theorem rat_period (p : Nat.Primes) :
    (Place.ratEquiv.symm (some p)).period = logPrime p := by
  have hp : (FinPlace.ratEquiv.symm p).p = p := FinPlace.ratEquiv.apply_symm_apply p
  rw [Place.ratEquiv_symm_some, Place.finite_period, FinPlace.q_rat, hp]
  rfl

theorem pressure {a : ℝ} (ha : a < logPrime r)
    (hv : 0 ≤ v) (hs : ∑ i, v i = Nat.card L.K * N)
    {f : Profile L.K} (hf : ∀ y : L.CompactPt, y.label = some r → f.fiber u.x y = v (u.pennant y))
    (e : B.P.Eval r) (I : Box a) (g : L.K) {d : ℝ} (hd : 0 ≤ d)
    (hw : d ≤ I.band.lower * (v (g * u.sea e) - I.age * logPrime r)) :
    (I.bar (measurableSet_singleton g)).mass ≤ N ∧
      Pressure (L.compactPt (some r) e) (f.fiber u.x) (I.bar (measurableSet_singleton g)) d := by
  have hn : 0 ≤ v (g * u.sea e) - I.age * logPrime r :=
    nonneg_of_mul_nonneg_right (hd.trans hw) I.band.lower_pos
  constructor
  · rw [Box.mass_bar, haarProb_real_singleton, ← div_eq_mul_inv,
      div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos), mul_comm N, ←hs]
    calc
      _ ≤ I.age * logPrime r :=
        mul_le_mul_of_nonneg_left (I.band.len_le.trans ha.le) I.pos.le
      _ ≤ v (g * u.sea e) := sub_nonneg.mp hn
      _ ≤ _ := Finset.single_le_sum (f := v) (fun i _ => hv i) (Finset.mem_univ _)
  · obtain ⟨b,hb⟩ := f.fiber_bdd u.x
    let x := L.compactPt (some r) e
    have hx : x.label = some r := label_compactPt ..
    have safe : Contact.SpanSafe (Place.ratEquiv.symm x.label).period a 1 (logPrime r) := by
      rw [hx, rat_period]
      exact Contact.spanSafe_discrete (ha.trans' (I.band.len_pos.trans_le I.band.len_le)) ha
    refine Pressure.of_spanSafe (u := I.band.lo) (f.fiber_measurable _) (f.fiber_nonneg _)
      (fun y => (le_abs_self _).trans (hb y)) safe hd ?_
    intro z hz
    rw [Box.bar] at hz ⊢
    have hz' : z ∈ TimeGroup.rect I.band.lo I.band.hi {g} :=
      by_contradiction fun hz' => hz.ne' (Profile.bar_notMem _ _ hz')
    have hk : z.2 = g := hz'.2
    refine ⟨⟨hz'.1.1.le, hz'.1.2.trans (by linarith [I.band.short])⟩, ?_⟩
    have hm : (z • x).label = some r :=
      (((x.label_eq _).mpr ⟨z,rfl⟩).symm).trans hx
    have hzl : I.band.lower ≤ z.scale := Real.exp_le_exp.mpr hz'.1.1.le
    rw [Profile.bar_mem _ _ hz', max_eq_left I.pos.le, one_mul, hf _ hm, pennant_act _ hx,
      hk, mul_comm _ I.age, add_comm, ← le_sub_iff_add_le,
      div_le_iff₀ (I.band.lower_pos.trans_le hzl), mul_comm _ z.scale]
    exact hw.trans (mul_le_mul_of_nonneg_right hzl hn)

end Harbor
end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
