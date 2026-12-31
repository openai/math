module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Pitch
public import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-! The markings of a completely split compact orbit. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Tower Tower.Level Multiplicative _root_.MeasureTheory Set

variable {B : Base} [B.Valid] {T : Tower B}

structure Harbor (L : T.Level) [L.CompactLaws] (r : Nat.Primes) where
  x : L.CompactPt
  label : x.label = some r
  pure (z : L.Z) : z • x = x → z.2 = 1

private theorem times_rat (r : Nat.Primes) :
    (Place.ratEquiv.symm (some r)).times = AddSubgroup.zmultiples (logPrime r) := by
  have hp : (FinPlace.ratEquiv.symm r).p = r := FinPlace.ratEquiv.apply_symm_apply r
  rw [Place.ratEquiv_symm_some, Place.finite_times, FinPlace.q_rat, hp]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem exists_harbor (q : LieQuotient T.K) [(lie q).CompactLaws]
    (h : T.PitchRigidity q) {r} (hp : r ∈ (T.motion q).retained)
    (hr : ∃ e, (T.motion q).h r e = 1) :
    (∀ e, (T.motion q).h r e = 1) ∧ Nonempty (Harbor (lie q) r) := by
  obtain ⟨e,he⟩ := hr
  let x := (lie q).compactPt (some r) e
  have hx : x.label = some r := label_compactPt ..
  let z : (lie q).Z := (ofAdd (logPrime r), 1)
  have hz : z • x = x := by
    obtain ⟨⟨t,k⟩,hk,ht⟩ := (x.times (logPrime r)).mp (by
      rw [hx, times_rat]
      exact AddSubgroup.mem_zmultiples _)
    have ht' : t = ofAdd (logPrime r) := ht
    subst t
    have h1 : k = 1 := (h hp e k hk).symm.trans he
    subst k
    exact hk
  refine ⟨?_,⟨⟨x,hx,?_⟩⟩⟩
  · intro e'
    apply h hp e'
    obtain ⟨w, hw⟩ := (x.label_eq ((lie q).compactPt (some r) e')).mp (by simp [hx])
    have hc : z * w = w * z := Prod.ext (mul_comm _ _) (by simp [z])
    change z • _ = _
    rw [← hw, ← mul_smul, hc, mul_smul, hz]
  · intro w hw
    have hm := (x.times _).mpr ⟨w,hw,rfl⟩
    rw [hx,times_rat] at hm
    obtain ⟨n,hn⟩ := hm
    have hz' : (z ^ (1-n)) • x = x :=
      (MulAction.stabilizer _ x).zpow_mem hz _
    refine Eq.trans (Eq.symm (h hp e w.2 ?_)) he
    have heq : (ofAdd (logPrime r), w.2) = z ^ (1-n) * w := by
      refine Prod.ext ?_ (by simp [z])
      apply toAdd.injective
      change logPrime r = ((1-n) • logPrime r) + w.1.toAdd
      rw [←show n • logPrime r = _ from hn, ← add_smul, sub_add_cancel, one_smul]
    rw [heq, mul_smul]
    change _ • (w • x) = x
    rw [hw, hz']

namespace Harbor

open MeasureTheory.Langlands

variable {L : T.Level} [L.CompactLaws] {r} (u : Harbor L r)

open scoped Classical in
def pennant (y : L.CompactPt) : L.K :=
  if h : ∃ z : L.Z, z • u.x = y then h.choose.2 else 1

theorem pennant_self (z : L.Z) : u.pennant (z • u.x) = z.2 := by
  have h : ∃ w : L.Z, w • u.x = z • u.x := ⟨z,rfl⟩
  simp only [pennant, dite_eq_left h]
  exact (inv_mul_eq_one.mp (u.pure (z⁻¹ * h.choose) (by rw
    [mul_smul, h.choose_spec, inv_smul_smul]))).symm

theorem exists_z {y : L.CompactPt} (hy : y.label = some r) :
    ∃ z : L.Z, z • u.x = y :=
  (u.x.label_eq _).mp (u.label.trans hy.symm)

theorem pennant_act {y : L.CompactPt} (hy : y.label = some r) (z : L.Z) :
    u.pennant (z • y) = z.2 * u.pennant y := by
  obtain ⟨w,rfl⟩ := u.exists_z hy
  rw [← mul_smul, pennant_self, pennant_self]
  rfl

theorem continuous_pennant : Continuous u.pennant := by
  rw [continuous_def]
  intro s hs
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  by_cases h : ∃ z : L.Z, z • u.x = y
  · obtain ⟨z,rfl⟩ := h
    refine ⟨_, ?_, u.x.isOpenMap_orbit _ (hs.preimage continuous_snd), z, ?_, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      simpa [pennant_self] using hw
    simpa [pennant_self] using hy
  · refine ⟨_, ?_, u.x.isCompact_orbit.isClosed.isOpen_compl, h⟩
    intro w hw
    have hw' : ¬ ∃ z : L.Z, z • u.x = w := hw
    simpa [pennant,h,hw'] using hy

theorem map_pennant : (L.compactLaw (some r)).map u.pennant = haarProb L.K := by
  have hc := u.continuous_pennant.measurable
  have : IsProbabilityMeasure ((L.compactLaw (some r)).map u.pennant) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
  have : Measure.IsMulLeftInvariant ((L.compactLaw (some r)).map u.pennant) := by
    constructor
    intro g
    let z : L.Z := (1,g)
    rw [Measure.map_map (measurable_const_mul g) hc]
    nth_rw 2 [← L.map_compactLaw_smul (some r) z]
    rw [Measure.map_map hc (continuous_const_smul z).measurable]
    refine Measure.map_congr ?_
    filter_upwards [L.ae_compactLaw (some r)] with y hy
    exact (u.pennant_act hy z).symm
  exact eq_haarProb _

def sea : B.P.Eval r → L.K := u.pennant ∘ L.compactPt (some r)

theorem continuous_sea : Continuous u.sea :=
  u.continuous_pennant.comp (L.continuous_compactPt _)

theorem uniform [Finite L.K] (g : L.K) :
    (B.P.law r).real {e | u.sea e = g} = 1 / Nat.card L.K := by
  rw [one_div, ← haarProb_real_singleton g, ← u.map_pennant, compactLaw_eq_map,
    Measure.map_map u.continuous_pennant.measurable (L.continuous_compactPt _).measurable,
    measureReal_def, measureReal_def, Measure.map_apply
      (u.continuous_pennant.comp (L.continuous_compactPt _)).measurable
      (measurableSet_singleton _)]
  rfl

end Harbor
end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
