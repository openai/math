module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Shutter.ColorWheel
import OAI.NumberTheory.Langlands.FiberBand

/-!
# Canonical flashes and spray rules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

open TimeGroup
namespace Shutter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

variable (K) in
private def allGroup : ClosedSubgroup (TimeGroup K) := ⟨⊤,isClosed_univ⟩

private lemma full_wheel (x : PlacePt K) : Wheel x (allGroup K) (span x.D) 1 where
  tick := span_pos x.D
  degree := one_pos
  flash l hl hb := by
    rw [div_one]
    refine ⟨hl,fun b ↦ ?_⟩
    have e : {z : x.D | (z : TimeGroup K) ∈ ((allGroup K) : ClosedSubgroup (TimeGroup K)) ∧
        tau x.D z ∈ Set.Ico b (b+l)} = tau x.D ⁻¹' Set.Ico b (b+l) := by
      ext
      exact and_iff_right trivial
    rw [e, MeasureTheory.measureReal_def, x.hasPeriod.beta_Ico hb, ENNReal.toReal_ofReal hl.le]

private def tick (p : ℝ) := if p = 0 then 1 else p

private lemma clear_wheel (x : PlacePt K) (E : GField) :
    Wheel x (clear K E.base) (tick (x.place E.base).period)
      ((x.place E.base).weight * Module.finrank ℚ E) := by
  have dpos : 0 < (Module.finrank ℚ E : ℝ) := by exact_mod_cast Module.finrank_pos
  have tpos : 0 < tick (x.place E.base).period := by
    rcases (Place.period_nonneg (x.place E.base)).eq_or_lt with h | h
    · rw [← h]; simp [tick]
    simpa [tick,h.ne'] using h
  have d := mul_pos (Place.weight_pos (x.place E.base)) dpos
  refine ⟨tpos,d,fun l hl he ↦ ⟨div_pos hl d, clear_mass E.base x hl.le ?_⟩⟩
  obtain ⟨n,rfl⟩ := he
  rcases (Place.period_nonneg (x.place E.base)).eq_or_lt with h|h
  · rw [← h]; simp
  rw [grid_pos h]
  exact ⟨n,by simp [tick,h.ne']⟩

variable {x : PlacePt K} {E : GField} {F : Profile K}

omit [BorelSpace K] [SecondCountableTopology K] in
lemma focus_coset (h : Focus x F E) (a b) (ha : 0 < F a) (hb : 0 < F b)
    (hab : a • x = b • x) : a⁻¹ * b ∈ clear K E.base := by
  have e : GalCompact.artin K E (a⁻¹ * b).2 = 1 := by
    simp [h _ _ ha hb hab]
  change (a⁻¹ * b).2 ∈ KF K E.base
  rw [mem_KF]
  change _ ∈ E.base.range
  rw [E.range_base, ← E.ker_proj, MonoidHom.mem_ker]
  rw [GalCompact.artin_apply] at e
  exact e

omit [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] in
private lemma period_pos (x : PlacePt K) (E : GField) (hp : 0 < x.rational.period) :
    0 < (x.place E.base).period := by
  refine hp.trans_le (period_le hp.le (Place.period_nonneg _) ?_)
  rw [← x.hasPeriod.range_tau, ← (x.hasPeriod_place E.base).range_tau]
  rintro _ ⟨z,rfl⟩
  exact ⟨⟨ZF.subtype K E.base z,z.2⟩, rfl⟩

omit [BorelSpace K] [SecondCountableTopology K] in
lemma spot_brief {H : ClosedSubgroup (TimeGroup K)} (hb : Brief x F)
    (hc : ∀ a b, 0 < F a → 0 < F b → a • x = b • x → a⁻¹*b ∈ H) :
    Spot x H F 0 where
  coset := hc
  length a ha := ⟨a.1.toAdd, fun b hb' e ↦ by rw [hb _ _ ha hb' e]; simp⟩

omit [BorelSpace K] [SecondCountableTopology K] in
lemma spot_lasts {H : ClosedSubgroup (TimeGroup K)} {L : ℝ} (hl : Lasts F L)
    (hc : ∀ a b, 0 < F a → 0 < F b → a • x = b • x → a⁻¹*b ∈ H) :
    Spot x H F L where
  coset := hc
  length _ _ := ⟨_, fun b hb _ ↦ hl.choose_spec b hb⟩

omit [BorelSpace K] [SecondCountableTopology K] in
lemma lasts_brief {L : ℝ} (h0 : 0 ≤ L) (hl : Lasts F L) (hp : L < x.rational.period) :
    Brief x F := by
  obtain ⟨r,hr⟩ := hl
  intro a b ha hb e
  let z : x.D := ⟨a⁻¹*b, (x.mem_D _).mpr (by rw [mul_smul, ← e, inv_smul_smul])⟩
  have h := x.hasPeriod.mem_grid z
  simp [tau,z] at h
  obtain ⟨_,_⟩ := hr a ha
  obtain ⟨_,_⟩ := hr b hb
  apply Multiplicative.toAdd.injective
  by_contra hn
  rcases le_abs.mp (grid_dist (h0.trans_lt hp) h (by contrapose! hn; linarith)) <;> linarith

private lemma rules {d : ℝ} {X : Pin} (cf : Continuous F) (hd : 0 < d) (hx : 0 ≤ X) :
    SprayRules x F d X where
  short h0 hl hp pay :=
    (full_wheel x).brief cf hd.le hx (spot_brief (lasts_brief h0 hl hp)
      (fun _ _ _ _ _ ↦ trivial))
      (by rwa [x.hasPeriod.span_pos (h0.trans_lt hp), div_one])
  long hb hl h0 h1 pay := by
    refine (full_wheel x).long cf hd.le hx (spot_lasts hl (fun _ _ _ _ _ ↦ trivial))
      hb ?_ h0 h1 pay
    rcases x.hasPeriod.nonneg.eq_or_lt with h | h
    · rw [← h, (show HasPeriod x.D 0 from h ▸ x.hasPeriod).span_zero, zero_add]
    · rw [x.hasPeriod.span_pos h]; linarith
  punct {E} hp hf hb pay :=
    (clear_wheel x E).brief cf hd.le hx (spot_brief hb (focus_coset hf))
      (by rw [tick,ite_eq_right (period_pos x E hp).ne']; exact pay)
  arc {E} {_} hb hl hf pay :=
    (clear_wheel x E).arc (Place.period_nonneg _) (by unfold tick; split <;> simp)
      cf hd.le hx (spot_lasts hl (focus_coset hf)) hb pay
end Shutter

theorem haveSpray : HaveSpray := ⟨fun _ ↦ Shutter.rules⟩

end OAI.NumberTheory.Langlands.BlochKato.TP
