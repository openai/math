module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Rule

@[expose] public section
noncomputable section

/-!
# The scale criterion

We use a threshold argument at two places instead of taking a limit
of all the ratios themselves.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Calibration

open Sites Display _root_.MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {k : Type} [CommRing k] {G : Ground} [G.Places]
variable {F : Frame k G.Z} {sep : Bool}
variable {M : Marks G.Pt (F.oneStage sep)} {N : Marks G.Z (F.twoStage sep)}
variable {β : Ultrafilter Nat.Primes} {c d : Option Nat.Primes → ℝ}

theorem Passes.scale {I b a} (p : Passes M β c I b) {t : ℝ} (ht : 0 < t)
    (le : ∀ᶠ q in (β : Filter Nat.Primes), t * c (some q) ≤ d (some q))
    (h : ∀ z, a z ≤ t * b z) :
    Passes M β d I a := by
  intro z r hr
  have h' : r / t < b z := (div_lt_iff₀' ht).mpr (hr.trans_le (h z))
  filter_upwards [p z _ h', (tendsto_comap (f := Ground.Far.prime)).eventually le]
      with f i j
  unfold read at *
  rw [f.label] at i ⊢
  rw [show f.duration z * r = t * (f.duration z * (r / t)) by
        rw [mul_left_comm, mul_div_cancel₀ _ ht.ne'],
      ENNReal.ofReal_mul ht.le]
  apply le_trans (mul_le_mul' le_rfl i)
  rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal j) le_rfl


variable [ContinuousConstSMul G.Z G.Pt] [G.IntersectionRules]

omit [G.Places] [ContinuousConstSMul G.Z G.Pt] [G.IntersectionRules] in
private theorem smulD (a : Pattern G.Z) (u v x) (q : ℝ≥0) :
    G.D (q • a) u v x = ENNReal.ofReal q * G.D a u v x := by
  simp only [Ground.D, Pattern.smul_apply, ENNReal.ofReal_mul q.coe_nonneg,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [mul_left_comm]

namespace Valid

variable (h : Valid M N) (g : GoodBeta β)
include h g

/-- Pointwise bounds for a threshold r. -/
theorem sandwich {r : ℝ} (hr : 0 < r)
    {a : Pattern G.Z} (ca : Continuous a) (off : 1 ∉ a.carrier) (x) :
    let t := ENNReal.ofReal (r⁻¹ * c (G.place x)) * G.D a 1 1 x
    ((∀ᶠ p in (β : Filter Nat.Primes), c (some p) ≤ r) → t ≤ low M β c a x) ∧
    ((∀ᶠ p in (β : Filter Nat.Primes), r ≤ c (some p)) → low M β c a x ≤ t) := by
  let q : ℝ≥0 := ⟨r⁻¹, (inv_pos.mpr hr).le⟩
  let b := q • a
  have cb : Continuous b := continuous_const.mul ca
  dsimp only
  rw [ENNReal.ofReal_mul (inv_pos.mpr hr).le, mul_comm (ENNReal.ofReal (r⁻¹)),
      mul_assoc, ← show (q : ℝ) = r⁻¹ from rfl, ← smulD]

  constructor
  · intros ev
    apply le_low_iff.mpr
    intro I p
    have e : Passes M β 1 I b := p.scale (inv_pos.mpr hr)
      (ev.mono fun _ i => (inv_mul_le_iff₀ hr).mpr (by simpa using i)) (fun _ => le_rfl)
    have z := (h.probe _ g).contact cb e 1 1 x
    rw [read_one] at z
    exact mul_le_mul' le_rfl z
  · intros ev
    have e : Passes M β c (N.ord b) a :=
      ((h.probe _ g).pass cb).scale hr (ev.mono fun _ i => by simpa using i) (fun z => by
        change a z ≤ r * (r⁻¹ * a z)
        rw [mul_inv_cancel_left₀ hr.ne'])
    have z := h.restrict_read (u := 1) (v := 1) cb (by simpa [b] using off) x
    rw [read_one] at z
    exact (low_le e x).trans (mul_le_mul' le_rfl z.le)

theorem low_constant {r : ℝ} (hr : 0 < r) (e : ∀ v, c v = r)
    {a : Pattern G.Z} (ca : Continuous a) (off : 1 ∉ a.carrier) (x) :
    low M β c a x = G.D a 1 1 x := by
  obtain ⟨l,u⟩ := h.sandwich (c := c) g hr ca off x
  simpa [e,hr.ne'] using le_antisymm (u (.of_forall fun _ => (e _).ge))
    (l (.of_forall fun _ => (e _).le))


variable [G.CalibrationRules] [G.OrbitRules]

theorem criterion {φ} (f : Ballast φ) (hc : ∀ v, 0 < c v) :
    Normalized M β φ c ↔ ∃ r : ℝ, 0 < r ∧ ∀ v, c v = r := by
  obtain ⟨a,ha,lim⟩ := Ground.CalibrationRules.calibrate (G := G)
      φ f.continuous f.nonneg f.tsupport f.integral
  have fun_eq {t} (ht : 0 < t) : pulse G φ t = (a t).height := (funext (ha t ht).2.2).symm
  constructor
  case mpr =>
    rintro ⟨r,hr,e⟩ x
    apply (lim x).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [fun_eq ht, h.low_constant g hr e (ha t ht).1.continuous (ha t ht).2.1]
  intro Nrm
  have anti (v w) : c w ≤ c v := by
    by_contra! bad
    obtain ⟨r,hv,hw⟩ := exists_between bad
    have hr := (hc _).trans hv
    have mul_lim (x : G.Pt) :
        Tendsto (fun t => ENNReal.ofReal (r⁻¹ * c (G.place x)) * G.D (a t) 1 1 x)
          atTop (𝓝 (ENNReal.ofReal (r⁻¹ * c (G.place x)))) := by
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (r⁻¹ * c (G.place x)))
        (lim x) (.inr ENNReal.ofReal_ne_top)
    by_cases ev : ∀ᶠ p in (β : Filter Nat.Primes), c (some p) ≤ r

    · obtain ⟨x,rfl⟩ := Ground.OrbitRules.surjective (G := G) w
      have z : ENNReal.ofReal (r⁻¹ * c (G.place x)) ≤ 1 := by
        apply le_of_tendsto_of_tendsto (mul_lim x) (Nrm x)
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [fun_eq ht]
        exact (h.sandwich g hr (ha t ht).1.continuous (ha t ht).2.1 x).1 ev
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one,
          inv_mul_le_iff₀ hr, mul_one] at z
      exact hw.not_ge z
    · have ev' : ∀ᶠ p in (β : Filter Nat.Primes), r ≤ c (some p) :=
        (Ultrafilter.eventually_not.mpr ev).mono fun _ i => (not_le.mp i).le
      obtain ⟨x,rfl⟩ := Ground.OrbitRules.surjective (G := G) v
      have z : 1 ≤ ENNReal.ofReal (r⁻¹ * c (G.place x)) := by
        apply le_of_tendsto_of_tendsto (Nrm x) (mul_lim x)
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [fun_eq ht]
        exact (h.sandwich g hr (ha t ht).1.continuous (ha t ht).2.1 x).2 ev'
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (inv_pos.mpr hr).le (hc _).le), le_inv_mul_iff₀ hr, mul_one] at z
      exact hv.not_ge z
  exact ⟨c none, hc _, fun v => le_antisymm (anti _ _) (anti _ _)⟩

end Valid
end OAI.NumberTheory.Langlands.FundamentalCurve.Calibration
