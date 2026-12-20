module

public import OAI.NumberTheory.BSD.C12.Recover.Aligned
public import OAI.NumberTheory.BSD.C12.Recover.Localize
import OAI.NumberTheory.BSD.C12.Amp.Condition
import OAI.NumberTheory.BSD.C11.F.Resolve.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C12.Recover
open C11 MeasureTheory Set Filter
open scoped Quaternion

/-- Data fields of a recovery experiment.
`P` will index unary programs. -/
structure Experiment (P : Type*) (a : ℕ) where
  z : P → ℍ
  d : P → (Col a → ℤ) → Set (Snapshot a) → ℝ
  d₂ : P → P → (Col a ⊕ Col a → ℤ) → Set (Snapshot a × Snapshot a) → ℝ

variable {a : ℕ} {P : Type*}

/-- Unary and pair data satisfying the observations. -/
structure Tests (μ : Measure (Snapshot a)) (E : Experiment P a) : Prop where
  frame : FrameLaw μ
  nz i : E.z i ≠ 0
  unary i : ∃ q, Scores μ (E.d i) q
  pair i j : ∃ q, Scores (μ.prod μ) (E.d₂ i j) q
  blocks i j : Blocks μ (E.d₂ i j) (E.d i) (E.d j)
  obs i j t {s} (hs : MeasurableSet s) :
    E.d₂ i j t (photo ⁻¹' s) =
    ∫ p in photo ⁻¹' s,
      ‖Photo.eval (E.z i) (E.z j) (t ∘ Sum.inl) (t ∘ Sum.inr) (photo p)‖^2 ∂(μ.prod μ)

/-- Data have deterministic scores by a common form. -/
structure Calibration (μ : Measure (Snapshot a)) (E : Experiment P a) (Q : Multi a → ℝ) :
    Prop where
  tests : Tests μ E
  square : SquareLike Q
  unary i : Scores μ (E.d i) (fun x t => Q (anchor (E.z i) x t))
  pair i j : Scores (μ.prod μ) (E.d₂ i j)
    (fun p t => Q (couple (anchor (E.z i) p.1) (anchor (E.z j) p.2) t))

variable {μ : Measure (Snapshot a)} [IsFiniteMeasure μ] {E : Experiment P a}

namespace Tests

lemma obs₁ (h : Tests μ E) (i t) {s : Set (Roster a)} (hs : MeasurableSet s) :
    E.d i t (Prod.fst ⁻¹' s) =
      ∫ x in Prod.fst ⁻¹' s, ‖Roster.eval (E.z i) t x.1‖^2 ∂μ := by
  have hn : μ.real univ ≠ 0 := by
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨mt Measure.measure_univ_eq_zero.mp h.frame.ne_zero,
      measure_ne_top _ _⟩
  apply mul_right_cancel₀ hn
  rw [← (h.blocks i i).left t (measurable_fst hs) MeasurableSet.univ]
  have ho := h.obs i i (Sum.elim t 0) (measurable_fst hs)
  rw [show photo ⁻¹' (Prod.fst ⁻¹' s) = (Prod.fst ⁻¹' s) ×ˢ univ by ext; simp [photo]] at ho
  rw [ho]
  simp only [← norm_couple_anchor_rvec, rvec_elim, C11.rvec_zero,
    couple_elim, map_zero, add_zero, norm_anchor_rvec]
  simpa using setIntegral_prod_mul (μ := μ) (ν := μ)
    (fun x => ‖Roster.eval (E.z i) t x.1‖^2) (fun _ => 1) (Prod.fst ⁻¹' s) univ

lemma kernel (h : Tests μ E) (i j q) (hq : Scores (μ.prod μ) (E.d₂ i j) q) :
    ∀ᵐ p ∂μ.prod μ, ∀ t,
      couple (anchor (E.z i) p.1) (anchor (E.z j) p.2) t = 0 → q p t = 0 := by
  let g (y : Photo a) t := ‖stereo (E.z i) (E.z j) y t‖^2
  have hg y : SquareLike (g y) :=
    SquareLike.norm_sq.comp _ (stereo ..).continuous_of_finiteDimensional
  have cg t : Continuous fun y => g y t := (continuous_stereo ..).norm.pow 2
  have hobs t s (hs : MeasurableSet s) :
      (∫ p in photo ⁻¹' s, q p (rvec t) ∂(μ.prod μ)) =
       ∫ p in photo ⁻¹' s, g (photo p) (rvec t) ∂(μ.prod μ) := by
    rw [← hq.eq _ (continuous_photo.measurable hs), h.obs _ _ _ hs]
    simp only [g, stereo_rvec]
  let D : Set (Col a ⊕ Col a → ℝ) := {v | ∃ t, ∃ c : ℝ, v = c • rvec t}
  have hD : Dense D := fun v =>
    rvecScaleInduction (p := fun v => v ∈ closure D) v isClosed_closure
      fun t _ _ => subset_closure ⟨t, _, rfl⟩
  have seq t (c : ℝ) : (fun p => q p (c • rvec t)) =ᵐ[μ.prod μ]
      (fun p => c^2 * q p (rvec t)) :=
    hq.ae.mono fun _ hp => hp.smul ..
  have hae : ∀ᵐ p ∂μ.prod μ, ∀ t, g (photo p) t = 0 → q p t = 0 := by
    refine Amp.zero_condition continuous_photo.measurable
      (hq.ae.mono fun _ hp => hp.nonneg)
      (hq.ae.mono fun _ hp => hp.continuous)
      (.of_forall fun _ => (hg _).continuous) hD
      ?_ (fun t _ => (cg t).measurable)
      (fun t _ => h.frame.integrable_prod ((cg t).comp continuous_photo)) ?_
    · rintro _ ⟨t, c, rfl⟩
      exact ((hq.integrable t).const_mul _).congr (seq t c).symm
    · rintro _ ⟨t, c, rfl⟩ s hs
      simp only [fun y => (hg y).smul]
      rw [integral_congr_ae (ae_restrict_of_ae (seq t c)),
        integral_const_mul, integral_const_mul, hobs t s hs]
  filter_upwards [hae] with p hp t ht
  apply hp
  simp [g, ← norm_couple_anchor, ht]

lemma calibration (h : Tests μ E) (i₀ : P) :
    ∃ Q, Calibration μ E Q := by
  obtain ⟨Q, hQ, u, p⟩ := common_scores i₀ h.frame.ne_zero
    (fun i => anchor (E.z i)) (fun i => h.frame.basis (h.nz i))
    h.unary h.pair h.blocks h.kernel
  exact ⟨Q, h, hQ, u, p⟩

end Tests

namespace Calibration

variable {Q : Multi a → ℝ}

/-- One program suffices to identify the deterministic score,
by call comparison at dense thresholds (allowed to vary with test). -/
lemma is_norm (h : Calibration μ E Q) (i)
    (calls : ∀ t, ∃ S : Set ℝ, Dense S ∧ ∀ r ∈ S,
      (∫ x, max (Q (anchor (E.z i) x (rvec t)) - r) 0 ∂μ) ≤
        ∫ x, max (‖Roster.eval (E.z i) t x.1‖^2 - r) 0 ∂μ) :
    Q = (fun w => ‖w‖^2) := by
  have hae : ∀ᵐ x ∂μ, ∀ t,
      Q (anchor (E.z i) x (rvec t)) = ‖anchor (E.z i) x (rvec t)‖^2 := by
    refine ae_all_iff.mpr fun t => ?_
    simp only [norm_anchor_rvec]
    obtain ⟨S, hS, hcall⟩ := calls t
    have hc := (continuous_roster (a := a) (E.z i) t).norm.pow 2
    refine ae_eq_of_call_le ((h.unary i).integrable t)
      (h.tests.frame.integrable (hc.comp continuous_fst))
      (hc.measurable.comp measurable_fst) ?_ hS hcall
    intro r
    have hm := hc.measurable (show MeasurableSet (Ioi r) from measurableSet_Ioi)
    exact ((h.unary i).eq t (measurable_fst hm)).symm.trans (h.tests.obs₁ i t hm)
  have : NeZero μ := ⟨h.tests.frame.ne_zero⟩
  obtain ⟨x, he, hx⟩ := (hae.and (h.tests.frame.basis (h.tests.nz i))).exists
  funext w
  obtain ⟨v, rfl⟩ := hx.surjective w
  have hc := (anchor (E.z i) x).continuous_of_finiteDimensional
  exact (h.square.comp _ hc).ext (SquareLike.norm_sq.comp _ hc) he v

open HeckeWeil.AR

variable {L : Type*} [RankLat L]

/-- Resolve kθ for test t by a scaled witness estimate.
Here k may be a real multiplier as far as the criterion is concerned;
the constant K may depend on k. -/
lemma resolved (h : Calibration μ E Q)
    {D : Degree L} (hD : D.RegularUSC)
    {x : Label L (Snapshot a)} (hx : x.All D.Splits) (mass : x.mass = μ)
    (i t) (k K : ℝ)
    (hd : ∀ s, MeasurableSet s → D.d (x.ev s) = k * E.d i t s)
    (witness : ∀ m : ℤ, 0 < m → ∃ j, (m : ℝ) • E.z j = E.z i ∧
      ∀ s, MeasurableSet s → 0 < μ.real s →
      D.callOn (x.ev s) (D.d (x.ev s) / μ.real s) / μ.real s ≤
        K * (m : ℝ) *
          (E.d₂ i j (Sum.elim 0 t) (s ×ˢ s) / (μ.real s * μ.real s) +
            E.d₂ i j (Sum.elim t (-(m • t))) (s ×ˢ s) / (μ.real s * μ.real s))) :
    D.Resolved x (fun y => k * Q (anchor (E.z i) y (rvec t))) := by
  have hc : Continuous (fun y => k * Q (anchor (E.z i) y (rvec t))) :=
    continuous_const.mul (h.square.continuous.comp (continuous_anchor (E.z i) (rvec t)))
  apply Degree.resolved_of_residual hD hx hc
  · rw [mass]
    exact h.tests.frame.integrable hc
  · intro s hs
    rw [mass, hd s hs, integral_const_mul, (h.unary i).eq t hs]
  intro y ε hε
  obtain ⟨m, hm⟩ := exists_int_gt (max 0 (K * Q (anchor (E.z i) y (rvec t)) / ε))
  have hm0 : 0 < (m : ℝ) := (max_lt_iff.mp hm).1
  obtain ⟨j, hz, hw⟩ := witness m (Int.cast_pos.mp hm0)
  let f u (p : Snapshot a × Snapshot a) :=
    Q (couple (anchor (E.z i) p.1) (anchor (E.z j) p.2) (rvec u))
  let u : Col a ⊕ Col a → ℤ := Sum.elim 0 t
  let v := Sum.elim t (-(m • t))
  let cost p := K * m * (f u p + f v p)
  have cf s : Continuous (f s) :=
    h.square.continuous.comp (continuous_couple_anchor ..)
  have cc : Continuous cost := continuous_const.mul ((cf u).add (cf v))
  refine ⟨cost, cc, by rw [mass]; exact h.tests.frame.integrable_prod cc, ?_, ?_⟩
  · have e : anchor (E.z i) y (rvec t) = (m : ℝ) • anchor (E.z j) y (rvec t) := by
      rw [← anchor_smul, hz]
    have ev : f v (y,y) = 0 := by
      simp only [v, f, rvec_elim, C11.rvec_neg, C11.rvec_zsmul, couple_elim, map_neg,
        map_smul, e, add_neg_cancel, h.square.zero]
    have eu : f u (y,y) = Q (anchor (E.z j) y (rvec t)) := by simp [u, f, rvec_elim]
    have hm' := (max_lt_iff.mp hm).2
    rw [div_lt_iff₀ hε, e, h.square.smul] at hm'
    dsimp only [cost]
    rw [eu, ev, add_zero]
    apply (mul_le_mul_iff_right₀ hm0).mp
    exact le_of_eq_of_le (by ring) hm'.le
  · intro s hs
    rw [mass]
    intro hs0
    apply (hw s hs hs0).trans_eq
    have eq t := (h.pair i j).eq t (hs.prod hs)
    have hi r := (h.tests.frame.integrable_prod (cf r)).integrableOn (s := s ×ˢ s)
    rw [eq, eq, setAverage_eq, measureReal_def, measureReal_def, Measure.prod_prod,
      ENNReal.toReal_mul, smul_eq_mul]
    simp only [cost, integral_const_mul, integral_add (hi u) (hi v)]
    change K * (m : ℝ) * ((∫ p in s ×ˢ s, f u p ∂(μ.prod μ)) / _ +
      (∫ p in s ×ˢ s, f v p ∂(μ.prod μ)) / _) = _
    ring

/-- Mixed-degree estimate for specialization. -/
lemma tight_pair (h : Calibration μ E (fun v => ‖v‖^2)) {v ε s}
    (hs : TightEvent μ v ε s) (i j) (ℓ ℓ') :
    |E.d₂ i j (Sum.elim (Pi.single ℓ 1) (Pi.single ℓ' 1)) (s ×ˢ s)
      / (μ.real s * μ.real s) - ‖v ℓ ⬝ᵣ E.z i + v ℓ' ⬝ᵣ E.z j‖^2| ≤
      ε * (‖E.z i‖ + ‖E.z j‖)^2 := by
  let t := Sum.elim (Pi.single ℓ (1 : ℤ)) (Pi.single ℓ' (1 : ℤ))
  let f (p : Snapshot a × Snapshot a) :=
    ‖couple (anchor (E.z i) p.1) (anchor (E.z j) p.2) (rvec t)‖^2
  rw [(h.pair i j).eq t (hs.meas.prod hs.meas)]
  have e : (∫ p in s ×ˢ s, f p ∂μ.prod μ) / (μ.real s * μ.real s) =
      ⨍ p in s ×ˢ s, f p ∂μ.prod μ := by
    simp only [setAverage_eq, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, smul_eq_mul]
    exact div_eq_inv_mul ..
  change |((∫ p in s ×ˢ s, f p ∂μ.prod μ) / _) - _| ≤ _
  rw [e]
  have hne : μ.prod μ (s ×ˢ s) ≠ 0 := by
    have hμ := (ENNReal.toReal_ne_zero.mp hs.pos.ne').1
    rw [Measure.prod_prod]
    exact mul_ne_zero hμ hμ
  have hi : IntegrableOn f (s ×ˢ s) (μ.prod μ) := ((h.pair i j).integrable t).integrableOn
  rw [abs_le]
  constructor
  · obtain ⟨p, hp, hb⟩ := exists_le_setAverage hne (measure_ne_top _ _) hi
    apply le_trans _ (sub_le_sub_right hb _)
    simp only [f, t, rvec_elim, couple_elim, anchor_single]
    exact (abs_le.mp (hs.bound ℓ ℓ' _ _ hp.1 hp.2)).1
  · obtain ⟨p, hp, hb⟩ := exists_setAverage_le hne (measure_ne_top _ _) hi
    apply le_trans (sub_le_sub_right hb _)
    simp only [f, t, rvec_elim, couple_elim, anchor_single]
    exact (abs_le.mp (hs.bound ℓ ℓ' _ _ hp.1 hp.2)).2

end Calibration

open HeckeWeil.AR

omit [IsFiniteMeasure μ] in
/-- Width window after specializing. -/
lemma TightEvent.window {v ε s} (hs : TightEvent μ v ε s)
    {L : Type*} [RankLat L] {D : Degree L} {x : Label L (Snapshot a)}
    (k : ℝ) (z : ℍ) (i)
    (hr : D.Resolved x (fun y => k * ‖anchor z y (rvec (Pi.single i 1))‖^2)) :
    D.callOn (x.ev s) (k * ‖v i ⬝ᵣ z‖^2 + ε * |k| * ‖z‖^2) = 0 ∧
    D.putOn (x.ev s) (k * ‖v i ⬝ᵣ z‖^2 - ε * |k| * ‖z‖^2) = 0 := by
  have e y (hy : y ∈ s) :
      |k * ‖anchor z y (rvec (Pi.single i 1))‖^2 - k * ‖v i ⬝ᵣ z‖^2| ≤
        ε * |k| * ‖z‖^2 := by
    rw [anchor_single, ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hs.unary _ _ hy) (abs_nonneg k)).trans_eq (by ring)
  rw [hr.callOn, hr.putOn]
  constructor
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hs.meas] with y hy
    exact max_eq_right (sub_nonpos.mpr (by linarith only [(abs_le.mp (e y hy)).2]))
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem hs.meas] with y hy
    exact max_eq_right (sub_nonpos.mpr (by linarith only [(abs_le.mp (e y hy)).1]))

end OAI.NumberTheory.BSD.C12.Recover
