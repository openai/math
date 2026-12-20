module
public import OAI.NumberTheory.BSD.C09.Wave.Profile

/-!
# Convergence lemmas for profiles

L¹ convergence of profiles controls the mass always. With supports
bounded in frequency, it also controls reversal and all moments. The
same conclusion holds if uniform frequency bounds are replaced by
convergence of comass.
-/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped Quaternion Topology

namespace OAI.NumberTheory.BSD.Profile

variable {G : PhaseGroup} {P Q : Profile G} {s t : Set (Z G)}

theorem On.subset (h : P.On s) (hst : s ⊆ t) : P.On t :=
  fun _ hz => hst (h hz)

theorem On.mono (h : P.On s) (hle : Q ≤ P) : Q.On s :=
  fun z hz => h (((Q.mem_support z).mp hz).trans_le (hle z)).ne'

theorem On.eq_zero (h : P.On s) {z : Z G} (hz : z ∉ s) : P z = 0 :=
  by_contra fun ne => hz (h ne)

theorem on_support (P : Profile G) : P.On (Function.support P) := Subset.rfl
theorem on_tsupport (P : Profile G) : P.On (tsupport P) :=
  P.on_support.subset (subset_tsupport _)
theorem on_zero : (0 : Profile G).On s := fun _ hz => (hz rfl).elim

theorem On.smul (h : P.On s) (a : ℝ) : (a • P).On s := by
  intro z hz
  by_contra he
  simp [h.eq_zero he] at hz

theorem On.add (h : P.On s) (h' : Q.On s) : (P + Q).On s := by
  intro z hz
  by_contra he
  simp [h.eq_zero he, h'.eq_zero he] at hz

theorem On.sup (h : P.On s) (h' : Q.On s) : (P ⊔ Q).On s := by
  intro z hz
  by_contra he
  simp [h.eq_zero he, h'.eq_zero he] at hz

theorem On.mass_le (h : P.On s) (hs : MeasurableSet s) (hb : Bornology.IsBounded s) :
    P.mass ≤ (κ G).real s * P.height := by
  have he : P ≤ box s P.height := by
    intro z
    rw [box_apply _ _ hs hb]
    by_cases hz : z ∈ s
    · rw [indicator_of_mem hz]
      exact le_max_of_le_left (P.le_height z)
    rw [indicator_of_notMem hz, h.eq_zero hz]
  simpa only [mass_box _ hs hb, max_eq_left P.height_nonneg] using mass_mono he

theorem comass_le (P : Profile G) {b : ℝ} (h : ∀ z, 0 < P z → z.freq ≤ b) :
    P.comass ≤ b * P.mass := by
  unfold mass comass
  rw [← integral_const_mul]
  refine integral_mono P.integrable_freq (P.integrable.const_mul _) fun z => ?_
  change _ ≤ b * P z
  rcases (P.nonneg z).eq_or_lt with he | he
  · rw [← he, mul_zero, mul_zero]
  exact mul_le_mul_of_nonneg_right (h z he) he.le

theorem le_comass (P : Profile G) {a : ℝ} (h : ∀ z, 0 < P z → a ≤ z.freq) :
    a * P.mass ≤ P.comass := by
  unfold mass comass
  rw [← integral_const_mul]
  refine integral_mono (P.integrable.const_mul _) P.integrable_freq fun z => ?_
  change a * P z ≤ _
  rcases (P.nonneg z).eq_or_lt with he | he
  · rw [← he, mul_zero, mul_zero]
  exact mul_le_mul_of_nonneg_right (h z he) he.le

theorem amp_le (P : Profile G) {b : ℝ} (h : ∀ z, 0 < P z → z.rho ≤ b) :
    P.amp ≤ b * P.mass := by
  unfold mass amp
  rw [← integral_const_mul]
  refine integral_mono P.integrable_rho (P.integrable.const_mul _) fun z => ?_
  change _ ≤ b * P z
  rcases (P.nonneg z).eq_or_lt with he | he
  · rw [← he, mul_zero, mul_zero]
  exact mul_le_mul_of_nonneg_right (h z he) he.le

section Thin
variable {z x : Z G} {ε : ℝ}

theorem Thin.on (h : P.Thin z ε) : P.On (Metric.closedBall z ε) :=
  fun _ hx => Metric.mem_closedBall.mpr (h.dist ((P.mem_support _).mp hx))

theorem Thin.freq_le (h : P.Thin z ε) (hx : 0 < P x) :
    x.freq ≤ z.freq * Real.exp ε := by
  rw [Z.freq, Z.freq, ← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add']
  exact (le_abs_self _).trans ((x.dist_t_le z).trans (h.dist hx))

theorem Thin.le_freq (h : P.Thin z ε) (hx : 0 < P x) :
    z.freq * Real.exp (-ε) ≤ x.freq := by
  rw [Z.freq, Z.freq, ← Real.exp_add, Real.exp_le_exp, ← le_sub_iff_add_le']
  exact (abs_le.mp ((x.dist_t_le z).trans (h.dist hx))).1

theorem Thin.comass_le (h : P.Thin z ε) :
    P.comass ≤ (z.freq * Real.exp ε) * P.mass :=
  P.comass_le fun _ hx => h.freq_le hx

theorem Thin.le_comass (h : P.Thin z ε) :
    (z.freq * Real.exp (-ε)) * P.mass ≤ P.comass :=
  P.le_comass fun _ hx => h.le_freq hx

end Thin

theorem amp_sq_le (P : Profile G) : P.amp ^ 2 ≤ P.mass * P.comass := by
  have hd : discrim P.mass (2 * P.amp) P.comass ≤ 0 := by
    refine discrim_le_zero fun x => ?_
    rw [mul_comm P.mass, mul_right_comm _ P.amp]
    unfold mass amp comass
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (P.integrable.const_mul _) (P.integrable_rho.const_mul _),
      ← integral_add _ P.integrable_freq]
    swap; exact (P.integrable.const_mul _).add (P.integrable_rho.const_mul _)
    refine integral_nonneg fun z => ?_
    rw [← z.rho_sq]
    change 0 ≤ _
    convert mul_nonneg (sq_nonneg (x + z.rho)) (P.nonneg z) using 1
    ring
  unfold discrim at hd
  linarith

section
variable (P Q)

/-- Pointwise absolute difference. -/
@[expose] def absDiff : Profile G := (P ⊔ Q) - (P ⊓ Q)

theorem absDiff_apply (z : Z G) : P.absDiff Q z = |P z - Q z| := by
  rw [absDiff, sub_apply_of_le z inf_le_sup, sup_apply, inf_apply, max_sub_min_eq_abs, abs_sub_comm]

theorem absDiff_eq : P.absDiff Q = (P - Q) + (Q - P) := by
  ext z
  rw [absDiff_apply, add_apply, sub_apply, sub_apply, ← neg_sub (P z) (Q z)]
  exact (posPart_add_negPart _).symm

theorem mass_absDiff : (P.absDiff Q).mass = dist P Q := by
  rw [dist_eq_mass, absDiff, mass_sub_of_le inf_le_sup]

theorem comass_absDiff : (P.absDiff Q).comass = dist (star P) (star Q) := by
  rw [← mass_star, ← mass_absDiff]
  simp [absDiff]

theorem dist_amp_le : dist P.amp Q.amp ≤ (P.absDiff Q).amp := by
  have h : P ≤ P.absDiff Q + Q := fun z => by
    rw [add_apply, absDiff_apply, ← sub_le_iff_le_add]
    exact le_abs_self _
  have h' : Q ≤ P.absDiff Q + P := fun z => by
    rw [add_apply, absDiff_apply, ← sub_le_iff_le_add, abs_sub_comm]
    exact le_abs_self _
  simpa [Real.dist_eq, abs_sub_le_iff, sub_le_iff_le_add] using And.intro (amp_mono h) (amp_mono h')

theorem dist_mixed_le : dist P.mixed Q.mixed ≤ (P.absDiff Q).amp := by
  rw [absDiff_eq, amp_add]
  have eq : P.mixed - Q.mixed = (P-Q).mixed - (Q-P).mixed := by
    rw [sub_eq_sub_iff_add_eq_add, ← mixed_add, ← mixed_add, add_comm P, sub_add_eq_sup,
      sub_add_eq_sup, sup_comm]
  rw [dist_eq_norm, eq]
  exact (norm_sub_le _ _).trans (add_le_add (norm_mixed_le _) (norm_mixed_le _))

end

theorem On.absDiff (h : P.On s) (h' : Q.On s) : (P.absDiff Q).On s :=
  (h.sup h').mono tsub_le_self

theorem On.dist_star_le (h : P.On s) (h' : Q.On s)
    {b : ℝ} (hb : ∀ z ∈ s, (z : Z G).freq ≤ b) :
    dist (star P) (star Q) ≤ b * dist P Q := by
  rw [← comass_absDiff, ← mass_absDiff]
  exact comass_le _ fun z hz => hb z (h.absDiff h' hz.ne')

theorem exists_dist_lt (P : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Q ≤ P, (∀ z, P z ≤ Q z + δ) → dist Q P < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_mul_lt hε ((κ G).real (tsupport P))
  refine ⟨δ, hδ, fun Q hle hunif => ?_⟩
  have habsDiff : (Q.absDiff P).height ≤ δ := (height_le _).mpr fun z => by
    rw [absDiff_apply, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle z)), sub_le_iff_le_add']
    exact hunif z
  have hon := (P.on_tsupport.mono hle).absDiff P.on_tsupport
  rw [← mass_absDiff]
  exact (hon.mass_le P.compact.measurableSet P.compact.isBounded).trans_lt
    ((mul_le_mul_of_nonneg_left habsDiff measureReal_nonneg).trans_lt h)

variable {ι : Type*} {l : Filter ι} {f : ι → Profile G}

theorem tendsto_of_ae_dominated [l.IsCountablyGenerated] (Q : Profile G)
    (h : ∀ᶠ i in l, ∀ᵐ z ∂κ G, f i z ≤ Q z)
    (h' : ∀ᵐ z ∂κ G, Tendsto (fun i => f i z) l (𝓝 (P z))) :
    Tendsto f l (𝓝 P) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq]
  rw [← integral_zero (Z G) ℝ]
  refine tendsto_integral_filter_of_dominated_convergence (P + Q : Profile G)
    (.of_forall fun i => by fun_prop) ?_ (integrable _) ?_
  · filter_upwards [h] with i hi
    filter_upwards [hi] with z hz
    rw [Real.norm_eq_abs, abs_abs, add_apply, abs_le]
    constructor <;> linarith [P.nonneg z, Q.nonneg z, (f i).nonneg z]
  · filter_upwards [h'] with z hz
    simpa using (hz.sub_const (P z)).abs

theorem tendsto_of_dominated [l.IsCountablyGenerated] (Q : Profile G)
    (h : ∀ᶠ i in l, f i ≤ Q)
    (h' : ∀ z, Tendsto (fun i => f i z) l (𝓝 (P z))) :
    Tendsto f l (𝓝 P) :=
  tendsto_of_ae_dominated Q (h.mono fun _ hi => .of_forall hi) (.of_forall h')

theorem tendsto_mass (hf : Tendsto f l (𝓝 P)) :
    Tendsto (fun i => (f i).mass) l (𝓝 P.mass) :=
  (continuous_mass.tendsto _).comp hf

theorem exists_freq_bound (P : Profile G) :
    ∃ b, P.On {z | z.freq ≤ b} := by
  obtain ⟨b, hb⟩ := (P.compact.image Z.continuous_freq).bddAbove
  exact ⟨b, P.on_tsupport.subset fun z hz => hb ⟨z, hz, rfl⟩⟩

theorem tendsto_star_of_freq_bound (hf : Tendsto f l (𝓝 P)) {b : ℝ}
    (hb : ∀ᶠ i in l, (f i).On {z | z.freq ≤ b}) :
    Tendsto (fun i => star (f i)) l (𝓝 (star P)) := by
  obtain ⟨a, ha⟩ := P.exists_freq_bound
  rw [tendsto_iff_dist_tendsto_zero] at hf ⊢
  have hm : Tendsto (fun i => max a b * dist (f i) P) l (𝓝 0) := by
    simpa using hf.const_mul (max a b)
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hm
  filter_upwards [hb] with i hi
  exact On.dist_star_le (s := {z | z.freq ≤ max a b})
    (hi.subset fun z hz => show z.freq ≤ _ from le_max_of_le_right hz)
    (ha.subset fun z hz => show z.freq ≤ _ from le_max_of_le_left hz) (fun _ hz => hz)

theorem tendsto_comass_of_freq_bound (hf : Tendsto f l (𝓝 P)) {b : ℝ}
    (hb : ∀ᶠ i in l, (f i).On {z | z.freq ≤ b}) :
    Tendsto (fun i => (f i).comass) l (𝓝 P.comass) := by
  simpa using tendsto_mass (tendsto_star_of_freq_bound hf hb)

theorem tendsto_comass_of_dominated (Q : Profile G) (hf : Tendsto f l (𝓝 P))
    (h : ∀ᶠ i in l, f i ≤ Q) :
    Tendsto (fun i => (f i).comass) l (𝓝 P.comass) := by
  obtain ⟨b, hb⟩ := Q.exists_freq_bound
  exact tendsto_comass_of_freq_bound hf (h.mono fun _ hi => hb.mono hi)

theorem dist_eq_mass' (P Q : Profile G) :
    dist P Q = P.mass + Q.mass - 2 * (P ⊓ Q).mass := by
  rw [dist_eq_mass, ← mass_sup_add_mass_inf]
  ring

theorem tendsto_star (hf : Tendsto f l (𝓝 P))
    (hc : Tendsto (fun i => (f i).comass) l (𝓝 P.comass)) :
    Tendsto (fun i => star (f i)) l (𝓝 (star P)) := by
  have hi : Tendsto (fun i => f i ⊓ P) l (𝓝 P) := by
    simpa using hf.inf_nhds (tendsto_const_nhds (x := P))
  have hi' := tendsto_comass_of_dominated P hi (.of_forall fun _ => inf_le_right)
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq_mass', ← star_inf, mass_star]
  simpa [two_mul] using (hc.add_const P.comass).sub (hi'.const_mul 2)

theorem tendsto_absDiff_amp (hf : Tendsto f l (𝓝 P))
    (hc : Tendsto (fun i => (f i).comass) l (𝓝 P.comass)) :
    Tendsto (fun i => ((f i).absDiff P).amp) l (𝓝 0) := by
  have hs := tendsto_star hf hc
  rw [tendsto_iff_dist_tendsto_zero] at hf hs
  have h : Tendsto (fun i => Real.sqrt (dist (f i) P * dist (star (f i)) (star P))) l (𝓝 0) := by
    simpa using (hf.mul hs).sqrt
  refine squeeze_zero (fun _ => amp_nonneg _) (fun i => Real.le_sqrt_of_sq_le ?_) h
  simpa [mass_absDiff, comass_absDiff] using ((f i).absDiff P).amp_sq_le

theorem tendsto_amp (hf : Tendsto f l (𝓝 P))
    (hc : Tendsto (fun i => (f i).comass) l (𝓝 P.comass)) :
    Tendsto (fun i => (f i).amp) l (𝓝 P.amp) :=
  tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_amp_le ..) (tendsto_absDiff_amp hf hc))

theorem tendsto_mixed (hf : Tendsto f l (𝓝 P))
    (hc : Tendsto (fun i => (f i).comass) l (𝓝 P.comass)) :
    Tendsto (fun i => (f i).mixed) l (𝓝 P.mixed) :=
  tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_mixed_le ..) (tendsto_absDiff_amp hf hc))

theorem lowerSemicontinuous_comass : LowerSemicontinuous (comass (G := G)) := by
  intro P a ha
  have hi : Tendsto (fun Q => Q ⊓ P) (𝓝 P) (𝓝 P) := by
    simpa using (tendsto_id (α := Profile G) (x := 𝓝 P)).inf_nhds
      (tendsto_const_nhds (x := P))
  have hc := tendsto_comass_of_dominated P hi (.of_forall fun _ => inf_le_right)
  exact (hc.eventually (lt_mem_nhds ha)).mono fun _ h => h.trans_le (comass_mono inf_le_left)

theorem Lsc.isOpen_support (h : P.Lsc) : IsOpen (Function.support P) := by
  have : Function.support P = P ⁻¹' Ioi 0 := Set.ext (mem_support _)
  rw [this]; exact h.isOpen_preimage _

theorem Lsc.mass_pos (h : P.Lsc) (hne : P ≠ 0) : 0 < P.mass := by
  have hs : (Function.support P).Nonempty := by
    by_contra hs
    exact hne (ext fun _ => by_contra fun ne => hs ⟨_, ne⟩)
  exact (integral_pos_iff_support_of_nonneg P.nonneg P.integrable).mpr
    (h.isOpen_support.measure_pos _ hs)

theorem Lsc.comass_pos (h : P.Lsc) (hne : P ≠ 0) : 0 < P.comass := by
  rw [← mass_star]
  exact h.star.mass_pos (by simpa using hne)

theorem mass_ae_eq (h : P =ᵐ[κ G] Q) : P.mass = Q.mass := integral_congr_ae h

theorem comass_ae_eq (h : P =ᵐ[κ G] Q) : P.comass = Q.comass :=
  integral_congr_ae (h.mono fun _ he => congrArg _ he)

theorem amp_ae_eq (h : P =ᵐ[κ G] Q) : P.amp = Q.amp :=
  integral_congr_ae (h.mono fun _ he => congrArg _ he)

theorem mixed_ae_eq (h : P =ᵐ[κ G] Q) : P.mixed = Q.mixed :=
  integral_congr_ae (h.mono fun _ he => congrArg (· • _) he)

theorem star_ae_eq (h : P =ᵐ[κ G] Q) : (star P : Profile G).toFun =ᵐ[κ G] (star Q : Profile G).toFun := by
  have hi := h.comp_tendsto (Measure.measurePreserving_inv (κ G)).quasiMeasurePreserving.tendsto_ae
  exact hi.mono fun _ he => congrArg (_ * ·) he

end OAI.NumberTheory.BSD.Profile
