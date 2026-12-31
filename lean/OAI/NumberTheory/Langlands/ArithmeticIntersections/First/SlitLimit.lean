module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slot
import OAI.NumberTheory.Langlands.RollIntegral
import OAI.NumberTheory.Langlands.StepOn.Calculus

/-!
# Passing slit lengths to the ordinary limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

open Digit OrdFrame Filter Topology _root_.MeasureTheory

variable {o : OrdFrame} {p : ℕ} [Fact p.Prime]

/-- Moving point test for slit accuracy. `a n u` is an unscaled length at a
single axis; `A u` is the final integral density (**includes exp**). -/
structure SlitLimit (o : OrdFrame) (p : ℕ) [Fact p.Prime]
    (a : ℕ → ℝ → ℝ) (A : ℝ → ℝ) : Prop where
  step : ∀ᶠ n in o.U.f, StepOn (a n) (slit p)
  integrable : IntegrableOn A (slit p)
  shared : ∀ u : ℕ → ℝ, (∀ᶠ n in o.U.f, u n ∈ slit p) →
    ∃ x, Tendsto (fun n => Real.exp (u n) * a n (u n) / (n.factorial : ℝ)^2) o.U.f (𝓝 x)
      ∧ Tendsto (fun n => A (u n)) o.U.f (𝓝 x)

variable {a : ℕ → ℝ → ℝ} {A : ℝ → ℝ}

omit [Fact p.Prime] in
lemma slit_integrable {c : ℝ → ℝ} (hc : StepOn c (slit p)) :
    IntegrableOn (fun u => Real.exp u * c u) (slit p) :=
  hc.integrableOn_Ioc.integrable.bdd_mul (c := 1) Real.continuous_exp.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu => by
      simpa [Real.norm_eq_abs] using Real.exp_le_exp.mpr hu.2)

lemma SlitLimit.tendsto (h : SlitLimit o p a A) :
    Tendsto (fun n => (∫ u in slit p, Real.exp u * a n u) / (n.factorial : ℝ)^2)
      o.U.f (𝓝 (∫ u in slit p, A u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, he⟩ : ∃ δ > 0, δ * volume.real (slit p) < ε := by
    refine ⟨ε / (volume.real (slit p) + 1), by positivity, ?_⟩
    field_simp
    linarith
  have hu : ∀ᶠ n in o.U.f, ∀ u ∈ slit p,
      ‖Real.exp u * a n u / (n.factorial : ℝ)^2 - A u‖ ≤ δ := by
    apply o.U.eventually_forall.mpr
    intro u
    by_cases hun : ∀ᶠ n in o.U.f, u n ∈ slit p
    · obtain ⟨x, hx, hx'⟩ := h.shared u hun
      filter_upwards [(hx.sub hx').norm.eventually (ge_mem_nhds (by
        simpa using hδ : ‖x-x‖ < δ))] with n hn _
      exact hn
    · filter_upwards [Ultrafilter.eventually_not.mpr hun] with n hn hn'
      contradiction
  filter_upwards [hu,h.step] with n hn hs
  rw [← integral_div, dist_eq_norm, ← integral_sub
    ((slit_integrable hs).integrable.div_const _) h.integrable]
  exact lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top hn) he

lemma SlitLimit.axes (h : SlitLimit o p a A) (m : Axes o) :
    Tendsto (fun n => (∫ u in slit p, Real.exp u * (Fintype.card (m.ι n) * a n u))
      / ((n.factorial : ℝ)^2 * o.M n))
      o.U.f (𝓝 (m.ρ * ∫ u in slit p, A u)) := by
  apply (m.tends.mul h.tendsto).congr
  intro n
  simp_rw [mul_left_comm (Real.exp _ ) ((Fintype.card (m.ι n) : ℝ)),
    integral_const_mul,Nat.card_eq_fintype_card]
  ring

variable {D : ℕ → Type} [∀ n, AddCommGroup (D n)] {x y : OShell p D}

lemma SlitLimit.gap_eq (h : SlitLimit o p a A) (m : Axes o)
    (he : ∀ᶠ n in o.U.f, ∀ u ∈ slit p, boxGap p (x n u) (y n u)
      = Fintype.card (m.ι n) * a n u) :
    (o.digitScale.geom p D).gap x y = m.ρ * ∫ u in slit p, A u := by
  apply Tendsto.limUnder_eq
  apply (h.axes m).congr'
  filter_upwards [he] with n hn
  exact congrArg (· / _) (setIntegral_congr_fun measurableSet_Ioc
    (fun u hu => congrArg (Real.exp u * ·) (hn u hu).symm))

private lemma lim_le {v w : ℕ → ℝ} {b} (hw : Tendsto w o.U.f (𝓝 b))
    (he : ∀ᶠ n in o.U.f, 0 ≤ v n ∧ v n ≤ w n) : limUnder o.U.f v ≤ b := by
  obtain ⟨t, -, ht⟩ : ∃ t ∈ Set.Icc 0 (b+1), Tendsto v o.U.f (𝓝 t) := by
    refine isCompact_Icc.ultrafilter_le_nhds' (o.U.ultra.map v) ?_
    change ∀ᶠ n in o.U.f, 0 ≤ v n ∧ v n ≤ b+1
    filter_upwards [he, hw.eventually (ge_mem_nhds (lt_add_one b))] with n hv hn
    exact ⟨hv.1,hv.2.trans hn⟩
  rw [ht.limUnder_eq]
  exact le_of_tendsto_of_tendsto ht hw (he.mono fun _ => And.right)

/-- These bounds do not require valid representatives. -/
lemma SlitLimit.gap_le (h : SlitLimit o p a A) (m : Axes o)
    (he : ∀ᶠ n in o.U.f, ∀ u ∈ slit p, boxGap p (x n u) (y n u)
      ≤ Fintype.card (m.ι n) * a n u) :
    (o.digitScale.geom p D).gap x y ≤ m.ρ * ∫ u in slit p, A u := by
  apply lim_le (h.axes m)
  filter_upwards [he,h.step] with n hn hs

  let g u := Real.exp u * boxGap p (x n u) (y n u)
  have hg : 0 ≤ g := fun u => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  let k u := Real.exp u * (Fintype.card (m.ι n) * a n u)
  have hk : IntegrableOn k (slit p) := slit_integrable (hs.map _)
  have le : ∀ u ∈ slit p, g u ≤ k u :=
    fun u hu => mul_le_mul_of_nonneg_left (hn _ hu) (Real.exp_pos _).le
  have hp : 0 ≤ (n.factorial : ℝ)^2 * o.M n := by positivity
  refine ⟨div_nonneg (integral_nonneg hg) hp, div_le_div_of_nonneg_right ?_ hp⟩
  change ∫ u in slit p, g u ≤ ∫ u in slit p, k u
  by_cases h : IntegrableOn g (slit p)
  · exact setIntegral_mono_on h hk measurableSet_Ioc le
  rw [integral_undef h]
  exact setIntegral_nonneg measurableSet_Ioc (fun u hu => (hg u).trans (le u hu))

/-! Computing limits along moving slit points. -/

variable {u : ℕ → ℝ} {v : ℝ}

omit [Fact p.Prime] in
lemma slit_tends (hu : ∀ᶠ n in o.U.f, u n ∈ slit p) :
    ∃ v ∈ Set.Icc (-logP p) 0, Tendsto u o.U.f (𝓝 v) :=
  isCompact_Icc.ultrafilter_le_nhds' (o.U.ultra.map u)
    (hu.mono fun _ hx => Set.Ioc_subset_Icc_self hx)

omit [Fact p.Prime] in
lemma slit_freeze {α : Type*} {f : ℝ → α} (hu : ∀ᶠ n in o.U.f, u n ∈ slit p)
    (hf : StepOn f (slit p)) :
    ∃ x ∈ slit p, ∀ᶠ n in o.U.f, f (u n) = f x := by
  have : ∃ᶠ n in o.U.f, ∃ a ∈ f '' slit p, f (u n) = a :=
    hu.frequently.mono fun n hn => ⟨_,⟨_,hn,rfl⟩,rfl⟩
  obtain ⟨-, ⟨x,hx,rfl⟩, e⟩ := hf.finite_image.frequently_exists.mp this
  exact ⟨x,hx,Ultrafilter.frequently_iff_eventually.mp e⟩

lemma tends_rd (p : ℕ) [Fact p.Prime] (h : Tendsto u o.U.f (𝓝 v)) (H : ℝ) :
    Tendsto (fun n =>
      (roundDepth p n.factorial H (u n) : ℝ) * logP p / n.factorial)
      o.U.f (𝓝 (H * Real.exp (-v))) := by
  have hT : Tendsto (fun n => (roundTemp n.factorial H : ℝ)) o.U.f (𝓝 H) :=
    (tendsto_roundTemp _).comp o.digitScale.tends
  have hR : Tendsto (fun n => (roundRadius p n.factorial (u n) : ℝ) * logP p)
      o.U.f (𝓝 (Real.exp (-v))) := by
    have he : Tendsto (fun n => Real.exp (-u n)) o.U.f (𝓝 (Real.exp (-v))) :=
      Real.continuous_exp.continuousAt.tendsto.comp h.neg
    have hu := he.mul (tendsto_const_nhds (x := (1:ℝ)) |>.add
      (tendsto_const_nhds.div_atTop (a := logP p)
        (tendsto_atTop_add_const_right _ 1 o.tends)))
    rw [add_zero,mul_one] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le he hu
      (fun _ => (roundRadius_bounds ..).1.le) (fun _ => (roundRadius_bounds ..).2)
  apply (hT.mul hR).congr
  intro n
  rw [roundDepth]
  push_cast
  field_simp

lemma tends_age (o : OrdFrame) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => (⌈n.factorial * x⌉₊ : ℝ) / n.factorial) o.U.f (𝓝 x) := by
  have hu := tendsto_const_nhds (x := x) |>.add
    (tendsto_const_nhds.div_atTop (a := (1:ℝ)) o.tends)
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro n
    field_simp
    rw [mul_comm x]
    exact Nat.le_ceil _
  · intro n
    field_simp
    exact (Nat.ceil_lt_add_one (by positivity)).le

/-! Limit of the exact slit width for step slots. -/
variable {F : GField} {X : Profile F.G}

lemma tends_rollN_sum (o : OrdFrame) (X : Profile F.G) (p : ℕ) [Fact p.Prime] (u : ℝ) :
    Tendsto (fun n =>
        (((rollN X p u n.factorial).sum fun _ a => a : ℕ) : ℝ) / n.factorial)
      o.U.f (𝓝 ((X.roll p u).sum fun _ x => x)) := by
  have ht (z) := tends_age o (show 0 ≤ X.roll p u z from X.roll_nonneg _ _ _)
  apply (tendsto_finsetSum (X.roll p u).support (fun z _ => ht z)).congr
  intro n
  rw [Finsupp.sum_of_support_subset _ (rollN_support ..) _ (fun _ _ => rfl)]
  simp only [Nat.cast_sum,rollN_apply, Finset.sum_div]

/-- Width coefficient: degree times vertical exponent plus horizontal letter count. -/
def slotDegree (X : Profile F.G) (p : ℕ) [Fact p.Prime]
    (v : ℕ → ℕ) (n : ℕ) (u : ℝ) : ℕ :=
  Module.finrank ℚ F * v n + ((rollN X p u n.factorial).sum fun _ x => x)

private def density (X : Profile F.G) (p : ℕ) [Fact p.Prime]
    (s : ℝ) (u : ℝ) : ℝ :=
  Module.finrank ℚ F * (s / logP p) + ((X.roll p u).sum fun _ x => x)

private lemma density_step (hX : X.Step) (s : ℝ) :
    StepOn (density X p s) (slit p) :=
  (hX.roll p).map (fun t => _ + (t.sum fun _ x => x))

private lemma integral_density (hX : X.Step) (s : ℝ) :
    (∫ u in slit p, density X p s u) = Module.finrank ℚ F * (X.mass + s) := by
  unfold density
  have hi : IntegrableOn (fun u => (X.roll p u).sum fun _ x => x) (slit p) :=
    ((hX.roll p).map (fun t => t.sum fun _ x => x)).integrableOn_Ioc
  rw [integral_add ?_ hi.integrable, X.roll_mass,
    setIntegral_const, smul_eq_mul]
  have vol : volume.real (slit p) = logP p := by simp [slit,max_eq_left (logP_pos p).le]
  have card : Nat.card F.G = Module.finrank ℚ F := IsGalois.card_aut_eq_finrank ℚ F
  rw [vol,card]
  have := logP_pos p
  field_simp
  ring
  unfold slit; exact integrable_const _

variable {v : ℕ → ℕ} {s : ℝ}

private lemma tends_degree (X : Profile F.G)
    (hv : Tendsto (fun n => (v n : ℝ) / n.factorial) o.U.f (𝓝 (s / logP p)))
    (u : ℝ) :
    Tendsto (fun n => (slotDegree X p v n u : ℝ) / n.factorial)
      o.U.f (𝓝 (density X p s u)) := by
  apply ((hv.const_mul (Module.finrank ℚ F : ℝ)).add
    (tends_rollN_sum o X p u)).congr
  intro n
  rw [slotDegree,Nat.cast_add,Nat.cast_mul]
  ring

private lemma limit (hX : X.Step) (H : ℝ)
    (hr : ∀ n, StepOn (roundDepth p n H) (slit p))
    (hv : Tendsto (fun n => (v n : ℝ) / n.factorial) o.U.f (𝓝 (s / logP p))) :
    SlitLimit o p
      (fun n u => slotDegree X p v n u * ((roundDepth p n.factorial H u : ℝ) * logP p))
      (fun u => H * density X p s u) where
  step := .of_forall fun n =>
    have hd : StepOn (slotDegree X p v n) (slit p) :=
      (rollN_step p n.factorial hX).map (fun t => _ + (t.sum fun _ x => x))
    hd.map₂ (hr _) (fun x r => x * ((r:ℝ) * logP p))
  integrable := ((density_step hX s).map (H * ·)).integrableOn_Ioc

  shared u hu := by
    obtain ⟨z,-,hz⟩ := slit_tends hu
    obtain ⟨w,-,hw⟩ := slit_freeze hu (hX.roll p)
    refine ⟨H * density X p s w, ?_, tendsto_const_nhds.congr' ?_⟩
    · have he : Tendsto (fun n => Real.exp (u n)) o.U.f (𝓝 (Real.exp z)) :=
        Real.continuous_exp.continuousAt.tendsto.comp hz
      have hd := he.mul ((tends_degree X hv w).mul (tends_rd p hz H))
      have c (x : ℝ) : Real.exp z * (x * (H * Real.exp (-z))) = H * x := by
        rw [Real.exp_neg]; field_simp
      rw [c] at hd
      apply hd.congr'
      filter_upwards [hw] with n hn
      have e : slotDegree X p v n (u n) = slotDegree X p v n w := by
        unfold slotDegree rollN
        rw [hn]
      rw [e]
      ring
    · filter_upwards [hw] with n hn
      unfold density
      rw [hn]

lemma gap_of_slotDegree (m : Axes o) (hX : X.Step) (H : ℝ)
    (hr : ∀ n, StepOn (roundDepth p n H) (slit p))
    (hv : Tendsto (fun n => (v n : ℝ) / n.factorial) o.U.f (𝓝 (s / logP p)))
    {D : ℕ → Type} [∀ n, AddCommGroup (D n)] {x y : OShell p D}
    (he : ∀ᶠ n in o.U.f, ∀ u ∈ slit p, boxGap p (x n u) (y n u) =
      Fintype.card (m.ι n) *
        (slotDegree X p v n u * ((roundDepth p n.factorial H u : ℝ) * logP p))) :
    (o.digitScale.geom p D).gap x y =
      m.ρ * Module.finrank ℚ F * H * (X.mass + s) := by
  rw [(limit hX H hr hv).gap_eq m he, integral_const_mul,integral_density hX]
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
