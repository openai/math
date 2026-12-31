module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFFields
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Axes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFWindows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcAttain -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap -- internal
import Mathlib.MeasureTheory.Integral.Bochner.Set -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Elementary power-wavefront rules

Manipulating wavefront tests without Fourier inversion. A `Hit` asserts
the existence of a non-negligible test at the given location;
`HitLo` specifies a lower exponent. This stronger predicate satisfies
natural closure properties (including saturation), whereas `Hit` is
frequently convenient in combining and interpreting qualitative results.

We get precise derivative rules by integrating by parts; iterating one
of them localizes hits in frequency given derivative estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff Accelerate FastAdditive

open scoped Dominance Price Sat.Tactic

variable {E ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]

variable {K : Scale} {N M : ℋ (ι → ℝ)} {x y z ξ η : ℋ E}

variable [MeasureSpace E]
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {u v : ℋ (E → V)} {b c p : ℝ}

-- Uniform ambient assumptions on the API.

set_option linter.unusedSectionVars false

/-! ## Exponents -/

theorem HitLo.hit (h : K.HitLo N u x ξ b) : K.Hit N u x ξ := /-impl-/
  ⟨_, h⟩

theorem HitLo.mono (h : K.HitLo N u x ξ b) (hcb : c ≤ b) : K.HitLo N u x ξ c := /-impl-/ by
  obtain ⟨χ, ha, hl⟩ := h
  exact ⟨χ, ha, hl.mono hcb⟩

theorem HitLo.close (h : ∀ c < b, K.HitLo N u x ξ c) : K.HitLo N u x ξ b := /-impl-/
  Sat.attain_lo (P := K.Aperture N x) (by sati) K b (fun χ => Axes.test χ u ξ) h

theorem HitBd.mono (h : K.HitBd N u x ξ b) (hbc : b ≤ c) : K.HitBd N u x ξ c := /-impl-/
  fun χ ha => (h χ ha).mono hbc

theorem HitLo.le (h : K.HitLo N u x ξ b) (hc : K.HitBd N u x ξ c) : b ≤ c := /-impl-/ by
  obtain ⟨χ, ha, hl⟩ := h
  exact hl.le (hc χ ha)

theorem not_hitBd_iff : ¬ K.HitBd N u x ξ b ↔ ∃ c > b, K.HitLo N u x ξ c := /-impl-/ by
  constructor
  · intro h
    unfold HitBd at h
    push Not at h
    obtain ⟨χ, ha, h⟩ := h
    obtain ⟨c, hc, hl⟩ := not_bd_iff.mp h
    exact ⟨c, hc, χ, ha, hl⟩
  · rintro ⟨c, hc, hl⟩ h
    exact hc.not_ge (hl.le h)

theorem not_hitLo_iff : ¬ K.HitLo N u x ξ b ↔ ∃ c < b, K.HitBd N u x ξ c := /-impl-/ by
  constructor
  · contrapose!
    exact fun h => HitLo.close fun c hc => by
      obtain ⟨_, hd, hl⟩ := not_hitBd_iff.mp (h c hc)
      exact hl.mono hd.le
  · rintro ⟨c, hc, h⟩ hl
    exact hc.not_ge (hl.le h)

theorem not_hit_iff : ¬ K.Hit N u x ξ ↔ ∀ b, K.HitBd N u x ξ b := /-impl-/ by
  constructor
  · intro h b
    by_contra hn
    obtain ⟨_, _, hl⟩ := not_hitBd_iff.mp hn
    exact h hl.hit
  · rintro h ⟨b, hl⟩
    obtain ⟨_, hc⟩ := exists_lt b
    exact hc.not_ge (hl.le (h _))

theorem hit_iff : K.Hit N u x ξ ↔
    ∃ χ : ℋ (E → ℂ), K.Aperture N x χ ∧ ¬ K.Negl (Axes.test χ u ξ) := /-impl-/ by
  constructor
  · rintro ⟨_, χ, ha, hl⟩
    exact ⟨χ, ha, hl.not_negl⟩
  · rintro ⟨χ, ha, h⟩
    obtain ⟨_, hl⟩ := not_negl_iff.mp h
    exact ⟨_, χ, ha, hl⟩

theorem sat_hitLo {α : ℋ (Type)} [∀ [Cur], Nonempty α]
    (K : Scale) (n : ℋ (α → ι → ℝ)) (u : ℋ (α → E → V))
    (x ξ : ℋ (α → E)) (b : ℝ) :
    Sat (fun a : ℋ α => K.HitLo (n a) (u a) (x a) (ξ a) b) := /-impl-/ by
  sati

/-! ## Movement, modulation and conjugation -/

/-- Hit strength is invariant within both tolerances. -/
theorem HitLo.move (h : K.HitLo N u x ξ b) (r : K.Res N)
    (hx : K.XNear N x y) (hξ : K.FNear N ξ η) : K.HitLo N u y η b := /-impl-/ by
  obtain ⟨χ, ha, hl⟩ := h
  have hn : K.FNear N (η - ξ) 0 := fun i => by simpa only [sub_zero] using hξ.symm i
  refine ⟨_, (ha.move hx).wave r hn, hl.congr ?_⟩
  evt []
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    simp only [smul_smul]
    rw [mul_comm (χ z), ← mul_assoc, ← Axes.add_wave, neg_add_eq_sub, sub_right_comm,
      sub_self, zero_sub]

theorem Hit.move (h : K.Hit N u x ξ) (r : K.Res N)
    (hx : K.XNear N x y) (hξ : K.FNear N ξ η) : K.Hit N u y η := /-impl-/ by
  obtain ⟨_, hl⟩ := h
  exact (hl.move r hx hξ).hit

theorem hitLo_wave_iff (η : ℋ E) :
    K.HitLo N (fun z => Axes.wave η z • u z) x ξ b ↔ K.HitLo N u x (ξ - η) b := /-impl-/ by
  unfold HitLo
  refine exists_congr fun χ => and_congr_right fun _ => ?_
  unfold Axes.ft
  have e [Cur] (z : E) : Axes.wave (-ξ) z • χ z • Axes.wave η z • u z =
      Axes.wave (-(ξ - η)) z • χ z • u z := by
    rw [smul_comm (χ z), smul_smul, ← Axes.add_wave, neg_add_eq_sub, neg_sub]
  simp only [e]

theorem hit_wave_iff (η : ℋ E) :
    K.Hit N (fun z => Axes.wave η z • u z) x ξ ↔ K.Hit N u x (ξ - η) := /-impl-/
  exists_congr fun _ => hitLo_wave_iff η

variable [BorelSpace E] [IsAxesVolume E]
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem hitLo_conj_iff {u : ℋ (E → ℂ)} :
    K.HitLo N (fun z => star (u z)) x ξ b ↔ K.HitLo N u x (-ξ) b := /-impl-/ by
  have f {ξ : ℋ E} {u : ℋ (E → ℂ)} (h : K.HitLo N u x ξ b) :
      K.HitLo N (fun z => star (u z)) x (-ξ) b := by
    obtain ⟨χ, ha, hl⟩ := h
    refine ⟨_, ha.conj, hl.mono_left ?_⟩
    evt []
    unfold Axes.ft
    conv_lhs => rw [← RCLike.norm_conj, ← integral_conj]
    simp only [smul_eq_mul, map_mul, Axes.conj_wave, Complex.star_def, le_refl]
  exact ⟨fun h => by simpa only [star_star] using f h,
    fun h => by simpa only [neg_neg] using f h⟩

theorem hit_conj_iff {u : ℋ (E → ℂ)} :
    K.Hit N (fun z => star (u z)) x ξ ↔ K.Hit N u x (-ξ) := /-impl-/
  exists_congr fun _ => hitLo_conj_iff

/-! ## Relation to pointwise values -/

section
variable {X Z : Type} [MeasurableSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

-- begin internal

private theorem extract_weight {μ : Measure X} {g : X → Z} {w : X → ℝ} {t : ℝ}
    (hg : (∫ x, g x ∂μ) ≠ 0) (hw : Integrable w μ) (hn : ∀ x, 0 ≤ w x) (ht : 0 < t) :
    ∃ x, w x * ‖∫ x, g x ∂μ‖ < ((∫ x, w x ∂μ) + t) * ‖g x‖ := by
  by_contra! h
  let A := (∫ x, w x ∂μ) + t
  let B := ‖∫ x, g x ∂μ‖
  have hA : 0 < A := add_pos_of_nonneg_of_pos (integral_nonneg hn) ht
  have hB : 0 < B := norm_pos_iff.mpr hg
  have hv : B ≤ ∫ x, w x * (B / A) ∂μ := by
    refine norm_integral_le_of_norm_le (hw.mul_const _) (Filter.Eventually.of_forall fun x => ?_)
    rw [← mul_div_assoc]
    exact (le_div_iff₀' hA).mpr (h x)
  rw [integral_mul_const, ← mul_div_assoc, le_div_iff₀' hA] at hv
  exact (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ ht) hB).not_ge hv

-- end internal

variable [Nonempty X] {μ : ℋ (Measure X)} {g : ℋ (X → Z)}

/-- Significant integral: extract a point by comparison with a reference
density of known mass (applies e.g. when the support volume itself wouldn't
give good control). -/
theorem Lo.extract_density (h : K.Lo b (∫ x, g x ∂μ)) (w : ℋ (X → ℝ))
    (hw : Ev (Integrable w μ ∧ ∀ x, 0 ≤ w x))
    (hm : K.Bd p (∫ x, w x ∂μ)) :
    ∃ x : ℋ X, Ev (g x ≠ 0) ∧ K.g.Dom (K.val ^ (b - p) * w x) ‖g x‖ := /-impl-/ by
  have he : Ev (∃ x, w x * ‖∫ x, g x ∂μ‖ < ((∫ x, w x ∂μ) + K.val ^ p) * ‖g x‖) := by
    evt [hw, h.ne_zero] with hw h
    exact extract_weight h hw.1 hw.2 (Real.rpow_pos_of_pos K.pos _)
  obtain ⟨x, hx⟩ := Ev.exists_iff.mp he
  have hn : Ev (0 ≤ w x) := hw.mono fun hw => hw.2 _
  exact ⟨x, by dominance only [hx, hn], by dominance only [hx, hn, h, hm]⟩

theorem Lo.extract_set (h : K.Lo b (∫ x, g x ∂μ)) (s : ℋ (Set X))
    (hs : Ev (MeasurableSet s ∧ μ s ≠ ⊤))
    (hg : ∀ x : ℋ X, Ev (g x ≠ 0) → Ev (x ∈ s))
    (hm : K.Bd p (μ.real s)) :
    ∃ x : ℋ X, Ev (g x ≠ 0) ∧ K.Lo (b - p) (g x) := /-impl-/ by
  refine (h.extract_density (s.indicator (fun _ => 1)) ?_ (hm.congr ?_)).imp ?_
  · evt [hs] with hs
    exact ⟨(integrable_indicator_iff hs.1).mpr (integrableOn_const hs.2),
      fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) _⟩
  · evt [hs] with hs
    rw [integral_indicator_const 1 hs.1, smul_eq_mul, mul_one]
  · rintro x ⟨hx, hlo⟩
    have he : Ev (s.indicator (fun _ => 1 : X → ℝ) x = 1) :=
      (hg x hx).mono fun hx => Set.indicator_of_mem hx _
    exact ⟨hx, by dominance only [hlo, he]⟩

end

/-- Significant wavefront test: the field itself is large somewhere within
the spatial resolution. Pay the volume scale of that resolution. -/
theorem HitLo.val (h : K.HitLo N u x ξ b) (r : K.Res N) :
    ∃ y : ℋ E, K.XNear N x y ∧ K.Lo b (Axes.vol N * ‖u y‖) := /-impl-/ by
  have := IsAxesVolume.haar E
  obtain ⟨χ, ha, hl⟩ := h
  obtain ⟨p, hp⟩ := r.extract_vol
  unfold Axes.ft at hl
  have hb : K.Bd p (volume.real (tsupport χ)) := by dominance only [ha.volume r, hp]
  obtain ⟨y, hy, hl⟩ := hl.extract_set (tsupport χ)
    ((ha.suppMod r).compact.mono fun hc =>
      ⟨(isClosed_tsupport _).measurableSet, hc.measure_lt_top.ne⟩)
    (fun _ hx => hx.mono fun hn =>
      subset_closure (left_ne_zero_of_smul (right_ne_zero_of_smul hn))) hb
  have hn : Ev (χ y ≠ 0) := hy.mono fun hn => left_ne_zero_of_smul (right_ne_zero_of_smul hn)
  have he : Ev (‖Axes.wave (-ξ) y‖ = 1) := Ev.all (Axes.norm_wave ..)
  exact ⟨y, (ha.near hn).symm, by dominance only [hp, hl, he, (ha.sym y).val]⟩

theorem Hit.val (h : K.Hit N u x ξ) (r : K.Res N) :
    ∃ y : ℋ E, K.XNear N x y ∧ ¬ K.Negl (u y) := /-impl-/ by
  obtain ⟨_, hl⟩ := h
  obtain ⟨y, hy, hl⟩ := hl.val r
  exact ⟨y, hy, by dominance only [hl, r.vol.1]⟩

theorem HitBd.of_val (r : K.Res N)
    (h : ∀ y : ℋ E, K.XNear N x y → K.Bd b (Axes.vol N * ‖u y‖)) :
    K.HitBd N u x ξ b := /-impl-/ by
  by_contra hn
  obtain ⟨_, hc, hl⟩ := not_hitBd_iff.mp hn
  obtain ⟨y, hy, hl⟩ := hl.val r
  exact hc.not_ge (hl.le (h _ hy))

theorem HitTame.bound (hu : K.HitTame N u x) (r : K.Res N) :
    ∃ b, ∀ ξ : ℋ E, K.HitBd N u x ξ b := /-impl-/ by
  obtain ⟨b, hb⟩ := hu.sym 0
  obtain ⟨c, hc⟩ := r.vol.1
  exact ⟨c + b, fun _ =>
    .of_val r fun y hy => hc.mul (Bd.of_dom (hb y hy).val).norm⟩

/-- A strongest valuation is attained. -/
theorem Hit.top (h : K.Hit N u x ξ) (r : K.Res N) (hu : K.HitTame N u x) :
    ∃ b, K.HitLo N u x ξ b ∧ K.HitBd N u x ξ b := /-impl-/ by
  let s := {b | K.HitLo N u x ξ b}
  obtain ⟨c, hc⟩ := hu.bound r
  have hne : s.Nonempty := h
  have hb : BddAbove s := ⟨c, fun _ hl => HitLo.le hl (hc _)⟩
  refine ⟨sSup s, .close fun _ hb => ?_, ?_⟩
  · obtain ⟨_, hl, hc⟩ := exists_lt_of_lt_csSup hne hb
    exact HitLo.mono hl hc.le
  · by_contra hn
    obtain ⟨_, hc, hl⟩ := not_hitBd_iff.mp hn
    exact hc.not_ge (le_csSup hb hl)

theorem HitLo.change (h : K.HitLo N u x ξ b)
    (he : ∀ y : ℋ E, K.XNear N x y → Ev (u y = v y)) : K.HitLo N v x ξ b := /-impl-/ by
  obtain ⟨χ, ha, hl⟩ := h
  have hg : Ev (∀ y, χ y ≠ 0 → u y = v y) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => he y (ha.near hy).symm
  refine ⟨χ, ha, hl.congr ?_⟩
  evt [hg] with hg
  have hg' : (fun y => χ y • u y) = fun y => χ y • v y := by
    funext y
    by_cases hy : χ y = 0
    · rw [hy, zero_smul, zero_smul]
    · rw [hg y hy]
  rw [hg']

theorem Hit.change (h : K.Hit N u x ξ)
    (he : ∀ y : ℋ E, K.XNear N x y → Ev (u y = v y)) : K.Hit N v x ξ := /-impl-/ by
  obtain ⟨_, hl⟩ := h
  exact (hl.change he).hit

/-! ## Sums and reduction to components -/

variable {χ : ℋ (E → ℂ)}

theorem Aperture.supp_smul (ha : K.Aperture N x χ) (r : K.Res N) (u : ℋ (E → V)) :
    K.SuppMod (fun y => χ y • u y) := /-impl-/ by
  intro _ _ hy hz
  exact ha.suppMod r _ _ (hy.mono fun h => left_ne_zero_of_smul h)
    (hz.mono fun h => left_ne_zero_of_smul h)

theorem FieldOK.integrable_ev (hu : K.FieldOK u) (hs : K.SuppMod u) :
    Ev (Integrable u) := /-impl-/ by
  have := IsAxesVolume.haar E
  evt [hu.smooth 0, hs.compact] with hc hs
  exact hc.continuous.integrable_of_hasCompactSupport hs

theorem Aperture.tester_int (ha : K.Aperture N x χ) (r : K.Res N) (hu : K.HitTame N u x) :
    Ev (∀ ξ, Integrable fun z => Axes.wave (-ξ) z • χ z • u z) := /-impl-/
  ((ha.field_smul r hu).integrable_ev (ha.supp_smul r u)).mono
    fun hi _ => Axes.integrable_wave hi _

/-- Only one summand needs to be tame. -/
theorem HitLo.of_add (h : K.HitLo N (u + v) x ξ b) (r : K.Res N)
    (hu : K.HitTame N u x) : K.HitLo N u x ξ b ∨ K.HitLo N v x ξ b := /-impl-/ by
  obtain ⟨χ, ha, hl⟩ := h
  change K.Lo b (Axes.test χ (u + v) ξ) at hl
  have he : Ev (Axes.test χ (u + v) ξ = Axes.test χ u ξ + Axes.test χ v ξ) := by
    evt [hl.ne_zero, ha.tester_int r hu] with hn hi
    unfold Axes.test Axes.ft at hn ⊢
    rw [← sub_eq_iff_eq_add', ← integral_sub _ (hi ξ)]
    · simp only [← smul_sub, Pi.add_apply, add_sub_cancel_left]
    · exact of_not_not fun h => hn (integral_undef h)
  by_cases hu : K.Lo b (Axes.test χ u ξ)
  · exact .inl ⟨χ, ha, hu⟩
  · have hv : K.Lo b (Axes.test χ v ξ) := by dominance only [he, hu, hl]
    exact .inr ⟨χ, ha, hv⟩

theorem Hit.of_add (h : K.Hit N (u + v) x ξ) (r : K.Res N)
    (hu : K.HitTame N u x) : K.Hit N u x ξ ∨ K.Hit N v x ξ := /-impl-/ by
  obtain ⟨_, hl⟩ := h
  exact (hl.of_add r hu).imp HitLo.hit HitLo.hit

theorem HitLo.of_sub (h : K.HitLo N (u - v) x ξ b) (r : K.Res N)
    (hu : K.HitTame N u x) : K.HitLo N u x ξ b ∨ K.HitLo N v x ξ b := /-impl-/ by
  have h' : K.HitLo N (u + -v) x ξ b := by simpa only [sub_eq_add_neg] using h
  refine (h'.of_add r hu).imp id ?_
  rintro ⟨χ, ha, hl⟩
  refine ⟨χ, ha, hl.neg.congr ?_⟩
  evt []
  simp only [Axes.ft, Pi.neg_apply, smul_neg, integral_neg, neg_neg]

theorem Hit.of_sub (h : K.Hit N (u - v) x ξ) (r : K.Res N)
    (hu : K.HitTame N u x) : K.Hit N u x ξ ∨ K.Hit N v x ξ := /-impl-/ by
  obtain ⟨_, hl⟩ := h
  exact (hl.of_sub r hu).imp HitLo.hit HitLo.hit

/-- Stability by negligible difference (`v` locally tame). -/
theorem HitLo.congr (h : K.HitLo N u x ξ b) (r : K.Res N) (hv : K.HitTame N v x)
    (he : ∀ y : ℋ E, K.XNear N x y → K.Negl (u y - v y)) :
    K.HitLo N v x ξ b := /-impl-/ by
  have h' : K.HitLo N (v + (u - v)) x ξ b := by simpa using h
  rcases h'.of_add r hv with hv | hd
  · exact hv
  · obtain ⟨y, hy, hn⟩ := hd.hit.val r
    exact (hn (he y hy)).elim

theorem Hit.congr (h : K.Hit N u x ξ) (r : K.Res N) (hv : K.HitTame N v x)
    (he : ∀ y : ℋ E, K.XNear N x y → K.Negl (u y - v y)) : K.Hit N v x ξ := /-impl-/ by
  obtain ⟨_, hl⟩ := h
  exact (hl.congr r hv he).hit

theorem Lo.extract_finset {α : ℋ (Type)} [∀ [Cur], Nonempty α]
    {Z : Type} [NormedAddCommGroup Z] {s : ℋ (Finset α)} {f : ℋ (α → Z)}
    (h : K.Lo b (∑ i ∈ s, f i)) (hs : K.Bd c (Nat.cast s.card : ℋ ℝ)) :
    ∃ i : ℋ α, Ev (i ∈ s) ∧ K.Lo (b - c) (f i) := /-impl-/ by
  have : Ev (∃ i ∈ s, ‖∑ j ∈ s, f j‖ ≤ (s.card : ℝ) * ‖f i‖) := by
    evt [h.ne_zero] with hn
    have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he => hn (by rw [he]; simp)
    obtain ⟨i, hi, hm⟩ := s.exists_max_image (fun i => ‖f i‖) hs
    refine ⟨i, hi, (norm_sum_le _ _).trans ?_⟩
    simpa using Finset.sum_le_sum hm
  obtain ⟨i, hi⟩ := Ev.exists_dep.mp this
  obtain ⟨hi, hh⟩ := Ev.and_iff.mp hi
  exact ⟨i, hi, by dominance only [h, hs, hh]⟩

theorem HitLo.of_sum {α : ℋ (Type)} [∀ [Cur], Nonempty α]
    {s : ℋ (Finset α)} {w : ℋ (α → E → V)}
    (h : K.HitLo N (fun z => ∑ i ∈ s, w i z) x ξ b) (r : K.Res N)
    (hs : K.Bd c (Nat.cast s.card : ℋ ℝ))
    (hw : ∀ i : ℋ α, Ev (i ∈ s) → K.HitTame N (w i) x) :
    ∃ i : ℋ α, Ev (i ∈ s) ∧ K.HitLo N (w i) x ξ (b - c) := /-impl-/ by
  obtain ⟨χ, ha, hl⟩ := h
  have hi : Ev (∀ i ∈ s, Integrable fun z => Axes.wave (-ξ) z • χ z • w i z) :=
    Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi =>
      (ha.tester_int r (hw i hi)).mono fun h => h ξ
  have hl : K.Lo b (∑ i ∈ s, Axes.test χ (w i) ξ) := by
    refine hl.congr ?_
    evt [hi] with h
    simp only [Axes.test, Axes.ft, Finset.smul_sum]
    exact integral_finsetSum _ h
  obtain ⟨i, hi, hl⟩ := hl.extract_finset hs
  exact ⟨i, hi, χ, ha, hl⟩

theorem Hit.of_sum {α : ℋ (Type)} [∀ [Cur], Nonempty α]
    {s : ℋ (Finset α)} {w : ℋ (α → E → V)}
    (h : K.Hit N (fun z => ∑ i ∈ s, w i z) x ξ) (r : K.Res N)
    (hs : K.Modt (Nat.cast s.card : ℋ ℝ))
    (hw : ∀ i : ℋ α, Ev (i ∈ s) → K.HitTame N (w i) x) :
    ∃ i : ℋ α, Ev (i ∈ s) ∧ K.Hit N (w i) x ξ := /-impl-/ by
  obtain ⟨_, hl⟩ := h
  obtain ⟨_, hs⟩ := hs
  obtain ⟨_, hi, hl⟩ := hl.of_sum r hs hw
  exact ⟨_, hi, hl.hit⟩

theorem HitLo.extract_finite {α : Type} [Fintype α] {w : ℋ (α → E → V)}
    (h : K.HitLo N (fun z => ∑ i, w i z) x ξ b) (r : K.Res N)
    (hw : ∀ i, K.HitTame N (w i) x) :
    ∃ i, K.HitLo N (w i) x ξ b := /-impl-/ by
  classical
  generalize (Finset.univ : Finset α) = s at h
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty] at h
    obtain ⟨_, _, hn⟩ := h.hit.val r
    exact (hn .zero).elim
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi] at h
    change K.HitLo N (w i + fun z => ∑ j ∈ s, w j z) x ξ b at h
    exact (h.of_add r (hw i)).elim (fun hl => ⟨i, hl⟩) ih

theorem test_clm (a : V →L[ℂ] W) (u : E → V) (χ : E → ℂ) (ξ : E)
    (hi : Integrable fun z => Axes.wave (-ξ) z • χ z • u z) :
    Axes.test χ (a ∘ u) ξ = a (Axes.test χ u ξ) := /-impl-/ by
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  simpa only [Axes.test, Axes.ft, Function.comp_apply, map_smul] using
    a.integral_comp_comm hi

theorem HitLo.of_map {a : ℋ (V →L[ℂ] W)}
    (h : K.HitLo N (a ∘ u) x ξ b) (r : K.Res N)
    (hu : K.HitTame N u x) (ha : K.Bd p a) : K.HitLo N u x ξ (b - p) := /-impl-/ by
  obtain ⟨χ, hap, hl⟩ := h
  have hd : Ev (‖Axes.test χ (a ∘ u) ξ‖ ≤ ‖a‖ * ‖Axes.test χ u ξ‖) := by
    evt [hap.tester_int r hu] with hi
    rw [test_clm _ _ _ _ (hi ξ)]
    exact a.le_opNorm _
  refine ⟨χ, hap, ?_⟩
  unfold Axes.test at hd
  dominance only [ha, hd, hl]

theorem Hit.of_map {a : ℋ (V →L[ℂ] W)}
    (h : K.Hit N (a ∘ u) x ξ) (r : K.Res N)
    (hu : K.HitTame N u x) (ha : K.Modt a) : K.Hit N u x ξ := /-impl-/ by
  obtain ⟨_, hl⟩ := h
  obtain ⟨_, ha⟩ := ha
  exact (hl.of_map r hu ha).hit

theorem HitLo.of_fixedMap {a : V →L[ℂ] W}
    (h : K.HitLo N (a ∘ u) x ξ b) (r : K.Res N) (hu : K.HitTame N u x) :
    K.HitLo N u x ξ b := /-impl-/ by
  simpa only [sub_zero] using h.of_map r hu (p := 0) (by dominance only)

theorem HitTame.post (hu : K.HitTame N u x) (L : V →L[ℂ] W) :
    K.HitTame N (L ∘ u) x := /-impl-/
  fun y hy => (hu y hy).clm (L.restrictScalars ℝ)

theorem hitLo_pi_iff {α : Type} [Fintype α] {u : ℋ (E → α → W)}
    (r : K.Res N) (hu : K.HitTame N u x) :
    K.HitLo N u x ξ b ↔ ∃ i, K.HitLo N (fun z => u z i) x ξ b := /-impl-/ by
  classical
  let L : α → (α → W) →L[ℂ] W := fun i => ContinuousLinearMap.proj i
  let R := ContinuousLinearMap.single ℂ (fun _ : α => W)
  constructor
  · intro h
    have h : K.HitLo N (fun z => ∑ i, R i (L i (u z))) x ξ b :=
      h.change fun z _ => Ev.all (Finset.univ_sum_single (u z)).symm
    obtain ⟨i, hi⟩ := h.extract_finite r (fun i => (hu.post (L i)).post (R i))
    exact ⟨i, HitLo.of_fixedMap (a := R i) hi r (hu.post (L i))⟩
  · rintro ⟨i, hi⟩
    exact HitLo.of_fixedMap (a := L i) hi r hu

theorem hit_pi_iff {α : Type} [Fintype α] {u : ℋ (E → α → W)}
    (r : K.Res N) (hu : K.HitTame N u x) :
    K.Hit N u x ξ ↔ ∃ i, K.Hit N (fun z => u z i) x ξ := /-impl-/ by
  unfold Hit
  simp only [hitLo_pi_iff r hu]
  exact exists_comm

/-! ## Multipliers -/

theorem HitLo.cmul_lo (h : K.HitLo N u x ξ b) {a : ℋ ℂ} (ha : K.Lo p a) :
    K.HitLo N (fun z => a • u z) x ξ (b + p) := /-impl-/ by
  obtain ⟨χ, hap, hl⟩ := h
  have he : Ev (Axes.test χ (fun z => a • u z) ξ = a • Axes.test χ u ξ) := by
    evt []
    unfold Axes.test Axes.ft
    simp only [smul_comm _ a, integral_smul]
  refine ⟨χ, hap, ?_⟩
  unfold Axes.test at he
  dominance only [hl, he, ha]

/-- Multiplier with symbol bounds at resolution: hits can only be lost; pay the size
exponent of the multiplier. -/
theorem HitLo.of_smul {a : ℋ (E → ℂ)}
    (h : K.HitLo N (fun z => a z • u z) x ξ b) (r : K.Res N)
    (ha : ∀ y : ℋ E, K.XNear N x y → K.g.Sym ⊤ a y N (K.val ^ p)) :
    K.HitLo N u x ξ (b - p) := /-impl-/ by
  let d : ℋ ℂ := Complex.ofReal ((K.val ^ p)⁻¹)
  let ψ : ℋ (E → ℂ) := fun z => d * a z
  have hd : K.Mag (-p) d := by unfold d; dominance only
  obtain ⟨χ, hap, hl⟩ := h.cmul_lo hd.lo
  have hap' : K.Aperture N x (χ * ψ) :=
    hap.mul r fun y hy =>
      ((Gauge.Sym.const hd.bd.dom).mul (ha y hy)).mono (by dominance only)
  refine ⟨_, hap', ?_⟩
  simpa only [ψ, sub_eq_add_neg, Pi.mul_apply, mul_smul] using hl

theorem Hit.of_smul {a : ℋ (E → ℂ)}
    (h : K.Hit N (fun z => a z • u z) x ξ) (r : K.Res N) (p : ℝ)
    (ha : ∀ y : ℋ E, K.XNear N x y → K.g.Sym ⊤ a y N (K.val ^ p)) :
    K.Hit N u x ξ := /-impl-/ by
  obtain ⟨_, hl⟩ := h
  exact (hl.of_smul r ha).hit

/-- Matrix multiplier: same rule as `HitLo.of_smul`, here for tame fields.
Expand the multiplier in a fixed basis to apply the scalar rule. -/
theorem HitLo.of_action {a : ℋ (E → V →L[ℂ] W)}
    (h : K.HitLo N (fun z => a z (u z)) x ξ b) (r : K.Res N)
    (hu : K.HitTame N u x)
    (ha : ∀ y : ℋ E, K.XNear N x y → K.g.Sym ⊤ a y N (K.val ^ p)) :
    K.HitLo N u x ξ (b - p) := /-impl-/ by
  let B := Module.finBasis ℂ (V →L[ℂ] W)
  let L := fun i => (B.coord i).toContinuousLinearMap
  have hs i (y : ℋ E) (hy : K.XNear N x y) :
      K.g.Sym ⊤ (fun z => L i (a z)) y N (K.val ^ p) :=
    (ha y hy).clm ((L i).restrictScalars ℝ)
  have h : K.HitLo N (fun z => ∑ i, L i (a z) • B i (u z)) x ξ b := by
    refine h.change fun z _ => ?_
    evt []
    simpa only [sum_apply, smul_apply] using!
      congrArg (fun v : V →L[ℂ] W => v (u z)) (B.sum_repr (a z)).symm
  have ht i : K.HitTame N (fun z => L i (a z) • B i (u z)) x := fun y hy =>
    (JetMod.of_sym (hs i y hy) r.mod (by dominance only)).csmul (hu.post (B i) y hy)
  obtain ⟨i, hi⟩ := h.extract_finite r ht
  have hl : K.HitLo N (B i ∘ u) x ξ (b - p) := HitLo.of_smul hi r (hs i)
  exact hl.of_fixedMap r hu

theorem Hit.of_action {a : ℋ (E → V →L[ℂ] W)}
    (h : K.Hit N (fun z => a z (u z)) x ξ) (r : K.Res N)
    (hu : K.HitTame N u x) (p : ℝ)
    (ha : ∀ y : ℋ E, K.XNear N x y → K.g.Sym ⊤ a y N (K.val ^ p)) :
    K.Hit N u x ξ := /-impl-/ by
  obtain ⟨_, hl⟩ := h
  exact (hl.of_action r hu ha).hit

/-! ## Derivatives -/

theorem HitTame.diffWord (hu : K.HitTame N u x) (w : List ι) : K.HitTame N (pds w u) x := /-impl-/
  fun y hy => (hu y hy).pds w

theorem FieldOK.diffOne (hu : K.FieldOK u) (i : ι) : K.FieldOK (pd i u) := /-impl-/
  fun y => (hu y).pd i

theorem SuppMod.diffOne (hu : K.SuppMod u) (i : ι) : K.SuppMod (pd i u) := /-impl-/
  hu.mono (Ev.all <| fun hy => pd_tsupport_sub _ _ hy)

theorem Aperture.test_pd {χ : ℋ (E → ℂ)}
    (h : K.Aperture N x χ) (r : K.Res N) (hu : K.HitTame N u x) (i : ι) :
    Ev (∀ ξ : E, Axes.test χ (pd i u) ξ =
      (Complex.I * Axes.coord i ξ) • Axes.test χ u ξ - Axes.test (pd i χ) u ξ) := /-impl-/ by
  let w : ℋ (E → V) := fun z => χ z • u z
  have hw : K.FieldOK w := h.field_smul r hu
  have hs : K.SuppMod w := h.supp_smul r u
  have he : Ev (∀ z, StableAttractors.pd i w z = StableAttractors.pd i χ z • u z + χ z • StableAttractors.pd i u z) := by
    refine Ev.forall_iff.mpr fun z => ?_
    by_cases hz : K.XNear N x z
    · evt [(h.sym z).uc.diff le_top, (hu z hz).uc.diff le_top] with ha hb
      exact pd_smul i ha hb
    evt [h.off r hz] with ha
    have hw : w =ᶠ[nhds z] fun _ => 0 :=
      ha.mono fun _ hy => by simp only [w, hy, Pi.zero_apply, zero_smul]
    rw [pd_congr i ha, pd_congr i hw, ha.self_of_nhds]
    change _ = StableAttractors.pd i (fun _ => 0) z • _ + 0 • _
    rw [pd_const, pd_const, zero_smul, zero_smul, zero_add]
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  evt [he, hw.smooth 1, hs.compact, (hw.diffOne i).integrable_ev (hs.diffOne i),
    h.tester_int r (show K.HitTame N (StableAttractors.pd i u) x from hu.diffWord [i])] with he hw hs hi hj
  intro ξ
  unfold Axes.test
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← Axes.ft_pd (u := w) (by simpa using hw) hs]
  unfold Axes.ft
  rw [← integral_sub (Axes.integrable_wave hi _) (hj ξ)]
  simp only [← smul_sub, he, add_sub_cancel_right]

/-- Testing a derivative minus its symbol at the target frequency costs at
most the frequency resolution (in that direction). By `Aperture.test_pd`
the derivative moves to the aperture itself. -/
theorem HitLo.of_pd_sub {i : ι}
    (h : K.HitLo N (fun z => pd i u z - (Complex.I * Axes.coord i ξ) • u z) x ξ b)
    (r : K.Res N) (hu : K.HitTame N u x) (hN : K.Bd p (N i)) :
    K.HitLo N u x ξ (b - p) := /-impl-/ by
  obtain ⟨χ, ha, hl⟩ := h
  let ψ : ℋ (E → ℂ) := fun z => (N i)⁻¹ • pd i χ z
  let c : ℋ ℂ := Complex.I * Axes.coord i ξ
  let v : ℋ (E → V) := fun z => pd i u z - c • u z
  change K.Lo b (Axes.test χ v ξ) at hl
  have hd : K.HitTame N (pd i u) x := hu.diffWord [i]
  have he : Ev (Axes.test χ v ξ = -(N i • Axes.test ψ u ξ)) := by
    evt [ha.test_pd r hu i, ha.tester_int r hd, ha.tester_int r hu, r.pos i] with h hi hj hn
    calc
      _ = Axes.test χ (pd i u) ξ - c • Axes.test χ u ξ := by
        unfold Axes.test Axes.ft
        erw [← integral_smul, ← integral_sub (hi ξ) ((hj ξ).smul c)]
        simp only [Pi.smul_apply, v, smul_sub, smul_comm _ c]
      _ = -Axes.test (pd i χ) u ξ := by rw [h]; exact sub_sub_cancel_left _ _
      _ = _ := by
        unfold Axes.test Axes.ft
        rw [← integral_smul]
        simp only [ψ, smul_assoc, smul_comm (Axes.wave ..) (N i)⁻¹, smul_inv_smul₀ hn.ne']
  have hd : K.Lo (b - p) (Axes.test ψ u ξ) := by dominance only [hl, he, hN]
  exact ⟨_, ha.pd r i, hd⟩

theorem HitLo.of_pd {i : ι}
    (h : K.HitLo N (pd i u) x ξ b) (r : K.Res N)
    (hu : K.HitTame N u x) (hN : K.Bd p (N i)) (hξ : K.Bd p (Axes.coord i ξ)) :
    K.HitLo N u x ξ (b - p) := /-impl-/ by
  let a : ℋ ℂ := Complex.I * Axes.coord i ξ
  let w : ℋ (E → V) := fun z => a • u z
  have ha : K.Bd p a := by unfold a; dominance only [hξ]
  have hs (y : ℋ E) : K.g.Sym ⊤ (fun _ => a) y N (K.val ^ p) := .const ha.dom
  have ht : K.HitTame N w x := fun y hy =>
    (JetMod.of_sym (hs y) r.mod (by dominance only)).csmul (hu y hy)
  have h' : K.HitLo N (w + (pd i u - w)) x ξ b := by simpa using h
  rcases h'.of_add r ht with h | h
  · exact HitLo.of_smul h r (fun y _ => hs y)
  · exact HitLo.of_pd_sub h r hu hN

/-- Lower bound on test strength under differentiation, in the
oscillatory regime (target frequency in this direction exceeds resolution
by a power). Use a maximal test exponent at the original field; then
`of_pd_sub` ensures the remainder can't compete with the symbol term. -/
theorem HitLo.pd (h : K.HitLo N u x ξ b) (r : K.Res N) (hu : K.HitTame N u x)
    (i : ι) (hξ : K.Lo p (Axes.coord i ξ)) (hN : ¬ K.Lo p (N i)) :
    K.HitLo N (pd i u) x ξ (b + p) := /-impl-/ by
  obtain ⟨c, hl, hc⟩ := h.hit.top r hu
  let a : ℋ ℂ := Complex.I * Axes.coord i ξ
  let w : ℋ (E → V) := fun z => a • u z
  have ha : K.Lo p a := by unfold a; dominance only [hξ]
  have h' : K.HitLo N (StableAttractors.pd i u - (StableAttractors.pd i u - w)) x ξ (c+p) := by
    simpa using hl.cmul_lo ha
  have ht : K.HitTame N (StableAttractors.pd i u) x := hu.diffWord [i]
  rcases h'.of_sub r ht with h' | h'
  · exact h'.mono (by price only [h.le hc])
  obtain ⟨_, hlt, hb⟩ := not_lo_iff.mp hN
  have := (h'.of_pd_sub r hu hb).le hc
  exfalso
  price only [this, hlt]

theorem Hit.modt (h : K.Hit N u x ξ) (r : K.Res N) (hu : K.HitTame N u x) : K.Modt ξ := /-impl-/ by
  obtain ⟨b, hl⟩ := h
  refine modt_from_axes fun i => ?_
  have ht : K.HitTame N (StableAttractors.pd i u) x := hu.diffWord [i]
  obtain ⟨c, hc⟩ := ht.bound r
  obtain ⟨p, hp⟩ := r.mod i
  refine ⟨max p (c - b), ?_⟩
  by_contra hn
  obtain ⟨q, hq, hξ⟩ := not_bd_iff.mp hn
  have hN : ¬ K.Lo q (N i) := by dominance only [hq, hp]
  have := (hl.pd r hu i hξ hN).le (hc _)
  price only [hq, this]

theorem Hit.of_pd {i : ι} (h : K.Hit N (pd i u) x ξ) (r : K.Res N)
    (hu : K.HitTame N u x) : K.Hit N u x ξ := /-impl-/ by
  obtain ⟨q, hq⟩ := h.modt r (hu.diffWord [i])
  have hξ : K.Bd q (Axes.coord i ξ) := .of_dom (hq.dom.clm _)
  obtain ⟨_, hl⟩ := h
  obtain ⟨p, hp⟩ := r.mod i
  exact (hl.of_pd r hu (hp.mono (le_max_left ..)) (hξ.mono (le_max_right ..))).hit

theorem Hit.of_pds {w : List ι} (h : K.Hit N (pds w u) x ξ) (r : K.Res N)
    (hu : K.HitTame N u x) : K.Hit N u x ξ := /-impl-/ by
  induction w with
  | nil => exact h
  | cons i w ih =>
    simp only [pds_cons] at h
    exact ih (h.of_pd r (hu.diffWord w))

theorem Hit.pd (h : K.Hit N u x ξ) (r : K.Res N) (hu : K.HitTame N u x)
    (i : ι) (hξ : ¬ K.g.Dom (Axes.coord i ξ) (N i)) :
    K.Hit N (StableAttractors.pd i u) x ξ := /-impl-/ by
  obtain ⟨p, hp⟩ := r.extract_mag i
  have hn : ¬ K.Bd p (Axes.coord i ξ) := by dominance only [hp, hξ]
  obtain ⟨_, hlt, hlo⟩ := not_bd_iff.mp hn
  obtain ⟨_, hl⟩ := h
  exact (hl.pd r hu i hlo (by dominance only [hp, hlt])).hit

/-- Frequency localization by repeated derivatives in one direction. -/
theorem Hit.coord (h : K.Hit N u x ξ) (r : K.Res N) (hu : K.HitTame N u x)
    (i : ι) (hN : K.Bd p (N i)) (b : ℝ)
    (hpd : ∀ n : ℕ, ∀ y : ℋ E, K.XNear N x y →
      K.Bd (b + n*p) (pds (List.replicate n i) u y)) :
    K.Bd p (Axes.coord i ξ) := /-impl-/ by
  obtain ⟨a, ha⟩ := h
  by_contra hn
  obtain ⟨q, hq, hlo⟩ := not_bd_iff.mp hn
  have hl (n : ℕ) : K.HitLo N (pds (List.replicate n i) u) x ξ (a + n*q) := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [List.replicate_succ, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact ih.pd r (hu.diffWord _) i hlo (by dominance only [hq, hN])
  obtain ⟨p', hv⟩ := r.vol.1
  obtain ⟨n, hn⟩ := exists_nat_gt ((p'+b-a)/(q-p))
  rw [div_lt_iff₀ (sub_pos.mpr hq)] at hn
  obtain ⟨y, hy, hl⟩ := (hl n).val r
  dominance only [hv, hl, hpd n y hy, hn]

theorem Hit.freq (h : K.Hit N u x ξ) (r : K.Res N)
    (m : K.Res M) (hNM : ∀ i, K.g.Dom (N i) (M i)) (b : ℝ)
    (hu : ∀ y : ℋ E, K.XNear N x y → K.g.Sym ⊤ u y M (K.val ^ b)) :
    K.FNear M ξ 0 := /-impl-/ by
  have ht : K.HitTame N u x := fun y hy =>
    JetMod.of_sym (hu y hy) m.mod (by dominance only)
  intro i
  simp only [sub_zero]
  obtain ⟨p, hp⟩ := m.extract_mag i
  have hN : K.Bd p (N i) := by dominance only [hp, hNM i]
  have hb : K.Bd p (Axes.coord i ξ) := by
    refine h.coord r ht i hN b (fun n y hy => ?_)
    have hd := (hu y hy).bound (List.replicate n i) le_top
    simp only [List.map_replicate, List.prod_replicate] at hd
    dominance only [hd, hp]
  dominance only [hp, hb]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
