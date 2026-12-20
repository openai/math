module

public import OAI.NumberTheory.HeckeWeil.Prism.Mask
public import OAI.NumberTheory.HeckeWeil.Prism.KernelAPI

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open Real Filter MeasureTheory T
open scoped Topology RealInnerProductSpace

local notation "PairS" => Pair Site

variable {p : PairS}

/-- A hinge with negative intercept vanishes near zero. -/
theorem eventually_hinge_eq_zero (hb : p.b < 0) : ∀ᶠ P in 𝓝 0, (p P)⁺ = 0 :=
  (p.lipschitz.continuous.continuousAt.eventually
    (gt_mem_nhds (by simpa using hb))).mono fun _ h => posPart_eq_zero.mpr (le_of_lt h)

lemma integrable_pair_bose [KernelAPI] (t : ℕ) (hb : p.b < 0) :
    Integrable (fun z => (p z)⁺) (bose t) :=
  (p.pl⁺).integrable_bose (eventually_hinge_eq_zero hb) t

/-- The sum of hinges for a list. -/
def hinges (s : List PairS) : PL Site := (s.map fun p => p.pl⁺).sum

@[simp] theorem hinges_nil : hinges [] = 0 := by simp [hinges]

@[simp] theorem hinges_cons (p : PairS) (s : List PairS) :
    hinges (p :: s) = p.pl⁺ + hinges s := by simp [hinges]

@[simp] theorem hinges_append (s t : List PairS) :
    hinges (s ++ t) = hinges s + hinges t := by simp [hinges]

namespace BoseMeasure

/-- A finite sum of hinges with negative intercepts. -/
inductive IsSum : PL Site → Prop
| zero : IsSum 0
| hinge {p : PairS} : p.b < 0 → IsSum p.pl⁺
| add {f g} : IsSum f → IsSum g → IsSum (f + g)

namespace IsSum

variable {f : PL Site}

theorem of_list {s : List PairS} (h : ∀ p ∈ s, p.b < 0) : IsSum (hinges s) := by
  induction s with
  | nil => rw [hinges_nil]; exact zero
  | cons p s ih =>
    simp only [List.forall_mem_cons] at h
    rw [hinges_cons]
    exact (hinge h.1).add (ih h.2)

theorem exists_list (hf : IsSum f) : ∃ s, (∀ p : PairS, p ∈ s → p.b < 0) ∧ f = hinges s := by
  induction hf with
  | zero => exact ⟨[], by simp⟩
  | @hinge p hp => exact ⟨[p], by simp [hp]⟩
  | add _ _ ih jh =>
    obtain ⟨s, hs, rfl⟩ := ih
    obtain ⟨t, ht, rfl⟩ := jh
    exact ⟨s ++ t, fun p h => (List.mem_append.mp h).elim (hs p) (ht p), (hinges_append ..).symm⟩

theorem smul (hf : IsSum f) {c : ℝ} (hc : 0 ≤ c) : IsSum (c • f) := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul]
    exact zero
  induction hf with
  | zero => rw [smul_zero]; exact zero
  | @hinge p hp =>
    convert hinge (p := c • p) (mul_neg_of_pos_of_neg hc hp) using 1
    ext P
    simp [posPart_def, mul_max_of_nonneg _ _ hc.le]
  | add _ _ ih jh => rw [smul_add]; exact ih.add jh

theorem nonneg (hf : IsSum f) : 0 ≤ f := by
  induction hf with
  | zero => exact le_rfl
  | hinge _ => exact posPart_nonneg _
  | add _ _ ih jh => exact add_nonneg ih jh

theorem eventually_eq_zero (hf : IsSum f) : ∀ᶠ P in 𝓝 0, f P = 0 := by
  induction hf with
  | zero => simp
  | hinge hp => exact eventually_hinge_eq_zero hp
  | add _ _ ih jh =>
    filter_upwards [ih, jh] with P h k
    simp [h, k]

theorem integrable [KernelAPI] (hf : IsSum f) (t : ℕ) : Integrable f (bose t) := by
  induction hf with
  | zero => exact integrable_zero _ _ _
  | hinge hp => exact integrable_pair_bose t hp
  | add _ _ ih jh => exact ih.add jh

end IsSum

/-- Unit-price Bose potential with temperature parameter. -/
def potential (t x : ℝ) := -log (1 - exp (-(x / t)))

theorem tendsto_potential {t : ℝ} (ht : 0 < t) : Tendsto (potential t) atTop (𝓝 0) := by
  have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const ht))
  unfold potential
  simpa using ((h.const_sub 1).log (by norm_num)).neg

lemma integrable_hinge [KernelAPI] (t : ℕ) (u : Site) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => (⟪u, x⟫ - a)⁺) (bose t) :=
  integrable_pair_bose (p := ⟨u, -a⟩) t (neg_neg_of_pos ha)

lemma integral_hinge [KernelAPI] (u : Site) {a : ℝ} (ha : 0 < a) :
    (∫ x, (⟪u, x⟫ - a)⁺ ∂bose 0) = ‖u‖ * potential 1 (a / ‖u‖) := by
  rw [KernelAPI.bose_hinge _ (.inl ha)]
  by_cases h : u = 0
  · simp [h]
  rw [KernelAPI.partition_full (div_pos ha (norm_pos_iff.mpr h)), potential, div_one, log_inv]

/-- Site orthonormal basis. -/
def ebasis : OrthonormalBasis (Fin 3) ℝ Site :=
  (stdOrthonormalBasis ℝ Site).reindex (finCongr (by
    change Module.finrank ℝ (WithLp 2 (ℝ × OAI.NumberTheory.Transcendence.Tensor.Plane)) = 3
    rw [(WithLp.linearEquiv ..).finrank_eq, Module.finrank_prod]
    simp [OAI.NumberTheory.Transcendence.Tensor.Plane]))

/-! ### Six-hinge buffer -/

local notation "e" => ebasis

/-- Six hinges in coordinate directions at threshold `a`. -/
def buffer (a : ℝ) : PL Site := ∑ i, ((Pair.mk (e i) (-a)).pl⁺ + (Pair.mk (-e i) (-a)).pl⁺)

private theorem buffer_apply (a : ℝ) (P : Site) :
    buffer a P = ∑ i, ((⟪e i, P⟫ - a)⁺ + (⟪-e i, P⟫ - a)⁺) := by
  rw [buffer, PL.sum_apply]
  simp [posPart_def, sub_eq_add_neg]

variable {a : ℝ} {P : Site}

theorem buffer_sum (ha : 0 < a) : IsSum (buffer a) := by
  rw [buffer, Fin.sum_univ_three]
  exact .add (.add (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))
    (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))
    )
    (.add (.hinge (neg_neg_of_pos ha)) (.hinge (neg_neg_of_pos ha)))

theorem buffer_antitone : Antitone buffer := by
  intro a b hab P
  simp only [buffer_apply, posPart_def]
  gcongr

theorem buffer_zero (h : ‖P‖ ≤ a) : buffer a P = 0 := by
  have key (u : Site) (hu : ‖u‖ = 1) : (⟪u, P⟫ - a)⁺ = 0 :=
    posPart_eq_zero.mpr (sub_nonpos.mpr ((real_inner_le_norm ..).trans (by rwa [hu, one_mul])))
  rw [buffer_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [key _ ((e).norm_eq_one i), key _ (by rw [norm_neg, (e).norm_eq_one]), add_zero]

/-- Buffer pays at least half the norm past radius `6*a`. -/
theorem buffer_bound (h : 6 * a ≤ ‖P‖) : ‖P‖ ≤ 2 * buffer a P := by
  have : ‖P‖ ≤ buffer a P + 3 * a := by
    nth_rw 1 [← (e).sum_repr' P]
    refine (norm_sum_le ..).trans ?_
    rw [buffer_apply, show 3 * a = ∑ _i : Fin 3, a by simp, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, (e).norm_eq_one, mul_one, Real.norm_eq_abs, inner_neg_left]
    generalize ⟪e i, P⟫ = x
    exact abs_le'.mpr ⟨by linarith [le_posPart (x - a), posPart_nonneg (-x - a)],
      by linarith [le_posPart (-x - a), posPart_nonneg (x - a)]⟩
  linarith

theorem integral_buffer [KernelAPI] (ha : 0 < a) :
    ∫ P, buffer a P ∂(bose 0) = 6 * potential 1 a := by
  simp_rw [buffer_apply]
  rw [integral_finsetSum]
  swap
  · exact fun i _ => (integrable_hinge 0 _ ha).add (integrable_hinge 0 _ ha)
  calc
    _ = ∑ _i : Fin 3, (potential 1 a + potential 1 a) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_add (integrable_hinge 0 _ ha) (integrable_hinge 0 _ ha),
        integral_hinge _ ha, integral_hinge _ ha, norm_neg, (e).norm_eq_one, one_mul, div_one]
    _ = _ := by rw [Fin.sum_univ_three]; ring

/-- Any function vanishing near the origin, of at most linear growth, can be
majorized by a scaled six-hinge buffer. -/
theorem exists_buffer {f : Site → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ a > 0, ∃ c ≥ 0, ∀ P, f P ≤ c * buffer a P := by
  obtain ⟨C, hC⟩ := hg
  have hC0 : 0 ≤ C := by simpa [hz.self_of_nhds] using hC 0
  obtain ⟨r, hr, hz⟩ := Metric.eventually_nhds_iff.mp hz
  have ha : 0 < r / 6 := by positivity
  refine ⟨r / 6, ha, C * (1 / r + 1) * 2, by positivity, fun P => ?_⟩
  rcases lt_or_ge ‖P‖ r with h | h
  · rw [hz (by simpa using h)]
    exact mul_nonneg (by positivity) ((buffer_sum ha).nonneg P)
  calc
    f P ≤ C * (1 + ‖P‖) := hC _
    _ ≤ C * ((1 / r + 1) * ‖P‖) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      field_simp
      linarith
    _ ≤ C * ((1 / r + 1) * (2 * buffer (r / 6) P)) := by
      gcongr
      exact buffer_bound (by linarith)
    _ = _ := by ring

theorem exists_sum {f : Site → ℝ}
    (hz : ∀ᶠ P in 𝓝 0, f P = 0) (hg : ∃ C, ∀ P, f P ≤ C * (1 + ‖P‖)) :
    ∃ s, IsSum s ∧ f ≤ s := by
  obtain ⟨_, ha, _, hc, h⟩ := exists_buffer hz hg
  exact ⟨_, (buffer_sum ha).smul hc, h⟩

theorem norm_le (f : PL Site) (hz : f 0 = 0) :
    ∃ C ≥ 0, ∀ P, ‖f P‖ ≤ C * ‖P‖ := by
  obtain ⟨C, h⟩ := f.exists_lipschitz
  exact ⟨C, C.coe_nonneg, fun P => by simpa [hz] using h.dist_le_mul P 0⟩

theorem linear_growth (f : PL Site) (hz : f 0 = 0) :
    ∃ C, ∀ P, ‖f P‖ ≤ C * (1 + ‖P‖) := by
  obtain ⟨C, hc, h⟩ := norm_le f hz
  exact ⟨C, fun P => (h P).trans (by gcongr; linarith)⟩

end BoseMeasure

open BoseMeasure

theorem integrable_hinges [KernelAPI] {s : List PairS} (hs : ∀ p ∈ s, p.b < 0) (t : ℕ) :
    Integrable (hinges s) (bose t) :=
  (IsSum.of_list hs).integrable t

end OAI.NumberTheory.HeckeWeil.Prism
