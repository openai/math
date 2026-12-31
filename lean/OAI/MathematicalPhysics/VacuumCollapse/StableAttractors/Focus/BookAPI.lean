module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Logbook
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ThroughAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Regular (nonoscillatory) books

Finite even-order expansions: evaluation, smoothness, Taylor coefficients,
embedding field-valued expansions as mean-mode sheets.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open ER Rows

open scoped Accelerate FastAdditive

local notation "D" => (ℝ × ℝ)

namespace Book

variable {E F X : Type}

namespace OK

variable {a b : Book E}

theorem of_imp [Zero E] [Zero F] (h : a.OK) {b : Book F}
    (e : ∀ t, a t = 0 → b t = 0) : b.OK :=
  ⟨h.1.subset (fun t => mt (e t)), fun t ho => e t (h.2 t ho)⟩

theorem map [Zero E] [Zero F] (h : a.OK) (L : E → F) (hL : L 0 = 0) :
    OK (fun t => L (a t)) :=
  h.of_imp fun _ ht => (congrArg L ht).trans hL

theorem apply [Zero E] {a : Book (X → E)} (h : a.OK) (x : X) :
    OK (fun t => a t x) :=
  h.map (· x) rfl

theorem zero [Zero E] : OK (fun _ => (0 : E)) := by simp [OK]

theorem add [AddZeroClass E] (h : a.OK) (g : b.OK) :
    OK (fun t => a t + b t) :=
  ⟨(h.1.union g.1).subset (Function.support_add ..),
   fun t ho => by simp only [h.2 t ho, g.2 t ho, add_zero]⟩

theorem neg [AddCommGroup E] (h : a.OK) :
    OK (fun t => -a t) :=
  h.map _ (neg_zero (G := E))

theorem sub [AddCommGroup E] (h : a.OK) (g : b.OK) :
    OK (fun t => a t - b t) := by simpa [sub_eq_add_neg] using h.add g.neg

theorem of_support [Zero E] (s : Finset Tick)
    (hs : ∀ t ∉ s, a t = 0) (ho : ∀ t, Odd t.n → a t = 0) : a.OK :=
  ⟨s.finite_toSet.subset fun t h => by_contra fun hn => h (hs t hn), ho⟩

theorem support [Zero E] (h : a.OK) : ∃ s : Finset Tick, ∀ t ∉ s, a t = 0 :=
  ⟨h.1.toFinset, by simp⟩

theorem bounded [Zero E] (h : a.OK) : ∃ n, ∀ t, n < t.n → a t = 0 := by
  obtain ⟨s, hs⟩ := h.support
  exact ⟨s.sup Tick.n, fun t ht => hs t (fun he => ht.not_ge (Finset.le_sup he))⟩

end OK

section
variable [AddCommGroup E] [Module ℝ E] {a b : Book E}

theorem eval_sum (s : Finset Tick) (hs : ∀ t ∉ s, a t = 0) (e : D) :
    eval e a = ∑ t ∈ s, t.mono e • a t :=
  finsum_eq_sum_of_support_subset _ (fun t ht => by_contra fun hn => ht (by simp only [hs t hn, smul_zero]))

theorem eval_map [AddCommGroup F] [Module ℝ F]
    (h : a.OK) (L : E →ₗ[ℝ] F) (e : D) :
    eval e (fun t => L (a t)) = L (eval e a) := by
  obtain ⟨s, hs⟩ := h.support
  rw [eval_sum s (fun t ht => (congrArg L (hs _ ht)).trans (map_zero _)), eval_sum s hs]
  simp only [map_sum, map_smul]

theorem eval_apply {a : Book (X → E)} (h : a.OK) (e : D) (x : X) :
    eval e a x = eval e (fun t => a t x) :=
  (eval_map h (.proj x) e).symm

theorem eval_origin (a : Book E) : eval 0 a = a 0 := by
  rw [eval, finsum_eq_single _ 0]
  · simp
  · intro t ht; simp [ht]

theorem eval_flip (h : a.OK) (e : D) :
    eval (-e.1, e.2) a = eval e a := by
  refine finsum_congr fun t => ?_
  rcases Nat.even_or_odd t.n with he | ho
  · simp [Tick.mono, he.neg_pow]
  · simp [h.2 t ho]

theorem eval_variation (h : a.OK) (x y : ℝ) :
    eval (x, y) a = eval (x, 0) a + y • (eval (x, 1) a - eval (x, 0) a) := by
  obtain ⟨s, hs⟩ := h.support
  simp only [eval_sum s hs, ← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Tick.mono]
  cases t.δ <;> simp [smul_smul, mul_comm]

theorem eval_add (h : a.OK) (g : b.OK) (e : D) :
    eval e (fun t => a t + b t) = eval e a + eval e b := by
  simp only [eval, smul_add]
  apply finsum_add_distrib
  · exact h.1.subset fun i hi hz => hi (by simp [hz])
  · exact g.1.subset fun i hi hz => hi (by simp [hz])

end

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Book E}

theorem eval_c (h : a.OK) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun e => eval e a) := by
  obtain ⟨s, hs⟩ := h.support
  simp only [eval_sum s hs]
  exact ContDiff.sum fun t _ => t.mono_c.smul contDiff_const

theorem plotCoeff_eval (h : a.OK) (z : Tick) :
    plotCoeff z (fun e => eval e a) = a z := by
  obtain ⟨s, hs⟩ := h.support
  simp only [eval_sum s hs]
  rw [plotCoeff_sum _ (fun t _ => t.mono_c.contDiffAt.smul contDiffAt_const)]
  simp only [plotCoeff_mono_const, Finset.sum_ite_eq]
  split; exacts [rfl, (hs z ‹_›).symm]

variable {a : Book (X → E)}

theorem eval_c_at (h : a.OK) (x : X) : CAt ⊤ (fun e => eval e a x) 0 := by
  simp only [eval_apply h]
  exact (eval_c (h.apply x)).contDiffAt

theorem plotCoeff_eval_at (h : a.OK) (z : Tick) (x : X) :
    plotCoeff z (fun e => eval e a x) = a z x := by
  simp only [eval_apply h]
  exact plotCoeff_eval (h.apply x) _

theorem eval_c_joint [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : a.OK) {e : F → D} {x : F → X} {y : F} {k : ℕ∞}
    (he : CAt k e y) (hx : ∀ t, CAt k (fun v => a t (x v)) y) :
    CAt k (fun v => eval (e v) a (x v)) y := by
  obtain ⟨s, hs⟩ := h.support
  simp only [eval_sum s hs, Finset.sum_apply, Pi.smul_apply]
  exact ContDiffAt.sum fun t _ => (CAt.chain t.mono_c.contDiffAt he).smul (hx t)

theorem eval_pd [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type} [Axes X ι]
    (h : a.OK) (x : X) (hd : ∀ t, DifferentiableAt ℝ (a t) x)
    (d : ι) (e : D) :
    pd d (eval e a) x = eval e (fun t => pd d (a t)) x := by
  obtain ⟨s, hs⟩ := h.support
  have hs' : ∀ t ∉ s, pd d (a t) = 0 := by
    intro t ht
    rw [hs t ht]; exact funext fun _ => pd_const d (0 : E)
  rw [eval_sum s hs, eval_sum s hs', Finset.sum_fn, pd_sum, Finset.sum_apply]
  · exact Finset.sum_congr rfl fun t _ =>
      pd_clm d (t.mono e • ContinuousLinearMap.id ℝ E) (hd t)
  · exact fun t _ => (hd t).const_smul _

end
end Book

/-! ### Zero harmonic embedding -/

theorem Tick.exists_mean (t : Tick) : (∃ i : Tone, i.tick = t ∧ i.k = 0) ↔ Even t.n := by
  constructor
  · rintro ⟨i, rfl, h⟩
    exact ⟨i.p, by rw [Tone.tick_n, Tone.n]; unfold Tone.k at h; omega⟩
  · rintro ⟨n, hn⟩
    exact ⟨⟨n, n, t.δ⟩, Tick.ext hn.symm rfl, sub_self _⟩

namespace Book

theorem coef_sheet (i : Tone) (a : Book ScalF) :
    coef i a.sheet = if i.k = 0 then (fun x => (a i.tick x : ℂ)) else 0 := rfl

theorem sheet_reality (a : Book ScalF) : Reality a.sheet := by
  intro i
  funext x
  by_cases h : i.k = 0 <;> simp [coef_sheet, h]

variable {a : Book ScalF}

theorem sheet_degree {n : ℕ} (h : ∀ t, n < t.n → a t = 0) :
    DegreeLE a.sheet n := by
  intro i hi
  ext x
  by_cases hk : i.k = 0 <;> simp [coef_sheet, hk, h i.tick hi]

theorem sheet_finite (h : a.OK) : Finite a.sheet := by
  obtain ⟨n, hn⟩ := h.bounded
  exact (sheet_degree hn).finite

theorem sheet_harmonic_of (t : Tick) (h : Odd t.n → a t = 0)
    (θ : ℝ) (x : StableAttractors.X 4) :
    harmonic t θ (atPt x a.sheet) = Complex.ofReal (a t x) := by
  rcases Nat.even_or_odd t.n with he | ho
  · obtain ⟨i, hi, hk⟩ := (Tick.exists_mean t).mpr he
    rw [harmonic, Finset.sum_eq_single_of_mem i (Tick.mem_tones.mpr hi)]
    · simp [coef_sheet, Tone.cis, hi, hk]
    · intro j hj hn
      have hne : j.k ≠ 0 :=
        fun he => hn (Tone.ext_tick ((Tick.mem_tones.mp hj).trans hi.symm) (he.trans hk.symm))
      simp [coef_sheet, hne]
  · simp only [h ho, Pi.zero_apply, Complex.ofReal_zero, harmonic]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hk : i.k = 0 <;> simp [coef_sheet, hk, Tick.mem_tones.mp hi, h ho]

theorem sheet_harmonic (h : a.OK) (t : Tick) (θ : ℝ) (x : X 4) :
    harmonic t θ (atPt x a.sheet) = Complex.ofReal (a t x) :=
  sheet_harmonic_of t (h.2 t) θ x

theorem sheet_eval (h : a.OK) (e : D) (θ : ℝ) :
    Sheet.eval e θ a.sheet = a.eval e := by
  obtain ⟨n, hn⟩ := h.bounded
  have hs : ∀ t ∉ Finset.Iic (Tick.mk n true), a t = 0 :=
    fun t ht => hn t (lt_of_not_ge (fun he => ht (Finset.mem_Iic.mpr ⟨he, le_top⟩)))
  ext x
  have hd : DegreeLE (atPt x a.sheet) n :=
    fun i hi => congrFun (sheet_degree hn i hi) x
  rw [Sheet.eval_eq (sheet_finite h), evalC_degree _ _ hd, eval_sum _ hs]
  simp [sheet_harmonic h, Finset.sum_apply]

theorem sheet_through (h : a.OK) (x : X 4) (z : Tick) :
    Through z (atPt x a.sheet) (fun _ e => a.eval e x) := by
  simpa only [sheet_eval h] using Sheet.through_eval (sheet_finite h) x ((sheet_reality _).atPt x) z

end Book

/-! ### Done componentwise -/

namespace Book

variable {ι : Type} {a : Book (X 4 → ι → ℝ)}

theorem OK.field (h : a.OK) (i : ι) :
    OK (fun t x => a t x i) :=
  h.map (fun f x => f x i) rfl

theorem eval_field (h : a.OK) (i : ι) (e : D) (x : X 4) :
    eval e (fun t x => a t x i) x = eval e a x i := by
  rw [eval_apply h _ x, eval_apply (h.apply x), eval_apply (h.field i)]

theorem sheet_through_field (h : a.OK) (i : ι) (x : X 4) (z : Tick) :
    Through z (atPt x (sheet (fun t y => a t y i))) (fun _ e => eval e a x i) := by
  simpa only [eval_field h] using sheet_through (h.field i) x z

end Book

variable {c : Source.Config}

namespace Logbook.OK
variable {b : Logbook c}

theorem G_finite (h : b.OK) (i : IdS) :
    Finite (b.G i) :=
  Book.sheet_finite (h.metric.field i)

theorem G_through (h : b.OK) (i : IdS) (x : X 4) (z : Tick) :
    Through z (atPt x (b.G i)) (fun _ e => b.metric.eval e x i) :=
  Book.sheet_through_field h.metric i x z

end Logbook.OK

theorem Codes.P_through {a : Codes} (h : Book.OK a) (i : Port) (x : X 4) (z : Tick) :
    Through z (atPt x (a.P i)) (fun _ e => Book.eval e a x i) :=
  Book.sheet_through_field h i x z

/-! ### Interpolation -/

namespace Blend

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (B : Blend ι) (z : Tick)

theorem dials_book {f : ι → Book E} {a : Book E}
    (hf : ∀ i, (f i).OK) (ha : a.OK) :
    B.Dials z (fun i e => (f i).eval e) (fun e => a.eval e) ↔
      ∀ t ≤ z, B.Rel t (fun i => f i t) (a t) := by
  constructor
  · intro h t ht
    simpa only [Book.plotCoeff_eval (hf _), Book.plotCoeff_eval ha] using h.rel t ht
  · intro h
    refine ⟨fun i => (Book.eval_c (hf i)).contDiffAt, (Book.eval_c ha).contDiffAt, fun t ht => ?_⟩
    simp only [Book.plotCoeff_eval (hf _), Book.plotCoeff_eval ha]
    exact h t ht

theorem dials_book_at {X : Type} {f : ι → Book (X → E)} {a : Book (X → E)}
    (hf : ∀ i, (f i).OK) (ha : a.OK) (x : X) :
    B.Dials z (fun i e => (f i).eval e x) (fun e => a.eval e x) ↔
      ∀ t ≤ z, B.Rel t (fun i => f i t x) (a t x) := by
  simp only [Book.eval_apply (hf _) _ x, Book.eval_apply ha _ x]
  exact dials_book B z (fun i => (hf i).apply _) (ha.apply _)

end Blend

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
