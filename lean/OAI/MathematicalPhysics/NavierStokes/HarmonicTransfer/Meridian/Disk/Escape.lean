module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Complex.BranchLogRoot


namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.Meridian.Disk

namespace Escape

/-- Continuous complex logarithm of a nonvanishing function on a vector space. -/
theorem exists_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℂ) (hf : Continuous f) (h : ∀ x, f x ≠ 0) :
    ∃ g : E → ℂ, Continuous g ∧ ∀ x, Complex.exp (g x) = f x := by
  have hc : IsSimplyConnected (univ : Set E) := by
    have : ContractibleSpace (univ : Set E) :=
      convex_univ.contractibleSpace univ_nonempty
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨g, hg, e⟩ := Complex.exists_continuousOn_eqOn_exp_comp hc isOpen_univ hf.continuousOn
    (by simpa using h)
  exact ⟨g, continuousOn_univ.mp hg, fun _ => e (mem_univ _)⟩

open scoped ComplexConjugate Real

private theorem angle_ge {x y w z : ℂ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx : x = s • Complex.exp w) (hy : y = t • Complex.exp z)
    (h : ‖x + y‖ ≤ max ‖x‖ ‖y‖) :
    π / 2 ≤ |w.im - z.im| := by
  by_contra! hc
  have hp : 0 < (Complex.exp w * conj (Complex.exp z)).re := by
    rw [← Complex.exp_conj, ← Complex.exp_add, Complex.exp_re]
    apply mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo _)
    simpa [sub_eq_add_neg] using abs_lt.mp hc
  have e : x * conj y = ((s * t : ℝ) : ℂ) * (Complex.exp w * conj (Complex.exp z)) := by
    rw [hx, hy, Complex.real_smul, Complex.real_smul, map_mul,
      Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hp' : 0 < (x * conj y).re := by
    rw [e, Complex.re_ofReal_mul]
    positivity
  have n := Complex.normSq_add x y
  simp only [Complex.normSq_eq_norm_sq] at n
  rcases le_max_iff.mp h with l | l
  · nlinarith [norm_nonneg (x + y)]
  · nlinarith [norm_nonneg (x + y)]

variable {γ : ℝ → ℂ}

/-- On a chord shortest in the sense of `len`, the total turning angle
must have magnitude at least π. -/
private theorem angle_change (g : ℝ × ℝ → ℂ) (hg : Continuous g)
    (h : ∀ a b : ℝ, γ b - γ a = (b - a) • Complex.exp (g (a, b)))
    {a b : ℝ} (hab : a < b)
    (len : ∀ t ∈ Ioo a b, dist (γ b) (γ a) ≤ max (dist (γ t) (γ a)) (dist (γ b) (γ t))) :
    π ≤ |(g (a, a)).im - (g (b, b)).im| := by
  let d (t : ℝ) := (g (a, t)).im - (g (t, b)).im
  have cd : Continuous d := by unfold d; fun_prop
  have lo : Icc a b ⊆ {t | π / 2 ≤ |d t|} := by
    rw [← closure_Ioo hab.ne]
    apply closure_minimal _ (isClosed_le continuous_const cd.abs)
    intro t ht
    apply angle_ge (sub_pos.mpr ht.1) (sub_pos.mpr ht.2) (h a t) (h t b)
    rw [add_comm, sub_add_sub_cancel]
    simpa only [dist_eq_norm] using len t ht
  have : (d a + d b) / 2 ∈ uIcc (d a) (d b) := by
    rcases le_total (d a) (d b) with l | l
    · rw [uIcc_of_le l]; constructor <;> linarith
    · rw [uIcc_of_ge l]; constructor <;> linarith
  obtain ⟨t, ht, e⟩ := intermediate_value_uIcc cd.continuousOn this
  rw [uIcc_of_le hab.le] at ht
  have v : π / 2 ≤ |d t| := lo ht
  rw [e, abs_div] at v
  simp [d] at v
  linarith

variable {C : ℝ × ℂ → ℂ} {K : Set ℂ}

private theorem short (hC : Continuous C) (hn : ∀ x, C (0, x) ≠ 0)
    (chord : ∀ a b, γ b - γ a = (b - a) • C (b - a, γ a)) (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b, γ a ∈ K → b - a ∈ Icc δ (2 * δ) → δ ^ 2 ≤ dist (γ b) (γ a) := by
  have : ({0} : Set ℝ) ×ˢ K ⊆ {p | p.1 < ‖C p‖} := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    obtain rfl : t = 0 := ht
    exact norm_pos_iff.mpr (hn x)
  obtain ⟨u, v, hu, -, hu', hv, h⟩ := generalized_tube_lemma isCompact_singleton hK
    (isOpen_lt continuous_fst hC.norm) this
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp hu 0 (hu' rfl)
  refine ⟨r / 3, by positivity, ?_⟩
  rintro a b ha ⟨hl, hb⟩
  have p : 0 ≤ b - a := by linarith
  have l : b - a < ‖C (b - a, γ a)‖ := by
    apply @h (b - a, γ a) ⟨sub ?_, hv ha⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg p]
    linarith
  rw [dist_eq_norm, chord, norm_smul, Real.norm_eq_abs, abs_of_nonneg p, sq]
  exact mul_le_mul hl (hl.trans l.le) (by positivity) p

-- Minimize over time-separated pairs up to a sufficiently late time
-- securing one short chord. Pairs separated by between δ and 2δ are
-- excluded (`short`); thus `len`.
private theorem close (hγ : Continuous γ) (hC : Continuous C) (hn : ∀ x, C (0, x) ≠ 0)
    (chord : ∀ a b, γ b - γ a = (b - a) • C (b - a, γ a))
    (hK : IsCompact K) (stay : ∀ a, 0 ≤ a → γ a ∈ K) {ε : ℝ} (he : 0 < ε) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ dist (γ b) (γ a) < ε ∧
      ∀ t ∈ Ioo a b, dist (γ b) (γ a) ≤ max (dist (γ t) (γ a)) (dist (γ b) (γ t)) := by
  obtain ⟨δ, hδ, lower⟩ := short hC hn chord hK
  obtain ⟨x, -, φ, hφ, tend⟩ := hK.tendsto_subseq (x := fun n => γ (n * δ))
    (fun n => stay _ (by positivity))
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp tend.cauchySeq (min ε (δ ^ 2)) (by positivity)
  let s : ℝ := φ n * δ
  let u : ℝ := φ (n + 1) * δ
  have hs : 0 ≤ s := by unfold s; positivity
  have hu : δ ≤ u - s := by
    have l : (φ n : ℝ) + 1 ≤ φ (n + 1) := by exact_mod_cast hφ (Nat.lt_succ_self n)
    unfold s u
    linarith [mul_le_mul_of_nonneg_right l hδ.le]
  let K' := (Icc 0 u ×ˢ Icc 0 u) ∩ {p | δ ≤ p.2 - p.1}
  have mem (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ u) (h : δ ≤ b - a) : (a, b) ∈ K' := by
    have l : a ≤ b := by linarith
    exact ⟨⟨⟨ha, l.trans hb⟩, ⟨ha.trans l, hb⟩⟩, h⟩
  have compact : IsCompact K' :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨⟨a, b⟩, hab, mn⟩ := compact.exists_isMinOn ⟨_, mem s u hs le_rfl hu⟩
    (f := fun p => dist (γ p.2) (γ p.1)) (by fun_prop)
  have ha : 0 ≤ a := hab.1.1.1
  have hb : b ≤ u := hab.1.2.2
  have gap : δ ≤ b - a := hab.2
  have d : dist (γ b) (γ a) < min ε (δ ^ 2) :=
    lt_of_le_of_lt (mn (mem s u hs le_rfl hu)) (hn (n + 1) (by omega) n le_rfl)
  have l : 2 * δ < b - a := by
    by_contra! h
    exact (lower _ _ (stay a ha) ⟨gap, h⟩).not_gt (lt_min_iff.mp d).2
  refine ⟨a, b, ha, by linarith, (lt_min_iff.mp d).1, fun t ht => ?_⟩
  rw [le_max_iff]
  rcases le_or_gt δ (t - a) with h | h
  · exact .inl (mn (mem a t ha (ht.2.le.trans hb) h))
  · exact .inr (mn (mem t b (ha.trans ht.1.le) hb (by linarith)))

theorem unbounded (hγ : Continuous γ) (inj : Function.Injective γ)
    (hC : Continuous C) (hn : ∀ x, C (0, x) ≠ 0)
    (chord : ∀ a b, γ b - γ a = (b - a) • C (b - a, γ a)) (hK : IsCompact K) :
    ∃ a : ℝ, 0 ≤ a ∧ γ a ∉ K := by
  by_contra! stay
  obtain ⟨f, hf, ef⟩ := exists_log (fun x => C (0, x)) (by fun_prop) hn
  obtain ⟨g, hg, eg⟩ := exists_log (fun p : ℝ × ℝ => C (p.2 - p.1, γ p.1)) (by fun_prop) (by
    rintro ⟨a, b⟩ (h : C (b - a, γ a) = 0)
    have e : b = a := inj (sub_eq_zero.mp ((chord _ _).trans (by rw [h, smul_zero])))
    rw [e, sub_self] at h
    exact hn _ h)
  -- Choose the chord angle normalized to agree on diagonal with
  -- the lifted direction field. Thus we control angular change
  -- for nearby endpoints via uniform continuity.
  let ψ (p : ℝ × ℝ) := g p - g (p.1, p.1) + f (γ p.1)
  have eψ (a b : ℝ) : γ b - γ a = (b - a) • Complex.exp (ψ (a, b)) := by
    simp only [ψ, Complex.exp_add, Complex.exp_sub, ef, eg, sub_self,
      div_mul_cancel₀ _ (hn _)]
    exact chord a b
  obtain ⟨ε, hε, uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous (f := fun x => (f x).im) (by fun_prop)) π Real.pi_pos
  obtain ⟨a, b, ha, hab, d, len⟩ := close hγ hC hn chord hK stay hε
  apply (angle_change ψ (by unfold ψ; fun_prop) eψ hab len).not_gt
  rw [dist_comm] at d
  simpa [ψ, Real.dist_eq] using uc _ (stay a ha) _ (stay b (ha.trans hab.le)) d

theorem plane {γ : ℝ → ℝ × ℝ} {C : ℝ × ℝ × ℝ → ℝ × ℝ} {K : Set (ℝ × ℝ)}
    (hγ : Continuous γ) (inj : Function.Injective γ)
    (hC : Continuous C) (hn : ∀ x, C (0, x) ≠ 0)
    (chord : ∀ a b, γ b - γ a = (b - a) • C (b - a, γ a)) (hK : IsCompact K) :
    ∃ a : ℝ, 0 ≤ a ∧ γ a ∉ K := by
  let e := Complex.equivRealProdCLM.symm
  obtain ⟨a, ha, h⟩ := unbounded (γ := fun t => e (γ t))
    (C := fun p => e (C (p.1, e.symm p.2)))
    (by fun_prop) (e.injective.comp inj) (by fun_prop) (by simpa using fun x => hn (e.symm x))
    (by intro a b; rw [← map_sub, chord, map_smul, e.symm_apply_apply]) (hK.image e.continuous)
  exact ⟨a, ha, fun h' => h (mem_image_of_mem _ h')⟩

end Escape

end HarmonicTransfer.Meridian.Disk

end

end OAI.MathematicalPhysics.NavierStokes
