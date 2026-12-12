module

public import OAI.NumberTheory.ABC.Polar.DualPush
public import OAI.NumberTheory.ABC.Polar.RetractionAPI

/-!
# Transposing the retraction

We obtain the desired extension of Witt polynomials by transposing a module
retraction (cf. §5.2). Here our module retraction is supplied directly on
the polynomial presentation in the truncated range.
-/

public section
noncomputable section

namespace OAI.NumberTheory.ABC.Polar

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {I J : Type}

/-! ## Crossing from real weights (Witt degree) to natural weights (retraction system) -/

lemma weight_wt (m : I × Fin s →₀ ℕ) :
    Finsupp.weight (wt p) m = (Finsupp.weight (genWeight p) m : ℝ) := by
  have : wt (σ := I) (s := s) p = fun i => (genWeight p i : ℝ) := by
    ext; simp [wt, genWeight]
  rw [this, Witt.weight_natCast]

lemma homog_wt_iff {K : Type*} [Field K] {g : WP I s K} {n : ℕ} :
    Homog (wt p) n g ↔ IsWeightedHomogeneous (genWeight p) g n := by
  simp [Homog, OnSupp, weight_wt, mem_support_iff, IsWeightedHomogeneous]

variable [Fintype I] [Fintype J] [Fact p.Prime] [NeZero s]

lemma image_isWeightedHomogeneous (A : I → J → ℤ) (j : J × Fin s) :
    IsWeightedHomogeneous (genWeight p) (image (K := ZMod p) p A j) (genWeight p j) := by
  apply homog_wt_iff.mp; simpa [genWeight, wt] using image_homog p A j

/-! ## Construction and degree bounds -/

variable {A : I → J → ℤ} {D q : ℕ}
    (r : TriRetraction (s := s) (image (K := ZMod p) (s := s) p A) D q)
    (hD : (D : ℝ) < (p : ℝ) ^ s)

/-- Witt polynomial polarization via duality. -/
def transfer : WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p) :=
  (wlower_perfect p hD).response.comp
    (r.L.dualMap.comp (wlower p).pair.flip)

lemma transfer_deg (g : WP J s (ZMod p)) : Deg (wt p) D (transfer r hD g) :=
  (wlower_perfect p hD).mem_response _

lemma pair_transfer (g : WP J s (ZMod p)) {u : WP I s (ZMod p)} (hu : Deg (wt p) D u) :
    (wlower p).pair u (transfer r hD g) = (wlower p).pair (r.L u) g :=
  (wlower_perfect p hD).apply_response _ hu

lemma ret_monomial_homog (m : I × Fin s →₀ ℕ) :
    Homog (wt p) (Finsupp.weight (wt p) m) (r.L (monomial m 1)) := by
  rw [weight_wt, homog_wt_iff]
  exact r.homog (isWeightedHomogeneous_monomial _ _ _ rfl)

/-- Gradedness of the transfer. -/
lemma support_transfer (g : WP J s (ZMod p)) {m}
    (hm : m ∈ (transfer r hD g).support) :
    ∃ n ∈ g.support, Finsupp.weight (wt p) n = Finsupp.weight (wt p) m := by
  obtain ⟨m', hm', e, hn⟩ :=
    (wlower_lowers p).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  obtain ⟨k, hk, n, hn', e'⟩ := (wlower_lowers p).graded.detect_overlap hn
  exact ⟨n, hn', by rw [← e', ret_monomial_homog r m' _ hk, e]⟩

lemma transfer_one : transfer r hD 1 = 1 := by
  classical
  ext m
  by_cases hm : m = 0
  · subst m
    rw [← constantCoeff_eq, ← (wlower p).pair_one,
      pair_transfer r hD _ (Deg.one (Nat.cast_nonneg D)), r.one, Action.pair_one]
    simp
  rw [coeff_one, ite_eq_right (Ne.symm hm)]
  by_contra h
  obtain ⟨n, hn, e⟩ := support_transfer r hD 1 (mem_support_iff.mpr h)
  simp only [support_one, Finset.mem_singleton] at hn
  exact (slot_weight_ge_one p hm).not_gt (by rw [← e, hn, map_zero]; exact zero_lt_one)

/-- Channel degree bound. -/
lemma transfer_axis [DecidableEq I] (g : WP J s (ZMod p)) (i : I) :
    Deg (fun x => if x.1 = i then wt p x else 0)
      ((s : ℝ) * q * (p : ℝ) ^ (s - 1)) (transfer r hD g) := by
  intro m hm
  let v (j : I) : ℝ := if j = i then 1 else 0
  obtain ⟨m', hm', e, hn⟩ :=
    (wlower_scaled p v).graded.detect_support (wlower_perfect p hD) (transfer_deg r hD g) hm
  have ec : Finsupp.weight (scaledWt p v) m' =
      (↑(∑ h : Fin s, m' (i, h) * p ^ h.val) : ℝ) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype]
    · rw [Fintype.sum_prod_type]
      simp [scaledWt, v, wt]
    · simp
  rw [pair_transfer _ _ _ (Deg.monomial hm')] at hn
  rw [show (fun x : I × Fin s => if x.1 = i then wt p x else 0) =
    scaledWt p v from funext fun x => by simp [scaledWt, v], ← e, ec]
  suffices (∑ h : Fin s, m' (i, h) * p ^ h.val) ≤ s * q * p ^ (s - 1) by exact_mod_cast this
  by_contra! h
  exact hn (by
    rw [r.kill_channel i]
    · simp
    · simpa using h)

/-! ## Equivariance -/

/-- The dual of the module property. We apply the action on the transferred
polynomial before pulling back, so we are probing even transverse directions. -/
lemma pull_wlower_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g)
    {m : ℕ} {u : WP I s (ZMod p)} (hu : IsWeightedHomogeneous (genWeight p) u m) :
    pull p A (wlower p u (transfer r hD g)) = wlower p (r.L u) g := by
  refine (wlower_perfect p hD).ext_monomial
    (pull_deg A ((wlower_lowers p).deg' (wt_nonneg p) _ (transfer_deg r hD g)))
    ((wlower_lowers p).deg' (wt_nonneg p) _ hg) ?_
  intro d _
  rw [pair_pull, ← Action.pair_mul, ← Action.pair_mul]
  let n := Finsupp.weight (genWeight p) d
  have hv : IsWeightedHomogeneous (genWeight p) (monomial d (1 : ZMod p)) n :=
    isWeightedHomogeneous_monomial _ _ _ rfl
  have h₁ := homog_wt_iff.mpr ((Homogeneous.aeval hv (image_isWeightedHomogeneous A)).mul hu)
  rcases le_or_gt (n + m) D with h | h
  · rw [pair_transfer r hD _ (h₁.deg.mono (by exact_mod_cast h)),
        r.aeval_mul (image_isWeightedHomogeneous A) hv hu h]
  · have h₂ := homog_wt_iff.mpr (hv.mul (r.homog hu))
    rw [(wlower_lowers p).graded.zero_of_deg_lt h₁ (transfer_deg r hD g) (by exact_mod_cast h),
        (wlower_lowers p).graded.zero_of_deg_lt h₂ hg (by exact_mod_cast h)]

lemma pull_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g) :
    pull p A (transfer r hD g) = g := by
  simpa [r.one] using pull_wlower_transfer r hD hg (isWeightedHomogeneous_one _ _)

/-- Evaluate `pull_wlower_transfer` at a translating point. -/
lemma shift_transfer {g : WP J s (ZMod p)} (hg : Deg (wt p) D g)
    (z : J → W p s (ZMod p)) :
    shift (encode A z) (transfer r hD g) = transfer r hD (shift z g) := by
  refine (wlower_perfect p hD).ext_monomial (Deg.shift (transfer_deg r hD g) _)
    (transfer_deg r hD _) ?_
  intro m hm
  rw [pair_transfer r hD _ (Deg.monomial hm), Action.pair_apply, Action.pair_apply,
    ← shift_wlower, ← shift_wlower, constantCoeff_shift, constantCoeff_shift,
    ← waeval_pull, pull_wlower_transfer r hD hg (isWeightedHomogeneous_monomial _ _ _ rfl)]

lemma jet_transfer {f g : WP J s (ZMod p)} (hf : Deg (wt p) D f) (hg : Deg (wt p) D g)
    {z : J → W p s (ZMod p)} {b : ℝ}
    (h : Jet z b f g) :
    Jet (encode A z) b (transfer r hD f) (transfer r hD g) := by
  rw [Jet, ← map_sub, shift_transfer r hD (hf.sub hg)]
  intro m hm
  obtain ⟨n, hn, e⟩ := support_transfer r hD _ hm
  exact (h _ hn).trans_eq e

end OAI.NumberTheory.ABC.Polar
