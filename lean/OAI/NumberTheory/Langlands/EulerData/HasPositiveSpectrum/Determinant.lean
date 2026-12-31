module

public import OAI.NumberTheory.Langlands.EulerData.Continuation
public import OAI.NumberTheory.Langlands.EulerData.Mellin

/-!
# Spectral determinant identity

The determinant candidate `midDet` for the degree-one part is given by the
desired formula in terms of the completed function and edge polynomials. Thus it
is entire by the divisor result. The Mellin trace gives continuation in `u` of the
spectral zeta function and identifies its determinant with the candidate on
the right (`reg_mid`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Set Filter Complex
open scoped Topology Real

open ZetaReg Mellin MerUnits

namespace HasPositiveSpectrum

open Analysis.Langlands

variable {K : Type} [Field K] [NumberField K] {D : EulerData K} {m : ℂ → ℕ} {b : ℝ → ℕ}
  (sp : D.HasPositiveSpectrum m b) (hD : D.Tempered) {s u : ℂ}

def midDet : MerUnits :=
  const D.determinantConstant * (D.archFactor * D.L) * pairPoly sp.b_finite tauUnit

lemma midDet_formula :
    sp.midDet / pairPoly sp.b_finite tauUnit =
      const D.determinantConstant * D.completedCentered /
        D.conductorFactor.translate (-(1/2)) := by
  rw [midDet, mul_div_cancel_right, completedCentered]
  rw [mul_assoc (D.conductorFactor.translate _), mul_left_comm _ (D.conductorFactor.translate _),
     mul_div_cancel_left]

include hD in
lemma ord_midDet (s : ℂ) : sp.midDet.ord s = m s := by
  have ho := congrFun (sp.completion hD).2.1 s
  rw [ord_completed, stripSigned_eq] at ho
  rw [midDet, ord_mul, ord_mul, ord_mul, ord_const, ord_pairPoly, ho]
  ring

include hD in
lemma analytic_midDet (s : ℂ) : AnalyticAt ℂ sp.midDet s := by
  rw [← ord_nonneg_iff, sp.ord_midDet hD]
  positivity

include sp

lemma countOne : CountOne m id := by
  intro a ha
  simpa [Canonical.Count] using sp.count a ha

lemma sequenceHyp (hs : 1 < s.re) : SequenceHyp m (freq s) :=
  sp.countOne.seq_freq (fun _ hz ↦ (sp.strip _ hz).2.trans hs)

private lemma test_sum (hs : 1 < s.re) (hu : 2 ≤ u.re) :
    HasSum (fun z ↦ (stripSigned m b z : ℂ) * laplace (test s u) (z-1/2))
      ((zseries m (freq s) u -
        (zseries b (fun t ↦ freq s (edgePoint 0 t)) u +
          zseries b (fun t ↦ freq s (edgePoint 1 t)) u)) / pref u) := by
  have hu1 : 1 < u.re := by linarith
  have hu0 : 0 < u.re := by linarith
  have h (r : ℝ) :
      HasSum (fun z ↦ (edge b r z : ℂ) * freq s z ^ (-u))
        (zseries b (fun t ↦ freq s (edgePoint r t)) u) := by
    apply (hasSum_edge_iff ..).mpr
    refine (summable_of_hasFiniteSupport (sp.b_finite.subset ?_)).hasSum
    intro t ht
    exact fun e ↦ ht (by simp [e])
  have hm : HasSum (fun z ↦ (m z : ℂ) * freq s z ^ (-u)) (zseries m (freq s) u) :=
    ((sp.sequenceHyp hs).series hu1).hasSum
  refine ((hm.sub ((h 0).add (h 1))).div_const _).congr_fun (fun z ↦ ?_)
  have e : (m z : ℂ) - ((edge b 0 z : ℂ) + edge b 1 z) = stripSigned m b z := by
    rw [stripSigned_eq]
    push_cast
    ring
  rw [eq_div_iff (pref_ne hu0), ← add_mul, ← sub_mul, e]
  by_cases hz : stripSigned m b z = 0
  · simp [hz]
  rw [mul_assoc, mul_comm _ (pref u), pref_laplace ((sp.signed_strip _ hz).2.trans_lt hs) hu0]

include hD

/-- The one-sided Mellin test is allowed, including `u=2`. -/
lemma trace_mellin (hs : 1 < s.re) (hu : 2 ≤ u.re) :
    D.TraceIdentity m b (test s u) := by
  obtain ⟨hc,a,C,L,hb⟩ := test_ok hs hu
  exact sp.identity hD hb hc (.inl fun _ hx ↦ test_neg _ _ hx)
    (sp.test_sum hs hu).summable

lemma zseries_eq (hs : 1 < s.re) (hu : 2 ≤ u.re) :
    pref u * (-D.trace (test s u)) +
      (zseries b (fun t ↦ freq s (edgePoint 0 t)) u +
        zseries b (fun t ↦ freq s (edgePoint 1 t)) u)
      = zseries m (freq s) u := by
  have hu0 : 0 < u.re := by linarith
  rw [← eq_sub_iff_add_eq, mul_comm, ← eq_div_iff (pref_ne hu0)]
  exact (sp.trace_mellin hD hs hu).trace.unique (sp.test_sum hs hu)

lemma midDet_apply (hs : 1 < s.re) :
    sp.midDet s =
      (D.determinantConstant * D.archFactor s * D.eulerProduct s) *
        (edgePoly sp.b_finite 0 tauUnit s * edgePoly sp.b_finite 1 tauUnit s) := by
  have hc := (sp.completion hD).1
  have hs' : 0+1 < s.re := by linarith
  have h₁ := hc.L_ne_zero hD.growth hs'
  have h₂ := hD.archFactor_ne_zero (s := s) (by linarith)
  have hn : (const D.determinantConstant * (D.archFactor * D.L) : MerUnits) s ≠ 0 := by
    rw [const_mul_apply, mul_apply_left h₂]
    exact mul_ne_zero (Units.ne_zero _) (mul_ne_zero h₂ h₁)
  have he (r : ℝ) : 0 ≤ (edgePoly sp.b_finite r tauUnit).ord s := by
    rw [ord_edgePoly]
    positivity
  rw [midDet, mul_apply_left hn, const_mul_apply, mul_apply_left h₂, hc.L_apply hD.growth hs',
    pairPoly, mul_apply (he _) (he _), ← mul_assoc (D.determinantConstant : ℂ)]

def edgeNum (b : ℝ → ℕ) (s : ℂ) (r : ℝ) : ℂ → ℂ :=
  entireNum (zseries b (fun t ↦ freq s (edgePoint r t)))

def midNum (D : EulerData K) (b : ℝ → ℕ) (s : ℂ) : ℂ → ℂ :=
  numerator D s + (edgeNum b s 0 + edgeNum b s 1)

omit hD in
private lemma reg_edge (hs : 1 < s.re) (r : ℝ) (hr : r ≤ 1) :
    Reg (zseries b (fun t ↦ freq s (edgePoint r t))) (edgeNum b s r) 0 (mass b)
      (edgePoly sp.b_finite r tauUnit s) :=
  reg_finite_freq sp.b_finite (x := edgePoint r)
    (fun _ _ ↦ by rintro rfl; exact hs.not_ge (by simpa using hr))

lemma reg_mid (hs : 1 < s.re) :
    Reg (zseries m (freq s)) (midNum D b s)
      (residue D) (value D s + (mass b + mass b : ℂ)) (sp.midDet s) := by
  have he := sp.reg_edge hs
  have h := (reg_local hD hs).add ((he 0 (by norm_num)).add (he 1 le_rfl))
  rw [sp.midDet_apply hD hs]
  rw [add_zero, add_zero] at h
  exact h.congr (fun _ hu ↦ sp.zseries_eq hD hs hu.le)

/-- P3 (ana:mellin), (ana:value). Here the three `g` are numerators
for denominator `u-1`, entire and characterized by their spectral series.
See `numerator`, `hurwitzNum_spec`, `primeSeries_spec` and `logTerm`. -/
theorem mellin (hs : 1 < s.re) :
    ∃ g₀ g₁ g₂,
      HasZeta b (fun t ↦ freq s (edgePoint 0 t)) g₀ ∧
      HasZeta m (freq s) g₁ ∧
      HasZeta b (fun t ↦ freq s (edgePoint 1 t)) g₂ ∧
      g₁ - g₀ - g₂ = numerator D s ∧
      zeta (g₁ - g₀ - g₂) 0 = value D s := by
  have he (r : ℝ) (hr : r ≤ 1) :=
    ((countOne_finite sp.b_finite (edgePoint r)).seq_freq
      (fun _ _ ↦ by simpa using hr.trans_lt hs)).hasZeta (sp.reg_edge hs r hr)
  have hm := (sp.sequenceHyp hs).hasZeta (sp.reg_mid hD hs)
  have e : midNum D b s - edgeNum b s 0 - edgeNum b s 1 = numerator D s := by
    rw [midNum, ← sub_add_eq_sub_sub, add_sub_cancel_right]
  refine ⟨_,_,_,he 0 zero_le_one,hm,he 1 le_rfl,e,?_⟩
  rw [e]
  exact (reg_local hD hs).value

lemma midDet_isDeterminant : IsDeterminant m id sp.midDet :=
  ⟨sp.analytic_midDet hD, fun s hs ↦
    of_reg s (sp.sequenceHyp hs) (sp.reg_mid hD hs)⟩

theorem determinant : D.DeterminantLaw m id b := by
  have he (r : ℝ) (hr : r ≤ 1) :
      IsDeterminant b (edgePoint r) (edgePoly sp.b_finite r tauUnit) :=
    finite_isDeterminant sp.b_finite (fun t _ ↦ by simpa using hr)
  refine ⟨_, _, _, ?_, sp.midDet_isDeterminant hD, ?_, sp.midDet_formula⟩
  · have he0 := he 0 zero_le_one
    rwa [show (fun t : ℝ ↦ -I * t) = edgePoint 0 from funext fun t ↦ by simp [edgePoint]]
  · have he1 := he 1 le_rfl
    rwa [show (fun t : ℝ ↦ 1 - I * t) = edgePoint 1 from funext fun t ↦ by simp [edgePoint]]

end HasPositiveSpectrum
end OAI.NumberTheory.Langlands.EulerData
