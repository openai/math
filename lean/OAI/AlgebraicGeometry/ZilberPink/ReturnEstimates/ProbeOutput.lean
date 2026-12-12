module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ProbeRay
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.ScalarBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.ElementaryBounds
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support

/-! Transcendental flare. Adapting ReturnBounds.Heights.SelectProof
(see credits there too), as we need the concrete exponent eighth. -/

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds Heights

open Filter Real MvPolynomial in
private lemma scale (w : ℂ) (hw : w ≠ 0) (ht : Transcendental ℚ w) (u : ℝ) :
    ∃ v, exp u ≤ v ∧ exp (-v) ≤ ‖w‖ ∧ Separates (ray w) eighth v := by
  let z := w^2 + blue
  have h : Transcendental ℚ z := fun h => ht (.of_pow (n:=2) (by decide)
    (by simpa [z] using h.sub (mem_algebraicClosure_iff.mp cost_blue.alg)))
  obtain ⟨s,-,-,hz⟩ := Scalar.of_prerequisites.arch z h
  obtain ⟨n,e,g⟩ := (s.grows.eventually ((eventually_ge_atTop (exp u)).and
    (eventually_ge_atTop (-log ‖w‖)))).exists
  refine ⟨_,e,(le_log_iff_exp_le (norm_pos_iff.mpr hw)).mp (neg_le.mp g),?_⟩
  change Separates (fun _ : Fin 1 => z) eighth (s.k n)
  intro P h hs
  let p := uniqueAlgEquiv ℤ (Fin 1) P
  have hp : p ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr h
  have hl := Polynomial.leadingCoeff_ne_zero.mpr hp
  have d : p.natDegree ≤ P.totalDegree := by
    -- as in ProductsProof
    have e : Finsupp.single default p.natDegree ∈ P.support := by
      rw [mem_support_iff, ← coeff_uniqueAlgEquiv]
      exact hl
    simpa using degree_le_totalDegree e
  have c := p.isGreatest_supNorm
  have ps : 0 < p.supNorm :=
    (norm_pos_iff.mpr hl).trans_le (c.2 (Set.mem_range_self p.natDegree))
  have lg : log p.supNorm ≤ s.k n ^ eighth := by
    apply (log_le_iff_le_exp ps).mpr
    apply c.isLUB.2
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [coeff_uniqueAlgEquiv]
    exact (hs.2 _).trans (exp_le_exp.mpr (sub_le_self _ (Nat.cast_nonneg _)))
  have e : Polynomial.aeval z p = aeval (fun _ => z) P :=
    eval₂_const_uniqueAlgEquiv
  rw [← e]
  exact hz n p hp ((Nat.cast_le.mpr d).trans hs.1) lg

public theorem signal :
    ∀ᵂ M, ∀ {u : ★ ℝ}, Huge u → ∀ {w : ★ ℂ}, w ≠ 0 →
      ¬ isAlg w → FlagInterpolation u w := by
  eventually M =>
  intro u hu w ne trans
  obtain ⟨v,uv,gap,h⟩ : ∃ v : ★ ℝ, u ≤ sLog v ∧ sExp (-v) ≤ cnorm w ∧
      ☆(Separates (ray w) eighth v ∧ u ≤ v) := by
    transfer [ne,trans]
    obtain ⟨v,e,g,s⟩ := scale w ne (fun h => trans (mem_algebraicClosure_iff.mpr h)) u
    exact ⟨_,(Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le e)).mpr e,g,s,
      by linarith [Real.add_one_le_exp u]⟩
  have hv : Huge v := hu.of_le (by transfer [h]; exact h.2)
  refine ⟨v,v,hv,hv.subpower_log.of_le uv,?_,Poly.self,hv.one_le,gap⟩
  intro T sub _ p hp
  refine ⟨v,Poly.self,?_⟩
  have b : T < v ^ (1/8 : ★ ℝ) := by
    simpa using sub.lt_rat hv (by norm_num : (0:ℚ) < 1/8)
  have one := hv.one_le
  transfer [h,hp,b,one]
  refine le_trans ?_ (h.1 p hp.1 (hp.2.weaken b.le)).le
  exact Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_self_of_one_le one (by unfold eighth; norm_num)))

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
