module

public import OAI.NumberTheory.ShaFiniteness.Pad.Defs
import OAI.NumberTheory.RankCircuits.XL.North.Air

/-!
## Arithmetic Frobenius on the ambient field

Use `North`'s residue-action theorem on an algebraic closure of ℚp, and
extend to Cp. Transport by each finite embedding. This gives a single
lift we can use simultaneously at algebraic points, curves, sections,
etc. It need *not* only depend on the absolute value on ℂ in ramified
situations.
-/

noncomputable section

namespace OAI.NumberTheory.BSD

open RankCircuits ShaFiniteness
open RankCircuits.XL.North

variable (p : Nat.Primes)

private lemma alg_exists :
    ∃ g : Gal(PadicAlgCl p.val/ℚ_[p.val]),
      ∀ x, ‖x‖ ≤ 1 → ‖g x - x ^ p.val‖ < 1 := by
  obtain ⟨f, hf⟩ := exists_froben p
  let i := IsAlgClosure.equiv ℚ_[p.val] (PadicAlgCl p.val) (QL p)
  have hn (x) : ‖i x‖ = ‖x‖ := by
    rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p.val] (i x),
        NormedAlgebra.norm_eq_spectralNorm ℚ_[p.val] x]
    simp only [spectralNorm, minpoly.algEquiv_eq]
  refine ⟨i.trans (f.trans i.symm), fun x hx => ?_⟩
  rw [← hn, map_sub, map_pow, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.apply_symm_apply]
  exact hf _ ((hn x).trans_le hx)

open UniformSpace in
private lemma cp_exists :
    ∃ g : Cp p ≃+* Cp p, Isometry g ∧ ∀ x, ‖x‖ ≤ 1 → ‖g x - x ^ p.val‖ < 1 := by
  obtain ⟨g, hg⟩ := alg_exists p
  -- As in SF.cp_isometry.
  have iso (a : Gal(PadicAlgCl p.val/ℚ_[p.val])) : Isometry a :=
    AddMonoidHomClass.isometry_of_norm _ fun z => (spectralNorm_eq_of_equiv a z).symm
  let G : Cp p ≃+* Cp p := Completion.mapRingEquiv g.toRingEquiv
      (iso g).continuous (iso g.symm).continuous
  have his : Isometry G := (iso g).completion_map
  refine ⟨G, his, fun x => ?_⟩
  refine Completion.induction_on x ?_ ?_
  · have ho : IsOpen {y : Cp p | ‖y‖ ≤ 1} := by
      simpa only [Metric.closedBall, dist_zero_right] using
        IsUltrametricDist.isOpen_closedBall (0 : Cp p) one_ne_zero
    have hc : IsClosed {y : Cp p | ‖G y - y ^ p.val‖ < 1} := by
      have hh : IsClosed {y : Cp p | ‖y‖ < 1} := by
        simpa only [Metric.ball, dist_zero_right] using
          IsUltrametricDist.isClosed_ball (0 : Cp p) 1
      exact hh.preimage (his.continuous.sub (continuous_id'.pow _))
    simp only [imp_iff_not_or]
    exact ho.isClosed_compl.union hc
  · intro y hy
    have hGy : G y = (g y : PadicAlgCl p.val) :=
      Completion.map_coe (iso g).uniformContinuous y
    have hp : ((y ^ p.val : PadicAlgCl p.val) : Cp p) = (y : Cp p) ^ p.val :=
      map_pow (algebraMap (PadicAlgCl p.val) (Cp p)) y p.val
    rw [hGy, ← hp, ← Completion.coe_sub, Completion.norm_coe]
    exact hg y (by rwa [Completion.norm_coe] at hy)

/-- Chosen arithmetic Frobenius on Cp. -/
public def cpFrob : Cp p ≃+* Cp p :=
  (cp_exists p).choose

public lemma cpFrob_isometry : Isometry (cpFrob p) := (cp_exists p).choose_spec.1

public lemma cpFrob_congr (x : Cp p) : ‖x‖ ≤ 1 → ‖cpFrob p x - x ^ p.val‖ < 1 :=
  (cp_exists p).choose_spec.2 x

variable {p} (e : Pad p)

/-- Arithmetic Frobenius on ℂ at a chosen finite embedding. -/
public def arithFrob : AutC :=
  e.trans ((cpFrob p).trans e.symm)

public lemma arithFrob_spec (z : ℂ) :
    e (arithFrob e z) = cpFrob p (e z) :=
  e.apply_symm_apply _

@[simp] public lemma arithFrob_norm (z : ℂ) :
    ‖e (arithFrob e z)‖ = ‖e z‖ := by
  rw [arithFrob_spec]
  simpa using (cpFrob_isometry p).dist_eq (e z) 0

public lemma arithFrob_congr (z : ℂ) (hz : ‖e z‖ ≤ 1) :
    ‖e (arithFrob e z - z ^ p.val)‖ < 1 := by
  rw [map_sub, map_pow, arithFrob_spec]
  exact cpFrob_congr p _ hz

end OAI.NumberTheory.BSD
