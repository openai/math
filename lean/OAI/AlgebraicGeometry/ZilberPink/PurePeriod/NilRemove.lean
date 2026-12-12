module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHRadial
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Removal for a logarithmic differential equation

Single-valued matrix solution on punctured disc; nilpotent residue.
Use the Gronwall estimate of prior work (OAI.NumberTheory.Transcendence.MumfordTate.M.RH.Radial).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open M.RH


variable {n : Type} [Fintype n] [DecidableEq n] {A B f : ℂ → Matrix n n ℂ}

private lemma pole
    (a : ContinuousAt A 0) (b : ContinuousAt B 0)
    (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ f z ∧
      z • deriv f z = f z * A z - A z * f z + B z) :
    ∃ (k : ℕ) (g : ℂ → Matrix n n ℂ), AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), g z = z ^ k • f z := by
  obtain ⟨K,hK⟩ := exists_gt (max ‖A 0‖ ‖B 0‖)
  have pK := lt_of_le_of_lt ((norm_nonneg _).trans (le_max_left _ _)) hK
  let g z := (f z,(1:ℂ))
  have m : Moderate g 0 := by
    let x : Curves.U ∅ := ⟨0,by simp⟩
    refine (moderate_branch (a := 0) (K := K+K+K)
      (x := x) (y := fun _ => x) (f := fun z _ => g z) ?_).choose_spec
    filter_upwards [h, ((a.norm.max b.norm).eventually (gt_mem_nhds hK)).filter_mono
      nhdsWithin_le_nhds] with z hz k
    refine ⟨continuousAt_const,fun _ => ⟨_,
      hz.1.differentiableAt.hasDerivAt.prodMk (hasDerivAt_const z (1 : ℂ)),?_⟩⟩
    obtain ⟨ka,kb⟩ := max_lt_iff.mp k
    rw [sub_zero,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),← norm_smul]
    dsimp only
    erw [hz.2,add_mul,add_mul]
    have l : ‖f z‖ ≤ ‖g z‖ := le_max_left _ _
    have r : 1 ≤ ‖g z‖ := by simp [g,Prod.norm_def]
    refine (norm_add_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add
      ((norm_mul_le ..).trans ?_) ((norm_mul_le ..).trans ?_))) ?_)
    · rw [mul_comm]; gcongr
    · gcongr
    · exact kb.le.trans (le_mul_of_one_le_right pK.le r)
  obtain ⟨k,hk⟩ := m
  obtain ⟨c,hc⟩ := Asymptotics.isBigO_iff.mp hk
  have s := eventually_nhdsWithin_iff.mp (h.and hc)
  refine ⟨k,_,(Complex.differentiableOn_update_limUnder_of_bddAbove
    (f := fun z => z ^ k • f z) s ?_ ?_).analyticAt s,
    eventually_mem_nhdsWithin.mono fun _ hz => Function.update_of_ne hz _ _⟩
  · exact fun z hz => (((hasDerivAt_pow k z).differentiableAt).smul
      (hz.1 hz.2).1.1.differentiableAt).differentiableWithinAt
  · refine ⟨c, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    have p := (hz.1 hz.2).2
    rw [sub_zero,norm_pow,norm_inv,inv_pow,← div_eq_mul_inv,
      le_div_iff₀ (pow_pos (norm_pos_iff.mpr (show z ≠ 0 from hz.2)) k)] at p
    rw [Function.comp_apply,norm_smul,norm_pow,mul_comm]
    exact (mul_le_mul_of_nonneg_right (show ‖f z‖ ≤ ‖g z‖ from le_max_left _ _)
      (by positivity)).trans p

lemma nil_remove
    (a : ContinuousAt A 0) (b : ContinuousAt B 0) (nil : IsNilpotent (A 0))
    (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), AnalyticAt ℂ f z ∧
      z • deriv f z = f z * A z - A z * f z + B z) :
    ∃ g, AnalyticAt ℂ g 0 ∧ g =ᶠ[𝓝[≠] (0:ℂ)] f := by
  obtain ⟨k,g,hg,e⟩ := pole a b h
  induction k generalizing g with
  | zero => exact ⟨g,hg,e.mono fun _ u => by simpa using u⟩
  | succ k ih =>
    let c : ℂ := ↑(k+1)
    have lim : (0:ℂ) • deriv g 0 = (g 0 * A 0 - A 0 * g 0 + (0:ℂ)^(k+1) • B 0) + c • g 0 := by
      have q := hg.continuousAt
      refine tendsto_nhds_unique_of_eventuallyEq
        ((continuousAt_id.smul hg.deriv.continuousAt).continuousWithinAt (s := {0}ᶜ))
        ((((q.mul a).sub (a.mul q)).add ((continuousAt_id.pow (k+1)).smul b)).add
          ((continuousAt_const (y := c)).smul q)).continuousWithinAt ?_
      filter_upwards [h,(eventually_nhdsWithin_iff.mp e).eventually_nhds.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz e0 ne
      have ez : g =ᶠ[𝓝 z] fun w => w ^ (k+1) • f w :=
        (e0.and (isOpen_compl_singleton.eventually_mem ne)).mono fun _ r => r.1 r.2
      change z • deriv g z = g z * A z - A z * g z + z^(k+1) • B z + c • g z
      erw [(((hasDerivAt_pow (k+1) z).smul hz.1.differentiableAt.hasDerivAt).congr_of_eventuallyEq
        ez).deriv]
      erw [ez.self_of_nhds, smul_add,smul_comm z (z^(k+1)),hz.2,smul_add,smul_sub,
          Matrix.smul_mul,Matrix.mul_smul,← mul_smul z,← mul_smul c]
      congr 2
      simp [c,pow_succ]; ring
    rw [zero_smul,zero_pow (by omega),zero_smul,add_zero,sub_add_eq_add_sub] at lim
    have sem : SemiconjBy (g 0) (A 0 + c • 1) (A 0) := by
      rw [SemiconjBy,mul_add,Matrix.mul_smul,Matrix.mul_one]
      exact sub_eq_zero.mp lim.symm
    have u : IsUnit (A 0 + c • 1) :=
      nil.isUnit_add_right_of_commute
        (by rw [Algebra.smul_def,mul_one]; exact (isUnit_iff_ne_zero.mpr (show c ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))).map _)
        ((Commute.one_right _).smul_right _)
    obtain ⟨n,hn⟩ := nil
    have van : g 0 = 0 := (u.pow n).mul_left_inj.mp (by rw [(sem.pow_right n).eq,hn]; simp)
    refine ih (dslope g 0) (((Complex.differentiableOn_dslope hg.eventually_analyticAt).mpr
      (fun _ hx => hx.differentiableAt.differentiableWithinAt)).analyticAt hg.eventually_analyticAt) ?_
    filter_upwards [e,self_mem_nhdsWithin] with z ez hz
    apply smul_right_injective _ (show z ≠ 0 from hz)
    simpa [ez,van,pow_succ',mul_smul] using sub_smul_dslope g 0 z

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
