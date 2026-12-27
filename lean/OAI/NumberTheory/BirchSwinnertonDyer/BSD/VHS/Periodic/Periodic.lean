module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.CuspTools
import Mathlib.Analysis.Complex.AbsMax

/-!
Periodic holomorphic maps. On disks with radius comparable to height,
a zero of a periodic holomorphic bounded map implies faster-than-polynomial
decay on constant-sized concentric disks. Also, globally bounded high periodic
germs are holomorphic in q at zero.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate



namespace Periodic
open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section
variable [CompleteSpace E]

private lemma many_zeros {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R / 2)
    (c : ℂ) (a : ℕ → ℂ) (ha : Function.Injective a)
    (k : ℕ) (hk : ∀ i < k, dist (a i) c ≤ r)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f (closedBall c R))
    {B : ℝ} (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ B)
    (hz : ∀ i < k, f (a i) = 0) (z : ℂ) (hd : dist z c ≤ r) :
    ‖f z‖ ≤ B * (4*r/R)^k := by
  have p : 0 < R := by linarith
  induction k generalizing f B with
  | zero =>
    rw [pow_zero,mul_one]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hf.diffContOnCl_ball Subset.rfl)
    · rwa [frontier_ball _ p.ne']
    · exact subset_closure (show z ∈ ball c R from mem_ball.mpr (by linarith))
  | succ k ih =>
    have dr := hk k k.lt_succ_self
    have mem : a k ∈ ball c R := mem_ball.mpr (by linarith)
    let g := dslope f (a k)
    have dg : DifferentiableOn ℂ g (closedBall c R) :=
      (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem mem)).mpr hf
    have eq (x) : dist x (a k) * ‖g x‖ = ‖f x‖ := by
      rw [dist_eq_norm,← norm_smul]
      dsimp [g]
      rw [sub_smul_dslope,hz k k.lt_succ_self,sub_zero]
    have bd (x) (hx : x ∈ sphere c R) : ‖g x‖ ≤ B / (R/2) := by
      rw [le_div_iff₀' (by positivity : 0 < R/2)]
      have d : R/2 ≤ dist x (a k) := by
        linarith [dist_triangle x (a k) c,mem_sphere.mp hx]
      exact (mul_le_mul_of_nonneg_right d (norm_nonneg _)).trans
        ((eq x).le.trans (hb x hx))
    have zeros (i) (hi : i < k) : g (a i) = 0 := by
      have e := eq (a i)
      rwa [hz i (by omega),norm_zero,mul_eq_zero,dist_eq_zero,
        or_iff_right (ha.ne hi.ne),norm_eq_zero] at e
    have b := ih (fun i h => hk i (by omega)) dg bd zeros
    have dz : dist z (a k) ≤ 2*r := by
      linarith [dist_triangle_right z (a k) c]
    rw [← eq]
    refine (mul_le_mul dz b (norm_nonneg _) (by positivity)).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- For large Y, a bounded holomorphic function on the disk of radius aY
with zeros at the center and all its horizontal period translates
is arbitrarily polynomially small within fixed radius b. -/
lemma fast {a e : ℝ} (ha : 0 < a) (he : 0 < e) (b : ℝ) (d : ℕ) :
    ∀ᶠ Y in atTop, ∀ (c : ℂ) (f : ℂ → E),
      (∀ z ∈ closedBall c (a*Y), AnalyticAt ℂ f z ∧ ‖f z‖ ≤ 1) →
      (∀ i : ℕ, f (c + i * e) = 0) →
      ∀ z, dist z c ≤ b → ‖f z‖ ≤ 1 / Y^d := by
  let r := max b ((d+1:ℝ)*e)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2*r/a),
    eventually_ge_atTop ((4*r/a)^(d+1))] with Y hy hb hY
  intro c f hf zeros z hz
  have hR : r ≤ a*Y/2 := by rw [div_le_iff₀ ha] at hb; linarith
  have p := many_zeros hr hR c (fun i => c + i * e) (by
    intro i j h
    exact_mod_cast mul_right_cancel₀ (by exact_mod_cast he.ne' : (e:ℂ) ≠ 0)
      (add_left_cancel h)) (d+1) (by
        intro i hi
        rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_natCast,
            Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) he.le).trans (le_max_right ..))
    (fun x hx => (hf x hx).1.differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x (sphere_subset_closedBall hx)).2)
    (fun i _ => zeros i) z (hz.trans (le_max_left ..))
  refine p.trans ?_
  rw [one_mul, show 4*r/(a*Y) = (4*r/a)/Y by ring, div_pow]
  refine (div_le_div_of_nonneg_right hY (by positivity)).trans ?_
  rw [pow_succ]
  exact le_of_eq (by field_simp)

end

open Function.Periodic

variable {e : ℝ}

lemma descend [FiniteDimensional ℂ E] (he : 0 < e) {f : ℂ → E}
    (per : Function.Periodic f e) {C : ℝ}
    (hf : ∀ᶠ z in high, AnalyticAt ℂ f z ∧ ‖f z‖ ≤ C) :
    ∃ g : ℂ → E, AnalyticAt ℂ g 0 ∧ ∀ z, g (qParam e z) = f z := by
  let b := Module.finBasis ℂ E
  let L := fun i => (b.coord i).toContinuousLinearMap
  have p i : Function.Periodic (fun z => L i (f z)) e :=
    fun z => congrArg _ (per z)
  let g := fun i => cuspFunction e (fun z => L i (f z))
  have a i : AnalyticAt ℂ (g i) 0 := by
    have hd : ∀ᶠ z in high, DifferentiableAt ℂ (fun z => L i (f z)) z :=
      hf.mono fun z h => (L i).differentiableAt.comp z h.1.differentiableAt
    have bd : high.BoundedAtFilter (fun z => L i (f z)) :=
      (Asymptotics.isBigO_one_iff _).mpr ⟨‖L i‖ * C,
        hf.mono fun _ h => ((L i).le_opNorm _).trans (mul_le_mul_of_nonneg_left h.2 (norm_nonneg _))⟩
    refine DifferentiableOn.analyticAt (s := {z | DifferentiableAt ℂ (g i) z})
      (fun _ hz => DifferentiableAt.differentiableWithinAt hz) ?_
    filter_upwards [eventually_nhdsWithin_iff.mp
      (eventually_differentiableAt_cuspFunction_nhds_ne_zero he (p i) hd)] with z hz
    by_cases eq : z = 0
    · subst z; exact differentiableAt_cuspFunction_zero he (p i) hd bd
    exact hz eq
  refine ⟨fun q => ∑ i, g i q • b i,
    Finset.analyticAt_fun_sum _ (fun i _ => (a i).smul analyticAt_const), fun z => ?_⟩
  refine Eq.trans ?_ (b.sum_repr (f z))
  exact Finset.sum_congr rfl (fun i _ => congrArg (· • b i) (eq_cuspFunction he.ne' (p i) z))

lemma strip {S : Type*} (he : 0 < e) {f : ℂ → S}
    (per : Function.Periodic f e) (z : ℂ) :
    ∃ z' : ℂ, z'.im = z.im ∧ |z'.re| ≤ e ∧ f z = f z' := by
  let g := fun x : ℝ => f ⟨x,z.im⟩
  have p : Function.Periodic g e := by
    intro x
    rw [show g (x+e) = f ((⟨x,z.im⟩:ℂ) + e) from by dsimp [g]; congr 1; apply Complex.ext <;> simp]
    exact per _
  obtain ⟨x,⟨hx,hxe⟩,h⟩ := p.exists_mem_Ico he z.re 0
  exact ⟨⟨x,z.im⟩,rfl,show |x| ≤ e by rw [abs_of_nonneg hx]; linarith,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Periodic
