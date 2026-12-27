module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.More
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler

/-!
Explicit specializations with Euler factors omitted.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
open Set Filter Real MeasureTheory
open Common P3.Potential P4 Relative P6.Interpolation
open scoped Topology ComplexOrder

variable (B : Basin) {S : Finset Nat.Primes}

lemma central_half (A : AV ℚ) (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    0 < A.euler.DS S 0 ∧
    CentralGerm ((2⁻¹:ℝ) • primary B A.toGS 1 S)
      A.rank (log (A.B * ‖A.euler.DS S 0‖)) := by
  have hn : 0 < A.euler.DS S 0 := by
    simpa using A.eulerCompatible.good.DS_pos A.eulerCompatible.isReal
      (show -(1:ℝ)/2 < 0 by norm_num) S
  refine ⟨hn,?_⟩
  have h := central_av B A hs ha
  rw [← sub_add_cancel ((2⁻¹:ℝ) • primary B A.toGS 1 S) (fun z => log ‖A.euler.DS S z‖),
    ← restore_eq, ← R]
  have hf := h.atomic.at_point 0
  have hd := A.euler.analyticAt_DS S 0
  have hg := atomicAt_log_norm hd.meromorphicAt
  refine ⟨hf.add hg,?_,?_⟩
  · rw [hf.residue_add hg,h.residue_zero,residue_log_norm_of_ne hd hn.ne',add_zero]
  · rw [hf.regular_add hg,h.regular_zero,regular_log_norm_of_ne hd hn.ne',
      log_mul h.pos.ne' (norm_ne_zero_iff.mpr hn.ne')]

lemma central_atom (A : AV ℚ) (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    ∃ μ, HasCurvature (primary B A.toGS 1 S) μ univ ∧ μ.eval {0} = 2 * A.rank := by
  have hp := (euler_av B A hs ha).raw_growth.atomic
  have hc := hp.hasCurvature isOpen_univ
  refine ⟨_,hc,?_⟩
  have hf := hp.at_point 0
  rw [← hc.residue_eq trivial hf, ← (central_half B A hs ha).2.order,hf.residue_smul]
  ring

structure Omits (φ : ℂ → ℝ) (f : ℂ → ℂ) (r : ℕ) (v : ℂ) : Prop where
  mero : MeromorphicOn f univ
  eq : (2⁻¹:ℝ) • φ =ᵐ[volume] fun z => log ‖f z‖
  atomic : Atomic ((2⁻¹:ℝ) • φ)
  order : ∀ z, residue ((2⁻¹:ℝ) • φ) z = (meromorphicOrderAt f z).untop₀
  unit : ∃ g, AnalyticAt ℂ g 0 ∧ g 0 = v ∧ g =ᶠ[𝓝[≠] 0] fun z => z^r * f z
  pos : 0 < v

lemma Omits.of {φ : ℂ → ℝ} {f : ℂ → ℂ} {r : ℕ} {v : ℂ} {E : ℂ → ℂ}
    (h : Realizes ((2⁻¹:ℝ) • φ) E 0) (hm : MeromorphicOn f univ)
    (he : EqOn f E {z | 0 < z.re})
    (hu : ∃ g, AnalyticAt ℂ g 0 ∧ g 0 = v ∧ g =ᶠ[𝓝[≠] 0] fun z => z^r * f z)
    (hp : 0 < v) : Omits φ f r v :=
  let hs := show 0 < (1:ℂ).re by simp
  let hg := h.persists isOpen_univ isPreconnected_univ hm trivial hs
    (he.eventuallyEq_of_mem ((Chart.isOpen_half 0).mem_nhds hs))
  ⟨hm,by simpa [AEOn] using hg.1,h.atomic,fun z => hg.2.2 z trivial,hu,hp⟩

open Rose in
lemma omits_circle (hs : Guarded S) : Omits (raw B Primary.tate.gauss S) (L S) 0 (V S) := by
  have ha (z) : AnalyticAt ℂ (L S) z :=
    (((DirichletCharacter.differentiable_LFunction dir_ne_one).analyticAt _).comp
      (analyticAt_const.fun_add analyticAt_id)).mul (factors.analyticAt_DS S z)
  refine Omits.of (euler_gaussian B hs).omitted (fun z _ => (ha z).meromorphicAt)
    ?_ ⟨_,ha 0,(V_eq_L S).symm,by simp⟩ (by exact_mod_cast V_pos S)
  intro z (hz : 0 < z.re)
  rw [gaussian_good.L_without (by linarith), gaussian_L gaussian_reverse hz, L,mul_comm]
  have hd : gaussian.DS S z = factors.DS S z :=
    Finset.prod_congr rfl fun p _ => by
      rw [Euler.D, gaussian_reverse, Euler.D, factors, Euler.reverse_X_sub_C]
  rw [hd]
  rfl

lemma omits_torus (hs : Guarded S) :
    Omits (primary B (GS.Gm ℚ) 1 S)
      (fun z => (GS.Gm ℚ).euler.DS S z * riemannZeta (1+z)) 1
      (∏ p ∈ S, (1-(p.val:ℂ)⁻¹)) := by
  let D := (GS.Gm ℚ).euler.DS S
  have ha (z) : AnalyticAt ℂ D z := (GS.Gm ℚ).euler.analyticAt_DS S z
  have h0 : D 0 = (∏ p ∈ S, (1-(p.val:ℂ)⁻¹)) :=
    Finset.prod_congr rfl fun p _ => by
      rw [Euler.D, show (GS.Gm ℚ).euler p = _ from GS.euler_Gm (K:=ℚ) p,
        Euler.reverse_X_sub_C]
      simp
      exact Euler.q_natPrime _
  rw [← h0]
  have hE := GS.eulerCompatible_Gm (K:=ℚ)
  refine Omits.of (euler_torus B hs).omitted
    (fun z _ => (ha z).meromorphicAt.mul ((riemann_meromorphic _).comp_analyticAt
      (analyticAt_const.fun_add analyticAt_id))) ?_ ?_ ?_
  · intro z (hz : 0 < z.re)
    rw [hE.good.L_without (by linarith)]
    exact congrArg (D z * ·) (tate_L hz).symm
  · let f := fun z => z * riemannZeta (1+z)
    let g := Function.update f 0 1
    have hc : ContinuousAt g 0 := continuousAt_update_same.mpr (by
      have ht : Tendsto (fun z : ℂ => 1+z) (𝓝[≠] 0) (𝓝[≠] 1) := by
        apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        · simpa using (tendsto_const_nhds (x:=(1:ℂ))).add
            (nhdsWithin_le_nhds (a:=(0:ℂ)) |> tendsto_id'.mpr)
        · filter_upwards [self_mem_nhdsWithin] with z hz; simpa
      simpa [Function.comp_def] using riemannZeta_residue_one.comp ht)
    have hg : AnalyticAt ℂ g 0 := by
      refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
      have hi : AnalyticAt ℂ f z :=
        analyticAt_id.mul ((analyticOn_riemannZeta _ (by simpa)).comp
          (analyticAt_const.fun_add analyticAt_id))
      refine (hi.congr ?_).differentiableAt
      filter_upwards [eventually_ne_nhds hz] with w hw; simp [g,hw]
    refine ⟨_,(ha 0).fun_mul hg,by simp [g],?_⟩
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    simp [D,g,f,hz,mul_left_comm]
  · simpa using hE.good.DS_pos hE.isReal (show -(1:ℝ) < 0 by norm_num) S

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5
