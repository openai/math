module

public import OAI.NumberTheory.Langlands.BZ.CartanShell
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.Langlands.MGL.Congruence
import OAI.NumberTheory.Langlands.MaxK
import OAI.NumberTheory.Langlands.SmRep.Fixed
import OAI.NumberTheory.Langlands.SmRep.DualBasic

/-!
# Necessary ray condition

As a Cartan gap grows, shells leave every compact by volume growth.
Hence for L^p coefficients their integrals vanish. But shrinking the
compact open subgroups to ones fixing a pair of vectors, on an
eigen-coefficient the integral scales as a geometric progression
(up to a lower volume estimate). This gives a strict inequality,
including at the square integrability endpoint.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

open Langlands.MGL Langlands.FiniteRS _root_.MeasureTheory
open scoped Pointwise

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : ℕ}

local notation "G" => MGL n K
local notation "D" => centerDomain K n

open Filter _root_.Topology

variable {π : SmRep (MGL n K)} {χ : LocalChar K} {a b : ℕ} {p : ℝ}

section

variable [MeasurableSpace K] [BorelSpace K]
variable {μ : Measure (MGL n K)} [μ.IsHaarMeasure]

lemma small_on_shell {H : Subgroup (MGL n K)}
    (hc : IsCompact (H : Set G)) (ho : IsOpen (H : Set G)) (hk : H ≤ maxK n K)
    (r : ℕ → Grid n) (hd : Tendsto (fun j => borelDelta (avec K (r j))) atTop (𝓝 0))
    {f : G → ℝ} (hi : IntegrableOn f D μ)
    (w : ℕ → ℝ) (hw : ∀ j, ∀ g ∈ shell H (r j), f g = w j) :
    ∀ᶠ j in atTop, w j < borelDelta (avec K (r j)) := by
  let F := (D).indicator f
  let S j := shell H (r j)
  have hiF : Integrable F μ :=
    (integrable_indicator_iff isClopen_centerDomain.isOpen.measurableSet).mpr hi
  have hm (j) : MeasurableSet (S j) := (isCompact_shell hc _).measurableSet
  have tend : Tendsto (fun j => ∫ x, (S j).indicator F x ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _x : G, (0:ℝ) ∂μ) = 0 from integral_zero ..]
    refine tendsto_integral_of_dominated_convergence _
      (fun j => (hiF.indicator (hm j)).1) hiF.norm ?_ ?_
    · exact fun j => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [escape_shell μ hc ho r hd (isCompact_singleton (x := x))] with j hj
      exact (Set.indicator_of_notMem (fun h => hj h rfl) F).symm
  have hp : 0 < μ.real H := ENNReal.toReal_pos
    (ho.measure_pos μ ⟨_,H.one_mem⟩).ne' hc.measure_lt_top.ne
  filter_upwards [tend.eventually (gt_mem_nhds hp)] with j hj
  have e : Set.EqOn F (fun _ => w j) (S j) := fun x hx =>
    (Set.indicator_of_mem (shell_subset hk _ hx) _).trans (hw j x hx)
  change (∫ x, (S j).indicator F x ∂μ) < _ at hj
  rw [integral_indicator (hm j), setIntegral_congr_fun (hm j) e, setIntegral_const,
    smul_eq_mul,mul_comm] at hj
  exact lt_of_not_ge fun h => hj.not_ge ((lower_shell μ hc ho _).trans
    (mul_le_mul_of_nonneg_right h measureReal_nonneg))

lemma HasLpCoefficients.small_tor (hi : HasLpCoefficients π μ p)
    (hc : HasCentral π χ) (hu : χ.IsUnitary) (l : π.dual) (v : π)
    (r : ℕ → Grid n) (hd : Tendsto (fun j => borelDelta (avec K (r j))) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ‖π.eval l (π.ρ (tor K (r j)) v)‖ ^ p < borelDelta (avec K (r j)) := by
  obtain ⟨m,_,hm⟩ := exists_congrK_subset (inter_mem
    ((π.isOpen_stabilizer v).mem_nhds (π.stabilizer v).one_mem)
    ((π.dual.isOpen_stabilizer l).mem_nhds (π.dual.stabilizer l).one_mem))
  refine small_on_shell (isCompact_congrK n K m) (isOpen_congrK ..)
    congrK_le_maxK r hd (hi v l) _ ?_
  intro j g hg
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_shell.mp hg
  have hy' : π.ρ y v = v := (hm hy).1
  have hx' : π.dual.ρ x⁻¹ l = l := (hm ((congrK ..).inv_mem hx)).2
  have he (w) : π.eval l (π.ρ x w) = π.eval l w := by
    conv => rhs; rw [← hx',SmRep.eval_ρ, inv_inv]
  rw [SmRep.ρ_mul, hy', SmRep.ρ_mul, he,norm_coeff_core hc hu]

end

lemma CompactCoefficients.zero_tor (hi : CompactCoefficients π) (hc : HasCentral π χ)
    (l : π.dual) (v : π)
    (r : ℕ → Grid n) (hd : Tendsto (fun j => borelDelta (avec K (r j))) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, π.eval l (π.ρ (tor K (r j)) v) = 0 := by
  borelize K
  obtain ⟨C,hC,h⟩ := exists_compact_of_mod_center
    (Function.support (fun g => π.eval l (π.ρ g v))) (Set.finite_Ico 0 (max (n : ℤ) 1)) (hi l v)
  filter_upwards [escape_shell Measure.haar (isCompact_maxK n K) (isOpen_maxK ..) r hd hC]
    with j hj
  by_contra hn
  have hs : core K (r j) ∈ shell (maxK n K) (r j) :=
    mem_shell.mpr ⟨1,(maxK ..).one_mem,1,(maxK ..).one_mem,by rw [one_mul,mul_one]⟩
  obtain ⟨z,hz⟩ := coeff_core hc l v (r j)
  exact hj hs (h ⟨(hz.trans_ne (mul_ne_zero (χ z).ne_zero hn)), core_mem _⟩)

variable (h : a + b = n) (ha : 0 < a) (hb : 0 < b) {z : ℂ}
include ha hb

lemma coeff_eigen_seq
    (hz : Module.End.HasEigenvalue
      ((jacquet a b h π).ρ (scalarLeft a b (uniformizer K))) z) :
    ∃ (l : π.dual) (v : π) (r : ℕ → Grid n),
      Tendsto (fun j => borelDelta (avec K (r j))) atTop (𝓝 0) ∧
      (∀ j, borelDelta (avec K (r j)) = (cost K a b ^ 2) ^ j) ∧
      ∀ j, ‖π.eval l (π.ρ (tor K (r j)) v)‖ = (cost K a b * ‖z‖) ^ j := by
  obtain ⟨i,rfl⟩ : ∃ i : Fin n, a = cut i :=
    ⟨⟨a-1,by omega⟩, by dsimp [cut]; omega⟩
  obtain ⟨l,v,he⟩ := exists_coeff_eigenvalue _ _ h π _ (norm_uniformizer_lt_one K).le hz
  refine ⟨l,v,fun j => Pi.single i j, ?_, delta_single K i h, fun j => ?_⟩
  · simp_rw [delta_single K i h]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
      (pow_lt_one₀ (cost_pos K _ _).le (cost_lt K ha hb) (by decide))
  · rw [tor_single K i h, zpow_natCast]
    change ‖π.eval l (π.ρ (ray _ _ h (uniformizer K ^ j)) v)‖ = _
    rw [map_pow,he,norm_pow,norm_mul]
    rfl

lemma CompactCoefficients.no_eigen (hi : CompactCoefficients π) (hc : HasCentral π χ)
    (hne : z ≠ 0)
    (hz : Module.End.HasEigenvalue
      ((jacquet a b h π).ρ (scalarLeft a b (uniformizer K))) z) : False := by
  obtain ⟨l,v,r,hd,_,he⟩ := coeff_eigen_seq h ha hb hz
  obtain ⟨j,hj⟩ := (hi.zero_tor hc l v r hd).exists
  specialize he j
  rw [hj,norm_zero] at he
  exact (pow_pos (mul_pos (cost_pos K _ _) (norm_pos_iff.mpr hne)) j).ne he

lemma HasLpCoefficients.eigen_lt [MeasurableSpace K] [BorelSpace K]
    {μ : Measure G} [μ.IsHaarMeasure]
    (hi : HasLpCoefficients π μ p) (hc : HasCentral π χ) (hu : χ.IsUnitary)
    (hz : Module.End.HasEigenvalue
      ((jacquet a b h π).ρ (scalarLeft a b (uniformizer K))) z) :
    (cost K a b * ‖z‖) ^ p < cost K a b ^ 2 := by
  obtain ⟨l,v,r,hd,hvol,he⟩ := coeff_eigen_seq h ha hb hz
  obtain ⟨j,hj⟩ := (hi.small_tor hc hu l v r hd).exists
  have hp := mul_nonneg (cost_pos K a b).le (norm_nonneg z)
  rw [he,hvol, ← Real.rpow_natCast_mul hp,mul_comm (j : ℝ),Real.rpow_mul_natCast hp] at hj
  exact lt_of_not_ge (fun h => hj.not_ge (pow_le_pow_left₀ (sq_nonneg _) h _))

end OAI.NumberTheory.Langlands.BZ
