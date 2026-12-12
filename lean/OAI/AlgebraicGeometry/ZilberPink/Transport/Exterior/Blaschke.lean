module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior.DiagonalBounds
public import OAI.Analysis.Harmonic.Disc

/-! Cancel punctures by Blaschke factors. Uses OAI.Analysis.Harmonic.discSwap. -/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior
open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Schanuel Real Filter Topology Metric Set

structure BlaschkeData where
  holes : Finset ℂ
  small (z) : z ∈ holes → z ∈ inside
  cp : ℂ
  cp_ne : cp ∉ holes
  cp_inside : cp ∈ inside
  halo : CircleQuotient

namespace BlaschkeData

variable (B : BlaschkeData) {z : ℂ}

def field := disk \ (B.holes : Set ℂ)

lemma cp_mem : B.cp ∈ B.field := ⟨ball_subset_closedBall B.cp_inside, B.cp_ne⟩

lemma rim_mem (θ : Circle) : (θ : ℂ) ∈ B.field :=
  ⟨sphere_subset_closedBall θ.2, fun h => LT.lt.ne (B.small _ h) θ.2⟩

def clear (z : ℂ) := ∏ a ∈ B.holes, OAI.Analysis.Harmonic.discSwap a z

lemma clear_diff (hz : z ∈ disk) : DifferentiableAt ℂ B.clear z := by
  unfold clear
  apply DifferentiableAt.fun_finsetProd
  exact fun a ha => (OAI.Analysis.Harmonic.discSwap.analytic (B.small a ha) z hz).differentiableAt

lemma clear_zero (hz : z ∈ B.holes) : B.clear z = 0 :=
  Finset.prod_eq_zero hz (OAI.Analysis.Harmonic.discSwap.at_self _)

lemma clear_ne (hz : z ∈ B.field) : B.clear z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a ha => div_ne_zero
    (sub_ne_zero.mpr (by rintro rfl; exact hz.2 ha))
    (OAI.Analysis.Harmonic.discSwap.denom (B.small a ha) hz.1)

lemma clear_rim (θ : Circle) : ‖B.clear θ‖ = 1 := by
  rw [clear,norm_prod]
  exact Finset.prod_eq_one fun a ha => mem_sphere_zero_iff_norm.mp
    (OAI.Analysis.Harmonic.discSwap.maps_sphere (B.small a ha) θ.2)

def dark := -log ‖B.clear B.cp‖

lemma dark_nonneg : 0 ≤ B.dark := by
  apply neg_nonneg.mpr
  apply log_nonpos (norm_nonneg _)
  rw [clear,norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a ha =>
    mem_closedBall_zero_iff.mp
      (OAI.Analysis.Harmonic.discSwap.maps_closedBall (B.small a ha) B.cp_mem.1)

lemma dark_le {D : ℝ} (h : ∀ a ∈ B.holes, 2 * exp (-D) ≤ dist a B.cp) :
    B.dark ≤ B.holes.card * D := by
  rw [dark,neg_le,← exp_le_exp,exp_log (norm_pos_iff.mpr (B.clear_ne B.cp_mem)),
    ← mul_neg,exp_nat_mul,← Finset.prod_const,clear,norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) ?_
  intro a ha
  have ah := B.small a ha
  rw [discSwap, norm_div, le_div_iff₀
    (norm_pos_iff.mpr (OAI.Analysis.Harmonic.discSwap.denom ah B.cp_mem.1)), ← dist_eq_norm a B.cp]
  refine le_trans ?_ (h a ha)
  rw [mul_comm 2]
  gcongr
  refine (norm_sub_le ..).trans ?_
  rw [norm_one,norm_mul, RCLike.norm_conj]
  linarith only [(mul_le_of_le_one_left (norm_nonneg B.cp) (mem_ball_zero_iff.mp ah).le).trans
    (mem_ball_zero_iff.mp B.cp_inside).le]

lemma clear_pole {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {m : ℕ} {f : ℂ → V} {a} (ha : a ∈ B.holes)
    (h : Tendsto (fun z => (z - a)^m • f z) (𝓝[B.field] a) (𝓝 0)) :
    Tendsto (fun z => B.clear z ^ m • f z) (𝓝[B.field] a) (𝓝 0) := by
  have d := continuousAt_dslope_same.mpr
    (B.clear_diff (ball_subset_closedBall (B.small _ ha)))
  have p := ((d.tendsto.mono_left nhdsWithin_le_nhds).pow m).smul h
  rw [smul_zero] at p

  refine p.congr fun z => ?_
  rw [smul_smul, ← mul_pow, mul_comm, ← smul_eq_mul, sub_smul_dslope,
    B.clear_zero ha, sub_zero]
end BlaschkeData
end OAI.AlgebraicGeometry.ZilberPink.Transport.Exterior
