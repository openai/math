module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Calibrated
public import OAI.NumberTheory.Langlands.BlochKato.Assay
public import OAI.Probability.Langlands.Cov.TangentAPI
import OAI.Probability.Langlands.Cov.Invariance

/-!
# Using calibrated charts for `Assay.Flat`
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Calibrated

open Probability.Langlands

open Cov Filter Assay
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {C : Reel K} {D : Hub} {I : Type} {P : Pattern C D}
    {U : UFrame I} {k : I → ℕ}
    {B : ∀ i, Surface (C.G (k i))}
    {E : ∀ i, Engine (B i)} {pick : Crayon D k}
    {c : Loom P k (fun i => (E i).X)}
    {m : Type} [Fintype m]

theorem quiet {r} (h : Calibrated P U k r E pick c) (S : Stack P.shape m) (Q : Point m) :
    ∃ b : I → ℝ,
      (∀ᶠ i in U.f, (((E i).free _).mix 1 1).SlopeLe (c i S Q) (b i)) ∧
      Tendsto b U.f (𝓝 0) ∧
      Tendsto (fun i => b i * dist (c i S Q) 0) U.f (𝓝 0) := by
  have ht : Tendsto (fun i => (k i : ℝ) + 1) U.f atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp h.wide)
  refine ⟨_, h.slope S Q 3, ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp ht).inv_tendsto_atTop, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht.inv_tendsto_atTop
  · exact Eventually.of_forall fun i => by positivity
  · filter_upwards [h.size S Q] with i hi
    apply (mul_le_mul_of_nonneg_left hi (by positivity)).trans
    change _ ≤ ((k i : ℝ) + 1)⁻¹
    exact le_of_eq (by field_simp)

variable [DecidableEq m]

theorem metric_frame (h : Calibrated P U k 1 E pick c)
    (ht : TangentLaw m) (S : Stack P.shape m) (F : Frame m) (x y : Herm m) :
    Tendsto (fun ti : ℝ × I =>
      dist (c ti.2 S (F • exp (-(ti.1 • x)))) (c ti.2 S (F • exp (-(ti.1 • y)))) / ti.1)
      (zoom U).f (𝓝 (dist x y)) := by
  have e := (ht (-x) (-y)).mono_left small_le
  simp only [dist_neg_neg, smul_neg] at e
  intro _ hs
  obtain ⟨u, hu, ho, hh⟩ := mem_nhds_iff.mp hs
  refine small.eventually_prod.mpr ?_
  filter_upwards [e.eventually (ho.mem_nhds hh)] with t he
  have a := (h.weighs.metric S (F • exp (-(t • x))) (F • exp (-(t • y)))).div_const t
  rw [Cov.dist_smul, Real.sqrt_one, one_mul] at a
  exact a (mem_of_superset (ho.mem_nhds he) hu)

end OAI.NumberTheory.Langlands.BlochKato.Cal.Calibrated
