module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Variation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Dual vectors on perturbations

A functional supported by shifts in sensors must have the
probability and sensitivity properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

open Filter MeasureTheory
open scoped Topology

variable {N L : Type}

namespace Batch

variable (b : Batch N L)

/-- Every linear functional is given by pairing. -/
lemma linear_pair (l : b.Param →ₗ[ℝ] ℝ) : ∃ d, ∀ z, b.pair d z = l z := by
  classical
  let X g (i : (b.r g).X) : b.Param := Pi.single g (Pi.single i 1, 0)
  let I g (j : (b.r g).I) : b.Param := Pi.single g (0, Pi.single j 1)
  refine ⟨fun g => (fun i => l (X g i), fun j => l (I g j)), fun z => ?_⟩
  have h : z = ∑ g, ((∑ i, (z g).1 i • X g i) + ∑ j, (z g).2 j • I g j) := by
    funext g
    rw [Finset.sum_apply, Finset.sum_eq_single g]
    · ext <;> simp [X,I, Finset.sum_apply,Prod.fst_sum,Prod.snd_sum,Pi.single_apply]
    · intro k _ hk; simp [X,I,hk.symm]
    simp
  conv_rhs => rw [h]
  simp [Batch.pair,Cluster.pair,mul_comm]

lemma pair_smul (d : b.Param) (a : ℝ) (z : b.Param) :
    b.pair d (a • z) = a * b.pair d z := by
  simp [Batch.pair,Cluster.pair, Finset.mul_sum,mul_add,mul_left_comm]

lemma pair_single [DecidableEq b.G] (d : b.Param) (g) (z : (b.r g).Param) :
    b.pair d (Pi.single g z) = (b.r g).pair (d g) z := by
  unfold Batch.pair
  rw [Finset.sum_eq_single g]
  · rw [Pi.single_eq_same]
  · intro k _ hk; simp [hk,Cluster.pair]
  simp

end Batch

variable [Nontrivial N] [Finite L] [VerticalSystem] [TestAPI] {B : Samples N}

namespace Cluster

variable {r : Cluster N L} {d : r.Param} {t : ℝ}

lemma bounded_weights (hr : r.Valid) (ht : 0 < t)
    (h : ∀ z (c : ℝ), r.shiftAt B t z ≤ B.shift (r.shiftAt B t 0) c → r.pair d z ≤ c) :
    r.Weights d := by
  classical
  have letter (z : r.X → ℝ) (c : ℝ) (hz : ∀ i, z i ≤ c) :
      ∑ i, d.1 i * z i ≤ c := by
    have hf : r.pair d (z, 0) ≤ c := by
      apply h
      rw [shiftAt, shiftAt, readAt, readAt, ← B.pull_shift, ← B.vert_shift, ← B.mul_shift,
        ← B.score_shift]
      apply B.pull_mono; apply B.vert_mono
      intro p i
      simp only [Pi.mul_apply]
      apply mul_le_mul_right
      apply Scene.score_mono
      intro j
      simpa using hz j
    simpa [pair] using hf
  constructor
  · intro i
    simpa [Pi.single_apply] using letter (Pi.single i (-1)) 0 (by simp [Pi.single_apply]; intro; split <;> norm_num)
  · refine le_antisymm ?_ ?_
    · simpa using letter (fun _ => 1) 1 (fun _ => le_rfl)
    simpa using letter (fun _ => -1) (-1) (fun _ => le_rfl)
  intro j
  have sens (s δ : ℝ) (hδ : 0 ≤ δ) (hs : s ≤ t * δ)
      (hd : ∀ i, r.m.h i + δ < 0) :
      d.2 j * s ≤ s⁺ * (Λ Plane).real (r.m.contact j δ) := by
    let v : r.I → ℝ := Pi.single j s
    have f := listen_contact B r.apt (includeY r.F r.y) hr.model ht 0 v
      (d := fun _ => δ) hd (fun i => by
        by_cases e : i = j
        · subst i; simpa [v] using hs
        simpa [v,e] using mul_nonneg ht.le hδ)
    have k : r.pair d (0,v) ≤ _ := h (0,v) _ (by
      rw [shiftAt, shiftAt, readAt, readAt, ← B.pull_shift, ← B.vert_shift, ← B.shift_mul]
      apply B.pull_mono; apply B.vert_mono
      exact fun p i => mul_le_mul_left (f p i) _)
    simpa [v,pair,Pi.single_apply, apply_ite PosPart.posPart] using k
  constructor
  · simpa using sens (-1) 0 le_rfl (by simp) (by simpa using hr.model.h_neg)
  · have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, r.m.h i + δ < 0 :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_all.mpr fun i => by
        filter_upwards [gt_mem_nhds (neg_pos.mpr (hr.model.h_neg i))]; intros; linarith)
    refine ge_of_tendsto ((hr.model.tendsto_contact j).mono_left
      (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)) ?_
    filter_upwards [he,self_mem_nhdsWithin] with δ hd hδ
    have hp := mul_pos ht (show 0 < δ from hδ)
    have e := sens _ _ (le_of_lt hδ) le_rfl hd
    rwa [posPart_of_nonneg hp.le,mul_comm,mul_le_mul_iff_right₀ hp] at e

end Cluster

namespace Batch

variable {b : Batch N L} {d : b.Param} {t : ℝ}

/-- If every shift inequality in probes is respected in direction d, then
d satisfies the weight constraints. -/
lemma bounded_weights (hb : b.Valid) (ht : 0 < t) (bg : B.Pack L)
    (h : ∀ z (c : ℝ), b.shiftAt B bg t z ≤ B.shift (b.shiftAt B bg t 0) c → b.pair d z ≤ c) :
    b.Weights d := by
  classical
  intro g
  refine Cluster.bounded_weights (B := B) (hb g) ht fun z c h' => ?_
  rw [← b.pair_single d g]
  apply h
  unfold shiftAt
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ g), Pi.single_eq_same,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ g), ← B.mul_shift, ← B.shift_mul]
  have e :
      (∏ k ∈ Finset.univ.erase g, (b.r k).shiftAt B t ((Pi.single g z : b.Param) k)) =
      ∏ k ∈ Finset.univ.erase g, (b.r k).shiftAt B t 0 :=
    Finset.prod_congr rfl fun k hk => by rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1]
  rw [e]
  intro p i
  exact mul_le_mul_right (mul_le_mul_left (h' p i) _) _

end Batch

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide
