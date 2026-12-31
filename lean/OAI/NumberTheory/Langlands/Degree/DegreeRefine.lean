module

public import OAI.NumberTheory.Langlands.Degree.DegreeMesh
public import OAI.NumberTheory.Langlands.Degree.CompatSymm
public import OAI.NumberTheory.Langlands.BinStep
import OAI.NumberTheory.Langlands.FlagReadout
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Degree.LovaszUSC

/-!
# Refinement

Chains approximating L² Harder–Narasimhan points. And the compatibility
criterion on chain points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

open Langlands

open _root_.Filter Topology
open scoped NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

section

variable (D : Degree L) (hd : D.hn.L2)
include hd

theorem exists_mesh_binApprox (k : ℕ) :
    ∃ (n : ℕ) (C : FlagChain L n) (s : Fin n → ℝ),
      D.Mesh C ∧ StrictMono C.cut ∧ StrictAnti s ∧
      C.point s = D.hn2.binApprox k := by
  obtain ⟨n, C, s, hc, hs, he, hr⟩ := (D.hn2.finiteStep_binStep k).exists_point
  refine ⟨n, C, s, ?_, hc, hs, Score2.toScore_injective he⟩
  intro i
  obtain ⟨t, ht⟩ := hr.subset (Set.mem_range_self i)
  rw [←ht, D.hn2_eq hd, D.hn.ge_binStep]
  split
  · exact Or.inr (Or.inl rfl)
  split
  · exact Or.inr (Or.inr ⟨_, D.opt_hn_ge _⟩)
  · exact Or.inl rfl

/-- Exact subdivision with refined mean energies. Use `Mesh.antitone`,
`Mesh.tight`, `chainFuel_tight`. -/
theorem exists_refinement {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (C : FlagChain L n),
      D.Mesh C ∧ StrictMono C.cut ∧
      D.energy.toReal - ε < C.normSq (D.meshSlope C) := by
  have lim := (tendsto_iff_dist_tendsto_zero.mp D.hn2.tendsto_binApprox).pow 2
  rw [zero_pow (by decide)] at lim
  obtain ⟨k, hk⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨n, C, s, hm, hc, hs, he⟩ := D.exists_mesh_binApprox hd k
  change dist _ _ ^ 2 < ε at hk
  rw [← he, D.dist_sq_point_hn2 C hm.tight hd hs.antitone] at hk
  exact ⟨_, C, hm, hc, (sub_lt_comm.mp hk).trans_le (D.reward_le_mesh ..)⟩

theorem lovasz_binApprox (k : ℕ) :
    D.lovasz (D.hn2.binApprox k) = ↑(pairing D.hn2 (D.hn2.binApprox k)) := by
  obtain ⟨n, C, s, hm, -, hs, he⟩ := D.exists_mesh_binApprox hd k
  rw [← he, D.lovasz_point C (fun i => (hm.tight i).ne_bot) hs.antitone,
    pairing_comm, Score2.pairing_eq, D.hn2_eq hd, D.pair_point_hn C hm.tight hd hs.antitone]

end

variable {D E : Degree L} {c : ℝ} (hd : D.hn.L2) (he : E.hn.L2)

include he in
private theorem lovasz_solve (X Y : Score2 L) {t : ℝ≥0} (ht : 0 < t)
    {b : ℝ} (h : (t • E + X.degree).lovasz Y = ↑b) :
    E.lovasz Y = ↑((t:ℝ)⁻¹ * (b - pairing X Y) : ℝ) := by
  rw [lovasz_add_l2 _ (E.hn_l2_smul he t) (pairing_degree_l2 X),
    lovasz_smul, lovasz_pairing] at h
  rw [EReal.coe_mul, EReal.coe_sub, ← h, EReal.add_sub_cancel_right, ← mul_assoc,
    ← EReal.coe_mul, inv_mul_cancel₀ (NNReal.coe_pos.mpr ht).ne', EReal.coe_one, one_mul]

include hd he

theorem compat_of_step
    (h : ∀ {n} (C : FlagChain L n), (∀ i, E (C.cut i) ≠ ⊥) →
      ∀ s, StrictAnti s →
        E.lovasz (C.point s) + ↑c ≤ E.lovasz (D.prox (C.point s))) :
    D.Compat E c := by
  refine compat_of_prox_smul hd he ?_
  intro X t ht Y
  let F := t • E + X.degree
  have hf : F.hn.L2 := tilt_l2 _ (E.hn_l2_smul he t) X
  let Z := Y.binApprox
  have step (k) : E.lovasz (Z k) + ↑c ≤ E.lovasz (D.prox (Z k)) := by
    obtain ⟨n, C, s, hm, -, hs, eq⟩ := F.exists_mesh_binApprox hf k
    change C.point s = Z k at eq
    rw [← eq]
    refine h _ (fun i hb => (hm.tight i).ne_bot ?_) _ hs
    have hp : 0 < (↑(t:ℝ) : EReal) := by exact_mod_cast ht
    rw [show F = _ from rfl, add_apply, smul_apply, hb, EReal.mul_bot_of_pos hp]
    simp
  have limZ : Tendsto Z atTop (𝓝 Y) := Y.tendsto_binApprox
  have lim : Tendsto (fun k => E.lovasz (Z k) + ↑c) atTop (𝓝 (E.lovasz Y + ↑c)) := by
    have hY : F.lovasz Y = ↑(pairing Y Y) := by
      rw [pairing_self]; exact F.lovasz_hn2 hf
    rw [lovasz_solve he X Y ht hY, ← EReal.coe_add]
    simp_rw [fun k => lovasz_solve he X (Z k) ht (F.lovasz_binApprox hf k), ← EReal.coe_add]
    exact EReal.tendsto_coe.mpr ((((tendsto_const_nhds.pairing limZ).sub
      (tendsto_const_nhds.pairing limZ)).const_mul _).add_const _)
  refine lim.limsup_eq.ge.trans ((limsup_le_limsup (.of_forall step)).trans ?_)
  exact E.limsup_lovasz_le he (((D.continuous_prox hd).tendsto _).comp limZ)

end OAI.NumberTheory.Langlands.Degree
