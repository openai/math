module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Bounds
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Flow
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Split.Lead

/-! # Building blocks and mesh

Shared material for qualitative and quantitative splitting. A motion
flowing an autonomous field (for both), and the uniform mesh of time slots
(for the quantitative scores).
-/

open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.ODE.CompleteFlow
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.PotentialSynthesis.Scene

open Set
open scoped ContDiff FastVector

/-- A regular supported autonomous field. -/
structure Regular (K : Set R3) (v : R3 → R3) : Prop where
  compact : IsCompact K
  smooth : ContDiff ℝ ∞ v
  div : coordDivergence v = 0
  support : ∀ x ∉ K, v x = 0

/-- A motion flowing a given autonomous field. -/
structure Auto (K : Set R3) (v : R3 → R3) (F : Motion) : Prop where
  init : F 0 = id
  velocity (t) : F.velocity t = v
  support : F.SupportedIn K

theorem Regular.motion {K v} (h : Regular K v) : ∃ F, Auto K v F := by
  obtain ⟨F, h₀, hv, hs⟩ := Motion.exists_velocity_supported (v := fun _ => v)
    (h.smooth.comp contDiff_snd) (fun _ => congrFun h.div) h.compact (fun _ => h.support)
  exact ⟨F, h₀, congrFun hv, hs⟩

namespace Auto

variable {K : Set R3} {v : R3 → R3} {F : Motion}

theorem act (h : Auto K v F) (t) : F t = Split.act v t := by
  rw [Motion.eq_flow h.init, funext h.velocity]

theorem vc (h : Auto K v F) : CompleteVelocity ∞ (fun _ => v) univ := by
  rw [← funext h.velocity]
  exact F.vc

theorem add (h : Auto K v F) (t u : ℝ) (x : R3) :
    F t (F u x) = F (t + u) x := by
  rw [h.act, h.act, h.act]
  exact congrFun (Split.act_add h.vc t u) x

theorem symm (h : Auto K v F) (t : ℝ) : F.symm t = F (-t) := by
  funext x
  apply (F.bijective t).1
  rw [F.apply_symm_apply, h.add, add_neg_cancel, h.init, id_eq]

theorem flow_back (h : Auto K v F) (t) : flow (fun _ => v) t 0 = F.symm t := by
  funext x
  rw [← funext h.velocity, F.flow_velocity, h.init, id_eq]

end Auto

section Mesh

/-- Time nodes on the uniform mesh of n slots. -/
def node (n m : ℕ) : ℝ := (m : ℝ) / n

variable {n : ℕ}

@[simp] theorem node_zero : node n 0 = 0 := by simp [node]

theorem node_last (hn : 0 < n) : node n n = 1 :=
  div_self (by positivity)

theorem node_sub (m : ℕ) : node n (m + 1) - node n m = (n : ℝ)⁻¹ := by
  simp [node, add_div]

theorem node_lt (hn : 0 < n) (m : ℕ) : node n m < node n (m + 1) := by
  rw [← sub_pos, node_sub]
  positivity

theorem node_mem (hn : 0 < n) {m : ℕ} (hm : m ≤ n) : node n m ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by unfold node; positivity, ?_⟩
  exact (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hm)

theorem node_cases (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ m < n, t ∈ Icc (node n m) (node n (m + 1)) := by
  rcases Motion.chain_cases (node n) n t with h | h | h
  · exact ⟨0, hn, by simpa using ht.1, h.trans (node_lt hn 0).le⟩
  · cases n with
    | zero => contradiction
    | succ m =>
      exact ⟨m, Nat.lt_succ_self m, (node_lt hn m).le.trans h,
        ht.2.trans (node_last hn).ge⟩
  · exact h

end Mesh

end VorticityPreparation.PotentialSynthesis.Scene

namespace VorticityPreparation.Motion

open Set

/-- At any time the chain agrees (in jets) with some single slot above the
corresponding prefix; the slot can be chosen uniformly given the mesh. -/
theorem chain_slot (T : ℕ → ℝ) {n : ℕ} (hp : 0 < n) (t : ℝ) :
    ∃ j < n, ∀ f, Motion.IsChain T f n →
      (Motion.chain T f n).AgreesAt
        ((Motion.endpoints f j).trans ((f j).slot (T j) (T (j + 1)))) t := by
  obtain _ | n := n
  · contradiction
  have last : n < n + 1 := Nat.lt_succ_self _
  rcases Motion.chain_cases T (n + 1) t with ht | ht | ⟨j, hj, ht⟩
  · exact ⟨0, hp, fun _ h => ⟨Iic (T 1), ht.trans (h.lt _ hp).le, uniqueDiffOn_Iic _,
      fun _ => h.prefix_eq hp⟩⟩
  · refine ⟨n, last, fun f h => ⟨Ici (T n), (h.lt _ last).le.trans ht, uniqueDiffOn_Ici _,
      fun _ hu => ?_⟩⟩
    funext x
    rw [Motion.chain, Motion.trans_apply, (h.mono last.le).after hu, Motion.trans_apply]
  · exact ⟨j, hj, fun _ h => ⟨_, ht, uniqueDiffOn_Icc (h.lt _ hj), fun _ => h.on hj⟩⟩

end VorticityPreparation.Motion

end

end OAI.MathematicalPhysics.NavierStokes
