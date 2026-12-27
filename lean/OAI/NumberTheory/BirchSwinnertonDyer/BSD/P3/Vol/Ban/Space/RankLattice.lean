module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ExactRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Approx
public import Mathlib.Order.ModularLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

namespace Ban

variable [P.Saturated] {X : Ban 𝕜 P}

namespace Space

theorem ses (S : X.Space) : IsSES S.ι.hom S.π.hom := S.sub.subSC_shortExact.ses

theorem rank_add_rank_quot (S : X.Space) : S.rank + S.quot.rank = X.rank :=
  (rank_ses S.ses).symm

theorem finite_quot (S : X.Space) (hX : X.Finite) : S.quot.Finite :=
  ((finite_ses S.ses).mp hX).2

theorem rank_inf_add_rank_push_π (S T : X.Space) (hT : T.Finite) :
    (S ⊓ T).rank + (T.push S.π).rank = T.rank := by
  simpa only [ker_π, inf_comm T] using T.rank_inf_ker_add_rank_push hT S.π

theorem rank_add_rank_push_π {S T : X.Space} (h : S ≤ T) (hT : T.Finite) :
    S.rank + (T.push S.π).rank = T.rank := by
  simpa [inf_eq_left.mpr h] using S.rank_inf_add_rank_push_π T hT

theorem eq_of_rank_le {S T : X.Space} (h : S ≤ T) (hS : S.Finite) (hr : T.rank ≤ S.rank) :
    S = T := by
  have hz : T.push S.π = ⊥ := by
    apply (rank_zero_iff _).mp
    apply (ENNReal.add_right_inj hS.rank_ne_top).mp
    rw [add_zero, rank_add_rank_push_π h (finite_of_rank_le hS hr)]
    exact hr.antisymm (rank_mono h)
  refine h.antisymm ?_
  simpa [hz] using le_pull_push S.π T

theorem rank_lt {S T : X.Space} (h : S < T) (hS : S.Finite) : S.rank < T.rank :=
  lt_of_not_ge fun hr => h.ne (eq_of_rank_le h.le hS hr)

theorem rank_strictMono (hX : X.Finite) : StrictMono (rank (X := X)) :=
  fun S _ h => rank_lt h (S.finite hX)

theorem dim_strictMono (hX : X.Finite) : StrictMono (Space.dim (X := X)) := by
  intro S T h
  rw [← toReal_rank, ← toReal_rank]
  exact (ENNReal.toReal_lt_toReal (S.finite hX).rank_ne_top (T.finite hX).rank_ne_top).mpr
    (rank_strictMono hX h)

theorem rank_sup_add_rank_inf (S T : X.Space) :
    (S ⊔ T).rank + (S ⊓ T).rank = S.rank + T.rank := by
  by_cases h : (S ⊔ T).Finite
  · have hp : S.push S.π = ⊥ := by simpa using push_ker S.π
    rw [← rank_add_rank_push_π le_sup_left h, push_sup, hp, bot_sup_eq, add_assoc,
      add_comm _ (rank (S ⊓ T)), rank_inf_add_rank_push_π _ _ ((finite_sup S T).mp h).2]
  rw [finite_iff, not_ne_iff] at h
  rw [h, top_add]
  exact (top_unique (h ▸ S.rank_sup_le T)).symm

theorem dim_sup_add_dim_inf (S T : X.Space) (hX : X.Finite) :
    (S ⊔ T).dim + (S ⊓ T).dim = S.dim + T.dim := by
  simp only [← toReal_rank, ← ENNReal.toReal_add (finite _ hX).rank_ne_top
    (finite _ hX).rank_ne_top]
  rw [rank_sup_add_rank_inf]

theorem modular (hX : X.Finite) : IsModularLattice X.Space where
  sup_inf_le_assoc_of_le {A} B {C} h := by
    have hl : A ⊔ (B ⊓ C) ≤ (A ⊔ B) ⊓ C :=
      sup_le (le_inf le_sup_left h) (le_inf (inf_le_left.trans le_sup_right) inf_le_right)
    by_contra hn
    have hr := dim_strictMono hX (lt_of_le_not_ge hl hn)
    have hc := (A ⊔ B).dim_sup_add_dim_inf C hX
    rw [sup_assoc, sup_eq_right.mpr (h.trans (le_sup_right (a := B)))] at hc
    have ha := A.dim_sup_add_dim_inf (B ⊓ C) hX
    rw [← inf_assoc, inf_eq_left.mpr (inf_le_left.trans h)] at ha
    linarith [A.dim_sup_add_dim_inf B hX, B.dim_sup_add_dim_inf C hX]

variable {I : Sort*}

private theorem rank_iInf_bot [Nonempty I] (hX : X.Finite) (S : I → X.Space)
    (hd : Directed (· ≥ ·) S) (h : (⨅ i, S i) = ⊥) :
    (⨅ i, (S i).rank) = 0 := by
  apply bot_unique
  refine le_of_forall_gt_imp_ge_of_dense fun η hη => ?_
  obtain ⟨i, hi⟩ := approx_inter hX (fun i => (S i).part)
    (fun i j => by
      obtain ⟨k, hki, hkj⟩ := hd i j
      exact ⟨k, part_le_part.mpr hki, part_le_part.mpr hkj⟩)
    (fun i => ⟨i, Part.sub_le_iff.mpr fun _ _ _ => (S i).sub.isGroup_part.sub⟩)
    (fun i => (S i).closed) zero_lt_one (Real.exp_pos (-1)) hη
  rw [← part_iInf, h, part_bot, Part.bot_eq_zero, zero_add,
    inf_comm, ← image_ball, h_image] at hi
  refine iInf_le_of_le i (le_trans ?_ hi.le)
  refine iInf₂_le_of_le 1 zero_lt_one ?_
  rw [ENNReal.ofReal_one, div_one]
  exact le_rfl

theorem rank_iInf [Nonempty I] (hX : X.Finite) (S : I → X.Space)
    (hd : Directed (· ≥ ·) S) :
    (⨅ i, S i).rank = ⨅ i, (S i).rank := by
  let A := ⨅ i, S i
  let T i := (S i).push A.π
  have hp (i) : (T i).pull A.π = S i :=
    pull_push_of_ker_le _ (by rw [ker_π]; exact iInf_le _ _)
  have ht : (⨅ i, T i) = ⊥ := by
    apply bot_unique
    rw [← pull_le_pull_iff A.π, pull_iInf, pull_bot, ker_π]
    exact iInf_mono fun i => (hp i).le
  have hd' : Directed (· ≥ ·) T := fun i j => by
    obtain ⟨k, hki, hkj⟩ := hd i j
    exact ⟨k, push_mono _ hki, push_mono _ hkj⟩
  calc
    _ = A.rank + (⨅ i, (T i).rank) := by
      rw [rank_iInf_bot (A.finite_quot hX) T hd' ht, add_zero]
    _ = _ := by
      rw [ENNReal.add_iInf]
      exact iInf_congr fun i => rank_add_rank_push_π (iInf_le S i) ((S i).finite hX)

theorem rank_iInf_eq_finset {J : Type*} (hX : X.Finite) (S : J → X.Space) :
    (⨅ i, S i).rank = ⨅ j : Finset J, (j.inf S).rank := by
  classical
  have e : (⨅ j : Finset J, j.inf S) = ⨅ i, S i :=
    le_antisymm (le_iInf fun i => iInf_le_of_le {i} (by simp))
      (le_iInf fun _ => Finset.le_inf fun i _ => iInf_le _ i)
  rw [← e]
  exact rank_iInf hX _ fun a b =>
    ⟨a ∪ b, Finset.inf_mono Finset.subset_union_left, Finset.inf_mono Finset.subset_union_right⟩

/-- Arbitrary intersections, in particular common kernels, reduce
to countable ones. -/
theorem exists_countable_iInf {J : Type*} (hX : X.Finite) (S : J → X.Space) :
    ∃ s : Set J, s.Countable ∧ (⨅ i, S i) = ⨅ i ∈ s, S i := by
  obtain ⟨r, _, hr, hm⟩ := exists_seq_tendsto_sInf
    (Set.range_nonempty (fun j : Finset J => (j.inf S).rank)) (OrderBot.bddBelow _)
  choose j hj using hm
  refine ⟨⋃ n, ↑(j n), Set.countable_iUnion fun n => (j n).countable_toSet,
    eq_of_rank_le (le_iInf₂ fun i _ => iInf_le _ i) (finite _ hX) ?_⟩
  rw [rank_iInf_eq_finset hX S]
  exact ge_of_tendsto hr (.of_forall fun n => (rank_mono (Finset.le_inf fun i hi =>
    iInf₂_le i (Set.mem_iUnion.mpr ⟨n, hi⟩))).trans (hj n).le)

end Space
end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
