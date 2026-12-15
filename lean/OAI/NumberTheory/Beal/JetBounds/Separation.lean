module

public import OAI.NumberTheory.Beal.JetBounds.Aligned

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

variable {α β : Type*} {S : Finset α} {I : Sector}

namespace ProbeCalculus.BProbe

variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]

theorem additive_down {A B : α → BProbe L I X}
    (h : (S.sup B).cap = ∑ i ∈ S, (B i).cap) (hle : ∀ i ∈ S, A i ≤ B i) :
    (S.sup A).cap = ∑ i ∈ S, (A i).cap := by
  apply (cap_finset_sup_le ..).antisymm
  rw [← sub_le_sub_iff_left (S.sup B).cap]
  calc
    _ ≤ (S.sup B).defect (S.sup A) := cap_sub_le_defect ..
    _ ≤ _ := defect_finset_sup ..
    _ = _ := by
      rw [h, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi => defect_of_ge (hle i hi)

theorem additive_fiberwise [Fintype β] [DecidableEq β]
    (A : α → BProbe L I X) (f : α → β) (B : β → BProbe L I X)
    (hle : ∀ i ∈ S, A i ≤ B (f i))
    (h : (Finset.univ.sup B).cap = ∑ j, (B j).cap)
    (hf : ∀ j, ((S.filter (fun i => f i = j)).sup A).cap =
      ∑ i ∈ S with f i = j, (A i).cap) :
    (S.sup A).cap = ∑ i ∈ S, (A i).cap := by
  let F j := S.filter (fun i => f i = j)
  have he : Finset.univ.sup (fun j => (F j).sup A) = S.sup A := by
    refine le_antisymm (Finset.sup_le fun _ _ =>
      Finset.sup_mono (Finset.filter_subset ..)) (Finset.sup_le fun i hi => ?_)
    exact Finset.le_sup_of_le (Finset.mem_univ (f i))
      (Finset.le_sup (Finset.mem_filter.mpr ⟨hi, rfl⟩))
  rw [← he, additive_down h, ← Finset.sum_fiberwise S f]
  · exact Finset.sum_congr rfl fun j _ => hf j
  · refine fun j _ => Finset.sup_le fun i hi => ?_
    obtain ⟨hm, rfl⟩ := Finset.mem_filter.mp hi
    exact hle i hm

end ProbeCalculus.BProbe

namespace Jets

variable {b : Budget p}

namespace Strip

instance : DistribLattice (Strip b) where
  le_sup_inf _ _ _ _ := le_sup_inf

end Strip

namespace Frame

variable [NumberField K] {P : Prism p K} (T : Frame L P b)
variable {m j : ℕ}

theorem le_F_sup (g : α → Strip b) (A : α → BProbe L I T.X)
    (hle : ∀ i ∈ S, A i ≤ T.F I (g i)) :
    S.sup A ≤ T.F I (S.sup g) :=
  Finset.sup_le fun i hi => (hle i hi).trans (T.F_mono I (Finset.le_sup hi))

theorem additive_split (g : α → Strip b) (A : α → BProbe L I T.X)
    (hle : ∀ i ∈ S, A i ≤ T.F I (g i))
    (hd : (S : Set α).Pairwise fun i k => Disjoint (g i) (g k)) :
    (S.sup A).cap = ∑ i ∈ S, (A i).cap := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.coe_insert, Set.pairwise_insert] at hd
    have h₀ := fun k hk => hle k (Finset.mem_insert_of_mem hk)
    have disj : Disjoint (g i) (S.sup g) :=
      Finset.disjoint_sup_right.mpr fun _ hk =>
        (hd.2 _ hk (by rintro rfl; exact hi hk)).1
    rw [Finset.sum_insert hi, Finset.sup_insert,
      T.cap_split I disj (hle i (Finset.mem_insert_self ..)) (T.le_F_sup g A h₀), ih h₀ hd.1]

variable (hu : ‖(discr K : ℂ_[p])‖ = 1) (hm : m ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
include hu hm hj₀ hj

theorem additive_unram (I : Sector) (g : Strip b) :
    (T.joint I j Finset.univ (fun σ => (m,σ)) g).cap =
      ∑ σ, (T.jet I (m,σ) j g).cap := by
  let : LinearOrder (K →+* ℂ_[p]) := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨D, hd⟩ := g.exists_on
  have hc : P.contacts Finset.univ (fun σ => (m,σ)) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ hτ => ?_
    rw [Prism.w, P.contact_unram hu m (Finset.mem_filter.mp hτ).2.ne',
      Real.log_one, neg_zero, zero_div]
  rw [T.cap_joint I (fun _ _ => hm)
    (show Function.Injective (fun σ : K →+* ℂ_[p] => (m,σ)) from
      fun _ _ he => congrArg Prod.snd he).injOn hj₀ hj (D := D),
    hc, mul_zero, mul_zero, sub_zero, mul_left_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  · exact Finset.sum_congr rfl fun σ _ => (T.cap_jet I hm hj g).symm
  · rw [hc, mul_zero]
    exact ⟨hd, fun r hr => mul_nonneg (D.mem_pos hr).le (g.nonneg _)⟩

theorem joint_unram (I : Sector) (g : Strip b) :
    T.joint I j Finset.univ (fun σ => (m,σ)) g = T.block I m j g := by
  refine eq_of_cap_le ?_ ?_
  · exact Finset.sup_le fun σ _ => T.jet_le_block I (m,σ) j g
  rw [T.additive_unram hu hm hj₀ hj, T.cap_block I hm hj]
  simp_rw [T.cap_jet I (s := (m,_)) hm hj]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, mul_left_comm]

theorem additive_slots (σ : α → (K →+* ℂ_[p])) (g : α → Strip b)
    (A : α → BProbe L I T.X)
    (hle : ∀ i ∈ S, A i ≤ T.jet I (m,σ i) j (g i))
    (hd : (S : Set α).Pairwise fun i k => σ i = σ k → Disjoint (g i) (g k)) :
    (S.sup A).cap = ∑ i ∈ S, (A i).cap := by
  classical
  refine additive_fiberwise A σ (fun i => T.jet I (m,i) j (S.sup g))
    (fun i hi => (hle i hi).trans (T.jet_mono I _ _ (Finset.le_sup hi)))
    (T.additive_unram hu hm hj₀ hj I _) ?_
  refine fun _ => T.additive_split g A ?_ ?_
  · exact fun i hi => (hle i (Finset.mem_filter.mp hi).1).trans (T.jet_le ..)
  · intro i hi k hk hik
    obtain ⟨him, hie⟩ := Finset.mem_filter.mp hi
    obtain ⟨hkm, hke⟩ := Finset.mem_filter.mp hk
    exact hd him hkm hik (hie.trans hke.symm)

end Frame
end Jets
end OAI.NumberTheory.Beal
