module

public import OAI.NumberTheory.Langlands.FinLaw.MutualInfo
public import OAI.NumberTheory.Langlands.FinLaw.Pi

/-!
# Entropy and finite products
-/

public section

namespace OAI.NumberTheory.Langlands.FinLaw

variable {ι : Type*} [Fintype ι] {α β γ : ι → Type*}
  (p : ∀ i, FinLaw (α i)) {Ω T : Type*}

lemma info_pi {x} (hx : x ∈ (pi p).support) :
    (pi p).info x = ∑ i, (p i).info (x i) := by
  unfold info
  rw [pi_apply, Real.log_prod, Finset.sum_neg_distrib]
  exact fun i _ => ((p i).pos ((mem_support_pi p x).mp hx i)).ne'

lemma shannon_pi : (pi p).shannon = ∑ i, (p i).shannon := by
  refine (expect_congr _ (fun _ hx => info_pi p hx)).trans ?_
  rw [expect_sum]
  exact Finset.sum_congr rfl fun i _ => expect_eval_pi p i (p i).info

lemma entropy_pi (X : ∀ i, α i → β i) :
    (pi p).entropy (fun a i => X i (a i)) = ∑ i, (p i).entropy (X i) := by
  rw [entropy, map_pi, shannon_pi]
  rfl

lemma entropy_pi_pair (X : ∀ i, α i → β i) (Y : ∀ i, α i → γ i) :
    (pi p).entropy (fun a => ((fun i => X i (a i)), fun i => Y i (a i))) =
      ∑ i, (p i).entropy (fun x => (X i x,Y i x)) := by
  rw [← entropy_pi p (fun i x => (X i x, Y i x))]
  let g (b : ∀ i, β i × γ i) := ((fun i => (b i).1), fun i => (b i).2)
  have hg : Function.Injective g := by
    intro b b' h
    exact funext fun i => Prod.ext (congrFun (congrArg Prod.fst h) i)
      (congrFun (congrArg Prod.snd h) i)
  exact (pi p).entropy_comp_of_injective (g := g) (fun a i => (X i (a i),Y i (a i))) hg

lemma condEntropy_pi (X : ∀ i, α i → β i) (Y : ∀ i, α i → γ i) :
    (pi p).condEntropy (fun a i => X i (a i)) (fun a i => Y i (a i)) =
      ∑ i, (p i).condEntropy (X i) (Y i) := by
  unfold condEntropy
  rw [entropy_pi_pair, entropy_pi, Finset.sum_sub_distrib]

lemma mutualInfo_pi (X : ∀ i, α i → β i) (Y : ∀ i, α i → γ i) :
    (pi p).mutualInfo (fun a i => X i (a i)) (fun a i => Y i (a i)) =
      ∑ i, (p i).mutualInfo (X i) (Y i) := by
  simp only [mutualInfo_eq, entropy_pi, condEntropy_pi, Finset.sum_sub_distrib]

section Subadd

variable (q : FinLaw Ω) (X : ∀ i, Ω → α i)

lemma support_joint_subset :
    (q.map (fun a i => X i a)).support ⊆ (pi (fun i => q.map (X i))).support := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (q.mem_support_map _ _).mp hx
  exact (mem_support_pi ..).mpr fun i => q.map_mem (X i) ha

lemma expect_info_joint :
    (q.map (fun a i => X i a)).expect (pi (fun i => q.map (X i))).info =
      ∑ i, q.entropy (X i) := by
  refine (expect_congr _ (fun _ hx => info_pi _ (q.support_joint_subset X hx))).trans ?_
  rw [expect_map, expect_sum]
  exact Finset.sum_congr rfl fun i _ => (q.entropy_eq (X i)).symm

lemma entropy_joint_le :
    q.entropy (fun a i => X i a) ≤ ∑ i, q.entropy (X i) :=
  (shannon_le_expect_info (q.support_joint_subset X)).trans_eq (q.expect_info_joint X)

lemma entropy_joint_eq_iff :
    q.entropy (fun a i => X i a) = ∑ i, q.entropy (X i) ↔
      q.map (fun a i => X i a) = pi (fun i => q.map (X i)) := by
  rw [entropy, ← expect_info_joint]
  constructor
  · intro h
    by_contra hn
    exact (shannon_lt_expect_info (q.support_joint_subset X) hn).ne h
  · intro h
    rw [h, shannon]

lemma condEntropy_joint_le (Y : Ω → T) :
    q.condEntropy (fun a i => X i a) Y ≤ ∑ i, q.condEntropy (X i) Y := by
  simp only [condEntropy_eq, ← expect_sum]
  exact expect_mono _ fun _ _ => entropy_joint_le ..

lemma condEntropy_joint_joint_le (Y : ∀ i, Ω → β i) :
    q.condEntropy (fun a i => X i a) (fun a i => Y i a) ≤ ∑ i, q.condEntropy (X i) (Y i) :=
  (q.condEntropy_joint_le X _).trans (Finset.sum_le_sum fun i _ =>
    (q.refines_comp (fun a i => Y i a) (fun y => y i)).condEntropy_le_right (X i))

lemma sum_mutualInfo_le (Y : Ω → T)
    (h : q.map (fun a i => X i a) = pi (fun i => q.map (X i))) :
    ∑ i, q.mutualInfo (X i) Y ≤ q.mutualInfo (fun a i => X i a) Y := by
  simp only [mutualInfo_eq, Finset.sum_sub_distrib]
  exact sub_le_sub ((q.entropy_joint_eq_iff X).mpr h).ge (q.condEntropy_joint_le X Y)

end Subadd

end OAI.NumberTheory.Langlands.FinLaw
