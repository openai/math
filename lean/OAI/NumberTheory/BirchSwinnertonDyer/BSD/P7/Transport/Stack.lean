module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Attain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Exchange
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PullDirect


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open SharedCat _root_.CategoryTheory CategoryTheory Limits Subobject

variable {ι : Type*} {J : Type} [Fintype J]
  {C : Type*} [Category* C] [Abelian C] {W : J → C}

def direct (K : ∀ j, System ι (W j)) : System ι (⨁ W) := fun i =>
  ⟨fun s => directSum (fun j => K j i s),
    fun _ _ h => directSum_mono (fun j => (K j i).monotone h)⟩

lemma read_direct (K : ∀ j, System ι (W j)) (i : ι) (s : ℝ) :
    readTest (direct K) i s = directSum (fun j => readTest (K j) i s) := rfl

namespace Cut
variable [Length C] [Fintype ι] (q : Cut)

private lemma dir_direct (U V : ∀ j, Subobject (W j)) :
    dirDist (directSum U) (directSum V) = ∑ j, dirDist (U j) (V j) := by
  simp only [dirDist, ← directSum_inf, size_directSum, Finset.sum_sub_distrib]

lemma fee_direct (U : ∀ j, Subobject (W j)) :
    q.fee (directSum U) = ∑ j, q.fee (U j) := by
  unfold fee
  rw [← directSum_top, dir_direct, Finset.mul_sum]

lemma gap_direct (K : ∀ j, System ι (W j)) (U : ∀ j, Subobject (W j)) :
    q.gap (fixed (directSum U)) (direct K) = ∑ j, q.gap (fixed (U j)) (K j) := by
  simp only [gap, readTest_fixed, read_direct, dir_direct]
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_congr rfl (fun i _ =>
    intervalIntegral.integral_finsetSum (fun j _ => q.intTest (fixed (U j)) (K j) i))

lemma value_direct [Length.Complete C] [Nonempty ι] (K : ∀ j, System ι (W j)) :
    q.value (direct K) = ∑ j, q.value (K j) := by
  apply le_antisymm
  · choose U hU using (fun j => q.attain (K j))
    refine (q.value_le _ (directSum U)).trans ?_
    rw [q.fee_direct, q.gap_direct, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => (hU j).ge)
  · have hp : Closed (fun V : Subobject (⨁ W) => ∃ U, directSum U = V) := by
      constructor
      · intro _ f h; choose U he using h
        exact ⟨_, by rw [directSum_iInf U]; simp only [he]⟩
      · intro _ f h; choose U he using h
        exact ⟨_, by rw [directSum_iSup U]; simp only [he]⟩
    obtain ⟨_, ⟨U,rfl⟩, he⟩ := q.attain_closed hp (direct K) (fun _ _ => ⟨_, rfl⟩)
    rw [he, q.fee_direct, q.gap_direct, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun _ _ => q.value_le ..)
end Cut

variable {X : C} (A : J → Subobject X)

/-- Each system `K j` depends only on a quotient by `A j`. -/
def Based {Z : Type*} [Lattice Z] (a : J → Z) (K : J → Test ι Z) :=
  ∀ j, fixed (a j) ≤ K j

/-- Descend a system to a quotient by a core. -/
def descend (a : Subobject X) (K : System ι X) : System ι a.quot := fun i =>
  ⟨fun s => push a.proj (K i s), fun _ _ h => push_mono _ ((K i).monotone h)⟩

lemma descend_back {a : Subobject X} {K : System ι X} (h : fixed a ≤ K) :
    pullTest a.proj (descend a K) = K := by
  refine test_ext (fun i s => pull_push_of_le ?_)
  rw [← pull_bot, pull_proj_bot]
  exact test_le.mp h i s

/-- Direct sum system on the sum of specified quotient domains. -/
def stack (K : J → System ι X) : System ι (⨁ fun j => (A j).quot) :=
  direct fun j => descend (A j) (K j)

def diag : X ⟶ ⨁ fun j => (A j).quot :=
  biproduct.lift fun j => (A j).proj

lemma stack_back {K : J → System ι X} (h : Based A K) :
    pullTest (diag A) (stack A K) = Finset.univ.inf K := by
  refine test_ext (fun i s => ?_)
  rw [read_pullTest, stack, read_direct, diag, pull_lift_directSum, readTest_finset_inf]
  refine Finset.inf_congr rfl (fun j _ => ?_)
  rw [← read_pullTest, descend_back (h j)]

lemma stack_inf (K : J → System ι X) {L : J → System ι X} (h : Based A L) :
    stack A (fun j => K j ⊓ L j) = stack A K ⊓ stack A L := by
  refine test_ext (fun i s => ?_)
  simp only [readTest_inf, stack, read_direct, ← directSum_inf]
  refine congrArg directSum (funext fun j => push_inf_of_le _ ?_)
  rw [← pull_bot, pull_proj_bot]
  exact test_le.mp (h j) i s

namespace Cut
variable [Length C] [Fintype ι] (q : Cut)

lemma fee_diag :
    q.fee (push (diag A) ⊤) = (∑ j, q.fee (A j)) - q.fee (Finset.univ.inf A) := by
  have hk : kernelSubobject (diag A) = Finset.univ.inf A := by
    rw [← pull_bot, ← directSum_bot, diag, pull_lift_directSum]
    simp only [pull_proj_bot]
  rw [fee_def, codim, size_push_eq_dirDist, hk, mul_sub]
  simp only [fee_def, dirDist_top_eq_codim, codim, size_top, len_biproduct, len_quot,
    Finset.mul_sum]

lemma value_stack [Length.Complete C] [Nonempty ι] {K : J → System ι X}
    (h : Based A K) :
    q.value (stack A K) = ∑ j, q.value (K j) := by
  rw [stack, q.value_direct]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← q.value_pull_epi (A j).proj, descend_back (h j)]

variable {Z : Type*} [CompleteLattice Z] [MetricSpace Z] [LengthLattice Z]
  [Nonempty ι]

lemma joint_vs_sum (rich : Rich Z) (a : J → Z) (L : J → Test ι Z) (h : Based a L) :
    q.value (Finset.univ.inf L) ≤ ∑ j, q.value (L j) ∧
    ∑ j, q.value (L j) ≤ q.value (Finset.univ.inf L) +
      ((∑ j, q.fee (a j)) - q.fee (Finset.univ.inf a)) := by
  cases rich
  rw [← q.value_stack a h, ← stack_back a h, ← q.fee_diag a]
  exact ⟨q.value_pull_le .., q.value_pull_ge ..⟩

lemma transfer_stack (rich : Rich Z) (a : J → Z) (K : Test ι Z) (L : J → Test ι Z)
    (N : Test ι Z) (M : J → Test ι Z) (h : ∀ j, K ≤ L j) (hL : Based a L) (hM : Based a M) :
    q.value (N ⊓ K) - q.value K ≤
      (∑ j, (q.value (M j ⊓ L j) - q.value (L j))) + q.gap (Finset.univ.inf M) N := by
  cases rich
  have hML : Based a (fun j => M j ⊓ L j) := fun j => le_inf (hM j) (hL j)
  rw [← stack_back a hM, Finset.sum_sub_distrib,
    ← q.value_stack a hL, ← q.value_stack a hML, stack_inf a M hL]
  apply q.transfer
  rw [stack_back a hL]
  exact Finset.le_inf (fun j _ => h j)

end Cut
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport
