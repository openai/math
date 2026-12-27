module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport
open SharedCat _root_.CategoryTheory CategoryTheory Limits Subobject

variable {ι : Type*} {C : Type*} [Category* C] [Abelian C]
    {X Y : C} (f : X ⟶ Y)

abbrev System (ι : Type*) (X : C) := Test ι (Subobject X)

def pullTest (K : System ι Y) : System ι X := fun i =>
  ⟨fun s => pull f (K i s), fun _ _ h => pull_mono _ ((K i).monotone h)⟩

lemma read_pullTest (K : System ι Y) (i : ι) (s : ℝ) :
    readTest (pullTest f K) i s = pull f (readTest K i s) := rfl

lemma pullTest_id (K : System ι X) : pullTest (𝟙 _) K = K :=
  test_ext (fun _ _ => pull_id _)

lemma pullTest_top : pullTest f (⊤ : System ι Y) = ⊤ :=
  test_ext (fun _ _ => pull_top _)

namespace Cut
variable [Length C] [Fintype ι] (q : Cut)

private lemma switch_size (U : Subobject X) (V : Subobject Y) :
    size (U ⊓ pull f V) + size (push f U ⊔ V) = size U + size V := by
  have h := dirDist_push f U V
  rw [dirDist_eq_size_sup_sub, dirDist] at h
  linarith only [h]

private lemma switch_fee (U : Subobject X) (V : Subobject Y) :
    q.fee (U ⊓ pull f V) + q.fee (push f U ⊔ V) = q.fee U + q.fee V := by
  simp only [fee_def, codim, ← mul_add, sub_add_sub_comm, switch_size]

private lemma switch_detect (U x : Subobject X) (V y z : Subobject Y) (h : x ≤ pull f y) :
    dirDist (U ⊓ pull f V) (pull f z ⊓ x) + dirDist (push f U ⊔ V) y ≤
    dirDist U x + dirDist V (z ⊓ y) := by
  have h₁ : (U ⊓ x) ⊓ pull f (V ⊓ (z ⊓ y)) ≤
      (U ⊓ pull f V) ⊓ (pull f z ⊓ x) :=
    le_inf (inf_le_inf inf_le_left (pull_mono _ inf_le_left))
      (le_inf (inf_le_right.trans <| pull_mono _ (inf_le_right.trans inf_le_left))
        (inf_le_left.trans inf_le_right))
  have h₂ : push f (U ⊓ x) ⊔ (V ⊓ (z ⊓ y)) ≤ (push f U ⊔ V) ⊓ y :=
    le_inf (sup_le_sup (push_mono _ inf_le_left) inf_le_left)
      (sup_le (push_le_iff_le_pull.mpr (inf_le_right.trans h)) (inf_le_right.trans inf_le_right))
  simp only [dirDist, sub_add_sub_comm, switch_size]
  exact sub_le_sub_left ((switch_size ..).ge.trans (add_le_add (size_mono h₁) (size_mono h₂))) _

lemma transfer_exact {K : System ι X} {L : System ι Y}
    (h : K ≤ pullTest f L) (M : System ι Y) :
    q.value (pullTest f M ⊓ K) - q.value K ≤ q.value (M ⊓ L) - q.value L := by
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  refine q.le_value _ (fun U => ?_)
  rw [sub_sub_eq_add_sub, sub_le_iff_le_add', ← sub_le_iff_le_add]
  refine q.le_value _ (fun V => ?_)
  have h₁ : q.gap (fixed (U ⊓ pull f V)) (pullTest f M ⊓ K) +
      q.gap (fixed (push f U ⊔ V)) L ≤ q.gap (fixed U) K + q.gap (fixed V) (M ⊓ L) :=
    q.pair_le_pair (fun i s => switch_detect f U _ V _ _ (test_le.mp h i s))
  linarith only [q.value_le (pullTest f M ⊓ K) (U ⊓ pull f V), q.value_le L (push f U ⊔ V),
    h₁, q.switch_fee f U V]

/-- Comparison of marginals. If there is also a comparison `J ≤ pullTest f M`,
the error `gap` is the integrated kernel length of this second comparison
(more precisely of the induced map **on the output images**). -/
lemma transfer {K : System ι X} {L : System ι Y}
    (h : K ≤ pullTest f L) (J : System ι X) (M : System ι Y) :
    q.value (J ⊓ K) - q.value K ≤
      q.value (M ⊓ L) - q.value L + q.gap (pullTest f M) J := by
  linarith only [q.transfer_exact f h M, q.value_inf_compare J (pullTest f M) K]

lemma value_pull_le (M : System ι Y) :
    q.value (pullTest f M) ≤ q.value M := by
  simpa [q.value_top] using q.transfer_exact f (pullTest_top f).ge M

/-- Pulling back loses at most the cokernel penalty: test on images. -/
lemma value_pull_ge (M : System ι Y) :
    q.value M ≤ q.value (pullTest f M) + q.fee (push f ⊤) := by
  rw [← sub_le_iff_le_add]
  refine q.le_value _ (fun U => ?_)
  have hfee : q.fee (push f U) ≤ q.fee (push f ⊤) + q.fee U := by
    rw [fee, fee, fee, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((dirDist_triangle ..).trans (add_le_add le_rfl (dirDist_push_le ..))) q.weight_nonneg
  have hgap : q.gap (fixed (push f U)) M = q.gap (fixed U) (pullTest f M) := by
    simp only [gap, readTest_fixed, read_pullTest, dirDist_push]
  linarith only [q.value_le M (push f U), hfee, hgap]

lemma value_pull_epi [Epi f] (M : System ι Y) :
    q.value (pullTest f M) = q.value M := by
  have : push f ⊤ = ⊤ := by rw [push_top, image_eq_top_iff]; infer_instance
  refine le_antisymm (q.value_pull_le ..) ?_
  simpa only [this,q.fee_top,add_zero] using q.value_pull_ge f M

lemma exchange {Z : Type*} [CompleteLattice Z] [MetricSpace Z] [LengthLattice Z]
    (rich : Rich Z) {K L : Test ι Z} (h : K ≤ L) (M : Test ι Z) :
    q.value (M ⊓ K) - q.value K ≤ q.value (M ⊓ L) - q.value L := by
  cases rich
  simpa only [pullTest_id] using q.transfer_exact (𝟙 _) (h.trans (pullTest_id L).ge) M

end Cut
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Transport
