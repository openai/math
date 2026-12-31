module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Sharp

/-! Key small-kernel estimate, via the exact Stone shear. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ACloud

open Set Filter
open scoped NNReal ENNReal Pointwise Topology

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable (A : ACloud E X)

/-- If `Kᵢ` compact, unit-bounded and decreasing to zero,
some `Kᵢ` is close to the zero subspace (small entropy cost). -/
theorem thin (hf : A.rank ≠ ∞) {ι : Type} [Nonempty ι] {K : ι → Set X}
    (kd : Directed (· ⊇ ·) K) (kc : ∀ i, E.Compact (K i))
    (kb : ∀ i, K i ⊆ A.ball 1) (kt : (⋂ i, K i) = {0})
    {t : ℝ≥0} (ht : 0 < t) {c : ℝ≥0∞} (hc : 0 < c) :
    ∃ i, E.h (K i) (A.ball t) < c := by
  by_contra! cost
  have kz (i) : (0:X) ∈ K i :=
    mem_iInter.mp (kt ▸ mem_singleton _) i
  let d (p : X × X) := p.1 - p.2
  have e : E.Equivar d := fun _ _ => (smul_sub ..).symm
  let R i := A.ball t ×ˢ K i
  have rc (i) : E.Compact (R i) :=
    A.stone.compact_prod A.stone (A.compact _) (kc _)
  have rd : Directed (· ⊇ ·) R := by
    intro i j
    obtain ⟨k,u,v⟩ := kd i j
    exact ⟨k,prod_mono .rfl u,prod_mono .rfl v⟩
  have dd : Directed (· ⊇ ·) (fun i => d '' R i) := by
    intro i j
    obtain ⟨k,u,v⟩ := rd i j
    exact ⟨k,image_mono u,image_mono v⟩
  have dt : (⋂ i, d '' R i) ⊆ A.ball t := by
    rw [← (A.stone.prod A.stone).image_iInter A.stone e rd rc]
    rintro _ ⟨⟨x,y⟩,w,rfl⟩
    change x-y ∈ _
    have : y = 0 := by
      rw [← mem_singleton_iff, ← kt]
      exact mem_iInter.mpr fun i => (mem_iInter.mp w i).2
    rw [this,sub_zero]
    exact (mem_iInter.mp w (Classical.arbitrary _)).1
  let f r := E.h (A.ball r) (A.ball t)
  have step (r) : f r + c ≤ f (r+1) := by
    refine (add_le_add_left (E.h_mono .rfl dt) c).trans ?_
    rw [A.stone.h_iInter dd (fun i => (rc i).image e), ENNReal.iSup_add]
    refine iSup_le fun i => ?_
    have sh := (A.tether hf r).shear A.stone (A.stable r) (kc i) (A.nonempty _)
      ⟨_,kz i⟩ (fun _ u _ v => A.add u (kb i v)) (A.compact t)
    refine le_trans (add_le_add (E.h_mono .rfl ?_) (cost i)) sh
    rintro _ ⟨x,wx,y,wy,rfl⟩
    exact ⟨(x,y),⟨wx,wy⟩,rfl⟩
  have iter (r n) : f r + (n:ℕ) * c ≤ f (r+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simpa [add_mul, add_assoc] using (add_le_add_left ih c).trans (step _)

  obtain ⟨n,w⟩ := ENNReal.exists_nat_mul_gt hc.ne' (A.H_fin hf 2)
  apply w.not_ge
  specialize iter n n
  unfold f at iter
  rw [A.h_eq ht, A.h_eq ht, ← mul_two, mul_div_right_comm] at iter
  exact (ENNReal.add_le_add_iff_left (A.H_fin hf _)).mp (iter.trans (A.H_mul ..))

end ACloud

end OAI.NumberTheory.Langlands.BlochKato.TP
