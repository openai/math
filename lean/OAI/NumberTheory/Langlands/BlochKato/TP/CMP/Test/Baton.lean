module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Staves
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Triad
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools

/-!
# Moving between stars

A test-arrow guarantees passage by guards to the desired slots.
In a change of root one uses three-axes triangle guards. This file
shows that the needed inequalities in absolute units all follow from
the inclusion of masks and labels.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

namespace Test

open Real (exp)

private def rectangle (z : ℕ → TimeGroup K) (f : ℕ → ℝ) (p : ∀ i, 0 < f i) : Box where
  t i := (z i).1.toAdd
  a i := f i / exp (z i).1.toAdd
  pos i := div_pos (p i) (Real.exp_pos _)

variable {X Y : Test}

/-- Absolute thickness of a leaf. -/
private def width (X : Test) (z : ℕ → TimeGroup K) (i : ℕ) : ℝ :=
  exp (z i).1.toAdd * X.edge K i (z i * (z X.root)⁻¹)

private lemma mask_test (X : Test) (z : ℕ → TimeGroup K) (f : ℕ → ℝ) (p : ∀ i, 0 < f i) :
    ((fun i => TimeGroup.gal K (z i)) ∈ X.labels ∧ rectangle z f p ∈ X.mask) ↔
      ∀ i ∈ X.leaves, f i + f X.root < width X z i := by
  unfold Test.labels Fan.mask
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← forall_and]
  refine forall_congr' fun i => ?_
  rw [← forall_and]
  refine forall_congr' fun _ => ?_
  unfold width
  rw [edge,Seam.tint_apply,map_mul,map_inv]
  split
  next h =>
    rw [and_iff_right h, ← div_lt_iff₀' (Real.exp_pos _), add_div]
    have e (a b x : ℝ) : exp (-(a-b)) * (x / exp b) = x / exp a := by
      rw [neg_sub, Real.exp_sub]; field_simp
    simp only [rectangle, Box.lag,e]
    exact Iff.rfl
  next h => simp [h, (add_pos (p i) (p _)).not_gt]

private def need (X : Test) (z : ℕ → TimeGroup K) i :=
  if i ∈ X.leaves then width X z i else 0

private lemma dominates (h : X ≤ Y) (z : ℕ → TimeGroup K)
    (hz : ∀ i ∈ X.leaves, 0 < X.edge K i (z i * (z X.root)⁻¹))
    (i) (hi : i ∈ Y.leaves) :
    need X z i + need X z Y.root ≤ width Y z i := by
  by_contra! n
  let d := need X z i + need X z Y.root - width Y z i
  have hd : 0 < d := sub_pos.mpr n
  let s := insert d (X.leaves.image (width X z))
  have ns : s.Nonempty := Finset.insert_nonempty ..
  let ε := s.min' ns / 8
  have he : 0 < ε := by
    apply div_pos _ (by norm_num)
    have m := s.min'_mem ns
    rcases Finset.mem_insert.mp m with e|m
    · rw [e]; exact hd
    obtain ⟨j,hj,e⟩ := Finset.mem_image.mp m
    rw [←e]
    exact mul_pos (Real.exp_pos _) (hz _ hj)
  have small (t) (m : t ∈ s) : ε * 8 ≤ t := by
    unfold ε; linarith [s.min'_le t m]
  let f j := if j ∈ X.leaves then width X z j - 2*ε else ε
  have p j : 0 < f j := by
    unfold f
    split
    next hj =>
      linarith [small (width X z j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))]
    · exact he
  have k j : need X z j ≤ f j + 2*ε := by unfold need f; split <;> linarith
  have l j (hj : j ∈ X.leaves) : f j + f X.root < width X z j := by
    unfold f
    rw [ite_eq_left hj, ite_eq_right (by simp [Fan.leaves])]
    linarith
  have m := (mask_test _ _ _ p).mpr l
  have g := (mask_test _ _ _ p).mp ⟨h.2 m.1, h.1.2 m.2⟩ i hi
  have r := small d (Finset.mem_insert_self ..)
  unfold d at r; linarith [k i, k Y.root]

/-- No leaf cut is dead. -/
def Heard (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] (X : Test) :=
  ∀ i ∈ X.leaves, ∃ z, 0 < X.edge K i z

private lemma fill (a : X.Heard K) (u : ℕ → TimeGroup K) :
    ∃ z : ℕ → TimeGroup K, z X.root = u X.root ∧ (∀ i ∈ X.leaves,
      0 < X.edge K i (u i * (u X.root)⁻¹) → z i = u i) ∧
      (∀ i ∈ X.leaves, 0 < X.edge K i (z i * (z X.root)⁻¹)) := by
  choose! w hw using a
  let z i := if i ∈ X.leaves ∧ ¬ 0 < X.edge K i (u i * (u X.root)⁻¹)
    then w i * u X.root else u i
  have e : z X.root = u X.root := by simp [z,Fan.leaves]
  refine ⟨z, e, fun i _ h => by simp [z,h], fun i hi => ?_⟩
  rw [e]
  unfold z
  split
  · simpa using hw i hi
  next n => simpa [hi] using n

private lemma lone (h : X ≤ Y) (a : X.Heard K) (i) (hi : i ∈ Y.leaves)
    (j) (hj : j ∈ X.leaves) (x : TimeGroup K)
    (pos : 0 < X.edge K j x) :
    ∃ z, need X z i + need X z Y.root ≤ width Y z i ∧
      z X.root = 1 ∧ z j = x := by
  obtain ⟨z,e,f,k⟩ := fill a (fun n => if n = X.root then 1 else x)
  have ne := (Finset.mem_erase.mp hj).1
  exact ⟨z, dominates h z k i hi, by simpa using e, by simpa [ne] using f j hj (by simpa [ne])⟩

lemma edge_same (h : X ≤ Y) (a : X.Heard K) (r : Y.root = X.root)
    {i} (hi : i ∈ Y.leaves) : X.edge K i ≤ Y.edge K i := by
  have ix : i ∈ X.leaves := Finset.mem_erase.mpr
    ⟨r ▸ (Finset.mem_erase.mp hi).1,h.1.1 (Finset.mem_erase.mp hi).2⟩
  intro x
  rcases le_or_gt (X.edge K i x) 0 with n|p
  · exact n.trans ((Y.bud K i).1 _)
  obtain ⟨z,l,e,f⟩ := lone h a i hi i ix x p
  rw [need,ite_eq_left ix,r,need,ite_eq_right (by simp [Fan.leaves]), add_zero, width,width,r,e,f] at l
  simpa using (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp l

lemma edge_swap (h : X ≤ Y) (a : X.Heard K)
    (hi : X.root ∈ Y.leaves) : X.edge K Y.root ≤ (Y.edge K X.root).flip := by
  have iy : Y.root ∈ X.leaves := Finset.mem_erase.mpr
    ⟨Ne.symm (Finset.mem_erase.mp hi).1,h.1.1 Y.rooted⟩
  intro x
  rcases le_or_gt (X.edge K Y.root x) 0 with n|p
  · exact n.trans (Seam.flip_nonneg.mpr (Y.bud K X.root).1 x)
  obtain ⟨z,l,e,f⟩ := lone h a _ hi _ iy x p
  rw [need,ite_eq_right (by simp [Fan.leaves]), zero_add, need, ite_eq_left iy,
    width,width, ← Seam.scale_flip (Y.edge K X.root),e,f] at l
  simpa using (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp l

lemma edge_triad (h : X ≤ Y) (a : X.Heard K) (r : Y.root ≠ X.root)
    {i} (hi : i ∈ Y.leaves) (ne : i ≠ X.root) :
    Triad (X.edge K i).flip (X.edge K Y.root).flip (Y.edge K i) := by
  have iy : Y.root ∈ X.leaves := Finset.mem_erase.mpr ⟨r,h.1.1 Y.rooted⟩
  have ix : i ∈ X.leaves := Finset.mem_erase.mpr ⟨ne,h.1.1 (Finset.mem_erase.mp hi).2⟩
  have ii := (Finset.mem_erase.mp hi).1
  intro x y z h1 h2
  let u := fun j => if j = X.root then x else if j = Y.root then z else y
  obtain ⟨t,e,f,k⟩ := fill a u
  have l := dominates h t k i hi
  have p : 0 < X.edge K i (u i * (u X.root)⁻¹) := by
    rw [Seam.flip_apply] at h1
    simpa [u,ne,ii] using pos_of_mul_pos_right h1 (Real.exp_pos _).le
  have q : 0 < X.edge K Y.root (u Y.root * (u X.root)⁻¹) := by
    rw [Seam.flip_apply] at h2
    simpa [u,r] using pos_of_mul_pos_right h2 (Real.exp_pos _).le
  rw [mul_add, Seam.scale_flip, Seam.scale_flip]
  rw [need,ite_eq_left ix,need,ite_eq_left iy,width,width,width,e,f i ix p,f _ iy q] at l
  simpa [u,r,ne,ii] using l

variable [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]
variable {F : Fabric R (Paint K)}

theorem mute (a : ¬ X.Heard K) : 0 ∈ X.cut K := by
  unfold Heard at a
  push Not at a
  obtain ⟨i,hi,e⟩ := a
  have eq : X.edge K i = 0 := le_antisymm (fun x => e x) (X.bud K i).1
  simpa [eq] using X.branch K hi

omit [MeasurableSpace K] [BorelSpace K] in
private lemma flip_bud {p : Seam K} (h : Bud p) : Bud p.flip := by
  obtain ⟨_,t⟩ := Seam.exists_box h.2
  exact ⟨Seam.flip_nonneg.mpr h.1,t.flip.compact⟩

private lemma struck {i} (hi : i ∈ X.leaves) {q : Paint K}
    (le : seam i X.root (X.edge K i) ≤ q) (d) :
    F.w (d-q) ≤ F.den (X.cut K) d :=
  (F.mono (sub_le_sub_left le d)).trans (F.le_den (X.branch K hi)
    (seam_nonneg (X.bud K i).1) d)

theorem converts
    (triangle : ∀ x y z : ℕ, x ≠ y → x ≠ z → y ≠ z →
      ∀ a b c : Seam K, Bud a → Bud b → Bud c → Triad a b c →
      F.Guard {seam x y a, seam x z b} (seam y z c)) (h : X ≤ Y) (d) :
    F.To (Y.cut K) d (X.cut K) d := by
  refine ⟨le_rfl,F.den_le ?_⟩
  by_cases k : X.Heard K
  · rintro _ ⟨i, hi : i ∈ Y.leaves,rfl⟩ -
    dsimp only
    have keep (e : i ≠ X.root) : i ∈ X.leaves :=
      Finset.mem_erase.mpr ⟨e,h.1.1 (Finset.mem_erase.mp hi).2⟩
    have iy := (Finset.mem_erase.mp hi).1
    by_cases r : Y.root = X.root
    · rw [r]
      exact struck (keep (r ▸ iy)) (seam_mono _ _ (edge_same h k r hi)) d
    have y : Y.root ∈ X.leaves := Finset.mem_erase.mpr ⟨r,h.1.1 Y.rooted⟩
    by_cases e : i = X.root
    · subst i; apply struck y
      rw [←seam_turn Y.root X.root (Y.edge K _)]
      exact seam_mono _ _ (edge_swap h k hi)
    have g := triangle _ _ _ (Ne.symm e) (Ne.symm r) iy _ _ _
      (flip_bud (X.bud K i)) (flip_bud (X.bud K _)) (Y.bud ..) (edge_triad h k r hi e)
    rw [Seam.seam_flip,Seam.seam_flip] at g
    refine (g.le _).trans ?_
    rw [sub_add_cancel]
    exact F.den_subset (Set.insert_subset (X.branch K (keep e))
      (Set.singleton_subset_iff.mpr (X.branch K y))) d
  · intro q _ n
    exact (F.mono (sub_le_sub_left n d)).trans (F.le_den (mute k) le_rfl d)

end Test
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP
