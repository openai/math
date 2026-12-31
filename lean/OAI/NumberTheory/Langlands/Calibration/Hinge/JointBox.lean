module

public import OAI.NumberTheory.Langlands.Calibration.Hinge
import OAI.NumberTheory.Langlands.Calibration.Hinge.Joint
import OAI.NumberTheory.Langlands.Tread
import OAI.NumberTheory.Langlands.RankBand
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# The hinge lemma on one axis
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration.Hinge

open DG Probe _root_.CategoryTheory

variable {D : DGCat.{0}} [Stable D] (P : Price D.triCat) {n k : ℕ}

private lemma toll_level (x) : toll (level x) = x := by simp [toll, level]

private lemma mem (x : ℤ) (a : 0 ≤ x) (b : x ≤ n) :
    level x ∈ box (dim n) 0 :=
  box_zero.mpr fun _ => ⟨a,b⟩

private lemma ge_joint (J : Joint n (-k) D) (b : k ≤ n+1)
    (X : Diag _ D) (p : ℝ)
    (h : ∀ j ∈ box (dim n) 0, P.Ge (p - toll j) (X.ob (corner _ (-1-j)))) :
    P.Ge p (X.ob (J.joint k)) := by
  suffices ∀ t ≤ k, P.Ge (p - k + t) (X.ob (J.joint t)) by simpa using this k le_rfl
  intro t a
  induction t with
  | zero => exact P.high_ge (P.high_zero _ (J.zero X))
  | succ t ih =>
    apply P.ge_right (J.ext X t) ((J.copies X t).ge P.toCuts ?_) (ih (by omega))
      (by push_cast; linarith)
    specialize h _ (mem (k-t-1) (by omega) (by omega))
    rw [toll_level, show -1 - level (k-t-1) = level (-k+t) by ext; simp [level]; omega] at h
    push_cast at *
    convert h using 1
    ring

private lemma low_joint (J : Joint n (-k) D) (u : 0 < k) (b : k ≤ n+1)
    (X : Diag _ D) (p : ℝ)
    (h : ∀ j ∈ box (dim n) 0, P.Low (p + toll j) (X.ob (corner _ j))) :
    P.Low p (X.ob (J.joint k)) := by
  suffices ∀ t ≤ n+2, k ≤ t → P.Low (p - k + t) (X.ob (J.joint t)) by
    simpa using this k (by omega) le_rfl
  intro t a
  induction a using Nat.decreasingInduction with
  | self => exact fun _ => P.low_zero _ (J.tip X)
  | of_succ t _ ih =>
    intro v
    apply P.low_left (J.ext X t) ((J.copies X t).low P.toCuts ?_) (ih (by omega))
      (by push_cast; linarith)
    specialize h _ (mem (-k+t) (by omega) (by omega))
    rw [toll_level] at h
    push_cast at h
    convert h using 1
    ring

private lemma hinge_joint (J : Joint n (-k) D) (u : 0 < k) (b : k ≤ n+1) :
    Hinge P (dim n) (J.joint k) where
  ge := ge_joint P J b
  low := low_joint P J u b
  cheap X w h := by
    suffices ∀ t, Cheap P w (fun i => (X i).ob (J.joint t)) from this k
    intro t
    induction t with
    | zero => exact ⟨0,le_rfl,fun i => by rw [P.mass_eq_zero_iff.mpr (J.zero _), zero_mul]⟩
    | succ t ih =>
      obtain ⟨a,ap,hx⟩ := ih
      obtain ⟨b,bp,hy⟩ := h (level (-k+t))
      refine ⟨a + Nat.card (Cube.Layer (n+1) t) * b, by positivity, fun i => ?_⟩
      apply (P.mass_triangle_right (J.ext (X i) t)).trans
      rw [(J.copies (X i) t).mass P, add_mul, mul_assoc]
      exact add_le_add (hx i) (mul_le_mul_of_nonneg_left (hy i) (by positivity))

variable {I : Type} (X : I → Diag (shape ℤ (dim n)) D)
    (S : Submodule ℂ (I → ℂ))

private def z (v : (shape ℤ (dim n)).Obj) : I → ℂ :=
  fun i => P.Z ((X i).ob v)

private lemma charge (J : Joint n (-k) D) (t : ℕ) :
    (Nat.card (Cube.Layer (n+1) t) : ℂ) • z P X (c n (-k+t)) =
      z P X (J.joint t) + z P X (J.joint (t+1)) := by
  ext i : 1
  simp only [z, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [← P.add (J.ext (X i) t)]
  exact ((J.copies _ t).charge P).symm

private lemma sweep (u : 0 < k) (b : k ≤ n+1)
    (h : ∀ v, Hinge P (dim n) v → z P X v ∈ S)
    (g : ∀ x : ℤ, 0 ≤ x → x < -k + (n+1 : ℕ) → z P X (c n x) ∈ S) :
    z P X (c n (-k+(n+1 : ℕ))) ∈ S := by
  obtain ⟨J⟩ := joint_exists (D := D) n (-k)
  have joints (t : ℕ) (a : k ≤ t) (e : t ≤ n+1) : z P X (J.joint t) ∈ S := by
    induction t, a using Nat.le_induction with
    | base => exact h _ (hinge_joint P J u b)
    | succ t _ ih =>
      rw [eq_sub_of_add_eq' (charge P X J t).symm]
      exact S.sub_mem (S.smul_mem _ (g _ (by omega) (by omega))) (ih (by omega))
  have : Nonempty (Cube.Layer (n+1) (n+1)) := ⟨fun _ => true, by simp [Cube.level]⟩
  have pos : (Nat.card (Cube.Layer (n+1) (n+1)) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  apply (S.smul_mem_iff pos).mp
  rw [charge P X J]
  apply S.add_mem (joints _ b le_rfl)
  have zz : z P X (J.joint (n+2)) = 0 := funext fun i => P.Z_zero (J.tip _)
  rw [zz]
  exact S.zero_mem

public lemma unit (n : ℕ) : Hinged P (fun _ : Unit => n) := by
  intro I X S h j hj
  have all (q : ℕ) (b : q ≤ n) : z P X (c n q) ∈ S := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      let k := n+1-q
      rw [show (q : ℤ) = -k + (n+1 : ℕ) by unfold k; omega]
      exact sweep P X S (by omega) (by omega) h (fun x ax bx => by
        lift x to ℕ using ax
        exact ih x (by omega) (by omega))
  obtain ⟨q,rfl⟩ : ∃ q, level q = j := ⟨_,funext fun | () => rfl⟩
  have b : 0 ≤ q ∧ q ≤ n := box_zero.mp hj ()
  lift q to ℕ using b.1
  exact all q (by omega)

end OAI.NumberTheory.Langlands.Calibration.Hinge
