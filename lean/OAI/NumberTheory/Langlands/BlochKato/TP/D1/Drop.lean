module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Boom
import Mathlib.Tactic.Linarith

/-!
# A deployment for driving two degrees negative
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
 [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable {q : Floor K} {c : ℕ → ℝ} {x y : ℕ} {d : Paint K}

variable {R : Type} [Ring R] {A : Fabric R (Paint K)} {b : Boom K}

/-- Loom and boost. -/
structure Woven (q : Floor K) (c : ℕ → ℝ) (A : Fabric R (Paint K)) : Prop extends
    A.Loom (q.bed c) (shortRoad K) where
  boost : A.Boost (q.bed c) (shortRoad K)

namespace Boom

def Drop (b : Boom K) (q : Floor K) (c : ℕ → ℝ) (A : Fabric R (Paint K)) (x : ℕ)
    (D : ℕ → ℝ) (G : ℝ) : Prop :=
  ∃ l v, Route.Legal (shortRoad K) l ∧ A.Deploy (q.bed c) l v ∧ l.cuts = b.cuts x ∧
    l.pay.card + 1 = (b.axes x).card ∧ v x ≤ G ∧ (∀ i ∉ b.axes x, v i ≤ 0) ∧
    ∀ i ∈ b.axes x, i ≠ x → v i ≤ -D i

variable {D : ℕ → ℝ} {G : ℝ}

lemma Drop.nil (g : 0 ≤ G) : Drop nil q c A x D G := by
  refine ⟨.nil,0,trivial,.nil,rfl,by simp,g,fun _ _ => le_rfl,?_⟩
  simp

lemma Drop.edge {z : ℕ} {B : Seam K} {s t}
    (ne : x ≠ z) (nn : 0 ≤ B) (short : HasCompactSupport B)
    (debit : A.Debit (q.bed c) (seam x z B)
      (Finsupp.single z (-D z) + Finsupp.single x G)) :
    Drop (edge z B s t) q c A x D G := by
  refine ⟨.cons (.edge z x (turn B)) .nil,_,?_, .cons (by simpa using debit) .nil,?_,?_,?_,?_,?_⟩
  · simp [ne.symm,nn]
    exact Seam.compact_flip short
  · simp
  · simp [ne]
  · simp [ne]
  · simpa using (show ∀ i, i ≠ x → i ≠ z → _ from fun i n m => by simp [n,m])
  · simp [ne.symm]

lemma Drop.beam_cold [Fabric.ForestTheorem] (drop : b.Drop q c A x D G)
    (woven : Woven q c A) (leg : b.Legal q x) (hy : y ∉ b.axes x)
    (rect : d.2 = 0) {F : Seam K} {u v : ℝ} (a : q.P.Allows F u v)
    (coldX : q.w d x + G + c x + b.fee x x ≤ F.mass - u)
    (coldY : q.w d y + c y ≤ F.flip.mass - v)
    (high : ∀ i ∈ b.axes x, i ≠ x → q.w d i + c i + b.fee x i ≤ D i) :
    (A.slot (b.cuts x) (d - seam x y F)).AtLeast 2 := by
  have ne : x ≠ y := by rintro rfl; exact hy (b.mem x)
  obtain ⟨l,t,L,M,e,cnt,cx,out,side⟩ := drop
  rw [← e]
  apply woven.toLoom.bounds.lower L M
  intro f hf
  rw [e] at hf
  obtain ⟨s,⟨σ,n,p,rfl⟩,low⟩ := leg.tax (Floor.tax_sub_seam rect ne a) (.beam rect hy _) hf
  refine ⟨insert y (b.axes x),σ,by rw [Finset.card_insert_of_notMem hy]; omega,
    ⟨n,fun r _ => p r⟩,?_⟩
  intro i hi₀
  have h := low i
  dsimp only [Finsupp.add_apply] at h
  simp only [q.w_sub_seam _ ne] at h
  simp only [Floor.bed_w,Bed.due,Floor.bed_rug]
  rcases Finset.mem_insert.mp hi₀ with h' | hi
  · subst i
    simp [ne.symm,fee_zero hy] at h
    linarith [out y hy, le_abs_self (q.w f y - (q.w d y - F.flip.mass))]
  rcases eq_or_ne i x with hx|hx
  · subst i
    simp [ne] at h
    linarith [le_abs_self (q.w f x - (q.w d x - F.mass))]
  · have n : i ≠ y := by rintro rfl; exact hy hi
    simp [n,hx] at h
    linarith [high i hi hx, side i hi hx, le_abs_self (q.w f i - q.w d i)]

end Boom

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
