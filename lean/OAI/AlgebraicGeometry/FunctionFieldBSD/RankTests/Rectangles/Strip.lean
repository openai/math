module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Rectangles.Market
public import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Long thin rectangles
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Rectangle
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Kronecker

/-- Error tolerance. -/
def toll : ℝ := (2:ℝ)^(-(2000:ℝ))

lemma toll_pos : 0 < toll := by unfold toll; positivity

def pt (x y : ℝ) : Plane := !₂[x, y]

structure Strip (k : Type) [Field k] (B : Type) where
  p : Price k Plane
  hd : p.d = dist
  l : ℝ
  r : ℝ
  a : ℝ
  b : ℝ
  length : r - l = 3
  skinny : (a-b)^2 ≤ 1
  altitude : (a-b)^2 * bits B = 1000

namespace Strip

variable {B : Type} (s : Strip k B)

lemma coords (x y u v : ℝ) :
    s.p.d (pt x u) (pt y v) = √((x-y)^2 + (u-v)^2) := by
  rw [s.hd, EuclideanSpace.dist_eq]
  simp [pt, Fin.sum_univ_two, Real.dist_eq]

lemma straight (u : ℝ) : s.p.d (pt s.r u) (pt s.l u) = 3 := by
  rw [s.coords, s.length]
  rw [sub_self, zero_pow (by decide), add_zero, Real.sqrt_sq (by norm_num)]

abbrev zone {A : Type} (x : ℝ) : Layout Plane (A × B) := pair (pt x s.a) (pt x s.b)

variable {A : Type} [Fintype A] [Fintype B]

def excess (M : Matrix (A × B) (A × B) k) : ℝ :=
  cost s.p (s.zone s.r) (s.zone s.l) M - 3 * (bits A + bits B)

lemma zero : s.excess (0 : Matrix (A × B) _ k) ≤ 0 := by
  rw [excess, cost_zero]
  linarith [bits_nonneg A, bits_nonneg B]

lemma add (M N : Matrix (A × B) (A × B) k) :
    s.excess (M + N) ≤ max (s.excess M) (s.excess N) + 10 := by
  let g := ![pt s.r s.a, pt s.r s.b, pt s.l s.a, pt s.l s.b]
  have w : s.p.width g ≤ 10 := by
    apply (s.p.width_star g (pt s.r s.a)).trans
    rw [Fin.sum_univ_four]
    change s.p.d _ (pt s.r s.a) + s.p.d _ (pt s.r s.b) +
      s.p.d _ (pt s.l s.a) + s.p.d _ (pt s.l s.b) ≤ _
    rw [s.straight, s.coords, s.coords, s.coords, s.length,
      sub_self, sub_self, zero_pow (by decide), zero_add, zero_add, Real.sqrt_zero]
    linarith [show √((s.a-s.b)^2) ≤ 1 from Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [s.skinny]⟩,
      show √(3^2+(s.a-s.b)^2) ≤ 4 from Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [s.skinny]⟩]
  unfold excess
  rw [max_sub_sub_right, sub_add_eq_add_sub]
  refine sub_le_sub ?_ le_rfl
  refine (cost_add _ _ _ _ _ g ?_).trans (add_le_add le_rfl w)
  refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_) <;>
    refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_) <;>
    refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

variable [Nonempty A] [Nonempty B]

/-- Collect along diagonals to a central horizontal wire. -/
lemma route (c : ℝ) {X : Type} [Fintype X] [Nonempty X]
    (U : Matrix (A × B) X k) (V : Matrix X (A × B) k) :
    s.excess (U * V) ≤ bits X - (bits A + bits B) +
      ((s.a-c)^2 * bits A + (s.b-c)^2 * bits B) := by
  classical
  let P := pt (s.r - 1) c
  let Q := pt (s.l + 1) c
  have step : s.p.d P Q = 1 := by
    rw [s.coords, show s.r - 1 - (s.l + 1) = 1 by linarith [s.length]]
    norm_num
  have horiz : cost s.p (pair P P) (pair Q Q) (U * V) ≤ bits X := by
    rw [pair_self, pair_self]
    have u := cost_mul s.p (leg P) (leg Q) (leg P) U (1 : Matrix X X k)
    rw [Matrix.mul_one, cost_one, cost_single, step] at u
    apply (cost_mul _ _ _ (leg Q) ..).trans
    rw [cost_single]
    linarith
  have h := cost_move s.p (s.zone s.r) (pair P P) (s.zone s.l) (pair Q Q) (U * V)
  rw [cost_pair_one, cost_pair_one, s.coords, s.coords, s.coords, s.coords] at h
  rw [sub_sub_cancel, add_sub_cancel_left, sub_sq_comm c s.a, sub_sq_comm c s.b] at h
  have bound (x : ℝ) : √(1^2 + x^2) ≤ 1 + x^2/2 := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [sq_nonneg (x^2)]⟩
  unfold excess
  have h1 := mul_le_mul_of_nonneg_right (bound (s.a-c)) (bits_nonneg A)
  have h2 := mul_le_mul_of_nonneg_right (bound (s.b-c)) (bits_nonneg B)
  linear_combination h + horiz + 2 * h1 + 2 * h2

lemma small (M : Matrix (A × B) (A × B) k) (hA : bits A ≤ bits B / 1000) :
    s.excess M ≤ 1 := by
  classical
  have h := s.route s.b M 1
  rw [Matrix.mul_one, bits_prod] at h
  linarith [s.altitude, mul_le_mul_of_nonneg_left hA (sq_nonneg (s.a-s.b))]

lemma low (M : Matrix (A × B) (A × B) k) (hM : M.rank ≤ toll * Fintype.card (A × B)) :
    s.excess M ≤ 0 := by
  obtain ⟨U,V,e⟩ := MatrixApprox.factor_rank M
  rcases isEmpty_or_nonempty (Fin M.rank) with h | h
  · have z : U * V = 0 := by ext; simp [Matrix.mul_apply]
    rw [← e, z]
    exact s.zero
  have size : bits (Fin M.rank) ≤ -2000 + bits (A × B) := by
    rw [bits_le_iff, Real.rpow_add (by norm_num), rpow_bits, Fintype.card_fin]
    exact hM
  rw [bits_prod] at size
  have r := s.route s.a U V
  rw [e] at r
  linarith [s.altitude]

lemma repair (M N : Matrix (A × B) (A × B) k)
    {b : ℝ} (hb : 0 ≤ b) (h : s.excess N ≤ b)
    (hMN : (M-N).rank ≤ toll * Fintype.card (A × B)) :
    s.excess M ≤ b + 10 := by
  nth_rw 1 [← sub_add_cancel M N]
  exact (s.add ..).trans (add_le_add (max_le ((s.low _ hMN).trans hb) h) le_rfl)

end Strip

variable {A A' B : Type}

def amplify (X : Type) [DecidableEq X] (M : Matrix (A × B) (A × B) k) :
    Matrix ((X × A) × B) ((X × A) × B) k :=
  (1 ⊗ₖ M).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)

abbrev alice (B : Type) [DecidableEq B] (M : Matrix A A' k) : Matrix (A × B) (A' × B) k :=
  M ⊗ₖ 1

namespace Strip

variable [Fintype A] [Fintype A'] [Fintype B] (s : Strip k B)

lemma amplify_iff [Nonempty A] (X : Type) [Fintype X] [Nonempty X] [DecidableEq X]
    (M : Matrix (A × B) (A × B) k) {b : ℝ} (hb : 0 ≤ b) :
    s.excess (amplify X M) ≤ b ↔ s.excess M ≤ b := by
  by_cases z : M = 0
  · subst M
    have z : amplify X (0 : Matrix (A × B) _ k) = 0 := by simp [amplify]
    rw [z]
    exact iff_of_true (s.zero.trans hb) (s.zero.trans hb)
  have assoc (u : ℝ) : (s.zone u).Local ((leg (pt u s.a)).prod (s.zone u)) (Equiv.prodAssoc X A B) :=
    fun _ _ _ h => ⟨fun e => (Prod.mk.inj (h.1 e)).1, fun e => (Prod.mk.inj (h.1 e)).2, h.2⟩
  unfold excess
  rw [cost_reindex _ _ _ _ _ (amplify X M) (1 ⊗ₖ M) _ _ (assoc _) (assoc _) (fun _ _ => rfl),
    cost_kron, cost_one, s.straight, bits_prod]
  · ring_nf
  · exact one_ne_zero
  · exact z

variable [DecidableEq B]

lemma alice_free (x : ℝ) (T : Matrix A A' k) :
    cost s.p (s.zone x) (s.zone x) (alice B T) ≤ 0 := by
  exact (cost_kron_le ..).trans (by simp)

lemma pre (M : Matrix (A × B) (A × B) k) (R : Matrix A A k) :
    s.excess (M * alice B R) ≤ s.excess M := by
  unfold excess
  linarith [cost_mul s.p (s.zone s.r) (s.zone s.l) (s.zone s.l) M (alice B R),
    s.alice_free s.l R]

lemma squeeze (F : Matrix A A' k) (M : Matrix (A' × B) (A' × B) k) (R : Matrix A' A k) :
    s.excess (alice B F * M * alice B R) ≤ s.excess M + 3 * (bits A' - bits A) := by
  unfold excess
  linarith [
    cost_mul s.p (s.zone s.r) (s.zone s.l) (s.zone s.r) (alice B F) M,
    cost_mul s.p (s.zone s.r) (s.zone s.l) (s.zone s.l) (alice B F * M) (alice B R),
    s.alice_free s.r F, s.alice_free s.l R]

end Strip
end Rectangle
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
