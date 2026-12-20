module
public import OAI.NumberTheory.BSD.C02.Fiscal.Cash
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.C02.AlbumCost
open Matrix Mill

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def gain (s : A → ℝ) : Matrix A A ℂ :=
  diagonal fun i => Real.exp (s i)

omit [Fintype A] in
lemma gain_star (s : A → ℝ) : (gain s)ᴴ = gain s := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [gain, -Complex.ofReal_exp]
  · simp [gain, h, Ne.symm h]

lemma gain_neg (s : A → ℝ) : gain s * gain (-s) = 1 := by
  rw [gain, gain, diagonal_mul_diagonal]
  simp [Real.exp_neg]

lemma neg_gain (s : A → ℝ) : gain (-s) * gain s = 1 :=
  mul_eq_one_comm.mp (gain_neg s)

lemma gain_det (s : A → ℝ) : ‖(gain s).det‖ = Real.exp (∑ i, s i) := by
  simp [gain, Real.exp_sum]

/-- Choose unitary eigenbasis for the right Gram, recording nonnegative
log singular lengths for (I;Y). -/
structure Wing (Y : Matrix B A ℂ) where
  basis : Matrix A A ℂ
  unit : basisᴴ * basis = 1
  s : A → ℝ
  nn : ∀ i, 0 ≤ s i
  eig : (1 + Yᴴ * Y) * basis = basis * gain s * gain s

omit [DecidableEq B] in
lemma wing (Y : Matrix B A ℂ) : Nonempty (Wing Y) := by
  have h := isHermitian_conjTranspose_mul_self Y
  let e := h.eigenvalues
  let Q : Matrix A A ℂ := h.eigenvectorUnitary
  have left : star Q * Q = 1 := h.eigenvectorUnitary.property.1
  have he (i) : 0 ≤ e i := eigenvalues_conjTranspose_mul_self_nonneg Y i
  have eq : (Yᴴ * Y) * Q = Q * diagonal (fun i => (e i : ℂ)) := by
    rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply,
        Matrix.mul_assoc, left, Matrix.mul_one]
    rfl
  let s i := Real.log (1 + e i) / 2
  have sq : gain s * gain s = 1 + diagonal (fun i => (e i : ℂ)) := by
    rw [gain, diagonal_mul_diagonal, ← diagonal_one, diagonal_add]
    congr 1
    funext i
    have := he i
    rw [← Complex.ofReal_mul, ← Real.exp_add, show s i + s i = Real.log (1 + e i) by dsimp [s]; ring,
        Real.exp_log (by positivity)]
    push_cast
    rfl
  refine ⟨⟨Q, left, s, fun i => div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (he i))) (by positivity), ?_⟩⟩
  rw [Matrix.add_mul, Matrix.one_mul, eq, Matrix.mul_assoc, sq, Matrix.mul_add, Matrix.mul_one]

namespace Wing
omit [DecidableEq B]

variable {Y : Matrix B A ℂ} (a : Wing Y)

/-- Top half (I-site) of corresponding orthonormal columns on (I;Y). -/
def top := a.basis * gain (-a.s)
def bot := Y * a.top

lemma length : a.top + Yᴴ * a.bot = a.basis * gain a.s := by
  rw [bot, ← Matrix.mul_assoc, ← one_add_mul, top, ← Matrix.mul_assoc,
    a.eig, Matrix.mul_assoc, gain_neg, Matrix.mul_one]

lemma orth : a.topᴴ * a.top + a.botᴴ * a.bot = 1 := by
  rw [show a.botᴴ = a.topᴴ * Yᴴ from conjTranspose_mul ..,
    Matrix.mul_assoc, ← Matrix.mul_add, a.length, top,
    conjTranspose_mul, gain_star, ← Matrix.mul_assoc, Matrix.mul_assoc (gain _) _ a.basis,
    a.unit, Matrix.mul_one, neg_gain]

end Wing

lemma disc {Q : Matrix A A ℂ} (h : Qᴴ * Q = 1) (i j) : ‖Q i j‖ ≤ 1 :=
  entry_norm_bound_of_unitary ⟨h, mul_eq_one_comm.mp h⟩ i j

lemma det_unit {Q : Matrix A A ℂ} (h : Qᴴ * Q = 1) : ‖Q.det‖ = 1 :=
  CStarRing.norm_of_mem_unitary (det_of_mem_unitary ⟨h, mul_eq_one_comm.mp h⟩)

def g (X : Matrix A B ℂ) : Matrix (A ⊕ B) (A ⊕ B) ℂ :=
  fromBlocks 1 X 0 1

lemma g_mul (X : Matrix A B ℂ) : g X * g (-X) = 1 := by
  simp [g, fromBlocks_multiply, fromBlocks_one]

section
variable {X : Matrix A B ℂ} (a : Wing (-Xᴴ)) (b : Wing X)

-- Merge two sets of orthonormal columns, low score then high score.
def U : Matrix (A ⊕ B) (A ⊕ B) ℂ :=
  fromBlocks a.top b.bot a.bot b.top

lemma U_unit : (U a b)ᴴ * U a b = 1 := by
  have ul : a.topᴴ * b.bot + a.botᴴ * b.top = 0 := by
    simp [Wing.bot, Matrix.mul_assoc]
  have lo : b.botᴴ * a.top + b.topᴴ * a.bot = 0 := by
    simp [Wing.bot, Matrix.mul_assoc]
  rw [U, fromBlocks_conjTranspose, fromBlocks_multiply,
      a.orth, ul, lo, add_comm (b.botᴴ * _), b.orth, fromBlocks_one]

def len : A ⊕ B → ℝ := Sum.elim (-a.s) b.s

lemma gain_len : gain (len a b) =
    fromBlocks (gain (-a.s)) 0 0 (gain b.s) := by
  ext (_|_) (_|_) <;> simp [gain, len, diagonal_apply]

-- Right change of basis and inverse. These are explicit to
-- check the entry bounds with minimal estimates.
def V : Matrix (A ⊕ B) (A ⊕ B) ℂ :=
  fromBlocks a.basisᴴ 0 (gain (-b.s) * b.botᴴ) b.basisᴴ

def Vi : Matrix (A ⊕ B) (A ⊕ B) ℂ :=
  fromBlocks a.basis 0 (a.bot * gain (-a.s)) b.basis

lemma V_eq :
    (U a b)ᴴ * g X = gain (len a b) * V a b := by
  have hg : b.botᴴ * X + b.topᴴ = gain b.s * b.basisᴴ := by
    rw [add_comm]
    simpa [gain_star] using congrArg conjTranspose b.length
  have hz : a.topᴴ * X + a.botᴴ = 0 := by simp [Wing.bot]
  rw [U, g, V, gain_len, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hg, hz, ← Matrix.mul_assoc, gain_neg, Matrix.one_mul, Wing.top, conjTranspose_mul, gain_star]

lemma Vi_eq :
    Vi a b = g (-X) * U a b * gain (len a b) := by
  have hg : a.top + -X * a.bot = a.basis * gain a.s := by
    simpa using a.length
  have hz : b.bot + -X * b.top = 0 := by simp [Wing.bot]
  rw [U, g, Vi, gain_len, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero]
  rw [hz, hg, Matrix.mul_assoc, gain_neg, Matrix.mul_one, Matrix.zero_mul,
      Wing.top, Matrix.mul_assoc, neg_gain, Matrix.mul_one]

lemma Vi_V : Vi a b * V a b = 1 := by
  rw [Vi_eq, Matrix.mul_assoc, ← V_eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U a b), mul_eq_one_comm.mp (U_unit a b),
      Matrix.one_mul, mul_eq_one_comm.mp (g_mul X)]

lemma factor : g X = U a b * gain (len a b) * V a b := by
  rw [Matrix.mul_assoc, ← V_eq, ← Matrix.mul_assoc,
      mul_eq_one_comm.mp (U_unit a b), Matrix.one_mul]

lemma total : ∑ i, len a b i = 0 := by
  have hV : ‖(V a b).det‖ = 1 := by
    rw [V, det_fromBlocks_zero₁₂, norm_mul, det_conjTranspose, det_conjTranspose,
        norm_star, norm_star, det_unit a.unit, det_unit b.unit, mul_one]
  have hg : ‖(g X).det‖ = 1 := by simp [g]
  rw [factor a b, det_mul, norm_mul, hV, mul_one, det_mul, norm_mul,
      det_unit (U_unit a b), one_mul, gain_det] at hg
  exact Real.exp_injective (hg.trans Real.exp_zero.symm)

lemma U_disc i j : ‖U a b i j‖ ≤ 1 := disc (U_unit a b) i j

lemma U_star_disc i j : ‖(U a b)ᴴ i j‖ ≤ 1 := by
  rw [conjTranspose_apply, norm_star]
  exact U_disc ..

lemma V_disc i j : ‖V a b i j‖ ≤ 1 := by
  rcases i with i|i <;> rcases j with j|j
  · simpa [V] using disc a.unit j i
  · simp [V]
  · rw [V, fromBlocks_apply₂₁, gain, diagonal_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, conjTranspose_apply, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (b.nn _)))).trans
      (U_disc a b (.inl j) (.inr i))
  · simpa [V] using disc b.unit j i

lemma Vi_disc i j : ‖Vi a b i j‖ ≤ 1 := by
  rcases i with i|i <;> rcases j with j|j
  · exact disc a.unit i j
  · simp [Vi]
  · rw [Vi, fromBlocks_apply₂₁, gain, mul_diagonal, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (U_disc a b (.inr i) (.inl j))).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (a.nn _)))
  · exact disc b.unit i j

lemma gain_eq :
    gain (len a b) = (U a b)ᴴ * g X * Vi a b := by
  rw [V_eq, Matrix.mul_assoc, mul_eq_one_comm.mp (Vi_V a b), Matrix.mul_one]

lemma neg_eq :
    gain (-len a b) = V a b * g (-X) * U a b := by
  have h : Vi a b * gain (-len a b) = g (-X) * U a b := by
    rw [Vi_eq, Matrix.mul_assoc, gain_neg, Matrix.mul_one]
  rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, mul_eq_one_comm.mp (Vi_V a b), Matrix.one_mul]

omit [DecidableEq A] in
lemma small_mul {M N : Matrix A A ℂ} {s t c : ℝ}
    (hm : SmallMat M s) (hn : SmallMat N t) (hc : Fintype.card A ≤ Real.exp c) :
    SmallMat (M * N) (s+t+c) := by
  intro i j
  rw [Matrix.mul_apply, Real.exp_add]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_card_nsmul _ _ (Real.exp (s+t)) (fun k _ => ?_)).trans
  · rw [nsmul_eq_mul, Finset.card_univ, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  · rw [Real.exp_add, norm_mul]
    exact mul_le_mul (hm i k) (hn k j) (norm_nonneg _) (Real.exp_pos _).le

lemma bound_gain {M N R : Matrix A A ℂ} {s : A → ℝ} {d c : ℝ}
    (h : gain s = M * R * N) (hm : ∀ i j, ‖M i j‖ ≤ 1) (hn : ∀ i j, ‖N i j‖ ≤ 1)
    (hr : SmallMat R d) (hc : Fintype.card A ≤ Real.exp c) (i) :
    s i ≤ d + 2*c := by
  have m : SmallMat M 0 := by simpa [SmallMat]
  have n : SmallMat N 0 := by simpa [SmallMat]
  have k := small_mul (small_mul m hr hc) n hc i i
  rw [← h, gain, diagonal_apply_eq, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp] at k
  linarith

omit [Fintype A] [Fintype B] in
lemma g_small {d : ℝ} (hd : 0 ≤ d) (hx : SmallMat X d) : SmallMat (g X) d := by
  rintro (i|i) (j|j)
  · by_cases h : i = j <;> simp [g, h, hd, (Real.exp_pos d).le]
  · exact hx i j
  · simp [g, (Real.exp_pos d).le]
  · by_cases h : i = j <;> simp [g, h, hd, (Real.exp_pos d).le]

lemma bound {d c : ℝ} (hd : 0 ≤ d) (hx : SmallMat X d) (hc : Fintype.card (A ⊕ B) ≤ Real.exp c)
    (i) : |len a b i| ≤ d + 2*c :=
  abs_le'.mpr ⟨bound_gain (gain_eq a b) (U_star_disc a b) (Vi_disc a b) (g_small hd hx) hc i,
    bound_gain (neg_eq a b) (V_disc a b) (U_disc a b)
      (g_small hd (fun i j => by simpa using hx i j)) hc i⟩

end

def patch (C D : Slot) [i : DecidableEq C] [j : DecidableEq D]
    (M : Matrix C D ℂ) (N : Matrix D C ℂ) (h : M * N = 1) (k : N * M = 1) :
    Patch C D where
  mat := M
  inv := N
  right {u} := by cases Subsingleton.elim i u; exact h
  left {v} := by cases Subsingleton.elim j v; exact k

lemma qr {C : Slot} {m : Comb ℂ C} {l : m.col → ℝ} {t : ℝ} [j : DecidableEq m.col]
    (h : ∑ i, l i = 0)
    (P : Patch C m.col) (Q : Patch m.col m.col)
    (u : P.Cheap t) (v : Q.Cheap t)
    (s : Q.Triangular m.score)
    (f : m.mat = P.mat * diagonal (fun i => (Real.exp (l i) : ℂ)) * Q.mat) :
    QR m l t :=
  ⟨h, P, Q, u, v, s, fun {v} => by cases Subsingleton.elim j v; exact f⟩

set_option backward.isDefEq.respectTransparency false in
/-- QR with arbitrary nonnegative cheapness parameter, for the dual
(domain score -1, target score 0). Log lengths sum to zero (via QR);
we also give a sign for the domain group and a two-sided bound. -/
public theorem graph_cert {R : Type} [CommRing R] (C D : Slot)
    (y : Matrix D C R) (f : R →+* ℂ) :
    ∃ l : C ⊕ D → ℝ,
      (∀ t : ℝ, 0 ≤ t → QR ((Comb.graph C D y).dual.map f) l t) ∧
      (∀ i, l (.inl i) ≤ 0) ∧
      ∀ d c : ℝ, 0 ≤ d → (∀ i j, ‖f (y i j)‖ ≤ Real.exp d) →
        Fintype.card (C ⊕ D) ≤ Real.exp c → ∀ i, |l i| ≤ d + 2*c := by
  classical
  let : DecidableEq (C+D : Slot) := inferInstanceAs (DecidableEq (C ⊕ D))
  let x := -(y.map f)ᵀ
  have eq : ((Comb.graph C D y).dual.map f).mat = g x := by
    change ((Comb.graph C D y).invᵀ.map f) = _
    rw [Comb.inv_graph]
    ext (_|_) (_|_) <;> simp [g, x, Matrix.one_apply, eq_comm]
  obtain ⟨a⟩ := wing (-xᴴ)
  obtain ⟨b⟩ := wing x
  refine ⟨len a b, fun t ht => ?_, fun i => neg_nonpos.mpr (a.nn i), ?_⟩
  · let p := patch (C+D) (C+D) _ _ (mul_eq_one_comm.mp (U_unit a b)) (U_unit a b)
    let q := patch (C+D) (C+D) _ _ (mul_eq_one_comm.mp (Vi_V a b)) (Vi_V a b)
    have h := Real.one_le_exp ht
    refine qr (j := inferInstanceAs (DecidableEq (C ⊕ D))) (total a b) p q
      ⟨fun i j => (U_disc a b i j).trans h, fun i j => (U_star_disc a b i j).trans h⟩
      ⟨fun i j => (V_disc a b i j).trans h, fun i j => (Vi_disc a b i j).trans h⟩
      ?_ (eq.trans (factor a b))
    rintro (i|i) (j|j) lt
    · exact (lt_irrefl _ lt).elim
    · exact ⟨rfl,rfl⟩
    · change (-0:ℝ) < -1 at lt
      norm_num at lt
    · exact (lt_irrefl _ lt).elim
  · exact fun _ _ hd hy => bound a b hd (fun i j => by simpa [x] using hy j i)

/-! ## Operations on certificates -/

public lemma cheap_cert {C : Slot} {m : Comb ℂ C} {t : ℝ}
    (ht : 0 ≤ t) (h : Cheap m t) : QR m (fun _ => 0) t := by
  classical
  have one : SmallMat (1 : Matrix m.col m.col ℂ) t := by
    intro i j
    by_cases e : i = j <;> simp [Matrix.one_apply, e, ht, (Real.exp_pos t).le]
  refine qr (by simp) (patch _ _ m.mat m.inv m.right m.left)
    (patch _ _ 1 1 (Matrix.one_mul _) (Matrix.one_mul _))
    h ⟨one,one⟩ ?_ ?_
  · intro i j lt
    have : i ≠ j := by rintro rfl; exact lt_irrefl _ lt
    simp [patch, this]
  · simp [patch, diagonal_one]

open scoped Kronecker

variable {C D E F : Slot}

def tensor (p : Patch C D) (q : Patch E F) : Patch (C * E) (D * F) := by
  classical
  letI : DecidableEq (C*E : Slot) := inferInstanceAs (DecidableEq (C × E))
  letI : DecidableEq (D*F : Slot) := inferInstanceAs (DecidableEq (D × F))
  exact patch _ _ (p.mat ⊗ₖ q.mat) (p.inv ⊗ₖ q.inv)
    (by rw [← mul_kronecker_mul, p.right, q.right, one_kronecker_one])
    (by rw [← mul_kronecker_mul, p.left, q.left, one_kronecker_one])

lemma small_kron {a : Matrix C D ℂ} {b : Matrix E F ℂ} {s t : ℝ}
    (ha : SmallMat a s) (hb : SmallMat b t) : SmallMat (a ⊗ₖ b) (s+t) := by
  intro i j
  rw [kroneckerMap_apply, norm_mul, Real.exp_add]
  exact mul_le_mul (ha ..) (hb ..) (norm_nonneg _) (Real.exp_pos _).le

lemma cheap_tensor {p : Patch C D} {q : Patch E F} {s t : ℝ}
    (hp : p.Cheap s) (hq : q.Cheap t) : (tensor p q).Cheap (s+t) :=
  ⟨small_kron hp.1 hq.1, small_kron hp.2 hq.2⟩

lemma tri_tensor {p : Patch C C} {q : Patch D D} {s : C → ℝ} {t : D → ℝ}
    (hp : p.Triangular s) (hq : q.Triangular t) :
    (tensor p q).Triangular (fun i => s i.1 + t i.2) := by
  intro i j lt
  rcases lt_or_ge (s i.1) (s j.1) with h | h
  · exact ⟨mul_eq_zero_of_left (hp _ _ h).1 _, mul_eq_zero_of_left (hp _ _ h).2 _⟩
  · have k : t i.2 < t j.2 := by linarith
    exact ⟨mul_eq_zero_of_right _ (hq _ _ k).1, mul_eq_zero_of_right _ (hq _ _ k).2⟩

public lemma prod_cert {R : Type} [CommRing R] {f : R →+* ℂ}
    {m : Comb R C} {n : Comb R D} {l k} {s t : ℝ}
    (hm : QR (m.map f) l s) (hn : QR (n.map f) k t) :
    QR ((m.prod n).map f) (fun i => l i.1 + k i.2) (s+t) := by
  classical
  obtain ⟨p,p',hp,hp',tp,ep⟩ := hm.factors
  obtain ⟨q,q',hq,hq',tq,eq⟩ := hn.factors
  refine qr (j := inferInstanceAs (DecidableEq ((m.map f).col × (n.map f).col))) ?_
    _ _ (cheap_tensor hp hq) (cheap_tensor hp' hq') (tri_tensor tp tq) ?_
  · change (∑ i : (m.map f).col × (n.map f).col, (l i.1 + k i.2)) = 0
    simp [Fintype.sum_prod_type, Finset.sum_add_distrib, hn.sum_eq_zero,
      ← Finset.mul_sum, hm.sum_eq_zero]
  · have e : ((m.prod n).map f).mat = (m.map f).mat ⊗ₖ (n.map f).mat := by
      ext i j; exact map_mul f _ _
    rw [e, ep, eq, mul_kronecker_mul, mul_kronecker_mul, diagonal_kronecker_diagonal]
    simp only [Real.exp_add, Complex.ofReal_mul]
    rfl

public lemma dilate_cert {m : Comb ℂ C} {l} {s r : ℝ}
    (h : QR m l s) (hr : 0 < r) : QR (m.dilate r) l s := by
  obtain ⟨p,q,hp,hq,t,e⟩ := h.factors
  refine ⟨h.sum_eq_zero,p,q,hp,hq,?_,@e⟩
  exact fun i j lt => t _ _ ((mul_lt_mul_iff_right₀ hr).mp lt)

end OAI.NumberTheory.BSD.C02.AlbumCost
