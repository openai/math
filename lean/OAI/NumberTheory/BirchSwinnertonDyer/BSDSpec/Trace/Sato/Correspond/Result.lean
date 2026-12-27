module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Correspond.Boundary
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Correspond.Exterior

/-!
# Rational graph pairing
-/

noncomputable section

/-! ## Ordered words and their duals -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Trace.Sato.Correspond

open Matrix
open scoped Kronecker

open ExteriorAlgebra Numeric.Cartan

variable {I J : Type} {n : ℕ}

def tail (i : Tuple (n+1) I) : Tuple n I := fun k => i k.succ
def head (i : I) (t : Tuple n I) : Tuple (n+1) I := Fin.cons i t

@[simp] lemma tail_head (i : I) (t : Tuple n I) : tail (head i t) = t := rfl
@[simp] lemma zero_head (i : I) (t : Tuple n I) : head i t 0 = i := rfl

variable {M : Type} [AddCommMonoid M]

lemma split [Fintype I] (f : Tuple (n+1) I → M) :
    ∑ i, f i = ∑ a : I, ∑ t : Tuple n I, f (head a t) :=
  ((Fin.consEquiv (fun _ => I)).sum_comp f).symm.trans (Fintype.sum_prod_type _)

lemma mp_succ (A : Matrix I J ℂ) (i j) :
    mpow (n+1) A i j = A (i 0) (j 0) * mpow n A (tail i) (tail j) :=
  Fin.prod_univ_succ _

/-- Cup in order. -/
def letters [DecidableEq I] : {m : ℕ} → Tuple m I → E I
  | 0, _ => 1
  | _+1, i => e (i 0) * letters (tail i)

/-- Contract in (application) order. -/
def caps : {m : ℕ} → Tuple m I → E I →ₗ[ℂ] E I
  | 0, _ => LinearMap.id
  | _+1, i => caps (tail i) ∘ₗ cap (i 0)

lemma caps_succ (i : Tuple (n+1) I) (a) : caps i a = caps (tail i) (cap (i 0) a) := rfl

lemma caps_deg {m : ℕ} (i : Tuple n I) {a} (h : a ∈ Deg I m) :
    caps i a ∈ Deg I (m - n) := by
  induction n generalizing m a with
  | zero => exact h
  | succ n ih =>
    rw [show m - n.succ = m-1-n by omega]
    exact ih _ (lower _ h)

variable [DecidableEq I]

lemma letters_deg (i : Tuple n I) : letters i ∈ Deg I n := by
  induction n with
  | zero => exact unit
  | succ n ih => simpa [letters, add_comm] using cup (e_deg (i 0)) (ih (tail i))

lemma letters_rat (i : Tuple n I) : Q (letters i) := by
  induction n with
  | zero => exact Q.one
  | succ n ih => exact Q.letter _ (ih _)

lemma caps_rat (i : Tuple n I) {a} (h : Q a) : Q (caps i a) := by
  induction n generalizing a with
  | zero => exact h
  | succ n ih => exact ih _ (h.cap _)

/-- Künneth duality calculation: e_i cups ι_j = δ, iterated. -/
lemma cup_caps (i j : Tuple n I) (a) (ha : ∀ k, e (i k) * a = 0)
    (cross : ∀ k l, k ≠ l → i k ≠ j l) :
    letters i * caps j a = if i = j then a else 0 := by
  induction n generalizing a with
  | zero => simp [letters, caps, Subsingleton.elim i j]
  | succ n ih =>
    have box (k) :
        e (i k) * cap (j 0) a = if i k = j 0 then a else 0 := by
      have q := cap_e (j 0) (i k) a
      simp only [ha, map_zero, eq_comm (a := j 0)] at q
      exact (sub_eq_zero.mp q.symm).symm
    have eq : i = j ↔ tail i = tail j ∧ i 0 = j 0 :=
      ⟨fun h => by rw [h]; exact ⟨rfl,rfl⟩,
        fun h => funext (Fin.cases h.2 fun k => congrFun h.1 k)⟩
    rw [letters, caps_succ, mul_assoc, ih]
    · simp only [eq, ite_and, mul_ite, box, mul_zero]
    · exact fun k => (box k.succ).trans (_root_.ite_eq_right (cross _ _ k.succ_ne_zero))
    · exact fun k l h => cross _ _ (by simpa using h)

variable [Fintype I]

lemma caps_pb (A : Matrix I J ℂ) (j : Tuple n J) (a) :
    caps j (pb A a) = ∑ i, mpow n A i j • pb A (caps i a) := by
  induction n generalizing a with
  | zero => simp [caps, mpow_apply]
  | succ n ih =>
    rw [caps_succ, cap_pb, map_sum, split]
    simp only [map_smul, ih, Finset.smul_sum, smul_smul, caps_succ, mp_succ, zero_head, tail_head]

lemma pb_letters [Fintype J] [DecidableEq J] (A : Matrix I J ℂ) (i : Tuple n I) :
    pb A (letters i) = ∑ j, mpow n A i j • letters j := by
  induction n with
  | zero => simp [letters, mpow_apply]
  | succ n ih =>
    rw [letters, map_mul, pb_e, ih, split, Finset.sum_mul]
    simp only [Finset.mul_sum]
    simp only [smul_mul_assoc]
    simp only [mul_smul_comm, smul_smul, letters,
      mp_succ, zero_head, tail_head]

/-- The tuples taking degree one from each factor. -/
def key (i : Tuple n I) : Tuple n (Times n I) := fun k => (k, i k)

/-- Künneth basis vector on that summand. -/
def b (i : Tuple n I) : E (Times n I) := letters (key i)

omit [DecidableEq I] [Fintype I] in
lemma key_inj : Function.Injective (key (n := n) (I := I)) := fun _ _ h =>
  funext fun k => congrArg Prod.snd (congrFun h k)

omit [DecidableEq I] in
lemma key_sum {W : Type} [AddCommMonoid W] [Module ℂ W] (A : Mat I)
    (i : Tuple n I) (f : Tuple n (Times n I) → W) :
    ∑ j, mpow n (copies n A) (key i) j • f j =
    ∑ j, mpow n A i j • f (key j) := by
  symm
  refine Fintype.sum_of_injective key key_inj _ _ ?_ ?_
  · intro u hu
    obtain ⟨k,hk⟩ : ∃ k, (u k).1 ≠ k := by
      by_contra! h
      exact hu ⟨fun k => (u k).2, funext fun k => Prod.ext (h k).symm rfl⟩
    rw [mpow_apply, Finset.prod_eq_zero (Finset.mem_univ k), zero_smul]
    simp [copies, key, hk.symm]
  · intro u
    simp [mpow_apply, copies, key]

lemma pb_b (A : Mat I) (i : Tuple n I) :
    pb (copies n A) (b i) = ∑ j, mpow n A i j • b j := by
  rw [b, pb_letters, key_sum]; rfl

variable {d : ℕ} {N : Motion I} (V : Point (N.times n) d)

def dual (i : Tuple n I) : E (Times n I) := caps (key i) V.ω

lemma dual_deg (i) : dual V i ∈ Deg (Times n I) (2*d-n) := caps_deg _ V.deg

lemma b_dual (i j) : b i * dual V j = if i = j then V.ω else 0 := by
  rw [dual, b, cup_caps]
  · simp only [key_inj.eq_iff]
  · exact fun _ => V.toVolume.kill _
  · exact fun _ _ ne eq => ne (congrArg Prod.fst eq)

lemma pb_dual (s : Circle) (i) :
    ∑ j, mpow n (N s) j i • pb (copies n (N s)) (dual V j) =
    dual V i := by
  have hR : pb (copies n (N s)) V.ω = V.ω := V.hodge s
  calc
    _ = ∑ j, mpow n (copies n ((N s)ᵀ)) (key i) j •
        pb (copies n (N s)) (caps j V.ω) :=
      (key_sum (N s)ᵀ i (fun j => pb (copies n (N s)) (caps j V.ω))).symm
    _ = caps (key i) (pb (copies n (N s)) V.ω) := by
      rw [show copies n (N s)ᵀ = (copies n (N s))ᵀ by
        change (1 : Mat (Fin n)) ⊗ₖ (N s)ᵀ =
          (1 : Mat (Fin n))ᵀ ⊗ₖ (N s)ᵀ
        rw [transpose_one]]
      exact (caps_pb (copies n (N s)) (key i) V.ω).symm
    _ = _ := by rw [hR]; rfl

include V in
private lemma le (i : Tuple n I) : n ≤ 2*d := by
  rw [← V.dim]
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective (key i) (fun _ _ eq => congrArg Prod.fst eq)

lemma dual_cup (i : Tuple n I) {z : E (Times n I)} (hz : z ∈ Deg (Times n I) n) :
    dual V i * z = (-1 : ℂ)^n • (z * dual V i) := by
  rw [sign (dual_deg V i) hz]
  have parity : ((2*d - n)*n) % 2 = n % 2 := by
    have := le V i
    rw [Nat.mul_mod, show (2*d - n)%2 = n%2 by omega]
    rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h]
  rw [show (-1 : ℂ) ^ ((2*d - n)*n) = (-1 : ℂ)^n by
    rw [neg_one_pow_eq_pow_mod_two, parity, ← neg_one_pow_eq_pow_mod_two]]

/-! ### The Künneth class -/

variable (t : Mat (Tuple n I))

/-- γ_t = Σ b_i^* ⊠ t^∨ b_i. -/
def gamma : E (Twice (Times n I)) :=
  ∑ i, ∑ j, t i j • (pb x (dual V i) * pb y (b j))

lemma gamma_deg : gamma V t ∈ Deg _ (2*d) := by
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  have h := cup (pb_deg x (dual_deg V i)) (pb_deg y (letters_deg (key j)))
  rwa [Nat.sub_add_cancel (le V i)] at h

private theorem coevaluation {ι : Type} [Fintype ι]
    {A : Type} [Ring A] [Algebra ℂ A] (t R : Mat ι)
    (left right a b : ι → A) (comm : t * R = R * t)
    (h : ∀ j, ∑ i, R i j • left i = a j)
    (g : ∀ j, right j = ∑ k, R j k • b k) :
    (∑ i, ∑ j, t i j • (left i * right j)) =
      ∑ i, ∑ j, t i j • (a i * b j) := by
  calc
    _ = ∑ i, ∑ k, (t * R) i k • (left i * b k) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [g, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul,
        mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
    _ = ∑ j, ∑ k, t j k • ((∑ i, R i j • left i) * b k) := by
      rw [comm, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Finset.sum_mul, smul_mul_assoc, Finset.smul_sum,
        mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      simp only [smul_smul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm (R i j)]
    _ = _ := by simp only [h]

lemma gamma_class (ht : ∀ i j, t i j ∈ q)
    (hc : ∀ s, t * mpow n (N s) = mpow n (N s) * t) :
    Class (N.times n).twice d (gamma V t) where
  deg := gamma_deg ..
  rat := Q.sum fun i => Q.sum fun j => Q.smul (ht i j) (Q.mul
    ((caps_rat (key i) V.rat).pull rat_x)
    ((letters_rat (key j)).pull rat_y))
  hodge s := by
    change pb (both (copies n (N s))) _ = _
    simp only [gamma, map_sum, map_smul, map_mul, pb_pb, x_both, y_both]
    simp only [← pb_pb]
    apply coevaluation _ _ _ _ _ _ (hc s)
    · intro i
      rw [← pb_dual V s, map_sum]
      simp only [map_smul]
    · intro i
      rw [pb_b, map_sum]
      simp only [map_smul]

/-- Sign in the pullback of γ_t to the graph. -/
lemma gamma_trace (F : Mat I) :
    V.read (pb (graph (copies n F)) (gamma V t)) =
      (-1)^n * (t * mpow n F).trace := by
  simp only [gamma, map_sum, map_smul, map_mul, pb_pb, x_graph, pb_one, y_graph]
  have pair (i j : Tuple n I) :
      dual V i * pb (copies n F) (b j) =
        (-1 : ℂ)^n • (mpow n F j i • V.ω) := by
    have bj : b j ∈ Deg _ n := letters_deg _
    rw [dual_cup V i (pb_deg _ bj), pb_b]
    simp [Finset.sum_mul, b_dual]
  simp [pair, V.toVolume.read_volume, trace, mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end BSDSpec.Trace.Sato.Correspond

/-! ## Divisor pairing to rational traces -/

namespace BSDSpec.Trace.Sato.Correspond

open Matrix Numeric.Cartan
open scoped Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {N : Motion I} {d : ℕ}

/-! ### Divisor rationality -/

/-- Presenting divisor products. Here we take each divisor as an alternating
form; while not required mathematically, we can keep the order of factors. -/
def product : {m : ℕ} → (Fin m → Mat I) → E I
  | 0, _ => 1
  | _+1, P => theta (P 0) * product (tail P)

/-- Their row of coefficients. -/
def row : {m : ℕ} → (Fin m → Mat I) → Tuple (2*m) I → ℂ
  | 0, _, _ => 1
  | _+1, P, i => ((2 : ℂ)⁻¹ * P 0 (i 0) (tail i 0)) * row (tail P) (tail (tail i))

lemma product_const (P : Mat I) (n : ℕ) :
    product (fun _ : Fin n => P) = theta P ^ n := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product, pow_succ', ← ih]
    rfl

omit [DecidableEq I] in
lemma split₂ {M : Type} [AddCommMonoid M] {n : ℕ} (f : Tuple (2*(n+1)) I → M) :
    ∑ i, f i = ∑ x, ∑ y, ∑ i, f (head x (head y i)) :=
  (split (n := 2*n+1) f).trans (Finset.sum_congr rfl fun _ _ => split _)

lemma product_formula (P : Fin d → Mat I) :
    product P = ∑ i, row P i • letters i := by
  induction d with
  | zero =>
    simp [product, row, letters]
  | succ d ih =>
    rw [product, split₂, theta, smul_mul_assoc, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_mul_assoc, smul_smul, ih, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, smul_smul, mul_assoc (e x)]
    rfl

omit [DecidableEq I] in
lemma row_rat {P : Fin d → Mat I} (h : ∀ i, Divisor N (P i)) (j) :
    row P j ∈ q := by
  induction d with
  | zero => exact q.one_mem
  | succ d ih =>
    exact q.mul_mem (q.mul_mem (q.inv_mem (by norm_num)) ((h _).rat ..))
      (ih (P := tail P) (fun _ => h _) _)

omit [DecidableEq I] in
lemma row_mul {m : ℕ} (P : Fin (m+1) → Mat I) (A : Mat I) (j) :
    (row P ᵥ* mpow (2*(m+1)) A) j =
    ((2 : ℂ)⁻¹ * (Aᵀ * P 0 * A) (j 0) (tail j 0)) *
      (row (tail P) ᵥ* mpow (2*m) A) (tail (tail j)) := by
  simp only [vecMul, dotProduct]
  rw [split₂, Matrix.mul_assoc, mul_apply, Finset.mul_sum (a := (2 : ℂ)⁻¹), Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show (P 0 * A) x (tail j 0) = ∑ y, P 0 x y * A y (tail j 0) from mul_apply ..,
    Finset.mul_sum (a := Aᵀ (j 0) x), Finset.mul_sum (a := (2 : ℂ)⁻¹), Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((2 : ℂ)⁻¹ * P 0 x y * row (tail P) i) *
    mpow (2*m+1+1) A (head x (head y i)) j = _
  rw [mp_succ, mp_succ, zero_head, tail_head, zero_head, tail_head, transpose_apply]
  ac_rfl

omit [DecidableEq I] in
lemma row_hodge {P : Fin d → Mat I} (h : ∀ i, Divisor N (P i)) (s) :
    row P ᵥ* mpow (2*d) (N s) = row P := by
  induction d with
  | zero => ext; simp [vecMul, dotProduct, mpow_apply, row]
  | succ d ih =>
    ext j
    rw [row_mul, ih (P := tail P) (fun _ => h _), (h 0).hodge]
    rfl

variable (V : Point N (2*d))

/-- Pairing with a class γ gives a column. -/
def column (g : E I) (i : Tuple (2*d) I) : ℂ :=
  V.read (g * letters i)

variable {g : E I}

lemma column_top (hg : Class N d g) (i : Tuple (2*d) I) :
    g * letters i ∈ Deg I (2*(2*d)) := by
  rw [two_mul (2*d)]; exact cup hg.deg (letters_deg i)

lemma column_rat (hg : Class N d g) (i) : column V g i ∈ q :=
  V.toVolume.rational (column_top hg i) (Q.mul hg.rat (letters_rat i))

lemma column_mul (g : E I) (A : Mat I) (i) :
    (mpow (2*d) A *ᵥ column V g) i = V.read (g * pb A (letters i)) := by
  simp only [pb_letters, Finset.mul_sum, mul_smul_comm, map_sum, map_smul]
  rfl

lemma column_hodge (hg : Class N d g) (s) :
    mpow (2*d) (N s) *ᵥ column V g = column V g := by
  ext i
  rw [column_mul, ← hg.hodge s]
  conv_rhs => rw [hg.hodge]
  rw [← map_mul, column]
  conv_lhs => rw [← V.toVolume.reconstruct (column_top hg i)]
  rw [map_smul, V.hodge, map_smul, Volume.read_volume, smul_eq_mul, mul_one]

variable {C : Type}

/-- Divisor-product rationality (cohomological, specialized form).
Against any rational N-class; Frobenius enters via D. -/
def Rationality (N : Motion I) (D : C → Mat I) : Prop :=
  ∀ {d} (V : Point N (2*d)) {g}, Class N d g →
  ∀ (P : Fin d → Mat I), (∀ i, Divisor N (P i)) →
    ∃ a : ℚ, ∀ c, V.read (g * pb (D c) (product P)) = a

lemma divisor_rationality {D : C → Mat I} (H : Pairing N D) : Rationality N D := by
  intro d W g hg P hp
  obtain ⟨a, ha⟩ := H _ (column W g) (row P)
    (column_rat W hg) (row_rat hp) (column_hodge W hg) (row_hodge hp)
  refine ⟨a, fun c => ?_⟩
  rw [← ha c, product_formula]
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, dotProduct, column_mul, smul_eq_mul]

/-- Consequently, rationality in pairing with the graph. -/
lemma graph_rationality (P : Mat I) (hp : Divisor N P) (hne : P.det ≠ 0)
    (hd : Fintype.card I = 2*d)
    (G : E (Twice I)) (hg : Class N.twice d G)
    (F : C → Mat I) (H : Rationality N.twice (fun c => first (F c))) :
    ∃ a : ℚ, ∀ c, (hp.point hne hd).read (pb (graph (F c)) G) = a := by
  let v := hp.point hne hd
  obtain ⟨a, ha⟩ := H v.product hg
    (fun _ => diffᵀ * P * diff) (fun _ => hp.delta)
  refine ⟨a, fun c => ?_⟩
  rw [← ha c, product_const, ← pb_theta, ← map_pow]
  exact (v.formula (F c) hg.deg).symm

lemma projector (P : Mat I) (hp : Divisor N P) (hne : P.det ≠ 0)
    (n : ℕ) (F : C → Mat I)
    (H : Rationality (N.times n).twice (fun c => first (copies n (F c))))
    (t : Mat (Tuple n I)) (hq : ∀ i j, t i j ∈ q)
    (hc : ∀ s, t * mpow n (N s) = mpow n (N s) * t) :
    ∃ a : ℚ, ∀ c, (t * mpow n (F c)).trace = a := by
  have hp' := hp.copies n
  have hn' := det_copies hne n
  obtain ⟨d, hd⟩ := hp'.even hn'
  let v := hp'.point hn' hd
  obtain ⟨a, ha⟩ := graph_rationality _ hp' hn' hd
    (gamma v t) (gamma_class v t hq hc)
    (fun c => copies n (F c)) H
  refine ⟨a / (-1)^n, fun c => ?_⟩
  push_cast
  rw [← ha c, gamma_trace v t, mul_div_cancel_left₀ _ (by simp)]

/-- Rational projector traces from the synthetic pairing, via graph and sign. -/
public theorem goal : Goal := by
  intro I C _ _ N P hp hne n F H
  exact projector P hp hne n F (divisor_rationality H)

end BSDSpec.Trace.Sato.Correspond

end OAI.NumberTheory.BirchSwinnertonDyer
