module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Signs

/-!
# Discrete smoothing for submodular seminorms
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Permutations.Discrete
open scoped BigOperators
open Real PermCharge

variable {S : Type} {W : (S → ℝ) → ℝ}

structure Width (W : (S → ℝ) → ℝ) : Prop where
  add (x y) : W (x + y) ≤ W x + W y
  smul (t : ℝ) (x) : W (t • x) = |t| * W x
  const (t : ℝ) : W (fun _ => t) = 0
  submod (x y) : W (x ⊓ y) + W (x ⊔ y) ≤ W x + W y

variable (h : Width W)
include h

theorem Width.zero : W 0 = 0 := h.const _

theorem Width.neg (x) : W (-x) = W x := by simpa using h.smul (-1) x

theorem Width.nonneg (x) : 0 ≤ W x := by
  have := h.add x (-x)
  rw [add_neg_cancel, h.zero, h.neg] at this
  linarith

omit h

def Lip (W G : (S → ℝ) → ℝ) : Prop :=
  ∀ x y, G (x + y) ≤ G x + W y

theorem Lip.rev (h : Width W) {G} (hG : Lip W G) (x y) :
    G x ≤ G (x + y) + W y := by simpa [h.neg] using hG (x + y) (-y)

theorem Lip.shift (h : Width W) {G} (hG : Lip W G) (x) (t : ℝ) :
    G (x + fun _ => t) = G x := by
  apply le_antisymm
  · simpa [h.const] using hG x (fun _ => t)
  · simpa [h.const] using hG.rev h x (fun _ => t)

variable [DecidableEq S]

/-- Twice a coordinate vector. -/
def unit (i : S) : S → ℝ := fun j => if i = j then 2 else 0

/-- Negative mixed difference, on ordered pairs of distinct coordinates. -/
def edge (G : (S → ℝ) → ℝ) (x : S → ℝ) (i j : S) : ℝ :=
  G (x + unit i) + G (x + unit j) - G (x + unit i + unit j) - G x

theorem edge_comm (G : (S → ℝ) → ℝ) (x) (i j) : edge G x i j = edge G x j i := by
  unfold edge
  rw [add_comm (G _), add_right_comm x]

theorem Width.edge_nonneg (h : Width W) (x) {i j} (ne : i ≠ j) : 0 ≤ edge W x i j := by
  have e : (x + unit i) ⊓ (x + unit j) = x := by
    ext k
    by_cases hi : i = k
    · subst k; simp [unit, ne.symm]
    · by_cases hj : j = k <;> simp [unit, hi, hj]
  have f : (x + unit i) ⊔ (x + unit j) = x + unit i + unit j := by
    ext k
    by_cases hi : i = k
    · subst k; simp [unit, ne.symm]
    · by_cases hj : j = k <;> simp [unit, hi, hj]
  have := h.submod (x + unit i) (x + unit j)
  rw [e,f] at this
  unfold edge
  linarith

/-- Regularized for translations in `U`: edges at most double. -/
structure Regular (W : (S → ℝ) → ℝ) (U : Set (S → ℝ)) (G : (S → ℝ) → ℝ) : Prop where
  lip : Lip W G
  nonneg (x) {i j} (ne : i ≠ j) : 0 ≤ edge G x i j
  dbl (x) {i j} (ne : i ≠ j) (u) : u ∈ U → edge G (x + u) i j ≤ 2 * edge G x i j

open Filter Topology
variable {U : Set (S → ℝ)} {G H : (S → ℝ) → ℝ}

theorem Regular.affine (h : Regular W U G) (c : ℝ) :
    Regular W U (fun x => G x + c) := by
  have e (x i j) : edge (fun x => G x + c) x i j = edge G x i j := by unfold edge; ring
  exact {
    lip := fun x y => by dsimp; linarith [h.lip x y]
    nonneg := fun x i j ne => (e x i j).symm ▸ h.nonneg x ne
    dbl := fun x i j ne u hu => by rw [e,e]; exact h.dbl x ne u hu
  }

private theorem edge_mid (G H : (S → ℝ) → ℝ) (v x i j) :
    edge (fun x => (G x + H (x + v)) / 2) x i j =
      (edge G x i j + edge H (x + v) i j) / 2 := by
  simp only [edge]
  rw [add_right_comm (x + unit i) _ v, add_right_comm x (unit i) v,
    add_right_comm x (unit j) v]
  ring

theorem Regular.mid (g : Regular W U G) (h : Regular W U H) (v) :
    Regular W U (fun x => (G x + H (x + v)) / 2) where
  lip x y := by dsimp; rw [add_right_comm x y v]; linarith [g.lip x y, h.lip (x + v) y]
  nonneg x _ _ ne := by rw [edge_mid]; linarith [g.nonneg x ne, h.nonneg (x + v) ne]
  dbl x _ _ ne u hu := by
    rw [edge_mid, edge_mid, add_right_comm x u v]
    linarith [g.dbl x ne u hu, h.dbl (x + v) ne u hu]

theorem regular_limit (g : ℕ → (S → ℝ) → ℝ) (h : ∀ n, Regular W U (g n))
    (t : ∀ x, Tendsto (g · x) atTop (𝓝 (G x))) : Regular W U G := by
  have e (x i j) : Tendsto (fun n => edge (g n) x i j) atTop (𝓝 (edge G x i j)) :=
    (((t _).add (t _)).sub (t _)).sub (t _)
  exact {
    lip := fun x y => le_of_tendsto_of_tendsto' (t _) ((t _).add_const _) fun n => (h n).lip x y
    nonneg := fun x i j ne => ge_of_tendsto' (e x i j) fun n => (h n).nonneg x ne
    dbl := fun x i j ne u hu =>
      le_of_tendsto_of_tendsto' (e _ i j) ((e x i j).const_mul _) fun n => (h n).dbl x ne u hu
  }

theorem Regular.step (h : Width W) (g : Regular W U G) (v) :
    ∃ H, Regular W (insert v U) H ∧ ∀ x, |H x - G x| ≤ W v := by
  let f : ℕ → (S → ℝ) → ℝ := Nat.rec (fun x => G x + -W v)
    (fun _ F x => (G x + F (x + v)) / 2)
  have z (x) : f 0 x = G x + -W v := rfl
  have s (n x) : f (n+1) x = (G x + f n (x + v)) / 2 := rfl
  have hf (n) : Regular W U (f n) := by
    induction n with
    | zero => exact g.affine _
    | succ n ih => exact g.mid ih _

  have mo (x) : Monotone (f · x) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n generalizing x with
    | zero => rw [z,s,z]; linarith [g.lip.rev h x v]
    | succ n ih => rw [s (n+1) x, s n x]; gcongr; exact ih _
  have bd (n x) : f n x ≤ G x + W v := by
    induction n generalizing x with
    | zero => rw [z]; linarith [h.nonneg v]
    | succ n ih => rw [s]; linarith [g.lip x v, ih (x + v)]
  let H x := ⨆ n, f n x
  have t (x) : Tendsto (f · x) atTop (𝓝 (H x)) :=
    tendsto_atTop_ciSup (mo x) ⟨_, Set.forall_mem_range.mpr (bd · x)⟩
  have fp : (fun x => (G x + H (x + v)) / 2) = H := funext fun x =>
    tendsto_nhds_unique (((t _).const_add _).div_const _) ((t x).comp (tendsto_add_atTop_nat 1))
  have r := regular_limit f hf t
  refine ⟨H, ⟨r.lip, r.nonneg, ?_⟩, ?_⟩
  · rintro x i j ne u (rfl|hu)
    · have := edge_mid G H u x i j
      rw [fp] at this
      linarith [g.nonneg x ne]
    · exact r.dbl x ne u hu
  · intro x
    apply le_of_tendsto' (((t x).sub_const (G x)).abs)
    intro n
    rw [abs_le]
    constructor <;> linarith [mo x (Nat.zero_le n), bd n x, z x]

theorem Width.exists_regular (h : Width W) (hU : U.Finite) :
    ∃ G B, Regular W U G ∧ ∀ x, |G x - W x| ≤ B := by
  induction U, hU using Set.Finite.induction_on with
  | empty => exact ⟨W, 0, ⟨h.add, h.edge_nonneg, by simp⟩, by simp⟩
  | @insert v U _ _ ih =>
    obtain ⟨G,B,r,hg⟩ := ih
    obtain ⟨H,r',hh⟩ := r.step h v
    exact ⟨H, W v + B, r', fun x =>
      (abs_sub_le _ (G x) _).trans (add_le_add (hh x) (hg x))⟩

-- Telescope mixed differences using ordered prefixes

def mask (A : Finset S) : S → ℝ := ∑ i ∈ A, unit i

open Finset

private theorem telesc (A : Finset S) :
    ∃ p : S → Finset S, ∀ f : (S → ℝ) → ℝ,
      f (mask A) - f 0 = ∑ i ∈ A, (f (mask (p i) + unit i) - f (mask (p i))) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp [mask]⟩
  | @insert i A hi ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨Function.update p i A, fun f => ?_⟩
    rw [sum_insert hi, Function.update_self,
      show mask (insert i A) = mask A + unit i by rw [mask, sum_insert hi, add_comm]; rfl]
    rw [← sub_add_sub_cancel (f _) (f (mask A)), hp]
    refine congrArg _ (sum_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

private theorem mixed (G : (S → ℝ) → ℝ) (x) (A B : Finset S) :
    ∃ p q : S → Finset S,
      G (x + mask A) + G (x + mask B) - G (x + mask A + mask B) - G x =
      ∑ i ∈ A, ∑ j ∈ B, edge G (x + (mask (p i) + mask (q j))) i j := by
  obtain ⟨p,hp⟩ := telesc A
  obtain ⟨q,hq⟩ := telesc B
  refine ⟨p,q,?_⟩
  have e := hp (fun y => G (x + y) - G (x + y + mask B))
  simp only [add_zero] at e
  refine Eq.trans (Eq.trans ?_ e) (sum_congr rfl fun i _ => ?_)
  · ring
  have e' := hq (fun y =>
    G (x + mask (p i) + y) - G (x + (mask (p i) + unit i) + y))
  simp only [add_zero] at e'
  refine Eq.trans (Eq.trans ?_ e') (sum_congr rfl fun j _ => ?_)
  · ring
  simp only [edge, ← add_assoc]
  rw [add_right_comm (x + mask (p i)) (unit i) (mask (q j))]
  ring

def shifts (S : Type) [DecidableEq S] : Set (S → ℝ) :=
  Set.range (fun p : Finset S × Finset S => mask p.1 + mask p.2) ∪
  Set.range (fun p : Finset S × Finset S => -(mask p.1 + mask p.2))

def dd {X : Type*} [AddCommGroup X] (G : X → ℝ) (x v : X) : ℝ :=
  G (x + v) + G (x - v) - 2 * G x

variable [Fintype S]

theorem finite_shifts : (shifts S).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

def crossing (e : S → S → ℝ) (a : S → ZMod 2) : ℝ :=
  ∑ i, ∑ j, if a i = a j then 0 else e i j

omit [DecidableEq S] in
private theorem crossing_eq {e : S → S → ℝ} (he : ∀ i j, e i j = e j i)
    (a : S → ZMod 2) :
    crossing e a = 2 * ∑ i with a i = 0, ∑ j with a j = 1, e i j := by
  have symm : (∑ i with a i = 0, ∑ j with a j = 1, e i j) =
      ∑ i with a i = 1, ∑ j with a j = 0, e i j := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => he ..
  rw [crossing, two_mul, symm]
  conv_rhs => lhs; rw [← symm]
  rw [sum_filter, sum_filter (p := fun i => a i = 1) (f := fun i => ∑ j with a j = 0, e i j),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases eq_zero_or_one (a i) with hi|hi <;> simp [hi, sum_filter] <;>
    refine sum_congr rfl fun j _ => ?_ <;> rcases eq_zero_or_one (a j) with hj|hj <;> simp [hj]

theorem Regular.cross (h : Width W) (g : Regular W (shifts S) G) (x) (a) :
    crossing (edge G x) a ≤ 4 * dd G x (signVec a) ∧
    dd G x (signVec a) ≤ crossing (edge G x) a := by
  rw [crossing_eq (edge_comm G x)]
  let A := univ.filter (fun i => a i = 0)
  let B := univ.filter (fun i => a i = 1)
  have m₁ : x + mask A = x + signVec a + fun _ => 1 := by
    ext i; rcases eq_zero_or_one (a i) with e|e <;> simp [mask, A, unit, e, signVec]
    ring
  have m₂ : x + mask B = x - signVec a + fun _ => 1 := by
    ext i; rcases eq_zero_or_one (a i) with e|e <;> simp [mask, B, unit, e, signVec]
    ring
  have m₃ : x + mask A + mask B = x + fun _ => 2 := by
    ext i; rcases eq_zero_or_one (a i) with e|e <;> simp [mask, A, B, unit, e]
  obtain ⟨p,q,eq⟩ := mixed G x A B
  rw [m₃,m₂,m₁,g.lip.shift h,g.lip.shift h,g.lip.shift h,sub_sub,← two_mul] at eq

  have ne {i j} (hi : i ∈ A) (hj : j ∈ B) : i ≠ j := fun hij =>
    zero_ne_one ((mem_filter.mp hi).2.symm.trans
      ((congrArg a hij).trans (mem_filter.mp hj).2))
  rw [dd, eq]
  constructor
  · rw [show (4 : ℝ) = 2*2 by norm_num, mul_assoc]
    gcongr
    simp_rw [mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    simpa only [add_neg_cancel_right] using g.dbl (x + (mask (p i) + mask (q j))) (ne hi hj)
      (-(mask (p i) + mask (q j))) (Or.inr ⟨(p i,q j),rfl⟩)
  · simp_rw [mul_sum]
    exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
      g.dbl x (ne hi hj) _ (Or.inl ⟨(p i,q j),rfl⟩)

variable {I : Type} {b : I → S → ZMod 2} {m : ℝ}

/-- Every pair of distinct rows is distinguished at least m times. -/
def Separates (b : I → S → ZMod 2) (s : Finset I) (m : ℝ) : Prop :=
  ∀ i j, i ≠ j → m ≤ (s.filter fun k => b k i ≠ b k j).card

omit [DecidableEq S] [Fintype S] in
theorem Separates.reduce [Fintype I] [DecidableEq I] (h : Separates b univ m)
    (s : Finset I) {m' : ℝ} (le : m' + (univ.filter fun k => k ∉ s).card ≤ m) : Separates b s m' := by
  intro i j ne
  have sub : (univ.filter fun k => b k i ≠ b k j) ⊆
      (s.filter fun k => b k i ≠ b k j) ∪ (univ.filter fun k => k ∉ s) := by
    intro k hk
    by_cases t : k ∈ s <;> simp [t, (mem_filter.mp hk).2]
  have c := (card_le_card sub).trans (card_union_le ..)
  have r := (Nat.cast_le (α := ℝ)).mpr c
  rw [Nat.cast_add] at r
  linarith [h i j ne]

theorem Regular.trace (h : Width W) (g : Regular W (shifts S) G) (x) (a)
    {s : Finset I} (hm : 0 ≤ m) (sep : Separates b s m) :
    m * dd G x (signVec a) ≤ 4 * ∑ k ∈ s, dd G x (signVec (b k)) := by
  apply (mul_le_mul_of_nonneg_left (g.cross h x a).2 hm).trans
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum fun k _ => (g.cross h x (b k)).1)

  unfold crossing
  conv_rhs => rw [sum_comm]
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  conv_rhs => rw [sum_comm]
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases ne : i = j
  · simp [ne]
  simp_rw [← ite_not (p := b _ i = b _ j), ← sum_filter]
  rw [sum_const, nsmul_eq_mul]
  split
  · rw [mul_zero]
    exact mul_nonneg (by positivity) (g.nonneg x ne)
  · exact mul_le_mul_of_nonneg_right (sep i j ne) (g.nonneg x ne)

/-- Sum against a triangular kernel of radius T. Its second difference
in direction v directly reads the large-scale second difference of G. -/
def pot (G : (S → ℝ) → ℝ) (v : S → ℝ) (T : ℕ) (x : S → ℝ) : ℝ :=
  ∑ i ∈ range T, ∑ j ∈ range T, G (x + i • v - j • v)

omit [DecidableEq S] [Fintype S] in
theorem pot_le (g : Lip W G) (v T x) :
    pot G v T x ≤ pot G v T 0 + T^2 * W x := by
  have step (i j : ℕ) := g (0 + i • v - j • v) x
  have k (i j : ℕ) : G (x + i • v - j • v) ≤ G (0 + i • v - j • v) + W x :=
    (show x + i • v - j • v = 0 + i • v - j • v + x by abel) ▸ step i j
  apply (sum_le_sum fun i _ => sum_le_sum fun j _ => k i j).trans
  simp [pot, sum_add_distrib, sq, mul_assoc]

omit [DecidableEq S] [Fintype S] in
theorem dd_pot (v T x u) :
    dd (pot G v T) x u =
      ∑ i ∈ range T, ∑ j ∈ range T, dd G (x + i • v - j • v) u := by
  simp only [dd, pot, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show x + u + i • v - j • v = x + i • v - j • v + u by abel,
    show x - u + i • v - j • v = x + i • v - j • v - u by abel]

omit [DecidableEq S] [Fintype S] in
theorem dd_pot_self (v T x) :
    dd (pot G v T) x v = dd G x ((T : ℝ) • v) := by
  let f (i j : ℕ) := G (x + i • v - j • v)
  have step (i j : ℕ) :
      dd G (x + i • v - j • v) v =
        (f i (j+1) - f (i+1) (j+1)) - (f i j - f (i+1) j) := by
    simp only [dd, f, add_smul, one_smul]
    rw [sub_add_eq_add_sub, ← add_assoc x, sub_sub, add_sub_add_right_eq_sub]
    ring
  simp_rw [dd_pot, step]
  have col (i) := sum_range_sub (fun j => f i j - f (i+1) j) T
  simp_rw [col]
  rw [sum_sub_distrib, sum_range_sub' (fun i => f i T), sum_range_sub' (fun i => f i 0)]
  rw [Nat.cast_smul_eq_nsmul]
  simp [f, dd]
  ring

theorem Regular.trace_pot (h : Width W) (g : Regular W (shifts S) G)
    {B : ℝ} (err : ∀ x, |G x - W x| ≤ B) (a) (T : ℕ) (x)
    {s : Finset I} (hm : 0 ≤ m) (sep : Separates b s m) :
    m * (2 * T * W (signVec a) - 4 * (B + W x)) ≤
      4 * ∑ k ∈ s, dd (pot G (signVec a) T) x (signVec (b k)) := by
  have low : 2 * T * W (signVec a) - 4 * (B + W x) ≤
      dd G x ((T : ℝ) • signVec a) := by
    let u := (T : ℝ) • signVec a
    have k (y) : W y ≤ G (x + y) + B + W x := by
      rw [add_comm x y]
      linarith [g.lip.rev h y x, (abs_le.mp (err y)).1]
    have r : W u = T * W (signVec a) := by rw [h.smul, abs_of_nonneg (by positivity)]
    change _ ≤ dd G x u
    unfold dd
    rw [sub_eq_add_neg x]
    linarith [k u, k (-u), h.neg u, (abs_le.mp (err x)).2]
  rw [← dd_pot_self] at low
  apply (mul_le_mul_of_nonneg_left low hm).trans
  simp_rw [dd_pot]
  conv_rhs => rhs; rw [sum_comm]
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  conv_rhs => rhs; rw [sum_comm]
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun j _ => g.trace h _ a hm sep


end OAI.NumberTheory.BSD.RADCOM.Permutations.Discrete
