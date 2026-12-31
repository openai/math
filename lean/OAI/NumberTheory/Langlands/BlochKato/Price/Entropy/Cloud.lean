module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Change

/-!
# Rectangular independence by direct concentration

We need no supporting probabilities. The normalized derivative itself
is a monotone sublinear "expectation" with D(1)=1. Though nonlinear,
it adds on a score from each factor. Combined with submodularity this
gives D(X ∧ Y)+D(X ∨ Y)=D(X)+D(Y) on such scores.

Double the first factor repeatedly, averaging its score X. When X∈[0,1]
and Y is an indicator, min and max commute with this averaging; by
sublinearity the two terms on the left can only decrease, so are preserved
too. Meanwhile the upper tail of X above D(X)+ε decays by exponential
concentration; thus

```
D(X ∧ Y) ≤ D(D(X) ∧ Y) = D(X) D(Y)
D(X ∨ Y) ≤ D(D(X) ∨ Y) = D(X)+(1−D(X)) D(Y).
```

By the sum identity these are equalities.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open Set Filter Topology

structure Cloud (I : Type) where
  H : (I → ℝ) → ℝ
  shape : Shape H
  one : H 1 = 1

namespace Cloud
variable {I J : Type} (A : Cloud I)

def D := change A.H 1
def M (x : I → ℝ) := A.H (fun i => Real.exp (x i))

lemma dM (x : I → ℝ) : RightD (fun t => A.M (t • x)) (A.D x) := by
  simpa [M, D] using A.shape.exp_path 1 x

lemma M_zero : A.M 0 = 1 := by simp [M]; exact A.one

lemma const (c : ℝ) : A.D (fun _ => c) = c := by
  simpa [D, A.one, show c • (1 : I → ℝ) = (fun _ => c) by ext; simp] using A.shape.change_radial 1 c

lemma zero : A.D 0 = 0 := A.const 0

lemma scale {c : ℝ} (hc : 0 ≤ c) x : A.D (c • x) = c * A.D x :=
  A.shape.change_scale 1 hc x

lemma add x y : A.D (x + y) ≤ A.D x + A.D y := A.shape.change_add ..

lemma mono : Monotone A.D := A.shape.change_mono ..

lemma clamp {x} (hx : x ∈ Icc 0 1) : A.D x ∈ Icc 0 1 :=
  ⟨(A.const 0).symm.trans_le (A.mono hx.1),
   (A.mono hx.2).trans_eq (A.const 1)⟩

/-- Exponential concentration starts for positive, sufficiently small t. -/
lemma start {x} {a : ℝ} (hx : A.D x < a) :
    ∃ t : ℝ, 0 < t ∧ A.M (t • (x + (fun _ => -a))) ≤ 1 := by
  let y := x + (fun _ => -a)
  have neg : A.D y < 0 := by
    calc A.D y
      _ ≤ _ := A.add ..
      _ < 0 := by rw [A.const]; linarith
  obtain ⟨t, (ht : 0 < t), d⟩ := ((eventually_mem_nhdsWithin).and
    ((rightD_iff.mp (A.dM y)).eventually (gt_mem_nhds neg))).exists
  simp only [zero_smul, A.M_zero] at d
  exact ⟨t, ht, (sub_neg.mp (neg_of_mul_neg_right d (by positivity))).le⟩

private lemma clip_bound {x} {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t)
    (hm : A.M (t • (x + (fun _ => -(A.D x + ε)))) ≤ 1)
    {u v} (le : ∀ i, u i ≤ v i + max 0 (x i - A.D x)) :
    A.D u ≤ A.D v + (ε + t⁻¹) := by
  let a := A.D x + ε
  let tail i := Real.exp (t * (x i + -a))
  have h : A.D tail ≤ 1 := (A.shape.change_le ..).trans hm
  calc
    _ ≤ A.D (v + ((fun _ => ε) + t⁻¹ • tail)) := by
      refine A.mono fun i => (le i).trans ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have p : 0 < tail i := Real.exp_pos _
      have q : x i + -a ≤ t⁻¹ * tail i :=
        (le_inv_mul_iff₀ ht).mpr (by
          unfold tail
          linarith [Real.add_one_le_exp (t * (x i + -a))])
      exact add_le_add le_rfl (max_le (by positivity) (by dsimp [a] at q; linarith))
    _ ≤ _ := A.add ..
    _ ≤ _ := add_le_add le_rfl ((A.add ..).trans (by
      rw [A.const, A.scale (by positivity)]
      exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) h)))

private lemma clip {x y} (hx : x ∈ Icc 0 1) (hy : ∀ i, y i = 0 ∨ y i = 1)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t)
    (hm : A.M (t • (x + (fun _ => -(A.D x + ε)))) ≤ 1) :
    A.D (x ⊓ y) ≤ A.D x * A.D y + (ε + t⁻¹) ∧
    A.D (x ⊔ y) ≤ A.D x + (1 - A.D x) * A.D y + (ε + t⁻¹) := by
  obtain ⟨lo, hi⟩ := A.clamp hx
  constructor
  · rw [← A.scale lo]
    refine A.clip_bound hε ht hm fun i => ?_
    change min (x i) (y i) ≤ A.D x * y i + _
    rcases hy i with h|h
    · rw [h, mul_zero, zero_add]
      exact (min_le_right ..).trans (le_max_left ..)
    · rw [h, mul_one]
      exact (min_le_left ..).trans (by linarith [le_max_right 0 (x i - A.D x)])
  · let v := (fun _ => A.D x) + (1 - A.D x) • y
    have b : A.D v ≤ _ := A.add ..
    rw [A.const, A.scale (sub_nonneg.mpr hi)] at b
    refine (A.clip_bound hε ht hm ?_).trans (add_le_add b le_rfl)
    intro i
    change max (x i) (y i) ≤ A.D x + (1 - A.D x) * y i + _
    rcases hy i with h|h <;> rw [h] <;> apply max_le <;>
      linarith [le_max_right 0 (x i - A.D x), le_max_left 0 (x i - A.D x)]

/-- Factorization at product log-weights. -/
def Pair (B : Cloud J) (C : Cloud (I × J)) : Prop :=
  ∀ x y, C.M (x ∘ Prod.fst + y ∘ Prod.snd) = A.M x * B.M y

/-- Marginalization at log-weights. -/
def Project (B : Cloud J) (f : I → J) : Prop :=
  ∀ x, A.M (x ∘ f) = B.M x

lemma Project.d {A : Cloud I} {B : Cloud J} {f : I → J}
    (p : Project A B f) (x) : A.D (x ∘ f) = B.D x :=
  rightD_eq (A.dM _) (B.dM _) (fun t => p (t • x))

variable {A} {B : Cloud J} {C : Cloud (I × J)}

lemma Pair.fst (p : Pair A B C) : Project C A Prod.fst := by
  intro x
  simpa [M_zero] using p x 0

lemma Pair.snd (p : Pair A B C) : Project C B Prod.snd := by
  intro y
  simpa [M_zero] using p 0 y

lemma Pair.d (p : Pair A B C) (x y) :
    C.D (x ∘ Prod.fst + y ∘ Prod.snd) = A.D x + B.D y := by
  have h := rightD_eq (C.dM (x ∘ Prod.fst + y ∘ Prod.snd))
    ((A.dM x).mul (B.dM y)) (fun t => by rw [smul_add]; exact p (t • x) (t • y))
  simpa [M_zero] using h

lemma Pair.modular (p : Pair A B C) (x y) :
    C.D ((x ∘ Prod.fst) ⊓ (y ∘ Prod.snd)) +
    C.D ((x ∘ Prod.fst) ⊔ (y ∘ Prod.snd)) = A.D x + B.D y := by
  apply le_antisymm
  · rw [← p.fst.d, ← p.snd.d]
    exact C.shape.change_sub ..
  · refine (?_ : _ = _).trans_le (C.add ..)
    rw [← p.d]
    exact congrArg C.D (funext fun i => (inf_add_sup (x i.1) (y i.2)).symm)

/-- Iterate doubling with B retained. -/
inductive CanRepeat (B : Cloud J) :
    ℕ → {K : Type} → Cloud K → Cloud (K × J) → Prop
  | start {K} {A : Cloud K} {C} (p : Pair A B C) : CanRepeat B 0 A C
  | step {n} {K} {A : Cloud K} {C} (p : Pair A B C)
      (S : Cloud (K × K)) (T : Cloud ((K × K) × J))
      (sq : Pair A A S)
      (left : Project T C (fun z => (z.1.1, z.2)))
      (right : Project T C (fun z => (z.1.2, z.2)))
      (more : CanRepeat B n S T) : CanRepeat B (n + 1) A C

lemma CanRepeat.pair {n} (h : CanRepeat B n A C) : Pair A B C := by
  cases h <;> assumption

private def half (x y : I → ℝ) := (1 / 2 : ℝ) • (x + y)
private def avg (x : I → ℝ) := half (x ∘ Prod.fst) (x ∘ Prod.snd)

private lemma avg_clamp {x : I → ℝ} (hx : x ∈ Icc 0 1) :
    avg x ∈ Icc 0 1 := by
  constructor
  · intro z; exact mul_nonneg (by norm_num) (add_nonneg (hx.1 _) (hx.1 _))
  · intro z
    change 1 / 2 * (x z.1 + x z.2) ≤ 1
    linarith [show x z.1 ≤ 1 from hx.2 z.1, show x z.2 ≤ 1 from hx.2 z.2]

variable {S : Cloud (I × I)} {T : Cloud ((I × I) × J)}

private lemma Pair.avg_d (sq : Pair A A S) (x) :
    S.D (avg x) = A.D x := by
  rw [avg, half, S.scale (by norm_num), sq.d]
  ring

private lemma Project.half_le {A : Cloud I} {f g : I → J}
    (p : Project A B f) (q : Project A B g) (v) :
    A.D (half (v ∘ f) (v ∘ g)) ≤ B.D v := by
  rw [half, A.scale (by norm_num)]
  have h := A.add (v ∘ f) (v ∘ g)
  rw [p.d, q.d] at h
  linarith

private lemma half_lattice {a b r : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hr : r = 0 ∨ r = 1) :
    min (1 / 2 * (a + b)) r = 1 / 2 * (min a r + min b r) ∧
    max (1 / 2 * (a + b)) r = 1 / 2 * (max a r + max b r) := by
  rcases hr with rfl|rfl
  · have h : 0 ≤ 1 / 2 * (a + b) := by linarith [ha.1, hb.1]
    rw [min_eq_right h, max_eq_left h]
    simp [ha.1, hb.1]
  · have h : 1 / 2 * (a + b) ≤ 1 := by linarith [ha.2, hb.2]
    rw [min_eq_left h, max_eq_right h]
    norm_num [ha.2, hb.2]

private lemma Pair.avg_inf (p : Pair A B C) (q : Pair S B T) (sq : Pair A A S)
    (left : Project T C (fun z => (z.1.1, z.2)))
    (right : Project T C (fun z => (z.1.2, z.2)))
    {x : I → ℝ} {y : J → ℝ} (hx : x ∈ Icc 0 1) (hy : ∀ j, y j = 0 ∨ y j = 1) :
    T.D ((avg x ∘ Prod.fst) ⊓ (y ∘ Prod.snd)) =
      C.D ((x ∘ Prod.fst) ⊓ (y ∘ Prod.snd)) := by
  have both i k j := half_lattice ⟨hx.1 i, hx.2 i⟩ ⟨hx.1 k, hx.2 k⟩ (hy j)
  apply le_antisymm
  · exact (congrArg T.D (funext fun z => (both z.1.1 z.1.2 z.2).1)).trans_le
      (left.half_le right ((x ∘ Prod.fst) ⊓ (y ∘ Prod.snd)))
  have le : T.D ((avg x ∘ Prod.fst) ⊔ (y ∘ Prod.snd)) ≤
      C.D ((x ∘ Prod.fst) ⊔ (y ∘ Prod.snd)) :=
    (congrArg T.D (funext fun z => (both z.1.1 z.1.2 z.2).2)).trans_le
      (left.half_le right ((x ∘ Prod.fst) ⊔ (y ∘ Prod.snd)))
  linarith [p.modular x y, q.modular (avg x) y, sq.avg_d x]

private lemma CanRepeat.bound {n} (p : CanRepeat B n A C)
    {x : I → ℝ} {y : J → ℝ} (hx : x ∈ Icc 0 1) (hy : ∀ j, y j = 0 ∨ y j = 1)
    {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t)
    (hm : A.M (t • (x + (fun _ => -(A.D x + ε)))) ≤ 1) :
    |C.D ((x ∘ Prod.fst) ⊓ (y ∘ Prod.snd)) - A.D x * B.D y| ≤ ε + (t * 2 ^ n)⁻¹ := by
  induction p generalizing t with
  | @start I A C p =>
    obtain ⟨l, r⟩ := clip C
      (show (x ∘ Prod.fst) ∈ Icc 0 1 from ⟨fun i => hx.1 _, fun i => hx.2 _⟩)
      (y := y ∘ Prod.snd) (fun i => hy _) hε ht (by
        rw [p.fst.d]
        exact (p.fst _).trans_le hm)
    rw [p.fst.d, p.snd.d] at l r
    rw [pow_zero, mul_one]
    exact abs_le.mpr ⟨by linarith [p.modular x y], by linarith⟩
  | @step n I A C p S T sq l r more ih =>
    rw [← p.avg_inf more.pair sq l r hx hy, ← sq.avg_d x, pow_succ', ← mul_assoc]
    refine ih (avg_clamp hx) (by positivity) ?_
    rw [sq.avg_d]
    let v := t • (x + (fun _ => -(A.D x + ε)))
    calc
      _ = S.M (v ∘ Prod.fst + v ∘ Prod.snd) := by
        congr 1; ext
        simp [v, avg, half]
        ring
      _ = A.M v * A.M v := sq _ _
      _ ≤ 1 := (mul_le_of_le_one_left (A.shape.nn _) hm).trans hm

theorem independence (rep : ∀ n, CanRepeat B n A C)
    {x : I → ℝ} {y : J → ℝ} (hx : x ∈ Icc 0 1) (hy : ∀ j, y j = 0 ∨ y j = 1) :
    C.D ((x ∘ Prod.fst) ⊓ (y ∘ Prod.snd)) = A.D x * B.D y ∧
    C.D ((x ∘ Prod.fst) ⊔ (y ∘ Prod.snd)) =
      A.D x + B.D y - A.D x * B.D y := by
  suffices C.D ((x ∘ Prod.fst) ⊓ (y ∘ Prod.snd)) = A.D x * B.D y from
    ⟨this, by linarith [(rep 0).pair.modular x y]⟩
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  obtain ⟨t, ht, hm⟩ := A.start (x := x) (lt_add_of_pos_right _ hε)
  have g : Tendsto (fun n : ℕ => (t * 2 ^ n)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop ht).inv_tendsto_atTop
  exact (ge_of_tendsto' (g.const_add ε) (fun n => (rep n).bound hx hy hε.le ht hm)).trans_eq
    (add_zero ε)

end Cloud

def Shape.cloud {I : Type} {H : (I → ℝ) → ℝ} (h : Shape H)
    {z} (hz : 0 ≤ z) (pos : 0 < H z) : Cloud I where
  H v := H (z * v) / H z
  shape := h.normalize hz
  one := by rw [mul_one, div_self pos.ne']

lemma Shape.cloud_d {I : Type} {H : (I → ℝ) → ℝ} (h : Shape H)
    {z} (hz : 0 ≤ z) (pos : 0 < H z) (v) :
    (h.cloud hz pos).D v = change H z (z * v) / H z :=
  h.change_normalize hz v

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
