module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Expander.Gap

/-!
## Seed graphs

We iterate the strict gap using bilinear maps B : A × A → G of
elementary abelian groups. A random homomorphism from b-by-b matrices
to G sends matrix units to B(u_i, v_j) for independent random u,v.
Every board has the same image distribution, since the distribution
is invariant under row/column addition.

Apply the gap to the pullback of the given geometry via such homomorphisms
(with random translation). Thus: with B' : A^b × A^b → G the sum of b
copies of B, the mean cost of B' is at most qb times the mean cost of B.
Moreover the maximum cost is at most 4 times the mean, by subadditivity
and bilinearity. So a sum of any b^n values costs at most
4 (qb)^n times the mean.

Apply to outer product into m-by-m matrices, m = b^n. Thus the graph
of translations by outer products has degree 2^(2m) and Poincaré
constant sublinear in m.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Expander
open Finset

variable {G A I : Type}
  [AddCommGroup G] [Finite G] [BinaryAdd G]
  [AddCommGroup A] [Finite A] [BinaryAdd A]
  [DecidableEq I] [Fintype I]
  {q : ℝ}
  {d : G → G → ℝ}

private def pulled (d : G → G → ℝ) (f : Mat I →+ G) (x : G) (a b : Mat I) : ℝ :=
  d (x + f a) (x + f b)

omit [DecidableEq I] [BinaryAdd G] in
private theorem av_cost_pulled (d : G → G → ℝ) (f : Mat I →+ G) (m : Mat I) :
    (av fun x => cost (pulled d f x) m) = cost d (f m) := by
  unfold cost pulled
  simp only [map_add, ← add_assoc]
  rw [av_comm]
  simp only [av_add_right _ (fun x => d x (x + f m) ^ 2), av_const]

omit [BinaryAdd G] in
private theorem pull (h : Gap I q) (hd : Allowed d) (f : Mat I →+ G) :
    (av fun T : Boards I => cost d (∑ i, f (T.val i i))) ≤
    q * av fun T : Boards I => ∑ i, cost d (f (T.val i i)) := by
  have e (x : G) : Allowed (pulled d f x) := hd.pull _
  have g := av_mono fun x => h _ (e x)
  rw [av_mul, av_comm, av_comm (X := G)] at g
  simpa only [av_sum, av_cost_pulled, map_sum] using g

private def evalBoard (F : I → I → G) : Mat I →+ G where
  toFun m := ∑ i, ∑ j, if m i j = 0 then 0 else F i j
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases bin_cases (x i j) with hx|hx <;> rcases bin_cases (y i j) with hy|hy <;>
      simp [hx, hy, double]

omit [Finite G] in
private theorem eval_cell (F : I → I → G) (i j : I) :
    evalBoard F (cell i j) = F i j := by
  have h (a b) :
      (if cell i j a b = 0 then 0 else F a b) =
      if j = b then if i = a then F a b else 0 else 0 := by
    by_cases ha : i = a <;> by_cases hb : j = b <;> simp [cell, ha, hb]
  simp [evalBoard, h]

structure Bi (B : A → A → G) : Prop where
  left (u u' v) : B (u + u') v = B u v + B u' v
  right (u v v') : B u (v + v') = B u v + B u v'

private def grid (B : A → A → G) (u v : I → A) (i j : I) : G :=
  B (u i) (v j)

private def shift (a b : I) (u : I → A) (i : I) : A :=
  if i = a then u i + u b else u i

private def shiftPerm {a b : I} (n : a ≠ b) : Equiv.Perm (I → A) :=
  Function.Involutive.toPerm (shift a b) <| by
    intro u
    funext i
    by_cases h : i = a <;> simp [shift, h, n.symm, double_right]

variable {B : A → A → G}

omit [Finite A] [Finite G] in
private theorem eval_grid (hb : Bi B) {T : I → I → Mat I} (ht : Board T) :
    ∃ σ τ : Equiv.Perm (I → A), ∀ u v i j,
      evalBoard (grid B u v) (T i j) = B (σ u i) (τ v j) := by
  induction ht with
  | base => exact ⟨.refl _, .refl _, fun _ _ => eval_cell _⟩
  | @rows T a b _ n ih =>
    obtain ⟨σ, τ, h⟩ := ih
    refine ⟨σ.trans (shiftPerm n), τ, fun u v i j => ?_⟩
    change _ = B (shift a b (σ u) i) _
    unfold row shift
    split
    · rw [map_add, h, h, hb.left]
    · rw [h]
  | @cols T a b _ n ih =>
    obtain ⟨σ, τ, h⟩ := ih
    refine ⟨σ, τ.trans (shiftPerm n), fun u v i j => ?_⟩
    change _ = B _ (shift a b (τ v) j)
    unfold col shift
    split
    · rw [map_add, h, h, hb.right]
    · rw [h]

omit [Finite G] in
private theorem transfer (hb : Bi B) (f : (I → G) → ℝ) :
    (av fun u => av fun v => av fun T : Boards I =>
      f fun i => evalBoard (grid B u v) (T.val i i)) =
      (av fun u : I → A => av fun v : I → A => f fun i => B (u i) (v i)) := by
  simp_rw [av_comm (X := I → A) (Y := Boards I)]
  refine Eq.trans (av_congr fun T => ?_) (av_const _)
  obtain ⟨σ, τ, h⟩ := eval_grid hb T.property
  exact av_equiv σ fun _ => av_equiv τ fun _ => congrArg f (funext fun i => h ..)

def mean (d : G → G → ℝ) (B : A → A → G) : ℝ :=
  av fun u => av fun v => cost d (B u v)

def block (I : Type) [Fintype I] (B : A → A → G) (u v : I → A) : G :=
  ∑ i, B (u i) (v i)

omit [DecidableEq I] [Finite A] [Finite G] [BinaryAdd A] [BinaryAdd G] in
theorem Bi.block_bi (hb : Bi B) : Bi (block I B) := by
  constructor <;> intros <;> simp only [block, Pi.add_apply, hb.left, hb.right, sum_add_distrib]

theorem step (h : Gap I q) (hd : Allowed d) (hb : Bi B) :
    mean d (block I B) ≤ (q * Fintype.card I) * mean d B := by
  have e := av_mono fun u => av_mono fun v => pull h hd (evalBoard (grid B u v))
  simp only [av_mul] at e
  rw [transfer hb (fun x => cost d (∑ i, x i)),
      transfer hb (fun x => ∑ i, cost d (x i))] at e
  have marg (i : I) :
      (av fun u : I → A => av fun v : I → A => cost d (B (u i) (v i))) = mean d B := by
    refine Eq.trans (av_congr fun u => av_eval i (fun y => cost d (B (u i) y))) ?_
    exact av_eval i (fun x => av fun y => cost d (B x y))
  simp only [av_sum, marg, sum_const, card_univ, nsmul_eq_mul] at e
  rw [mul_assoc]
  exact e

private theorem twice (hd : Allowed d) (f : A → G) (hf : ∀ x y, f (x+y) = f x + f y) (x : A) :
    cost d (f x) ≤ (av fun y => cost d (f y)) + av fun y => cost d (f y) := by
  have h (y) := cost_add hd (f (x+y)) (f y)
  simp_rw [← hf, double_right] at h
  have e := le_av h
  rwa [av_add, av_add_left x (fun z => cost d (f z))] at e

theorem max_cost (hd : Allowed d) (hb : Bi B) (u v : A) :
    cost d (B u v) ≤ 4 * mean d B := by
  have h := twice hd (B · v) (fun x y => hb.left ..) u
  have g := av_mono fun x => twice hd (B x) (hb.right x) v
  rw [av_add] at g
  unfold mean
  linarith only [h,g]

theorem iter (h : Gap I q) (hq : 0 ≤ q) (hd : Allowed d)
    (n : ℕ) {J : Type} [Fintype J] (card : Fintype.card J = Fintype.card I ^ n)
    (hb : Bi B) (u v : J → A) :
    cost d (∑ j, B (u j) (v j)) ≤
      4 * (q * Fintype.card I) ^ n * mean d B := by
  induction n generalizing J A with
  | zero =>
    rw [pow_zero] at card
    obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp card
    let : Unique J := ⟨⟨x⟩,hx⟩
    rw [Fintype.sum_unique, pow_zero, mul_one]
    exact max_cost hd hb _ _
  | succ n ih =>
    let e : Fin (Fintype.card I ^ n) × I ≃ J :=
      Fintype.equivOfCardEq (by rw [card, Fintype.card_prod, Fintype.card_fin, pow_succ])
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine (ih (Fintype.card_fin _) (hb.block_bi (I := I))
      (fun j i => u (e (j,i))) (fun j i => v (e (j,i)))).trans ?_
    refine (mul_le_mul_of_nonneg_left (step h hd hb) (by positivity)).trans_eq ?_
    rw [pow_succ]
    ring

def translations (B : A → A → G) : A × A → Equiv.Perm G :=
  fun a => Equiv.addRight (B a.1 a.2)

omit [AddCommGroup A] [BinaryAdd A] [BinaryAdd G] in
theorem translations_pi (B : A → A → G) (K : ℝ)
    (h : ∀ d, Allowed d → ∀ u, cost d u ≤ K * mean d B) :
    PI (translations B) K := by
  intro d hd
  have em : edge (translations B) d = mean d B := by
    unfold edge
    rw [av_comm, av_prod]
    rfl
  have et : (av fun u => cost d u) = total d := by
    unfold cost
    rw [av_comm]
    exact av_congr fun x => av_add_left x (fun y => d x y ^ 2)
  rw [em, ← et]
  exact av_le (h d hd)

abbrev Vtx (m : ℕ) := Mat (Fin m)
abbrev Label (m : ℕ) := (Fin m → Bin) × (Fin m → Bin)

theorem card_vtx (m : ℕ) : Nat.card (Vtx m) = 2 ^ (m*m) := by
  simp [Nat.card_eq_fintype_card, Vtx, Mat, Bin, ZMod.card, pow_mul]

theorem card_label (m : ℕ) : Nat.card (Label m) = 2 ^ (2*m) := by
  simp [Nat.card_eq_fintype_card, Label, Bin, ZMod.card, two_mul, pow_add]

def outer {m : ℕ} (u v : Fin m → Bin) : Vtx m :=
  fun i j => u i * v j

def seed (m : ℕ) : Label m → Equiv.Perm (Vtx m) :=
  translations outer

theorem seed_pi (h : Gap I q) (hq : 0 ≤ q) (n : ℕ) (m : ℕ)
    (hm : m = Fintype.card I ^ n) :
    PI (seed m) (4 * q ^ n * m) := by
  have hb : Bi (@outer m) := by
    constructor
    · intro u u' v; funext i j; exact add_mul ..
    · intro u v v'; funext i j; exact mul_add ..
  apply translations_pi
  intro d hd x
  let e (i j : Fin m) : Bin := if i = j then 1 else 0
  have hx : ∑ i, outer (e i) (x i) = x := by
    funext i j
    simp [Finset.sum_apply, outer, e]
  rw [← hx]
  have hK : (4 : ℝ) * q ^ n * m = 4 * (q * Fintype.card I)^n := by
    rw [mul_pow, hm, Nat.cast_pow, mul_assoc]
  rw [hK]
  exact iter h hq hd n ((Fintype.card_fin _).trans hm) hb e x

theorem seed_arbitrarily_good {k : ℕ} (s : Step k)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, N ≤ m ∧ PI (seed m) (ε * m) := by
  let e : Fin (k+1) ↪ Fin (k+N+2) := Fin.castLEEmb (by omega)
  obtain ⟨q, hq, q1, h⟩ := gap s e (Fin.last _) (by
    intro i hi
    have he : i.val = k+N+1 := congrArg Fin.val hi
    omega)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show 0 < min 1 (ε / 4) by positivity) q1
  obtain ⟨hn, hε'⟩ := lt_min_iff.mp hn
  have nz : n ≠ 0 := by rintro rfl; simp at hn
  refine ⟨(k+N+2)^n, le_trans (by omega) (Nat.le_self_pow nz _),
    (seed_pi h hq n _ (by simp)).mono ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [hε']) (by positivity)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Expander
