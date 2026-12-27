module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed.Lab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
open Filter Topology BSD.Bound

variable {I : Type}

/-- Size parameter along the approximations. -/
def ramp (u : I → ℝ) (i : I) (n : ℕ) : ℝ := 1 + |u i| + n

abbrev rampFn (u : I → ℝ) : I × ℕ → ℝ := fun j => ramp u j.1 j.2

def NP (u : I → ℝ) (a : I → ℕ → ℕ) : Prop :=
  Poly (rampFn u) (fun j => a j.1 j.2)

def NM (u : I → ℝ) (a : I → ℕ → ℕ) : Prop :=
  Moderate (rampFn u) (fun j => a j.1 j.2)

theorem n_le_ramp (u : I → ℝ) (i : I) (n : ℕ) : n ≤ ramp u i n :=
  le_add_of_nonneg_left (by positivity)

theorem ramp_nn (u : I → ℝ) (i : I) (n : ℕ) : 0 ≤ ramp u i n :=
  (Nat.cast_nonneg _).trans (n_le_ramp u i n)

theorem ramp_mono (u : I → ℝ) (i : I) : Monotone (ramp u i) :=
  fun _ _ h => add_le_add le_rfl (Nat.cast_le.mpr h)

theorem ramp_top (u : I → ℝ) (i : I) : Tendsto (ramp u i) atTop atTop :=
  tendsto_atTop_mono (n_le_ramp u i) tendsto_natCast_atTop_atTop

variable {u : I → ℝ} {a b : I → ℕ → ℕ}

theorem NP.const (k : ℕ) : NP u (fun _ _ => k) := Poly.const _ _

theorem NP.idx : NP u (fun _ n => n) :=
  (Poly.refl (rampFn u)).of_le' (fun j => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact n_le_ramp _ _ _)

theorem NP.add (ha : NP u a) (hb : NP u b) : NP u (fun i n => a i n + b i n) :=
  (Poly.add ha hb).congr (fun _ => (Nat.cast_add ..).symm)

theorem NP.mul (ha : NP u a) (hb : NP u b) : NP u (fun i n => a i n * b i n) :=
  (Poly.mul ha hb).congr (fun _ => (Nat.cast_mul ..).symm)

theorem NP.ramp_comp (ha : NP u a) :
    Poly (rampFn u) (fun j => ramp u j.1 (a j.1 j.2)) := by
  have h : Poly (rampFn u) (fun j => 1 + |u j.1|) :=
    (Poly.refl _).of_le' (fun j => by
      rw [abs_of_nonneg (by positivity)]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _))
  exact h.add ha

theorem NP.comp (ha : NP u a) (hb : NP u b) : NP u (fun i n => a i (b i n)) :=
  hb.ramp_comp.trans (Poly.comp ha (fun j : I × ℕ => (j.1, b j.1 j.2)))

theorem NP.pointwise (ha : NP u a) (i : I) : Poly (ramp u i) (fun n => a i n) :=
  Poly.comp ha (fun n => (i,n))

theorem NP.accumulate (ha : NP u a) : NP u (fun i => exps (a i)) := by
  obtain ⟨P, h⟩ := ha
  have ha (i : I) (n : ℕ) : a i n ≤ P (ramp u i n) := by
    have h' : |((a i n) : ℝ)| ≤ P |ramp u i n| := h (i,n)
    rwa [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (ramp_nn ..)] at h'
  have hsum (i : I) (n : ℕ) : exps (a i) n ≤ (2*n+1)*P (ramp u i n) := by
    induction n with
    | zero => simpa [exps] using ha i 0
    | succ n ih =>
      have hP := P.mono (ramp_mono u i (Nat.le_succ n))
      have ih' := ih.trans (mul_le_mul_of_nonneg_left hP (by positivity))
      rw [exps]
      push_cast
      linarith [ha i (n+1)]
  have hk : NP u (fun _ n => 2*n+1) := ((NP.const 2).mul NP.idx).add (NP.const 1)
  refine (Poly.mul hk ((Poly.refl _).growth P)).of_le' (fun j => ?_)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  push_cast
  exact hsum _ _

theorem NP.pow_base (ha : NP u a) (d : ℕ) : NM u (fun i n => d ^ (a i n)) := by
  refine ((Poly.mul ha (Poly.const _ (d : ℝ))).exp).of_le' (fun j => ?_)
  rw [abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _

theorem NM.of_le (hb : NM u b) (h : ∀ i n, a i n ≤ b i n) : NM u a :=
  Moderate.of_le' hb (fun _ => by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (h _ _))

/-- Ring generators from the first n terms of two sequences, and −1. -/
def gens {R : Type*} [Ring R] (x y : ℕ → R) (n : ℕ) : Set R :=
  {z | z = -1 ∨ (∃ k ≤ n, z = x k) ∨ ∃ k ≤ n, z = y k}

def deep (v : ℝ) : ℕ := ⌈Real.exp v⌉₊

def atTwo : Nat.Primes := ⟨2, Nat.prime_two⟩

variable {R : I → Type*} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)]

structure Family (L : ∀ i, Lab (R i)) (u : I → ℝ) where
  d : ℕ
  base : ∀ i, (L i).d = d
  Good : ((i : I) → ℕ → R i) → Prop
  reindex : ∀ {x a}, Good x → NP u a → Good (fun i n => x i (a i n))
  nsmul : ∀ {x a}, Good x → NM u a → Good (fun i n => a i n • x i n)
  word : ∀ {x y z k}, Good x → Good y → NP u k →
      (∀ i n, Cost (gens (x i) (y i) n) (z i n) (k i n)) → Good z
  complete : ∀ {x}, Good x →
      (∀ i n, (L i).r (x i (n+1) - x i n) ≤ Real.exp (-(n:ℝ))) →
      ∃ y : ∀ i, R i, Good (fun i _ => y i) ∧
        ∀ i, Tendsto (fun n => (L i).r (y i - x i n)) atTop (𝓝 0)
  loss : ∀ {x}, Good x → (∀ i n, x i n ∈ (L i).A) →
      ∀ᶠ n in atTop, ∀ i, (L i).r (x i n) ≤
        ((L i).test atTwo (deep (ramp u i n))).ρ.f (x i n) + 3*Real.exp (-ramp u i n)
  den_small : ∀ {x}, Good x → ∀ (i : I) (C : ℝ),
      (∀ᶠ n in atTop, (L i).r (x i n) ≤ C * Real.exp (-ramp u i n)) →
      ∀ D ∈ (L i).den, Tendsto (fun n => D (x i n)) atTop (𝓝 0)

namespace Family

variable {L : ∀ i, Lab (R i)} {F : Family L u} {x y : ∀ i, ℕ → R i}

theorem Good.sub (hx : F.Good x) (hy : F.Good y) :
    F.Good (fun i n => x i n - y i n) :=
  F.word hx hy (NP.const 3) fun _ n =>
    Cost.sub (Cost.gen (.inr (.inl ⟨n, le_rfl, rfl⟩)))
      (Cost.gen (.inr (.inr ⟨n, le_rfl, rfl⟩))) (.inl rfl)

theorem Good.add (hx : F.Good x) (hy : F.Good y) :
    F.Good (fun i n => x i n + y i n) :=
  F.word hx hy (NP.const 2) fun _ n =>
    Cost.add (Cost.gen (.inr (.inl ⟨n, le_rfl, rfl⟩)))
      (Cost.gen (.inr (.inr ⟨n, le_rfl, rfl⟩)))

theorem Good.congr (hx : F.Good x) (h : ∀ i n, x i n = y i n) : F.Good y :=
  (show x = y from funext fun i => funext (h i)) ▸ hx

theorem Good.dilate (hx : F.Good x) (ha : NP u a) :
    F.Good (fun i n => (L i).dil (a i n) (x i n)) :=
  (F.nsmul hx (ha.pow_base F.d)).congr (fun i n => by rw [Chart.dil_nat, F.base])

theorem Good.shift (hx : F.Good x) (k : ℕ) : F.Good (fun i n => x i (n+k)) :=
  F.reindex hx (NP.idx.add (NP.const k))

theorem Good.prepare (hx : F.Good x) : F.Good (fun i => prep (x i)) :=
  F.word hx hx (((NP.const 5).mul NP.idx).add (NP.const 1)) fun _ _ =>
    cost_prep (.inl rfl) (fun j hj => .inr (.inl ⟨j, hj, rfl⟩))

theorem good_G (S : ∀ i, Couple (R i)) (hp : F.Good (fun i => (S i).P))
    (hh : F.Good (fun i => (S i).H)) : F.Good (fun i => (S i).G) :=
  F.word hp hh (((NP.const 8).mul NP.idx).add (NP.const 13)) fun i _ =>
    (S i).cost_G (.inl rfl)
      (fun j hj => .inr (.inl ⟨j, hj, rfl⟩)) (fun j hj => .inr (.inr ⟨j, hj, rfl⟩))

private theorem decay_tail {d e : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, d n ≤ d (n+1) + e n ∧ 2*e (n+1) ≤ e n) :
    ∀ᶠ n in atTop, d n ≤ 2*e n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have ht := hd.sub (he.const_mul 2)
  rw [mul_zero, sub_zero] at ht
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← sub_nonpos]
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    obtain ⟨a,b⟩ := hN m (hn.trans hm)
    linarith

private theorem ramp_succ (i : I) (n : ℕ) :
    2*Real.exp (-ramp u i (n+1)) ≤ Real.exp (-ramp u i n) := by
  have eqn : -ramp u i n = 1 + -ramp u i (n+1) := by unfold ramp; push_cast; ring
  rw [eqn, Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le

/-- Completeness with bounds starting eventually (uniformly in the
family), and pointwise tail estimate. -/
theorem complete_tail {C : ℝ} (hC : 0 ≤ C) (hx : F.Good x)
    (h : ∀ᶠ n in atTop, ∀ i, (L i).r (x i (n+1) - x i n) ≤ C * Real.exp (-ramp u i n)) :
    ∃ y : ∀ i, R i, F.Good (fun i _ => y i) ∧
      ∀ i, Tendsto (fun n => (L i).r (y i - x i n)) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, (L i).r (y i - x i n) ≤ 2*C * Real.exp (-ramp u i n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let k := N + ⌈C⌉₊
  have hh : ∀ i n, (L i).r (x i (n+1+k) - x i (n+k)) ≤ Real.exp (-(n:ℝ)) := by
    intro i n
    rw [show n+1+k = n+k+1 by omega]
    refine (hN _ (by omega) i).trans ?_
    have hCk : C ≤ Real.exp k := calc
      C ≤ ⌈C⌉₊ := Nat.le_ceil _
      _ ≤ k := by exact_mod_cast (Nat.le_add_left ..)
      _ ≤ Real.exp k := by linarith [Real.add_one_le_exp k]
    refine (mul_le_mul_of_nonneg_right hCk (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hnk := n_le_ramp u i (n+k)
    push_cast at hnk
    linarith
  obtain ⟨y, good, tend⟩ := F.complete (hx.shift k) hh
  refine ⟨y, good, fun i => ?_⟩
  have hd : Tendsto (fun n => (L i).r (y i - x i n)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat k).mp (tend i)
  refine ⟨hd, ?_⟩
  have he : Tendsto (fun n => C * Real.exp (-ramp u i n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (ramp_top u i)).const_mul C
  simp only [mul_assoc]
  refine decay_tail hd he ?_
  filter_upwards [h] with n hn
  constructor
  · rw [← sub_add_sub_cancel (y i) (x i (n+1)) (x i n)]
    exact ((L i).add _ _).trans (add_le_add le_rfl (hn i))
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ramp_succ i n) hC

end Family
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Seed
