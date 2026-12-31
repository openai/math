module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Cut

/-!
# Support implications

Fix a tilt. Modulo strictly positive order the ring of nonnegative order is reduced.
Call elements regular here if bounded (in each required direction) modulo this residue.
Define support implications x ≼ y testing annihilators against regular elements.

Key point: if y is a finite sum split by strict gaps, each summand is supported on y.
Also: support implications multiply.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open NNReal

variable {ι : Type} {X : Sky ι} {c : ℝ≥0} {x y z : X.R}

namespace Gauge.Cap

theorem t_mul (hx : X.Tick c 0 x) (hy : X.Tick c 0 y) : X.Tick c 0 (x*y) :=
  (hx.mul hy).mono (by simp)

theorem t_pow (hx : X.Tick c 0 x) (n : ℕ) : X.Tick c 0 (x^n) :=
  (hx.pow n).mono (by simp)

end Gauge.Cap

namespace Sky

def Nul (X : Sky ι) (c : ℝ≥0) (x : X.R) : Prop := X.better c 0 x

namespace Nul

theorem tick (hx : X.Nul c x) : X.Tick c 0 x :=
  let ⟨_,h,hx'⟩ := hx
  (tick_neg.mpr hx').mono (by simpa using h.le)

theorem zero : X.Nul c 0 :=
  ⟨_, zero_lt_one, (X.v ..).zero_mem⟩

theorem add (hx : X.Nul c x) (hy : X.Nul c y) : X.Nul c (x+y) :=
  let ⟨_,h,hx'⟩ := hx
  let ⟨_,g,hy'⟩ := hy
  ⟨_, lt_min h g, (X.v ..).add_mem (X.tick_mono c (min_le_left ..) hx')
    (X.tick_mono c (min_le_right ..) hy')⟩

theorem neg (hx : X.Nul c x) : X.Nul c (-x) :=
  let ⟨_,h,hx'⟩ := hx
  ⟨_,h,(X.v ..).neg_mem hx'⟩

theorem sub (hx : X.Nul c x) (hy : X.Nul c y) : X.Nul c (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : X.Nul c x) (hy : X.Tick c 0 y) : X.Nul c (x*y) :=
  let ⟨_,h,hx'⟩ := hx
  ⟨_, by simpa, X.tick_mul hx' (tick_zero.mp hy)⟩

theorem slice (hx : X.Nul c x) (p : Page ι) (u : Ray ι) (b : ℝ) :
    X.Nul c (X.slice p u b x) :=
  let ⟨_,h,hx'⟩ := hx
  ⟨_,h,X.tick_cut _ _ _ hx'⟩

theorem root {n : ℕ} (hn : 0 < n) (hx : X.Nul c (x^n)) : X.Nul c x := by
  obtain ⟨a,ha,h⟩ := hx
  refine ⟨a / n, by positivity, X.tick_root hn ?_⟩
  rwa [mul_div_cancel₀ _ (by positivity)]

end Nul

private theorem drop_pow (hz : X.Tick c 0 z) (n : ℕ) (hn : 0 < n)
    (h : X.Nul c (z*x^n)) : X.Nul c (z*x) := by
  obtain _|n := n
  · cases hn
  apply Nul.root hn
  convert h.mul (hz.t_pow n) using 1
  rw [mul_pow, pow_succ z]
  ring

variable {e : Aspect}

structure Reg (X : Sky ι) (c : ℝ≥0) (e : Aspect) (x : X.R) : Prop where
  tick : X.Tick c 0 x
  finite (p : Page ι) (j : Face ι) :
    ∃ (b : ℝ) (y : X.R), X.Bound p (normal e j) b y ∧ X.Nul c (x - y)

namespace Reg

theorem one : X.Reg c e 1 :=
  ⟨.one, fun _ _ => ⟨_,_, .one, by rw [sub_self]; exact .zero⟩⟩

theorem mul (hx : X.Reg c e x) (hy : X.Reg c e y) : X.Reg c e (x*y) := by
  refine ⟨hx.tick.t_mul hy.tick, fun p j => ?_⟩
  obtain ⟨_, x', hx', h₁⟩ := hx.finite p j
  obtain ⟨_, y', hy', h₂⟩ := hy.finite p j
  have tx : X.Tick c 0 x' := by simpa using hx.tick.sub h₁.tick
  refine ⟨_,_, hx'.mul hy', ?_⟩
  rw [show x*y - x'*y' = (x-x')*y + (y-y')*x' by ring]
  exact (h₁.mul hy.tick).add (h₂.mul tx)

theorem pow (hx : X.Reg c e x) (n : ℕ) : X.Reg c e (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem prod {τ : Type*} {s : Finset τ} {f : τ → X.R}
    (h : ∀ i, X.Reg c e (f i)) : X.Reg c e (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one fun i _ => h i

end Reg

/-- Support implication x ≼ y. -/
def Needs (X : Sky ι) (c : ℝ≥0) (e : Aspect) (x y : X.R) : Prop :=
  ∀ ⦃z⦄, X.Reg c e z → X.Nul c (z*y) → X.Nul c (z*x)

namespace Needs

theorem refl : X.Needs c e x x := fun _ _ h => h

theorem trans (h : X.Needs c e x y) (k : X.Needs c e y z) : X.Needs c e x z :=
  fun _ hw h₁ => h hw (k hw h₁)

theorem nul (h : X.Needs c e x y) (hy : X.Nul c y) : X.Nul c x := by
  simpa using h Reg.one (by simpa)

theorem one (hx : X.Tick c 0 x) : X.Needs c e x 1 := by
  intro z _ hz
  rw [mul_one] at hz
  exact hz.mul hx

theorem mul (h : X.Needs c e x y) (k : X.Needs c e x z)
    (hx : X.Reg c e x) (hy : X.Reg c e y) :
    X.Needs c e x (y*z) := by
  intro w hw h₁
  have h₂ := k (hw.mul hy) (by rwa [mul_assoc])
  have h₃ := h (hw.mul hx) (by rwa [mul_right_comm])
  apply drop_pow hw.tick 2 (by decide)
  rwa [sq, ← mul_assoc]

theorem pow (h : X.Needs c e x y) (hx : X.Tick c 0 x) (n : ℕ) :
    X.Needs c e x (y^n) := by
  by_cases hn : n = 0
  · rw [hn, pow_zero]; exact one hx
  exact fun _ hz k => h hz (drop_pow hz.tick _ (Nat.pos_of_ne_zero hn) k)

theorem prod (hx : X.Reg c e x) {τ : Type*} {s : Finset τ} {f : τ → X.R}
    (h : ∀ i, X.Needs c e x (f i)) (hf : ∀ i, X.Reg c e (f i)) :
    X.Needs c e x (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one hx.tick
  | @insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih hx (hf i)

variable {p : Page ι} {j : Face ι} {a b : ℝ}

private theorem pow_gap (h : X.Nul c (z*(x-y)))
    (tx : X.Tick c 0 x) (ty : X.Tick c 0 y) (n : ℕ) :
    X.Nul c (z*(x^n-y^n)) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self, mul_zero]; exact .zero
  | succ n ih =>
    convert (ih.mul tx).add (h.mul (ty.t_pow n)) using 1
    rw [pow_succ, pow_succ]
    ring

theorem gap_sub (hx : X.Bound p (normal e j) a x)
    (hy : X.Bound p (-normal e j) b y)
    (tx : X.Tick c 0 x) (ty : X.Tick c 0 y)
    (hgap : a + b < 0) :
    X.Needs c e x (x - y) := by
  intro z hz h
  obtain ⟨u, z₁, h₁, d₁⟩ := hz.finite p j
  obtain ⟨v, z₂, h₂, d₂⟩ := hz.finite p (flipSide j)
  rw [normal_flip] at h₂
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((u+v)/(-(a+b))) 0)
  rw [max_lt_iff, div_lt_iff₀ (by linarith)] at hn
  obtain ⟨r, hr₁, hr₂⟩ := exists_between (show u + n*a < -(v + n*b) by linarith [hn.1])
  have hx' := (h₁.mul (hx.pow' n)).edge hr₁
  have hy' := (h₂.mul (hy.pow' n)).edge (show _ < -r by linarith)
  have ex := d₁.mul (tx.t_pow n)
  have ey := d₂.mul (ty.t_pow n)
  rw [sub_mul] at ex ey
  have eq : X.Nul c (z₁*x^n - z₂*y^n) := by
    convert ((pow_gap h tx ty n).sub ex).add ey using 1
    ring
  replace eq := eq.slice p (normal e j) r
  rw [map_sub, hx'.fixed, slice_kill hy', sub_zero] at eq
  apply drop_pow hz.tick n (by exact_mod_cast hn.2)
  simpa using ex.add eq

theorem gap (hx : X.Bound p (normal e j) a x) (hy : X.Bound p (-normal e j) b y)
    (tx : X.Tick c 0 x) (ty : X.Tick c 0 y) (hgap : a + b < 0) :
    X.Needs c e x (x+y) := by
  simpa using gap_sub hx hy.neg tx ty.neg hgap

private theorem isolated_half {τ : Type*} (s : Finset τ) (f : τ → X.R)
    (h : ∀ i ∈ s, ∃ d < a, X.Bound p (normal e j) d (f i)) :
    ∃ d < a, X.Bound p (normal e j) d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨d,hd⟩ := exists_lt a
    rw [Finset.sum_empty]
    exact ⟨d,hd,.zero⟩
  | @insert i s hi ih =>
    obtain ⟨d,hd,h₁⟩ := h i (by simp)
    obtain ⟨d',hd',h₂⟩ := ih fun _ hm => h _ (Finset.mem_insert_of_mem hm)
    rw [Finset.sum_insert hi]
    exact ⟨_, max_lt hd hd', (h₁.mono (le_max_left ..)).add (h₂.mono (le_max_right ..))⟩

/-- A summand whose spectral interval has gaps to all others. -/
theorem isolated {τ : Type*} (s : Finset τ) (f : τ → X.R)
    (l u : τ → ℝ) (i : τ) (hi : i ∈ s) (hab : l i ≤ u i)
    (h : ∀ k, X.Tick c 0 (f k))
    (hl : ∀ k, X.Bound p (-normal e j) (-l k) (f k))
    (hu : ∀ k, X.Bound p (normal e j) (u k) (f k))
    (sep : ∀ k ∈ s, k ≠ i → u k < l i ∨ u i < l k) :
    X.Needs c e (f i) (∑ k ∈ s, f k) := by
  classical
  let low k := u k < l i
  let L := (s.erase i).filter low
  let H := (s.erase i).filter (fun k => ¬low k)
  obtain ⟨r,hr,hr'⟩ := isolated_half L f fun k hk =>
    ⟨_, (Finset.mem_filter.mp hk).2, hu k⟩
  obtain ⟨t,ht,ht'⟩ := isolated_half (p := p) (e := e) (j := flipSide j)
    (a := -u i) H f (by
      intro k hk
      obtain ⟨hm,hk'⟩ := Finset.mem_filter.mp hk
      obtain ⟨hne,hm'⟩ := Finset.mem_erase.mp hm
      rw [normal_flip]
      exact ⟨_, neg_lt_neg ((sep k hm' hne).resolve_left hk'), hl k⟩)
  rw [normal_flip] at ht'
  have tick : ∀ s' : Finset τ, X.Tick c 0 (∑ k ∈ s', f k) :=
    fun _ => .sum (fun k _ => h k)
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.sum_filter_add_sum_filter_not _ low,
    ← add_assoc]
  apply trans _ (gap ((hu i).add (hr'.mono (hr.le.trans hab))) ht'
    ((h i).add (tick L)) (tick H) (by linarith))
  have hl' := hl i
  rw [← normal_flip] at hl'
  apply gap (b := r) hl' _ (h i) (tick L) (by linarith)
  rwa [normal_flip, neg_neg]

end Needs
end Sky
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
