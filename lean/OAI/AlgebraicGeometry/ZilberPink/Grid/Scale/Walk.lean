module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Scale.ScaleRange

/-!
Quantitative path extension.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
open OAI.NumberTheory.Transcendence.PeriodBounds

def next (P N t : ℕ) := P ^ (P*t*N+1) * t

def steps (P N : ℕ) : ℕ → ℕ
  | 0 => P
  | n+1 => next P N (steps P N n)

abbrev Path (e : Engine) := ℤ → Pod' e

structure Walk (e : Engine) (l r : ℕ) (t : ℝ) (x : Path e) : Prop where
  safe (j : ℤ) : Safe e t (x j)
  cheap (j : ℤ) : -l ≤ j → j < r → flight e (x j) (x (j+1)) ≤ t * localShift e

def Hit (e : Engine) (l r : ℕ) (t c : ℝ) (i : Bool) :=
  ∃ x, Walk e l r t x ∧ Hook e i t c (x 0)

def Cross (e : Engine) (l r : ℕ) (t c : ℝ) :=
  ∃ x, Walk e l (r+1) t x ∧ Hook e false t c (x 0) ∧ Hook e true t c (x 1)

variable {e : Engine} {l r : ℕ} {p t c d : ℝ} {i : Bool}

lemma Cross.right (h : Cross e l r t c) : Hit e l (r+1) t c false :=
  let ⟨x,f,g,_⟩ := h; ⟨x,f,g⟩

lemma Cross.left (h : Cross e l r t c) : Hit e (l+1) r t c true :=
  let ⟨x,f,_,g⟩ := h
  ⟨fun j => x (j+1),⟨fun _ => f.safe _,fun j a b => f.cheap _ (by omega) (by omega)⟩,g⟩

lemma Hit.shorten (h : Hit e l r t c i) {l' r'} (hl : l' ≤ l) (hr : r' ≤ r) :
    Hit e l' r' t c i :=
  let ⟨x,f,g⟩ := h
  ⟨x,⟨f.safe,fun j a b => f.cheap _ (by omega) (by omega)⟩,g⟩

lemma Cross.hit (h : Cross e l r t c) (i) : Hit e l r t c i := by
  cases i
  · exact h.right.shorten le_rfl (by omega)
  exact h.left.shorten (by omega) le_rfl

namespace ScaleRange
variable (g : ScaleRange e p)
include g

lemma hook_mono {x} (h : Hook e i t c x) {t'} (ht : t ≤ t') (hc : c ≤ d) :
    Hook e i t' d x :=
  let ⟨y,hy,hf,hb⟩ := h
  have ts := mul_le_mul_of_nonneg_right ht g.s0
  ⟨y,hy,hf.trans ts,hb.trans (add_le_add (mul_le_mul_of_nonneg_right hc g.r0) ts)⟩

lemma hit_mono (h : Hit e l r t c i) {t'} (ht : t ≤ t') (hc : c ≤ d) :
    Hit e l r t' d i :=
  let ⟨x,f,k⟩ := h
  ⟨x, ⟨fun j => ⟨(f.safe j).1,fun _ => ((f.safe j).2 _).trans
    (mul_le_mul_of_nonneg_right ht g.r0)⟩,
    fun j a b => (f.cheap j a b).trans (mul_le_mul_of_nonneg_right ht g.s0)⟩,
    g.hook_mono k ht hc⟩

lemma cross_mono (h : Cross e l r t c) (hc : c ≤ d) : Cross e l r t d :=
  let ⟨x,f,k,k'⟩ := h
  ⟨x,f,g.hook_mono k le_rfl hc,g.hook_mono k' le_rfl hc⟩

lemma merge (ht : p ≤ t) (m : Bool → ℝ) (h : ∀ i, Hit e l r t (m i) i) :
    Cross e l r (p*t) ((m false + m true)/2) := by
  choose x f k using h
  let rows (j : ℤ) (i) := x i j
  let y (j : ℤ) := tune e (rows j)
  let z (j : ℤ) := if j ≤ 0 then y j false else y (j-1) true
  have s (j) (i) : Safe e t (rows j i) := (f i).safe _
  have u (j) : Tunable e (rows j) := fun _ => (s j _).1
  have cheap (j : ℤ) (a : -l ≤ j) (b : j < r) (i) :
      flight e (y j i) (y (j+1) i) ≤ p*t*localShift e :=
    g.climb ht (u _) (u _) (fun i => (f i).cheap j a b) i
  have lnk := g.link ht (s 0) k
  refine ⟨z,⟨fun j => ?_,fun j a b => ?_⟩,?_,?_⟩
  · unfold z
    split <;> exact (g.output ht (s _)).1 _
  · unfold z
    rcases lt_trichotomy j 0 with h|rfl|h
    · rw [ite_eq_left h.le, ite_eq_left (by omega)]
      exact cheap _ a (by omega) _
    · simpa [y, fee] using (g.output ht (s 0)).2
    · rw [ite_eq_right h.not_ge, ite_eq_right (by omega), show j+1-1 = j-1+1 by omega]
      exact cheap _ (by omega) (by omega) _
  · simpa [z,y] using lnk false
  · simpa [z,y] using lnk true

lemma duet (ht : p ≤ t) (h : Hit e l r t c i) (k : Hit e l r t d (!i)) :
    Cross e l r (p*t) ((c + d)/2) := by
  cases i
  · exact g.merge ht (fun b => cond b d c) (Bool.rec h k)
  rw [add_comm c]
  exact g.merge ht (fun b => cond b c d) (Bool.rec k h)

lemma pump (ht : p ≤ t) (hc : 0 ≤ c) (h : Hit e l r t c i) (n : ℕ) :
    Cross e l r (p ^ (n+1)*t) (c + p*t / 2^(n+1)) := by
  have t0 := zero_le_one.trans (g.one.trans ht)
  have step (j : ℕ) (k : Hit e l r (p^j*t) (c + p*t / 2^j) (!i)) :
      Cross e l r (p^(j+1)*t) (c + p*t / 2^(j+1)) := by
    have T := le_mul_of_one_le_left t0 (one_le_pow₀ (n := j) g.one)
    rw [pow_succ',mul_assoc,pow_succ, ← div_div,
      show c + (p*t / 2^j) / 2 = (c + (c + p*t / 2^j))/2 by ring]
    exact g.duet (ht.trans T) (g.hit_mono h T le_rfl) k
  induction n with
  | zero =>
    apply step
    rw [pow_zero, one_mul, pow_zero, div_one]
    obtain ⟨x,f,_⟩ := h
    exact g.hit_mono ⟨x,f,g.hook_any ht (f.safe _) (!i)⟩ le_rfl (le_add_of_nonneg_left hc)
  | succ j ih => exact step _ (ih.hit (!i))

end ScaleRange

namespace ScaleRange

variable {P N : ℕ} (g : ScaleRange e P)
include g

lemma steps_high (N n : ℕ) : (P:ℝ) ≤ steps P N n := by
  induction n with
  | zero => rw [steps]
  | succ n ih =>
    apply ih.trans
    rw [steps,next,Nat.cast_mul,Nat.cast_pow]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ g.one)

lemma extend {n : ℕ} (hN : 0 < N) (h : Hit e l r (steps P N n) ((n:ℝ)/N) i) :
    Cross e l r (steps P N (n+1)) (((n+1:ℕ) : ℝ)/N) := by
  rw [steps,next,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one, add_div]
  refine g.cross_mono (g.pump (g.steps_high _ _) (by positivity) h _) (add_le_add le_rfl ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (Nat.le_succ _).trans (Nat.lt_two_pow_self.le)

lemma reach (hN : 0 < N) (n l r : ℕ) (hs : l+r=n) :
    ∃ i, Hit e l r (steps P N n) ((n:ℝ)/N) i := by
  induction n generalizing l r with
  | zero =>
    obtain ⟨rfl,rfl⟩ : l=0 ∧ r=0 := by omega
    rw [steps,Nat.cast_zero,zero_div]
    obtain ⟨s,k⟩ := g.base false
    exact ⟨false,(fun _ => back e false),⟨fun _ => s,fun _ _ _ => by omega⟩,k⟩
  | succ n ih =>
    cases l with
    | succ l =>
      obtain ⟨i,h⟩ := ih l r (by omega)
      exact ⟨true,(g.extend hN h).left⟩
    | zero =>
      cases r with
      | zero => omega
      | succ r =>
        obtain ⟨i,h⟩ := ih 0 r (by omega)
        exact ⟨false,(g.extend hN h).right⟩

end ScaleRange

def load (P n : ℕ) := steps P ((n+1)^2) (n+n+1)

structure Ellipse (e : Engine) (n : ℕ) (x : Path e) : Prop where
  ready (j : ℤ) : Ready e (x j)
  cheap (j : ℤ) : -n ≤ j → j ≤ n → flight e (x j) (x (j+1)) ≤ rho e / (n+1)
  low : off e (1/4) (x 0) (beacon e false) ≤ 16 * (rho e / (n+1))
  high : off e (1/4) (x 1) (beacon e true) ≤ 16 * (rho e / (n+1))

theorem elliptic : ∃ P : ℕ, ∀ e, ↑P ≤ e.k → 1 ≤ rho e → ∀ n : ℕ,
    load P n * localShift e ≤ rho e / (n+1) → ∃ x, Ellipse e n x := by
  obtain ⟨Q,hQ,charge⟩ := charge
  let P := 100*Q*Q
  have qp : (Q:ℝ) ≤ P := by
    exact_mod_cast (show Q ≤ P from Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨P, ?_⟩
  intro e he hr n fits
  have g : ScaleRange e P := ⟨Q,charge e (qp.trans he) hr, by simp [P]⟩
  have hN : 0 < (n+1)^2 := by positivity
  obtain ⟨i,h⟩ := g.reach hN (n+n) n n rfl
  have cross : Cross e n n (load P n) (2/(n+1)) := by
    refine g.cross_mono (g.extend hN h) ?_
    push_cast
    field_simp
    linarith
  have hook {j x} (hx : Ready e x) (k : Hook e j (load P n) (2/(n+1)) x) :
      off e (1/4) x (beacon e j) ≤ 16 * (rho e / (n+1)) := by
    obtain ⟨y,hy,yo,b⟩ := k
    rw [show 2 / ((n:ℝ)+1) * rho e = 2 * (rho e / (n+1)) by ring] at b
    have pos := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ load P n from
      g.one.trans (g.steps_high ..)) g.fast
    refine (off_beacon hx hy j).trans ?_
    linarith only [b,yo,fits,pos]
  obtain ⟨x,w,h,k⟩ := cross
  exact ⟨x,⟨fun _ => (w.safe _).1, fun j a b => (w.cheap j a (by omega)).trans fits,
    hook (w.safe _).1 h, hook (w.safe _).1 k⟩⟩

end OAI.AlgebraicGeometry.ZilberPink.Grid.Tuning
