module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.SK.SKSpec
import OAI.MathematicalPhysics.NewtonianGravity.Three.Synth.Deep
import OAI.MathematicalPhysics.NewtonianGravity.NC.Index.IndexOps
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.NC.RunsQ
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# High precision words in the linear symplectic group

Approximate synthesis used for Block CH.
Applying Deep with coarse factors made using squeezes,
we get words for root elements of binary depths p (up to a fixed
constant in the parameter). Evaluation here is exact.
The prefix growth exponent in p can be made as small as desired.

We also set up a notion of synthesis to prescribed error and
prefix growth bounds (`Params.Achieves`).

To approximate a root element of bounded parameter, chain deep words
according to binary digits. At a prefix, the completed digits still
give a root element of bounded parameter. Thus the prefix growth
overhead is paid only once.

For squeezes, split off a string of doubling-type generators;
the remainder uses a bounded number of root approximations.

`SK.contract` proves the contract.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.SK

open NC Synth

abbrev Word (d : ℕ) := List (Symbol d)

variable {d k : ℕ}

/-! ## Bounds along words -/

section

variable {u v : Word d}

@[simp] theorem eval_nil : eval k (d := d) [] = 1 := rfl

@[simp] theorem eval_singleton (s : Symbol d) : eval k [s] = gen k s := mul_one _

theorem eval_append (u v : Word d) : eval k (u ++ v) = eval k v * eval k u := by
  rw [eval, List.reverse_append, List.map_append, List.prod_append, eval, eval]

/-- Bound for all prefixes. -/
def Bound (k : ℕ) (u : Word d) (B : ℝ) : Prop :=
  ∀ i, ‖(eval k (u.take i)).clm‖ ≤ B

namespace Bound

variable {A B C : ℝ}

theorem full (h : Bound k u A) : ‖(eval k u).clm‖ ≤ A := by
  simpa only [List.take_length] using h u.length

theorem mono (h : Bound k u A) (le : A ≤ B) : Bound k u B :=
  fun i => (h i).trans le

theorem nil (h : 1 ≤ B) : Bound k (d := d) [] B := by
  intro i
  rw [List.take_nil, eval_nil]
  exact Sp.norm_clm_one_le.trans h

theorem single (h : 1 ≤ B) (s : Symbol d) (hs : ‖(gen k s).clm‖ ≤ B) :
    Bound k [s] B := by
  rintro (_ | i)
  · exact Sp.norm_clm_one_le.trans h
  · simpa

theorem append (hu : Bound k u C) (uf : ‖(eval k u).clm‖ ≤ A)
    (hv : Bound k v B) (le : B * A ≤ C) :
    Bound k (u ++ v) C := by
  intro i
  rcases le_total i u.length with h | h
  · rw [List.take_append_of_le_length h]
    exact hu _
  · rw [List.take_append, List.take_of_length_le h, eval_append]
    exact (Sp.norm_clm_mul_le ..).trans
      ((mul_le_mul (hv _) uf (norm_nonneg _) ((norm_nonneg _).trans hv.full)).trans le)

theorem product (hu : Bound k u A) (hv : Bound k v B) (one : 1 ≤ B) :
    Bound k (u ++ v) (B * A) :=
  (hu.mono (le_mul_of_one_le_left ((norm_nonneg _).trans hu.full) one)).append hu.full hv le_rfl

end Bound

theorem eval_repeat (n) (s : Symbol d) :
    eval k (List.replicate n s) = gen k s ^ n := by simp [eval]

theorem eval_pad {n} (h : u.length ≤ n) :
    eval k (fit n none u) = eval k u := by
  rw [fit_of_le h, eval_append, eval_repeat, gen, one_pow, one_mul]

theorem Bound.pad {A} (hu : Bound k u A) {n} (h : u.length ≤ n) :
    Bound k (fit n none u) A := by
  intro i
  rw [fit_of_le h, List.take_append, List.take_replicate, eval_append, eval_repeat,
    gen, one_pow, one_mul]
  exact hu i

end

/-! ## Quality of synthesis -/

structure Window where
  err : ℝ
  over : ℝ
  err_nn : 0 ≤ err
  over_ge : 1 ≤ over

/-- Cost C for both endpoint norm bounds and accuracy.
May pay the same, times an overhead factor, on prefixes. -/
structure Quality (k : ℕ) (w : Window) (C : ℝ) (P : Sp d ℝ) (u : Word d) : Prop where
  one : 1 ≤ C
  ideal : ‖P.clm‖ ≤ C
  full : ‖(eval k u).clm‖ ≤ C
  close : ‖(eval k u).clm - P.clm‖ ≤ C * w.err
  bound : Bound k u (C * w.over)

namespace Quality

variable {u v : Word d} {P Q : Sp d ℝ} {A B : ℝ} {w : Window}

theorem nn (h : Quality k w A P u) : 0 ≤ A := zero_le_one.trans h.one

theorem pad (h : Quality k w A P u) {n} (le : u.length ≤ n) :
    Quality k w A P (fit n none u) :=
  { h with
    full := by rw [eval_pad le]; exact h.full
    close := by rw [eval_pad le]; exact h.close
    bound := h.bound.pad le }

theorem mono (h : Quality k w A P u) (le : A ≤ B) : Quality k w B P u where
  one := h.one.trans le
  ideal := h.ideal.trans le
  full := h.full.trans le
  close := h.close.trans (mul_le_mul_of_nonneg_right le w.err_nn)
  bound := h.bound.mono (mul_le_mul_of_nonneg_right le (zero_le_one.trans w.over_ge))

theorem exactEval (one : 1 ≤ A) (h : eval k u = P) (hp : ‖P.clm‖ ≤ A)
    (hb : Bound k u (A * w.over)) : Quality k w A P u :=
  ⟨one, hp, by rwa [h], by
    rw [h, sub_self, norm_zero]
    exact mul_nonneg (zero_le_one.trans one) w.err_nn, hb⟩

theorem simple (one : 1 ≤ A) (h : eval k u = P) (hb : Bound k u A) : Quality k w A P u :=
  exactEval one h (h ▸ hb.full) (hb.mono (le_mul_of_one_le_right (zero_le_one.trans one) w.over_ge))

theorem eval_eq (h : Quality k w A P u) (e : w.err = 0) : eval k u = P := by
  have := h.close
  rw [e, mul_zero, norm_le_zero_iff, sub_eq_zero] at this
  exact Sp.ext fun z => DFunLike.congr_fun this z

theorem sub_step {E : Type*} [NormedRing E] {a b x y : E} {e : ℝ}
    (ha : ‖a‖ ≤ A) (hy : ‖y‖ ≤ B) (hf : ‖a - x‖ ≤ A * e) (hg : ‖b - y‖ ≤ B * e) :
    ‖a * b - x * y‖ ≤ 2 * (A * B) * e := by
  rw [← sub_add_sub_cancel (a * b) (a * y) (x * y), ← mul_sub, ← sub_mul, mul_assoc, two_mul]
  refine (norm_add_le ..).trans (add_le_add ((norm_mul_le ..).trans ?_) ((norm_mul_le ..).trans ?_))
  · rw [mul_assoc]
    exact mul_le_mul ha hg (norm_nonneg _) ((norm_nonneg _).trans ha)
  · rw [mul_right_comm A]
    exact mul_le_mul hf hy (norm_nonneg _) ((norm_nonneg _).trans hf)

theorem mul (h : Quality k w A P u) (g : Quality k w B Q v) :
    Quality k w (2 * (A * B)) (P * Q) (v ++ u) := by
  have hab := mul_nonneg h.nn g.nn
  have le := le_mul_of_one_le_left hab one_le_two
  refine ⟨(one_le_mul_of_one_le_of_one_le h.one g.one).trans le, ?_, ?_, ?_, ?_⟩
  · exact (Sp.norm_clm_mul_le ..).trans
      ((mul_le_mul h.ideal g.ideal (norm_nonneg _) h.nn).trans le)
  · rw [eval_append]
    exact (Sp.norm_clm_mul_le ..).trans
      ((mul_le_mul h.full g.full (norm_nonneg _) h.nn).trans le)
  · have mp (x y : Sp d ℝ) : (x * y).clm = x.clm * y.clm := rfl
    rw [eval_append, mp, mp]
    exact sub_step h.full g.ideal h.close g.close
  · have wo := zero_le_one.trans w.over_ge
    have hb := g.bound.mono (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left g.nn h.one).trans le) wo)
    exact hb.append g.full h.bound
      (by rw [mul_right_comm A]; exact mul_le_mul_of_nonneg_right le wo)

end Quality

/-! ## Uniform synthesis -/

structure Params (I : Type) where
  win : I → Window
  time : I → ℕ
  ready {α : Type} : Ctx α → (α → I) → Prop

namespace Params

variable {I : Type} (p : Params I)

/-- Uniform achievement of target maps: allowance of constant factors
in length and quality; NC indexing in the specified contexts. -/
def Achieves (k : ℕ) (s : I → ℝ) (P : I → Sp d ℝ) : Prop :=
  ∃ (c : ℕ) (C : ℝ), 0 < C ∧ ∃ u : I → Word d,
    (∀ i, (u i).length ≤ c * p.time i ∧
      Quality k (p.win i) (C * s i) (P i) (u i)) ∧
    (∀ {α : Type} {D : Ctx α} {i}, p.ready D i → Index .nc D (fun a => u (i a)))

abbrev Makes (k : ℕ) (P : I → Sp d ℝ) : Prop := p.Achieves k (fun _ => 1) P

namespace Achieves

variable {p} {s t : I → ℝ} {P Q : I → Sp d ℝ}

theorem congr (h : p.Achieves k s P) (e : ∀ i, P i = Q i) : p.Achieves k s Q :=
  funext e ▸ h

theorem relax (h : p.Achieves k s P) (le : ∀ i, s i ≤ t i) : p.Achieves k t P := by
  obtain ⟨c, C, hC, u, hu, ix⟩ := h
  exact ⟨c, C, hC, u, fun i => ⟨(hu i).1,
    (hu i).2.mono (mul_le_mul_of_nonneg_left (le i) hC.le)⟩, ix⟩

theorem one (p : Params I) : p.Makes k (fun _ => (1 : Sp d ℝ)) := by
  refine ⟨0, 1, zero_lt_one, fun _ => [], fun _ => ⟨Nat.zero_le _, ?_⟩, fun _ => .const _⟩
  rw [mul_one]
  exact Quality.simple le_rfl eval_nil (Bound.nil le_rfl)

/-- Multiply by a family achievable with scale one. -/
theorem mul (h : p.Achieves k s P) (g : p.Makes k Q) :
    p.Achieves k s (fun i => P i * Q i) := by
  obtain ⟨a, A, hA, u, hu, ix⟩ := h
  obtain ⟨b, B, hB, v, hv, iy⟩ := g
  refine ⟨b + a, 2 * (A * B), mul_pos zero_lt_two (mul_pos hA hB), fun i => v i ++ u i,
    ?_, fun hi => (iy hi).append (ix hi)⟩
  intro i
  rw [List.length_append, add_mul]
  refine ⟨Nat.add_le_add (hv i).1 (hu i).1, ?_⟩
  have := (hu i).2.mul (hv i).2
  rw [mul_one, mul_right_comm A, ← mul_assoc] at this
  exact this

theorem ite {q : I → Prop} [DecidablePred q]
    (hq : ∀ {α : Type} {D : Ctx α} {i}, p.ready D i → Runs .nc D (fun a => q (i a)))
    (h : p.Achieves k s P) (g : p.Achieves k s Q) :
    p.Achieves k s (fun i => if q i then P i else Q i) := by
  obtain ⟨a, A, hA, u, hu, ix⟩ := h
  obtain ⟨b, B, hB, v, hv, iy⟩ := g
  refine ⟨max a b, max A B, hA.trans_le (le_max_left ..),
    fun i => if q i then u i else v i, ?_, fun hi => Index.ite (hq hi) (ix hi) (iy hi)⟩
  intro i
  have hs : 0 ≤ s i := nonneg_of_mul_nonneg_right (hu i).2.nn hA
  beta_reduce
  split
  · exact ⟨(hu i).1.trans (Nat.mul_le_mul_right _ (le_max_left ..)),
      (hu i).2.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hs)⟩
  · exact ⟨(hv i).1.trans (Nat.mul_le_mul_right _ (le_max_right ..)),
      (hv i).2.mono (mul_le_mul_of_nonneg_right (le_max_right ..) hs)⟩

theorem finite {Z : Type} [Encode Z] [DecidableEq Z] [Fintype Z]
    {f : Z → I → Sp d ℝ} (z : I → Z) (z₀ : Z)
    (hz : ∀ {α : Type} {D : Ctx α} {i}, p.ready D i → Runs .nc D (fun a => z (i a)))
    (h : ∀ b, p.Achieves k s (f b)) :
    p.Achieves k s (fun i => f (z i) i) :=
  dispatch z (fun b _ _ => ite (fun hi => (hz hi).eq (.const b)))
    Finset.univ (fun _ => Finset.mem_univ _) z₀ f h

end Achieves

/-! Pull synthesis back to a supply of linear lifts. -/

open Lift

def supply (d k : ℕ) : Supply I d ℝ where
  has f := ∃ P, p.Makes k P ∧ ∀ i, linear (P i) = f i
  one := ⟨_, Achieves.one _, fun _ => map_one linear⟩
  mul := by
    rintro f g ⟨P, h, u⟩ ⟨Q, h', v⟩
    exact ⟨_, h.mul h', fun i => by rw [map_mul, u, v]⟩

theorem root (r : Root d) (a : I → ℝ) :
    (p.supply d k).has (fun i => r.shape.lift (a i)) ↔
      p.Makes k (fun i => r.sp (a i)) := by
  constructor
  · rintro ⟨P, h, u⟩
    exact h.congr fun i => linear_injective ((u i).trans (r.linear_sp _).symm)
  · exact fun h => ⟨_, h, fun i => r.linear_sp _⟩

theorem tests {z : I → ℕ}
    (hz : ∀ {α : Type} {D : Ctx α} {i}, p.ready D i → Runs .nc D (fun a => z (i a))) :
    (p.supply d k).Tests z := by
  rintro c f g ⟨P, h, u⟩ ⟨Q, h', v⟩
  refine ⟨_, Achieves.ite (q := fun i => z i = c) (fun hi => (hz hi).eq (.const c)) h h',
    fun _ => ?_⟩
  beta_reduce
  split
  · exact u _
  · exact v _

end Params

/-! ## Squeezes and root generators -/

theorem dilate_mul (x : Axis d) (u v : ℝˣ) :
    dilate x (u * v) = dilate x u * dilate x v := by
  cases x <;> simp only [dilate, mul_inv, Sp.squeeze_mul]

@[simp] theorem dilate_one (x : Axis d) : dilate x 1 = 1 := by
  cases x <;> simp [dilate]

theorem dilate_pow (x : Axis d) (u : ℝˣ) (n : ℕ) : dilate x (u ^ n) = dilate x u ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, dilate_mul, ih]

theorem dilate_swap (x : Axis d) (u : ℝˣ) : dilate x.swap u = (dilate x u)⁻¹ := by
  cases x <;> simp [dilate, Sp.squeeze_inv]

theorem norm_dilate_two (x : Axis d) (m : ℕ) :
    ‖(dilate x (two ^ m)).clm‖ ≤ 2 ^ m := by
  have h : 1 ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
  have u : ‖((two ^ m : ℝˣ) : ℝ)‖ = 2 ^ m := by simp [two]
  have v : ‖(↑((two ^ m)⁻¹) : ℝ)‖ ≤ 2 ^ m := by
    rw [Units.val_inv_eq_inv_val, norm_inv, u]
    exact (inv_le_one_of_one_le₀ h).trans h
  cases x with
  | inl => exact Sp.norm_clm_squeeze_le _ h u.le v
  | inr => exact Sp.norm_clm_squeeze_le _ h v (by rw [inv_inv]; exact u.le)

def zoom (x : Axis d) (m : ℕ) : Word d :=
  List.replicate m (some (.inr x.pair, x.isRight))

@[simp] theorem length_zoom (x : Axis d) (m : ℕ) : (zoom x m).length = m :=
  List.length_replicate

theorem eval_zoom (x : Axis d) (m : ℕ) :
    eval k (zoom x m) = dilate x (two ^ (k * m)) := by
  rw [zoom, eval_repeat, pow_mul, dilate_pow]
  cases x <;> rfl

theorem bound_zoom (x : Axis d) (m) : Bound k (zoom x m) (2 ^ (k * m)) := by
  intro i
  rw [zoom, List.take_replicate, ← zoom, eval_zoom]
  exact (norm_dilate_two ..).trans
    (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left k (min_le_right i m)))

theorem index_zoom (x : Axis d) {α : Type} {C : Ctx α} {m} (h : Runs .nc C m) :
    Index .nc C (fun a => zoom x (m a)) :=
  Index.replicate h (.const _)

theorem conjugate {x y : Axis d} (h : x.pair ≠ y.pair) (m : ℕ) (t : ℝ) :
    dilate x (two ^ m) * (Root.short x y).sp t * dilate x.swap (two ^ m) =
      (Root.short x y).sp (t * (2 ^ m)⁻¹) := by
  have hx z : dilate x.swap (two ^ m) z x = (2 ^ m)⁻¹ * z x := by
    cases x <;> simp [dilate, two]
  have hy z : dilate x.swap (two ^ m) z y = 1 * z y := by
    rw [one_mul]
    cases x <;> exact Sp.squeeze_off _ _ _ _ h.symm
  rw [show dilate x (two ^ m) = (dilate x.swap (two ^ m))⁻¹ by rw [dilate_swap, inv_inv],
    Root.short_conj hx hy h h, mul_one]

def seed (r : Root d) (n : Bool) : Word d := [some (.inl r, n)]

theorem eval_seed (r : Root d) (n) : eval k (seed r n) = r.sp (signed n (k : ℝ)) := by
  rw [seed, eval_singleton]
  cases n <;> rfl

theorem bound_seed (r : Root d) (n) : Bound k (seed r n) (1 + k) := by
  apply Bound.single (le_add_of_nonneg_right (Nat.cast_nonneg _))
  rw [← eval_singleton, ← seed, eval_seed]
  apply (Root.norm_clm_sp_le ..).trans
  cases n <;> simp

/-! ## Deep words -/

variable {J : ℕ}

/-- Cost on prefixes. -/
def rent (k J p : ℕ) : ℝ := 2 ^ ((k * height k J p) * 2)

theorem rent_ge (k J p) : 1 ≤ rent k J p := one_le_pow₀ one_le_two

theorem rent_mono {m n} (h : m ≤ n) : rent k J m ≤ rent k J n :=
  pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right 2
    (Nat.mul_le_mul_left k (Nat.succ_le_succ (Nat.div_le_div_right h))))

/-- Digit depth, sign (true means negative), enable. -/
abbrev Digit := ℕ × Bool × Bool

def deep (k J : ℕ) : Params Digit where
  win i := ⟨0, rent k J i.1, le_rfl, rent_ge ..⟩
  time i := i.1 + 1
  ready C i := Runs .nc C i

theorem deep_base (r : Root d) :
    ((deep k J).supply d k).Gives r.shape (fun _ => k) := by
  intro n
  apply (Params.root ..).mpr
  have hc : 1 ≤ (1 + k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine ⟨1, 1 + k, zero_lt_one.trans_le hc, fun _ => seed r n,
    fun i => ⟨?_, ?_⟩, fun _ => .const _⟩
  · rw [one_mul]
    exact Nat.succ_pos i.1
  · rw [mul_one]
    exact Quality.simple hc (eval_seed ..) (bound_seed _ _)

def coarseWord (x y : Axis d) (m : ℕ) (n : Bool) :=
  zoom x.swap m ++ seed (.short x y) n ++ zoom x m

theorem deep_coarse (x y : Axis d) :
    ((deep k J).supply d k).Gives (.mix x y)
      (fun i => k * (2 ^ (k * height k J i.1))⁻¹) := by
  by_cases e : x.pair = y.pair
  · exact Supply.gives_trivial _ e _
  intro n
  apply (Params.root _ (.short x y) _).mpr
  have hc : 1 ≤ (1 + k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine ⟨3, 1 + k, zero_lt_one.trans_le hc, fun i => coarseWord x y (height k J i.1) n,
    fun i => ⟨?_, ?_⟩, ?_⟩
  · simp only [coarseWord, List.length_append, length_zoom, seed, List.length_singleton]
    change _ ≤ 3 * (i.1 + 1)
    unfold height roundUp
    have := Nat.div_le_self i.1 (2 * k * J)
    omega
  · beta_reduce
    rw [mul_one]
    apply Quality.exactEval hc
    · rw [coarseWord, eval_append, eval_append, eval_zoom, eval_seed, eval_zoom,
        ← mul_assoc, conjugate e, signed_mul]
    · refine (Root.norm_clm_sp_le ..).trans (add_le_add le_rfl ?_)
      rw [← signed_mul, norm_mul, norm_inv, norm_pow, Real.norm_ofNat]
      refine (mul_le_of_le_one_right (norm_nonneg _)
        (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))).trans ?_
      cases n <;> simp
    · refine ((bound_zoom _ _).product (bound_seed _ _) hc |>.product
        (bound_zoom _ _) (one_le_pow₀ one_le_two)).mono ?_
      change _ ≤ (1 + k) * rent k J i.1
      rw [rent, pow_mul _ _ 2, sq, mul_left_comm]
  · intro α C i hi
    change Runs .nc C i at hi
    have hm := (hi.fst.div (.const (2 * k * J))).add (.const 1)
    exact ((index_zoom _ hm).append (.const _)).append (index_zoom _ hm)

theorem deep_root (hd : 2 ≤ d) (hk : 0 < k) (hJ : 0 < J) (r : Root d) (n) :
    (deep k J).Makes k (fun i => r.sp (signed n ((fee k J : ℝ) * (2 ^ i.1)⁻¹))) := by
  refine (Params.root ..).mp (((deep k J).supply d k).deepen hd hk hJ Prod.fst
    deep_base deep_coarse ((deep k J).tests ?_) r n)
  intro α C i hi
  change Runs .nc C i at hi
  exact (Runs.const _).sub (hi.fst.mod (.const _))

/-- Signed digit, scaled by `fee`. -/
def value (k J : ℕ) (i : Digit) : ℝ :=
  if i.2.2 then signed i.2.1 (fee k J * (2 ^ i.1)⁻¹) else 0

theorem deep_digit (hd : 2 ≤ d) (hk : 0 < k) (hJ : 0 < J) (r : Root d) :
    (deep k J).Makes k (fun i => r.sp (value k J i)) := by
  have pair : ∀ {α : Type} {C : Ctx α} {i}, (deep k J).ready C i →
      Runs .nc C (fun a => (i a).2) := fun h => Runs.snd h
  have h := Params.Achieves.finite (f := fun n (i : Digit) => r.sp
      (signed n ((fee k J : ℝ) * (2 ^ i.1)⁻¹)))
    (fun i : Digit => i.2.1) false (fun h => (pair h).fst)
    (deep_root hd hk hJ r)
  refine (Params.Achieves.ite (q := fun i : Digit => i.2.2)
    (fun h => (pair h).snd.eq (.const true)) h (Params.Achieves.one _)).congr fun i => ?_
  rw [value]
  split
  · rfl
  · exact (r.sp_zero).symm

/-! ## Reduction to bounded-cost synthesis -/

abbrev Task (d : ℕ) := ℕ × Request d

structure Ready {α : Type} (C : Ctx α) (i : α → Task d) : Prop where
  size : Runs .nc C (fun a => (i a).1)
  poly : C.Poly (fun a => (i a).1)
  req : Runs .nc C (fun a => (i a).2)

def goal (k J H : ℕ) : Params (Task d) where
  win i := ⟨(2 ^ (H * i.1))⁻¹, rent k J (H * i.1),
    inv_nonneg.mpr (pow_nonneg zero_le_two _), rent_ge ..⟩
  time i := (i.1 + 1) ^ 2
  ready := Ready

def scale (i : Task d) : ℝ := 1 + |coeff i.2|

theorem scale_ge (i : Task d) : 1 ≤ scale i := le_add_of_nonneg_right (abs_nonneg _)

/-- Transform valid requests into synthesis goals (can totalize at will). -/
def CanSolve (d k J H : ℕ) : Prop :=
  ∃ P : Task d → Sp d ℝ, (goal k J H).Achieves k scale P ∧
    ∀ i, Valid i.1 i.2 → P i = target i.2

open Filter

theorem absorb {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * ((2 : ℝ) ^ n) ^ a ≤ ((2 : ℝ) ^ n) ^ b := by
  have t := tendsto_pow_atTop_atTop_of_one_lt
    (Real.one_lt_rpow (by exact one_lt_two) (sub_pos.mpr h))
  filter_upwards [t.eventually (eventually_ge_atTop C)] with n hn
  have hpos : 0 < (2 : ℝ) ^ n := pow_pos zero_lt_two _
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hpos _)).mp
  rw [← Real.rpow_sub hpos, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm,
    Real.rpow_mul zero_le_two, Real.rpow_natCast]
  exact hn

variable {P δ : ℝ} {H : ℕ}

theorem absorb_rent (hk : 0 < k) (hJ : 0 < J) (h : (H : ℝ) < δ * J)
    {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, C * rent k J (H * n) ≤ ((2 : ℝ) ^ n) ^ δ := by
  have hm : 0 < 2 * k * J := Nat.mul_pos (Nat.mul_pos (by decide) hk) hJ
  filter_upwards [absorb h (C ^ J * 2 ^ (2 * k * J))] with n hn
  have h2 : 0 ≤ (2 : ℝ) ^ n := pow_nonneg zero_le_two _
  rw [Real.rpow_mul h2, Real.rpow_natCast, Real.rpow_natCast,
    ← pow_mul _ n H, mul_assoc, ← pow_add, Nat.mul_comm n H] at hn
  apply le_of_pow_le_pow_left₀ hJ.ne' (Real.rpow_nonneg h2 δ)
  apply le_trans _ hn
  rw [mul_pow, rent, ← pow_mul]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc _)
  apply pow_le_pow_right₀ one_le_two
  rw [show k * height k J (H * n) * 2 * J = (2 * k * J) * height k J (H * n) by ring,
    height, aligned hm]
  exact Nat.add_le_add_right (slack_le ..) _

theorem scale_valid {n : ℕ} {r : Request d} (h : Valid n r) :
    scale (n, r) ≤ 2 * 2 ^ n := by
  have h2 : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
  rw [two_mul]
  apply add_le_add h2
  change |coeff r| ≤ _
  unfold Valid at h
  split at h
  · exact h.trans h2
  · exact (abs_of_nonneg (zero_le_one.trans h.1)).le.trans h.2

theorem upgrade (hk : 0 < k) (hJ : 0 < J)
    (hp : 1 - H < -P) (hj : (H : ℝ) < δ * J) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (r : Request d), Valid n r → ∀ u,
      Quality k ((goal k J H).win (n, r)) (C * scale (n, r)) (target r) u →
      Good k P δ n r u := by
  have d0 : 0 ≤ 2 * (d : ℝ) := mul_nonneg zero_le_two (Nat.cast_nonneg _)
  filter_upwards [absorb hp (C * 2), absorb_rent hk hJ hj hc,
    absorb_rent hk hJ hj (mul_nonneg d0 hc)] with n hp h1 h2
  intro r hr u q
  have s0 := zero_le_one.trans (scale_ge (n, r))
  constructor
  · refine q.close.trans (le_trans ?_ hp)
    rw [Real.rpow_sub (pow_pos zero_lt_two _), Real.rpow_one, Real.rpow_natCast,
      div_eq_mul_inv, ← pow_mul, Nat.mul_comm n H, ← mul_assoc, mul_assoc C 2 ((2 : ℝ) ^ n)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (scale_valid hr) hc)
      ((goal k J H).win (n, r)).err_nn
  · intro i
    refine (q.bound i).trans ?_
    rw [mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 s0
  · intro i
    refine (Sp.norm_clm_inv_le _).trans
      ((mul_le_mul_of_nonneg_left (q.bound i) d0).trans ?_)
    rw [mul_comm C, mul_assoc (scale _), mul_left_comm, ← mul_assoc _ C]
    exact mul_le_mul_of_nonneg_left h2 s0

theorem solver (hk : 0 < k) (solve : ∀ J, k ≤ J → ∀ H, CanSolve d k J H)
    (P δ : ℝ) (hδ : 0 < δ) :
    Nonempty (Solver d k P δ) := by
  obtain ⟨H, hH⟩ := exists_nat_gt (P + 1)
  have hp : 1 - H < -P := by rwa [sub_lt_iff_lt_add, lt_neg_add_iff_add_lt]
  obtain ⟨J, hj⟩ := exists_nat_gt (max (H / δ) (k : ℝ))
  obtain ⟨hj, hk'⟩ := max_lt_iff.mp hj
  have hkJ := Nat.cast_lt.mp hk'
  obtain ⟨T, ⟨c, C, hC, u, h, ix⟩, he⟩ := solve J hkJ.le H
  refine ⟨c, fun n r => fit (c * (n + 1) ^ 2) none (u (n, r)), fun _ _ => length_fit .., ?_, ?_⟩
  · filter_upwards [upgrade (d := d) hk (hk.trans hkJ) hp
      ((div_lt_iff₀' hδ).mp hj) hC.le] with n hn
    intro r hr
    apply hn r hr
    rw [← he (n, r) hr]
    exact (h _).2.pad (h _).1
  · intro _ _ n r rn pn rr
    have ind := ix (i := fun a => (n a, r a)) ⟨rn, pn, rr⟩
    exact ind.fit (by nc) (.const _)

end OAI.MathematicalPhysics.NewtonianGravity.Three.SK

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.SK

open Filter NC Synth

variable {d k J H : ℕ}

/-! ## Signed binary digits -/

namespace Bin

def tick (F t : ℝ) (i : ℕ) : ℤ := ⌊2 ^ i * (t / (2 * F)) + 1 / 2⌋

def diff (F t : ℝ) (i : ℕ) : ℤ := tick F t (i + 1) - 2 * tick F t i

def digit (k J : ℕ) (t : ℝ) (i : ℕ) : Digit :=
  let z := diff (fee k J) t i
  (i, decide (z < 0), decide (z ≠ 0))

def part (F t : ℝ) (i : ℕ) : ℝ :=
  (tick F t i * (2 * F)) * (2 ^ i)⁻¹

theorem part_zero {t F : ℝ} (ht : |t| < F) : part F t 0 = 0 := by
  have hF := (abs_nonneg _).trans_lt ht
  have : tick F t 0 = 0 := by
    rw [tick, pow_zero, one_mul, Int.floor_eq_zero_iff]
    constructor <;> est [ht, hF]
  rw [part, this, Int.cast_zero, zero_mul, zero_mul]

theorem err (F t : ℝ) (i : ℕ) : |tick F t i - 2 ^ i * (t / (2 * F))| ≤ 1 / 2 := by
  rw [tick]
  generalize 2 ^ i * (t / (2 * F)) = x
  est [Int.floor_le (x + 1 / 2), Int.lt_floor_add_one (x + 1 / 2)]

theorem close {F : ℝ} (hF : 0 < F) (t : ℝ) (i : ℕ) :
    |part F t i - t| ≤ F * (2 ^ i)⁻¹ := by
  rw [part]
  have h2 := pow_pos (show (0 : ℝ) < 2 from zero_lt_two) i
  have hc : 0 < 2 * F := mul_pos zero_lt_two hF
  have e : (2 ^ i * (t / (2 * F))) * (2 * F) * (2 ^ i)⁻¹ = t := by
    rw [mul_assoc _ _ (2 * F), div_mul_cancel₀ _ hc.ne', mul_right_comm,
      mul_inv_cancel₀ h2.ne', one_mul]
  nth_rw 2 [← e]
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (inv_pos.mpr h2)]
  rw [mul_le_mul_iff_of_pos_right (inv_pos.mpr h2)]
  est [err F t i, hF]

theorem bound {F t : ℝ} (ht : |t| < F) (i : ℕ) : |part F t i| ≤ 2 * F := by
  have hF := (abs_nonneg _).trans_lt ht
  est [ht, hF, close hF t i, show (1 : ℝ) ≤ 2 ^ i from one_le_pow₀ one_le_two]

theorem diff_trichotomy (F t : ℝ) (i : ℕ) :
    diff F t i = -1 ∨ diff F t i = 0 ∨ diff F t i = 1 := by
  have h : |(diff F t i : ℝ)| < 2 := by
    rw [diff, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    have g := err F t (i + 1)
    rw [pow_succ', mul_assoc] at g
    est [err F t i, g]
  have : |diff F t i| < 2 := by exact_mod_cast h
  rw [abs_lt] at this
  omega

theorem step (k J) (t : ℝ) (i : ℕ) :
    value k J (digit k J t i) + part (fee k J) t i = part (fee k J) t (i + 1) := by
  have h : value k J (digit k J t i) =
      diff (fee k J) t i * (fee k J * ((2 : ℝ) ^ i)⁻¹) := by
    rcases diff_trichotomy (fee k J) t i with e | e | e <;> simp [digit, value, e]
  rw [h, diff, part, part, pow_succ, mul_inv, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  est

theorem runs_digit (k J) {α : Type} {C : Ctx α} {t} (ht : RunsQ .nc C t)
    {i} (hi : Runs .nc C i) (pi : C.Poly i) :
    Runs .nc C (fun a => digit k J (t a) (i a)) := by
  have h : Runs .nc C (fun a => diff (fee k J) (t a) (i a)) := by
    unfold diff tick
    nc
  simp only [digit]
  nc

end Bin

/-! ## Chaining -/

open Bin

def chain (len : ℕ) (f : ℕ → Word d) := (List.range len).flatMap f

theorem part_norm (r : Root d) {F t : ℝ} (ht : |t| < F) (i) :
    ‖(r.sp (part F t i)).clm‖ ≤ 1 + 2 * F :=
  (r.norm_clm_sp_le _).trans (add_le_add le_rfl (by rw [Real.norm_eq_abs]; exact bound ht i))

theorem chain_eval {len} (r : Root d) {t} (ht : |t| < (fee k J : ℝ))
    {f : ℕ → Word d} {B} (hb : 1 ≤ B)
    (hf : ∀ i < len, eval k (f i) = r.sp (value k J (digit k J t i)) ∧ Bound k (f i) B) :
    eval k (chain len f) = r.sp (part (fee k J) t len) ∧
      Bound k (chain len f) (B * (1 + 2 * fee k J)) := by
  induction len with
  | zero =>
    rw [part_zero ht, Root.sp_zero]
    exact ⟨rfl, Bound.nil (by est [hb])⟩
  | succ i ih =>
    rw [chain, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← chain]
    obtain ⟨h, g⟩ := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    obtain ⟨p, q⟩ := hf i i.lt_succ_self
    refine ⟨?_, g.append (by rw [h]; exact part_norm r ht i) q le_rfl⟩
    rw [eval_append, h, p, ← Root.sp_add, step]

theorem chain_quality (r : Root d) {t} (ht : |t| < (fee k J : ℝ))
    (s : Task d) {f : ℕ → Word d} {C : ℝ} (hc : 1 ≤ C)
    (hf : ∀ i < H * s.1, Quality k ((deep k J).win (digit k J t i)) C
      (r.sp (value k J (digit k J t i))) (f i)) :
    Quality k ((goal k J H).win s) (C * (1 + 2 * fee k J)) (r.sp t)
      (chain (H * s.1) f) := by
  have hF := (abs_nonneg _).trans_lt ht
  have hr := rent_ge k J (H * s.1)
  obtain ⟨eq, g⟩ := chain_eval r ht (one_le_mul_of_one_le_of_one_le hc hr)
    (fun i hi => ⟨(hf i hi).eval_eq rfl, (hf i hi).bound.mono
      (mul_le_mul_of_nonneg_left (rent_mono hi.le) (zero_le_one.trans hc))⟩)
  have cost : 1 + 2 * (fee k J : ℝ) ≤ C * (1 + 2 * (fee k J : ℝ)) := by est [hc]
  constructor
  · est [cost]
  · refine (r.norm_clm_sp_le _).trans ?_
    rw [Real.norm_eq_abs]
    est [ht, cost]
  · rw [eq]
    exact (part_norm r ht _).trans cost
  · rw [eq]
    refine (r.norm_clm_sp_sub_le ..).trans ?_
    rw [Real.norm_eq_abs]
    exact (Bin.close hF t _).trans
      (mul_le_mul_of_nonneg_right (by est [cost]) ((goal k J H).win s).err_nn)
  · rw [mul_right_comm]
    exact g

/-- Rational-valued exact computation on requests. -/
def Exact (t : Task d → ℝ) : Prop :=
  ∀ {α : Type} {C : Ctx α} {s}, Ready C s → RunsQ .nc C (fun a => t (s a))

structure Settings (d k J : ℕ) : Prop where
  dim : 2 ≤ d
  pos : 0 < k
  stages : k ≤ J

theorem Settings.fee_big (h : Settings d k J) : (2 : ℝ) ^ k < fee k J := by
  have hb : 2 ≤ 2 * k ^ 2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos h.pos)
  have : 2 ^ k < fee k J :=
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le h.stages)).trans_le
      (Nat.pow_le_pow_left hb _)
  exact_mod_cast this

/-- Bounded root synthesis. -/
theorem root (h : Settings d k J) (r : Root d) {t : Task d → ℝ}
    (ht : ∀ s, |t s| ≤ 2 ^ k) (rt : Exact t) :
    (goal k J H).Makes k (fun s => r.sp (t s)) := by
  obtain ⟨c, C, hC, u, hu, ix⟩ := deep_digit h.dim h.pos (h.pos.trans_le h.stages) r
  have C1 : 1 ≤ C := by simpa only [mul_one] using (hu default).2.one
  let len := fun s : Task d => H * s.1
  let block := fun s i => fit (c * (len s + 1)) none (u (digit k J (t s) i))
  refine ⟨c * (H + 1) ^ 2, C * (1 + 2 * fee k J), by est [hC],
    fun s => chain (len s) (block s), fun s => ⟨?_, ?_⟩, ?_⟩
  · have hlen : UniformBlocks (List.range (len s)) (block s) (c * (len s + 1)) :=
      fun _ _ => length_fit ..
    change ((List.range _).flatMap _).length ≤ c * (H + 1) ^ 2 * (s.1 + 1) ^ 2
    rw [hlen.length, List.length_range, mul_left_comm, mul_assoc c, ← mul_pow, sq]
    have le : len s + 1 ≤ (H + 1) * (s.1 + 1) := by
      rw [Nat.succ_mul, Nat.mul_succ]
      unfold len
      omega
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ((Nat.le_succ _).trans le) le)
  · beta_reduce
    rw [mul_one]
    apply chain_quality r ((ht s).trans_lt h.fee_big) s C1
    intro i hi
    obtain ⟨l, q⟩ := hu (digit k J (t s) i)
    rw [mul_one] at q
    exact q.pad (l.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hi.le)))
  · intro α D s hs
    change Ready D s at hs
    have rl := (Runs.const H).mul hs.size
    have pl := (IsPoly.const H).mul hs.poly
    have rc := (Runs.const c).mul (rl.add (.const 1))
    refine Index.flatMap_range_fit rl rc ?_
    intro β E p e i ri hi
    have dig := runs_digit k J ((rt hs).lift e) ri
      ((e.poly pl).mono (Eventually.of_forall fun a => (hi a).le))
    exact (ix dig).fit (rc.lift e) (.const _)

/-! ## Small squeezes -/

structure Small (k : ℕ) (v : Task d → ℝˣ) : Prop where
  bound (s) : |(v s : ℝ)| ≤ 2 ^ k
  back (s) : |(↑((v s)⁻¹) : ℝ)| ≤ 2 ^ k
  runs : Exact (fun s => (v s : ℝ))

theorem Small.inv {v : Task d → ℝˣ} (g : Small k v) :
    Small k (fun s => (v s)⁻¹) where
  bound := g.back
  back s := by rw [inv_inv]; exact g.bound s
  runs h := by
    simp only [Units.val_inv_eq_inv_val]
    exact (g.runs h).inv

section

variable (h : Settings d k J) (i : Fin d)
include h

theorem turn_back : (goal (d := d) k J H).Makes k (fun _ => (Sp.turn i)⁻¹) := by
  have neg (x : Axis d) := root (H := H) h (.long x) (t := fun _ => -1)
    (fun _ => by rw [abs_neg, abs_one]; exact one_le_pow₀ one_le_two)
    (fun _ => RunsQ.one.neg)
  have p := neg (.inr i)
  refine (p.mul ((neg (.inl i)).mul p)).congr (fun _ => ?_)
  rw [Sp.turn, Sp.rotate, inv_one, Units.val_one, mul_inv_rev, mul_inv_rev,
    Root.sp_neg, Root.sp_neg]

theorem squeeze_small {v : Task d → ℝˣ} (g : Small k v) :
    (goal k J H).Makes k (fun s => Sp.squeeze i (v s)) := by
  have p := root (H := H) h (.long (.inr i)) g.bound g.runs
  have q := root (H := H) h (.long (.inl i)) g.back g.inv.runs
  have rot : (goal k J H).Makes k (fun s => Sp.rotate i (v s)) := (p.mul q).mul p
  exact (rot.mul (turn_back h i)).congr (fun _ => by rw [Sp.rotate_eq, mul_inv_cancel_right])

theorem dilate_small {v : Task d → ℝˣ} (g : Small k v) (x : Axis d) :
    (goal k J H).Makes k (fun s => dilate x (v s)) := by
  cases x with
  | inl => exact squeeze_small h _ g
  | inr => exact squeeze_small h _ g.inv

end

/-! ## Large squeezes -/

theorem exact_coeff : Exact (fun s : Task d => coeff s.2) :=
  fun hr => RunsQ.of_raw hr.req.snd

def ratio (s : Task d) : ℝˣ :=
  Units.mk0 (max 1 (min (2 ^ s.1) (coeff s.2)))
    (zero_lt_one.trans_le (le_max_left ..)).ne'

theorem exact_ratio : Exact (fun s : Task d => (ratio s : ℝ)) :=
  fun h => RunsQ.one.max (((RunsQ.ofNat 2).pow h.size h.poly).min (exact_coeff h))

theorem ratio_ge (s : Task d) : 1 ≤ (ratio s : ℝ) := le_max_left ..

theorem ratio_le (s : Task d) : (ratio s : ℝ) ≤ 2 ^ s.1 :=
  max_le (one_le_pow₀ one_le_two) (min_le_left ..)

theorem ratio_scale (s : Task d) : (ratio s : ℝ) ≤ scale s :=
  max_le (scale_ge _) (le_trans (min_le_right ..)
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)))

def times (k : ℕ) (s : Task d) := Nat.log (2 ^ k) ⌊(ratio s : ℝ)⌋₊

def rest (k : ℕ) (s : Task d) := ratio s / two ^ (k * times k s)

theorem Ready.times {α : Type} {C : Ctx α} {s : α → Task d} (h : Ready C s) (k : ℕ) :
    Runs .nc C (fun a => times k (s a)) :=
  (Runs.const _).log (exact_ratio h).floor_nat

theorem low (s : Task d) : 2 ^ (k * times k s) ≤ (ratio s : ℝ) := by
  have h := ratio_ge s
  have hn : 1 ≤ ⌊(ratio s : ℝ)⌋₊ := Nat.le_floor (by rwa [Nat.cast_one])
  have hn' := Nat.pow_log_le_self (2 ^ k) (Nat.ne_of_gt hn)
  rw [times, pow_mul]
  refine le_trans ?_ (Nat.floor_le (zero_le_one.trans h))
  exact_mod_cast hn'

theorem high (hk : 0 < k) (s : Task d) :
    (ratio s : ℝ) < 2 ^ k * 2 ^ (k * times k s) := by
  have hb : 1 < 2 ^ k := Nat.one_lt_pow hk.ne' (by decide)
  have h := (Nat.floor_lt (zero_le_one.trans (ratio_ge s))).mp (Nat.lt_pow_succ_log_self hb _)
  rw [times, pow_mul, ← pow_succ']
  push_cast at h
  exact h

theorem exponent_le (s : Task d) : k * times k s ≤ s.1 :=
  (pow_le_pow_iff_right₀ one_lt_two).mp ((low s).trans (ratio_le s))

theorem rest_val (s : Task d) :
    (rest k s : ℝ) = ratio s / (2 ^ (k * times k s) : ℝ) := by
  rw [rest, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
  rfl

theorem rest_ge (s : Task d) : 1 ≤ (rest k s : ℝ) := by
  rw [rest_val, le_div_iff₀ (pow_pos zero_lt_two _), one_mul]
  exact low s

theorem rest_small (hk : 0 < k) : Small k (rest (d := d) k) where
  bound s := by
    rw [abs_of_nonneg (zero_le_one.trans (rest_ge s)), rest_val,
      div_le_iff₀ (pow_pos zero_lt_two _)]
    exact (high hk s).le
  back s := by
    rw [Units.val_inv_eq_inv_val, abs_inv, abs_of_nonneg (zero_le_one.trans (rest_ge s))]
    exact (inv_le_one_of_one_le₀ (rest_ge s)).trans (one_le_pow₀ one_le_two)
  runs h := by
    simp only [rest_val]
    exact (exact_ratio h).div ((RunsQ.ofNat 2).pow ((Runs.const k).mul (h.times k))
      (h.poly.mono (Eventually.of_forall fun _ => exponent_le _)))

theorem zoom_achieves (hk : 0 < k) (x : Axis d) :
    (goal (d := d) k J H).Achieves k scale (fun s => dilate x (two ^ (k * times k s))) := by
  refine ⟨1, 1, zero_lt_one, fun s => zoom x (times k s), fun s => ⟨?_, ?_⟩,
    fun h => index_zoom _ (Ready.times h k)⟩
  · rw [length_zoom, one_mul]
    change _ ≤ (s.1 + 1) ^ 2
    rw [sq]
    exact (Nat.le_mul_of_pos_left _ hk).trans ((exponent_le s).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
  · rw [one_mul]
    exact Quality.simple (scale_ge s) (eval_zoom ..)
      ((bound_zoom _ _).mono ((low s).trans (ratio_scale s)))

theorem squeeze (h : Settings d k J) (x : Axis d) :
    (goal (d := d) k J H).Achieves k scale (fun s => dilate x (ratio s)) := by
  refine ((zoom_achieves h.pos x).mul (dilate_small h (rest_small h.pos) x)).congr
    fun s => ?_
  rw [← dilate_mul, rest, mul_div_cancel]

/-! ## Finishing -/

def capped (s : Task d) := max (-1 : ℝ) (min 1 (coeff s.2))

theorem exact_capped : Exact (capped (d := d)) :=
  fun h => RunsQ.one.neg.max (RunsQ.one.min (exact_coeff h))

theorem capped_bound (s : Task d) : |capped s| ≤ 2 ^ k := by
  refine le_trans ?_ (one_le_pow₀ one_le_two)
  exact abs_le.mpr ⟨le_max_left .., max_le (by est) (min_le_left ..)⟩

def total (tag : Root d ⊕ Axis d) (s : Task d) : Sp d ℝ :=
  match tag with
  | .inl r => r.sp (capped s)
  | .inr x => dilate x (ratio s)

theorem canSolve (h : Settings d k J) : CanSolve d k J H := by
  refine ⟨fun s => total s.2.1 s, ?_, ?_⟩
  · have hd := h.dim
    let x₀ : Axis d := .inl ⟨0, by omega⟩
    refine Params.Achieves.finite (f := total) _ (.inr x₀)
      (fun hr => (Ready.req hr).fst) ?_
    rintro (r | x)
    · exact (root h r capped_bound exact_capped).relax scale_ge
    · exact squeeze h x
  · intro s valid
    unfold Valid at valid
    beta_reduce
    unfold total target
    revert valid
    cases s.2.1 with
    | inl =>
      dsimp only; intro valid
      obtain ⟨a, b⟩ := abs_le.mp valid
      rw [capped, min_eq_right b, max_eq_right a]
    | inr x =>
      dsimp only; intro valid
      rw [dite_eq_left (zero_lt_one.trans_le valid.1).ne']
      refine congrArg (dilate x) (Units.ext ?_)
      change max 1 (min _ (coeff s.2)) = coeff s.2
      rw [min_eq_right valid.2, max_eq_right valid.1]

public theorem contract : Contract :=
  fun _ _ hd hk => solver hk (fun _ h _ => canSolve ⟨hd, hk, h⟩)

end OAI.MathematicalPhysics.NewtonianGravity.Three.SK
