module
public import OAI.NumberTheory.RankCircuits.W.Depth

/-! # Unilateral ghost arithmetic -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk
open OAI.NumberTheory.RankCircuits
variable {p : Nat.Primes} {A B : Type*} [CommRing A] [CommRing B]
namespace Coil

/-- A graded family of additive sets. -/
structure Layers (L : ℝ → A → Prop) : Prop where
  zero (c) : L c 0
  one : L 0 1
  add {c x y} : L c x → L c y → L c (x+y)
  neg {c x} : L c x → L c (-x)
  mul {c d x y} : L c x → L d y → L (c+d) (x*y)

namespace Layers
variable {L : ℝ → A → Prop} (h : Layers L) {c : ℝ} {x y : A}
include h

lemma sub (hx : L c x) (hy : L c y) : L c (x-y) :=
  sub_eq_add_neg x y ▸ h.add hx (h.neg hy)

lemma pow (hx : L c x) (n : ℕ) : L (n*c) (x^n) := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => simpa [pow_succ,add_mul] using h.mul ih hx

lemma natCast (n : ℕ) : L 0 n := by
  induction n with
  | zero => simpa using h.zero 0
  | succ n ih => simpa using h.add ih h.one

lemma scale (hx : L c x) (n : ℕ) : L c (n*x) := by simpa using h.mul (h.natCast n) hx

lemma sum {ι : Type*} {s : Finset ι} {f : ι → A} (hx : ∀ i ∈ s, L c (f i)) :
    L c (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => h.add) (h.zero c) hx

end Layers


def tail (x : ℕ → A) (n : ℕ) := x (n+1)

variable (p)

def tick (a : A) (n : ℕ) := a ^ (p.val ^ n)

@[simp] lemma tick_zero (a : A) : tick p a 0 = a := by simp [tick]

def V (x : ℕ → A) : ℕ → A
  | 0 => 0
  | n+1 => p.val * x n

variable [Algebra (Cp p) A] [Algebra (Cp p) B]

def step (x : ℕ → A) := (p.val : Cp p)⁻¹ • (tail x - x ^ p.val)

def strip (x : ℕ → A) := (p.val : Cp p)⁻¹ • tail x

local notation "q" => (p.val : ℝ)

def Prec (L : ℝ → A → Prop) : ℕ → ℝ → (ℕ → A) → Prop
  | 0, _, _ => True
  | k+1, c, x => L c (x 0) ∧ Prec L k (q*c) (step p x)

lemma step_apply (x : ℕ → A) (n) :
    step p x n = (p.val : Cp p)⁻¹ • (x (n+1) - x n ^ p.val) := rfl

lemma strip_apply (x : ℕ → A) (n) :
    strip p x n = (p.val : Cp p)⁻¹ • x (n+1) := rfl

lemma map_step (φ : A →ₐ[Cp p] B) (x : ℕ → A) :
    φ ∘ step p x = step p (φ ∘ x) := by ext; simp [step_apply]

lemma map_tick (φ : A →ₐ[Cp p] B) (x : A) :
    φ ∘ tick p x = tick p (φ x) := by ext; simp [tick]


lemma map_strip (φ : A →ₐ[Cp p] B) (x : ℕ → A) :
    φ ∘ strip p x = strip p (φ ∘ x) := by ext; simp [strip_apply]

lemma V_strip (x : ℕ → A) (h : x 0 = 0) : V p (strip p x) = x := by
  funext n
  cases n with
  | zero => exact h.symm
  | succ n =>
    rw [V, strip_apply, ← map_natCast (algebraMap (Cp p) A),
      ← Algebra.smul_def, smul_inv_smul₀ (W.p_unit p).ne_zero]

lemma step_spec (x : ℕ → A) :
    (p.val : ℕ → A) * step p x = tail x - x ^ p.val := by
  rw [step, ← map_natCast (algebraMap (Cp p) (ℕ → A)), ← Algebra.smul_def,
    smul_inv_smul₀ (W.p_unit p).ne_zero]

lemma step_zero : step p (0 : ℕ → A) = 0 := by
  ext; simp [step_apply,p.prop.ne_zero]

lemma step_one : step p (1 : ℕ → A) = 0 := by ext; simp [step_apply]

lemma step_tick (x : A) : step p (tick p x) = 0 := by ext; simp [step_apply,tick,pow_succ,pow_mul]

def defect (x y : ℕ → A) :=
  ∑ i ∈ Finset.Ioo 0 p.val, x ^ i * y ^ (p.val - i) *
    ((p.val.choose i / p.val : ℕ) : ℕ → A)

lemma step_add (x y : ℕ → A) :
    step p (x+y) = step p x + step p y - defect p x y := by
  apply (W.p_unit_alg p _).mul_right_inj.mp
  rw [step_spec,mul_sub,mul_add,step_spec,step_spec,add_pow_prime_eq' p.prop]
  rw [show tail (x+y) = tail x + tail y by rfl, defect]
  ring


lemma step_mul (x y : ℕ → A) :
    step p (x*y) = step p x * tail y + x ^ p.val * step p y := by
  apply (W.p_unit_alg p _).mul_right_inj.mp
  rw [step_spec, mul_add, ← mul_assoc, step_spec,
    mul_left_comm (p.val : ℕ → A) (x ^ p.val), step_spec,
    show tail (x*y) = tail x * tail y by rfl, mul_pow]
  ring

variable {p} {L : ℝ → A → Prop} {k : ℕ} {x y : ℕ → A} {c : ℝ}

lemma prec_succ : Prec p L (k+1) c x ↔ L c (x 0) ∧ Prec p L k (q*c) (step p x) := Iff.rfl

lemma Prec.head (hx : Prec p L (k+1) c x) : L c (x 0) := hx.1

lemma Prec.prev (hx : Prec p L (k+1) c x) : Prec p L k c x := by
  induction k generalizing c x with
  | zero => trivial
  | succ k ih => exact ⟨hx.1,ih hx.2⟩

lemma Prec.mono (h : ∀ a b x, a ≤ b → L b x → L a x)
    (hx : Prec p L k c x) {d} (hd : d ≤ c) : Prec p L k d x := by
  induction k generalizing c d x with
  | zero => trivial
  | succ k ih => exact ⟨h _ _ _ hd hx.1,ih hx.2 (mul_le_mul_of_nonneg_left hd (by positivity))⟩


variable (p) in
lemma Layers.prec (h : Layers L) (k : ℕ) : Layers (Prec p L k) := by
  induction k with
  | zero => constructor <;> intros <;> trivial
  | succ k ih =>
    have defct {c x y} (hx : Prec p L k c x) (hy : Prec p L k c y) :
        Prec p L k (q*c) (defect p x y) := by
      refine ih.sum fun i hi => ?_
      have g := ih.mul (ih.mul (ih.pow hx i) (ih.pow hy (p.val-i)))
        (ih.natCast (p.val.choose i / p.val))
      rwa [add_zero, ← add_mul, ← Nat.cast_add,
        Nat.add_sub_of_le (Finset.mem_Ioo.mp hi).2.le] at g
    constructor
    · intro c; exact ⟨h.zero c,by rw [step_zero]; exact ih.zero _⟩
    · exact ⟨h.one,by rw [step_one]; exact ih.zero _⟩
    · intro c x y hx hy
      exact ⟨h.add hx.1 hy.1,by
        rw [step_add]
        exact ih.sub (ih.add hx.2 hy.2) (defct hx.prev hy.prev)⟩
    · intro c x hx
      have e := step_add p x (-x)
      rw [add_neg_cancel,step_zero] at e
      have ee : step p (-x) = defect p x (-x) - step p x := by
        rw [eq_sub_iff_add_eq,add_comm]; exact sub_eq_zero.mp e.symm
      exact ⟨h.neg hx.1, ee.symm ▸ ih.sub (defct hx.prev (ih.neg hx.prev)) hx.2⟩

    · intro c d x y hx hy
      have ty : Prec p L k (q*d) (tail y) := by
        simpa only [step_spec,sub_add_cancel] using ih.add (ih.scale hy.2 p.val) (ih.pow hy.prev p.val)
      refine ⟨h.mul hx.1 hy.1,?_⟩
      rw [step_mul, mul_add]
      exact ih.add (ih.mul hx.2 ty) (ih.mul (ih.pow hx.prev p.val) hy.2)

variable (p) in
lemma Layers.prec_tick (h : Layers L) (k) {a} (ha : L c a) : Prec p L k c (tick p a) := by
  cases k
  · trivial
  rw [prec_succ,tick_zero,step_tick]
  exact ⟨ha,(h.prec ..).zero _⟩


variable (p) in
lemma step_v (x : ℕ → A) :
    step p (V p x) = x - (p.val : ℕ → A) ^ (p.val-2) * V p (x ^ p.val) := by
  apply (W.p_unit_alg p _).mul_right_inj.mp
  rw [step_spec, mul_sub, show tail (V p x) = p.val * x by ext; simp [tail,V]]
  congr 1
  funext n
  cases n with
  | zero => simp [V,p.prop.ne_zero]
  | succ n =>
    simp only [Pi.pow_apply,V,mul_pow,Pi.mul_apply,Pi.natCast_apply]
    rw [← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_succ, Nat.sub_add_cancel p.prop.two_le]


lemma Layers.prec_v (h : Layers L) :
    Prec p L (k+1) c (V p x) ↔ Prec p L k (q*c) x := by
  induction k generalizing c x with
  | zero => exact ⟨fun _ => trivial,fun _ => ⟨h.zero _,trivial⟩⟩
  | succ k ih =>
    have corr (hx : Prec p L k (q*c) x) :
        Prec p L (k+1) (q*c) ((p.val : ℕ → A) ^ (p.val-2) * V p (x ^ p.val)) := by
      rw [← Nat.cast_pow]
      exact (h.prec ..).scale (ih.mpr ((h.prec ..).pow hx p.val)) _
    constructor
    · intro hx
      have d := hx.2
      rw [step_v] at d
      simpa using (h.prec ..).add d (corr (ih.mp hx.prev))
    · intro hx
      exact ⟨h.zero _, by rw [step_v]; exact (h.prec ..).sub hx (corr hx.prev)⟩

lemma Layers.prec_strip (h : Layers L) (hx : x 0 = 0) :
    Prec p L k (q*c) (strip p x) ↔ Prec p L (k+1) c x := by
  rw [← h.prec_v, V_strip p x hx]


variable (p) in
/-- Update after splitting the head. -/
def nextSeq (x : ℕ → A) (a b : A) := strip p (x - (tick p a + tick p b))

variable (p) in
lemma map_next (φ : A →ₐ[Cp p] B) (x : ℕ → A) (a b) :
    φ ∘ nextSeq p x a b = nextSeq p (φ ∘ x) (φ a) (φ b) := by
  unfold nextSeq
  rw [map_strip, ← map_tick, ← map_tick]
  congr 1; ext; simp

lemma Layers.prec_next (h : Layers L) {a b} (e : x 0 = a+b)
    (hx : Prec p L (k+1) c x) (ha : L c a) (hb : L c b) :
    Prec p L k (q*c) (nextSeq p x a b) := by
  rw [nextSeq, h.prec_strip (by simp [e])]
  exact (h.prec ..).sub hx ((h.prec ..).add (h.prec_tick _ _ ha) (h.prec_tick _ _ hb))

lemma prec_steps : Prec p L k c x ↔
    ∀ n < k, L (q^n * c) ((step p)^[n] x 0) := by
  induction k generalizing c x with
  | zero => simp [Prec]
  | succ k ih =>
    rw [prec_succ,ih]
    constructor
    · rintro ⟨h,g⟩ (_|n) hn
      · simpa
      · rw [pow_succ,mul_assoc,Function.iterate_succ_apply]
        exact g n (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun n hn => ?_⟩
      rw [← mul_assoc, ← pow_succ, ← Function.iterate_succ_apply]
      exact h _ (by omega)



variable {A : Type*} [NormedCommRing A] [WBase A]
open Real (exp)

def Height (c : ℝ) (a : A) : Prop := ‖a‖ ≤ exp (-c)

lemma layers_deep : Layers (Height (A:=A)) where
  zero _ := by simp [Height,(Real.exp_pos _).le]
  one := by simpa [Height] using (WBase.one_le (A:=A))
  add hx hy := (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  neg hx := by simpa [Height]
  mul hx hy := by
    rw [Height, neg_add, Real.exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le)

variable [NormedAlgebra (Cp p) A]

def ghosts (j : ℤ) (a : W p A) (n : ℕ) := W.ghost (j+n) a

lemma step_ghosts (j : ℤ) (a : W p A) :
    step p (ghosts j a) = ghosts (j+1) (W.D a) := by
  funext n
  rw [step_apply]
  simp only [ghosts,W.ghost_eq,W.seq_D]
  rw [show j + n = j + 1 + n + -1 by omega, show j + (↑(n+1) : ℤ) = j+1+n by omega]
  rfl


lemma iter_ghosts (j : ℤ) (a : W p A) (n : ℕ) :
    (step p)^[n] (ghosts j a) 0 = W.ghost (j+n) (W.D^[n] a) := by
  induction n generalizing j a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, step_ghosts, ih,
      show (j+1) + n = j + (n+1:ℕ) by omega,
      Function.iterate_succ_apply]

lemma precise_ghosts {j : ℤ} {a : W p A}
    (hj : ∀ i : ℕ, i < k → q^(j+i) * c ≤ Real.log q) :
    Prec p Height k (q^j * c) (ghosts j a) ↔ W.Deep k c a := by
  rw [prec_steps,W.deep_iff]
  refine forall_congr' fun n => forall_congr' fun hn => ?_
  rw [iter_ghosts,W.high_ghost (hj n hn), zpow_add₀ (W.q_pos p).ne', zpow_natCast,
    ← mul_assoc,mul_comm (q^n)]
  rfl

lemma ghosts_prec_zero (k : ℕ) (j : ℤ) (a : W p A) :
    Prec p Height k 0 (ghosts j a) := by
  rw [prec_steps]
  intro n _
  rw [Height,mul_zero, neg_zero, Real.exp_zero,iter_ghosts]
  exact W.norm_ghost_le ..
