module

public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Pair
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Elementary pole calculations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

variable {K L : Type} [Field K] [Field L]

namespace Pair

variable {P : Pair K} {x y : K} {a b : P.k}

/-- Integral with residue `a`. -/
structure HasRes (P : Pair K) (x : K) (a : P.k) : Prop where
  int : x ∈ P.O
  eq : P.res ⟨x, int⟩ = a

namespace HasRes

theorem unique (h : P.HasRes x a) (h' : P.HasRes x b) : a = b :=
  h.eq.symm.trans h'.eq

theorem add (h : P.HasRes x a) (h' : P.HasRes y b) :
    P.HasRes (x + y) (a + b) := by
  rw [← h.eq, ← h'.eq]
  refine ⟨P.O.add_mem h.int h'.int, ?_⟩
  rw [← map_add]; rfl

theorem sub (h : P.HasRes x a) (h' : P.HasRes y b) :
    P.HasRes (x - y) (a - b) := by
  rw [← h.eq, ← h'.eq]
  refine ⟨P.O.sub_mem h.int h'.int, ?_⟩
  rw [← map_sub]; rfl

theorem mul (h : P.HasRes x a) (h' : P.HasRes y b) :
    P.HasRes (x * y) (a * b) := by
  rw [← h.eq, ← h'.eq]
  refine ⟨P.O.mul_mem h.int h'.int, ?_⟩
  rw [← map_mul]; rfl

theorem zero (P : Pair K) : P.HasRes 0 0 := ⟨P.O.zero_mem, map_zero P.res⟩

theorem one (P : Pair K) : P.HasRes 1 1 := ⟨P.O.one_mem, map_one P.res⟩

theorem t (P : Pair K) : P.HasRes P.t 0 := ⟨P.t_mem, P.res_t⟩

theorem ne (h : P.HasRes x a) (ha : a ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact ha (h.unique (.zero P))

theorem map (h : P.HasRes x a) {Q : Pair L} (f : PairHom P Q) :
    Q.HasRes (f.fieldMap x) (f.residue a) :=
  ⟨f.int_mem h.int, (f.compat ⟨x, h.int⟩).trans (congrArg _ h.eq)⟩

theorem cast (P : Pair K) (n : ℕ) : P.HasRes n n := by
  rw [← map_natCast P.O.subtype, ← map_natCast P.res]
  exact ⟨(n : P.O).property, rfl⟩

end HasRes

theorem hasRes (h : x ∈ P.O) : ∃ a, P.HasRes x a := ⟨_, h, rfl⟩

namespace HasRes

theorem inv_mem (h : P.HasRes x a) (ha : a ≠ 0) : x⁻¹ ∈ P.O :=
  P.inv_mem _ (h.eq.symm ▸ ha)

theorem inv (h : P.HasRes x a) (ha : a ≠ 0) : P.HasRes x⁻¹ a⁻¹ := by
  obtain ⟨b, hb⟩ := hasRes (h.inv_mem ha)
  have := hb.mul h
  rw [inv_mul_cancel₀ (h.ne ha)] at this
  rwa [← eq_inv_of_mul_eq_one_left (this.unique (.one P))]

theorem mul_zero (h : P.HasRes x 0) (hy : y ∈ P.O) : P.HasRes (x * y) 0 := by
  obtain ⟨b, hb⟩ := hasRes hy
  simpa only [zero_mul] using h.mul hb

end HasRes

variable {n : ℕ}

theorem res_self : P.HasRes (P.t * x) 0 ↔ x ∈ P.O := by
  refine ⟨fun h => ?_, fun hx => (HasRes.t P).mul_zero hx⟩
  have : P.t * x / P.t ∈ P.O := P.div_mem _ h.eq
  rwa [mul_div_cancel_left₀ _ P.t_ne] at this

theorem res_pow : P.HasRes (P.t ^ (n+1) * x) 0 ↔ P.t ^ n * x ∈ P.O := by
  rw [pow_succ', mul_assoc, res_self]

theorem vanish (hr : P.HasRes x 0) (hu : x⁻¹ ∈ P.O) : x = 0 := by
  by_contra hn
  have := hr.mul_zero hu
  rw [mul_inv_cancel₀ hn] at this
  exact zero_ne_one (this.unique (.one P))

theorem residue_lift (a : P.k) : ∃ x, P.HasRes x a := by
  obtain ⟨x, rfl⟩ := P.surj_res a
  exact ⟨x, x.2, rfl⟩

/-- Any leading term occurs at positive pole order. -/
theorem leading (n : ℕ) (a : P.k) :
    ∃ x ∈ P.A, P.HasRes (P.t ^ (n+1) * x) a := by
  obtain ⟨y, hy⟩ := residue_lift a
  obtain ⟨x, hx, h⟩ := P.fundamental (y / P.t ^ (n+1))
  refine ⟨x, hx, ?_⟩
  have hz := res_pow.mpr (P.O.mul_mem (P.O.pow_mem P.t_mem n) h)
  rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ P.t_ne)] at hz
  simpa only [sub_sub_cancel, sub_zero] using hy.sub hz

end Pair

namespace PairHom

variable {P : Pair K} {Q : Pair L} (f : PairHom P Q) {x : K}

/-- Integrality descends. -/
theorem int_descend (h : f.fieldMap x ∈ Q.O) : x ∈ P.O := by
  obtain ⟨n, hn⟩ := P.clear x
  induction n with
  | zero => rwa [pow_zero, one_mul] at hn
  | succ n ih =>
    obtain ⟨a, ha⟩ := Pair.hasRes hn
    have hx := ha.map f
    rw [map_mul, map_pow, f.map_t] at hx
    have hz := Pair.res_pow.mpr (Q.O.mul_mem (Q.O.pow_mem Q.t_mem n) h)
    have : a = 0 := (map_eq_zero f.residue).mp (hx.unique hz)
    exact ih (Pair.res_pow.mp (this ▸ ha))

theorem res_descend (h : Q.HasRes (f.fieldMap x) 0) : P.HasRes x 0 := by
  obtain ⟨a, ha⟩ := Pair.hasRes (f.int_descend h.int)
  have : a = 0 := (map_eq_zero f.residue).mp ((ha.map f).unique h)
  exact this ▸ ha

end PairHom

namespace Extension

variable {P : Pair K} (E : Extension P)

/-- Affine elements over base. -/
def Over (x : E.L) : Prop := ∃ a ∈ P.A, E.base.fieldMap a = x

/-- Residues over base. -/
def Old (x : E.Q.k) : Prop := ∃ a, E.base.residue a = x

variable {E}

theorem Old.cast_cancel {x : E.Q.k} {n : ℕ} (h : E.Old (n * x)) (hn : n ≠ 0) :
    E.Old x := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a / n, ?_⟩
  rw [map_div₀, ha, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]

theorem Old.fixed {x : E.Q.k} (h : E.Old x) (i : E.I) :
    (E.action i).residue x = x := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨y, hy⟩ := Pair.residue_lift a
  have := (hy.map E.base).map (E.action i)
  rw [E.fixed] at this
  exact this.unique (hy.map E.base)

theorem exists_new (E : Extension P) : ∃ x, ¬ E.Old x := by
  obtain ⟨x, hx⟩ := E.obstruction
  use x
  rintro ⟨a, rfl⟩
  obtain ⟨y, hy⟩ := Pair.residue_lift a
  obtain ⟨i, -, hi⟩ := hx _ (hy.map E.base).eq
  exact hi (E.fixed i y)

/-- An affine element agreeing with base up to an integral term is itself over base. -/
theorem over_approx {x : E.L} {a : K} (hx : x ∈ E.Q.A)
    (h : x - E.base.fieldMap a ∈ E.Q.O) : E.Over x := by
  obtain ⟨b, hb, hb'⟩ := P.fundamental a
  have := E.Q.O.add_mem h (E.base.int_mem hb')
  rw [map_sub, sub_add_sub_cancel] at this
  obtain ⟨c, hc, hc'⟩ :=
    E.constants (E.Q.A.sub_mem hx (E.base.affine_mem hb)) this
  exact ⟨c + b, P.A.add_mem hc hb, by rw [map_add, hc', sub_add_cancel]⟩

/-- Approximate one order better given a residue over base. -/
theorem Old.improve {x : E.Q.k} (h : E.Old x) (n : ℕ) {z : E.L}
    (hz : E.Q.HasRes (E.Q.t ^ (n+1) * z) x) :
    ∃ b, E.Q.t ^ n * (z - E.base.fieldMap b) ∈ E.Q.O := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, -, hb⟩ := Pair.leading n a
  have := hz.sub (hb.map E.base)
  rw [sub_self, map_mul, map_pow, E.base.map_t, ← mul_sub] at this
  exact ⟨b, Pair.res_pow.mp this⟩

end Extension

end OAI.ArithmeticGeometry.Langlands.PeriodRR
