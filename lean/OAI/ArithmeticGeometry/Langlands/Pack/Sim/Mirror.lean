module

public import OAI.ArithmeticGeometry.Langlands.Pack.Ground
public import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Residue mirror

Use moderate sequences at an auxiliary divergent horizon `H`, and
their residue field modulo negligible ones. Here we need the
construction for normed (not necessarily ordered) fields.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.Sim

open NumberTheory.Langlands
open Filter Real

abbrev fog := UFrame.omega.f

structure Horizon where
  H : ℕ → ℝ
  big : Tendsto H fog atTop

namespace Horizon

def standard : Horizon :=
  ⟨fun i ↦ i,tendsto_natCast_atTop_atTop.mono_left UFrame.omega_le_atTop⟩

variable {R : Type} [NormedRing R] (s : Horizon)

def Rate (x : ℕ → R) (a : ℝ) : Prop :=
  ∀ᶠ i in fog, ‖x i‖ ≤ exp (a*s.H i)

def Tame (x : ℕ → R) : Prop := ∃ a, s.Rate x a

def Slow (x : ℕ → R) : Prop := ∀ a : ℝ, 0 < a → s.Rate x a

def Tiny (x : ℕ → R) : Prop := ∀ a : ℝ, s.Rate x a

theorem positive : ∀ᶠ i in fog, 0 < s.H i := s.big.eventually (eventually_gt_atTop 0)

theorem mul_big {a : ℝ} (ha : 0 < a) : Tendsto (fun i ↦ a*s.H i) fog atTop :=
  s.big.const_mul_atTop ha

theorem slow_const (x : R) : s.Slow (fun _ ↦ x) := by
  intro a ha
  filter_upwards [(s.mul_big ha).eventually (eventually_ge_atTop ‖x‖)] with i hi
  linarith [add_one_le_exp (a*s.H i)]

variable {s} {x y : ℕ → R} {a b : ℝ}

theorem Rate.mono (h : s.Rate x a) (hab : a ≤ b) : s.Rate x b := by
  filter_upwards [h,s.positive] with i hi hp
  exact hi.trans (exp_le_exp.mpr (by gcongr))

theorem Rate.strict (h : s.Rate x a) (hab : a < b) :
    ∀ᶠ i in fog, ‖x i‖ < exp (b*s.H i) := by
  filter_upwards [h,s.positive] with i hi hp
  exact hi.trans_lt (exp_lt_exp.mpr ((mul_lt_mul_iff_left₀ hp).mpr hab))

theorem Rate.mul (h : s.Rate x a) (k : s.Rate y b) :
    s.Rate (fun i ↦ x i * y i) (a+b) := by
  filter_upwards [h,k] with i hi ki
  rw [add_mul,exp_add]
  exact (norm_mul_le ..).trans (mul_le_mul hi ki (norm_nonneg _) (exp_pos _).le)

theorem Rate.neg (h : s.Rate x a) : s.Rate (fun i ↦ -x i) a := by
  simpa only [Rate,norm_neg]

theorem Rate.add (h : s.Rate x a) (k : s.Rate y a) (hab : a < b) :
    s.Rate (fun i ↦ x i + y i) b := by
  filter_upwards [h,k,(s.mul_big (sub_pos.mpr hab)).eventually (eventually_ge_atTop 1)]
    with i hi ki gap
  calc
    _ ≤ exp (a*s.H i) + exp (a*s.H i) :=
      (norm_add_le _ _).trans (add_le_add hi ki)
    _ ≤ exp (a*s.H i) * exp 1 := by
      nlinarith [exp_pos (a*s.H i), add_one_le_exp 1]
    _ ≤ _ := by rw [← exp_add,exp_le_exp]; linarith

theorem Slow.tame (h : s.Slow x) : s.Tame x := ⟨_,h 1 zero_lt_one⟩

theorem Slow.add (h : s.Slow x) (k : s.Slow y) : s.Slow (fun i ↦ x i + y i) :=
  fun _ ha ↦ (h _ (half_pos ha)).add (k _ (half_pos ha)) (half_lt_self ha)

theorem Slow.mul (h : s.Slow x) (k : s.Slow y) : s.Slow (fun i ↦ x i * y i) :=
  fun a ha ↦ ((h _ (half_pos ha)).mul (k _ (half_pos ha))).mono (by linarith)

theorem Slow.neg (h : s.Slow x) : s.Slow (fun i ↦ -x i) :=
  fun _ ha ↦ (h _ ha).neg

theorem Tame.add (h : s.Tame x) (k : s.Tame y) : s.Tame (fun i ↦ x i + y i) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨_,(h.mono (le_max_left a b)).add (k.mono (le_max_right a b)) (lt_add_one _)⟩

theorem Tame.mul (h : s.Tame x) (k : s.Tame y) : s.Tame (fun i ↦ x i * y i) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨_,h.mul k⟩

theorem Tame.neg (h : s.Tame x) : s.Tame (fun i ↦ -x i) := by
  obtain ⟨a,h⟩ := h
  exact ⟨_,h.neg⟩

theorem Tiny.add (h : s.Tiny x) (k : s.Tiny y) : s.Tiny (fun i ↦ x i + y i) :=
  fun a ↦ (h _).add (k _) (sub_one_lt a)

theorem Tame.mul_tiny (h : s.Tame x) (k : s.Tiny y) : s.Tiny (fun i ↦ x i * y i) := by
  obtain ⟨a,h⟩ := h
  exact fun b ↦ (h.mul (k (b-a))).mono (by linarith)

theorem tiny_of_zero (s : Horizon) (h : ∀ᶠ i in fog, x i = 0) : s.Tiny x := by
  intro a
  filter_upwards [h] with i hi
  rw [hi,norm_zero]
  exact (exp_pos _).le

theorem Tiny.lt (h : s.Tiny x) (a : ℝ) :
    ∀ᶠ i in fog, ‖x i‖ < exp (a*s.H i) :=
  (h _).strict (sub_one_lt _)

theorem lower (h : ¬ s.Tiny x) :
    ∃ a, ∀ᶠ i in fog, exp (a*s.H i) < ‖x i‖ := by
  simpa only [Tiny, Rate, not_forall, ← Ultrafilter.eventually_not, not_le] using h

def ring (s : Horizon) (R : Type) [NormedRing R] : Subring (ℕ → R) where
  carrier := {x | s.Tame x}
  zero_mem' := (s.slow_const _).tame
  one_mem' := (s.slow_const _).tame
  add_mem' := Tame.add
  mul_mem' := Tame.mul
  neg_mem' := Tame.neg
end Horizon

/-- A residue field at the horizon. -/
structure Mirror (s : Horizon) (K F : Type) [NormedField K] [Field F] where
  proj : s.ring K →+* F
  onto : Function.Surjective proj
  ker : ∀ x, proj x = 0 ↔ s.Tiny (x : ℕ → K)

namespace Mirror

variable (s : Horizon) (K : Type) [NormedField K]

theorem exists_field : ∃ (F : Type) (_ : Field F), Nonempty (Mirror s K F) := by
  let I : Ideal (s.ring K) :=
    { carrier := {x | s.Tiny (x : ℕ → K)}
      zero_mem' := s.tiny_of_zero (Eventually.of_forall fun _ ↦ rfl)
      add_mem' := fun h k ↦ Horizon.Tiny.add h k
      smul_mem' := fun x _ h ↦ Horizon.Tame.mul_tiny x.property h }
  let pr := Ideal.Quotient.mk I
  have ker (x) : pr x = 0 ↔ s.Tiny (x : ℕ → K) := Ideal.Quotient.eq_zero_iff_mem
  have field : IsField (s.ring K ⧸ I) := by
    refine ⟨⟨pr 1, 0, fun h ↦ ?_⟩, mul_comm, ?_⟩
    · obtain ⟨i,hi⟩ := ((ker _).mp h).lt 0 |>.exists
      change ‖(1:K)‖ < _ at hi
      simp at hi
    · intro b hb
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨a,lo⟩ := Horizon.lower ((ker x).not.mp hb)
      have rate : s.Rate (fun i ↦ (x.val i)⁻¹) (-a) := by
        filter_upwards [lo] with i hi
        rw [norm_inv, neg_mul, exp_neg]
        simpa using one_div_le_one_div_of_le (exp_pos _) hi.le
      let y : s.ring K := ⟨_, show s.Tame _ from ⟨_,rate⟩⟩
      suffices e : pr x * pr y = 1 from ⟨_,e⟩
      rw [← map_mul, ← map_one pr, ← sub_eq_zero, ← map_sub, ker]
      apply s.tiny_of_zero
      filter_upwards [lo] with i hi
      change x.val i * (x.val i)⁻¹ - 1 = 0
      exact sub_eq_zero.mpr (mul_inv_cancel₀ (norm_pos_iff.mp ((exp_pos _).trans hi)))
  let := field.toField
  exact ⟨_,field.toField,⟨⟨pr,Ideal.Quotient.mk_surjective,ker⟩⟩⟩

variable {s K} {F : Type} [Field F] (M : Mirror s K F)

def Lifts (x : ℕ → K) (p : F) : Prop :=
  ∃ h : s.Tame x, M.proj ⟨x,h⟩ = p

theorem lift_exists (p : F) : ∃ x, M.Lifts x p := by
  obtain ⟨x,rfl⟩ := M.onto p
  exact ⟨x.val,x.property,rfl⟩

theorem lift_tame {x : ℕ → K} (h : s.Tame x) : ∃ p, M.Lifts x p :=
  ⟨M.proj ⟨x,h⟩, h, rfl⟩

def constMap : K →+* s.ring K where
  toFun x := ⟨fun _ ↦ x,(s.slow_const _).tame⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def incl : K →+* F := M.proj.comp constMap

theorem const_lifts (x : K) : M.Lifts (fun _ ↦ x) (M.incl x) :=
  ⟨(s.slow_const _).tame,rfl⟩

theorem zero_lifts : M.Lifts (fun _ ↦ 0) 0 := by simpa using M.const_lifts 0

theorem one_lifts : M.Lifts (fun _ ↦ 1) 1 := by simpa using M.const_lifts 1

namespace Lifts

variable {M} {x y : ℕ → K} {p q : F}

theorem tame (h : M.Lifts x p) : s.Tame x := h.choose

theorem zero (h : M.Lifts x p) : p = 0 ↔ s.Tiny x := by
  obtain ⟨_,rfl⟩ := h
  exact M.ker _

theorem nonzero (h : M.Lifts x p) (hp : p ≠ 0) : ∀ᶠ i in fog, x i ≠ 0 := by
  obtain ⟨a,lo⟩ := Horizon.lower (h.zero.not.mp hp)
  exact lo.mono fun _ hi ↦ norm_pos_iff.mp ((exp_pos _).trans hi)

theorem add (h : M.Lifts x p) (k : M.Lifts y q) :
    M.Lifts (fun i ↦ x i + y i) (p + q) := by
  obtain ⟨h,rfl⟩ := h
  obtain ⟨k,rfl⟩ := k
  exact ⟨h.add k,map_add M.proj ⟨x,h⟩ ⟨y,k⟩⟩

theorem mul (h : M.Lifts x p) (k : M.Lifts y q) :
    M.Lifts (fun i ↦ x i * y i) (p * q) := by
  obtain ⟨h,rfl⟩ := h
  obtain ⟨k,rfl⟩ := k
  exact ⟨h.mul k,map_mul M.proj ⟨x,h⟩ ⟨y,k⟩⟩

theorem neg (h : M.Lifts x p) : M.Lifts (fun i ↦ -x i) (-p) := by
  obtain ⟨h,rfl⟩ := h
  exact ⟨h.neg,map_neg M.proj ⟨x,h⟩⟩

theorem sub (h : M.Lifts x p) (k : M.Lifts y q) :
    M.Lifts (fun i ↦ x i - y i) (p - q) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem eq (h : M.Lifts x p) (k : M.Lifts y q) :
    p = q ↔ s.Tiny (fun i ↦ x i - y i) := by
  rw [← sub_eq_zero]; exact (h.sub k).zero

theorem sum {X : Type} {x : X → ℕ → K} {p : X → F}
    (h : ∀ j, M.Lifts (x j) (p j)) (t : Finset X) :
    M.Lifts (fun i ↦ ∑ j ∈ t, x j i) (∑ j ∈ t, p j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using M.zero_lifts
  | @insert j t ne ih =>
    simp_rw [Finset.sum_insert ne]
    exact (h j).add ih

end Lifts
end Mirror
end OAI.ArithmeticGeometry.Langlands.Pack.Sim

/-! The low-rational subfield and slow integer lifts. -/

namespace OAI.ArithmeticGeometry.Langlands.Pack.Sim

open Filter Finset Real

variable {K : Type} [NormedField K] {s : Horizon}

theorem Horizon.Slow.cast {z : ℕ → ℤ} (h : s.Slow z) :
    s.Slow (fun i ↦ (z i : K)) := by
  intro a ha
  filter_upwards [h a ha] with i hi
  have : ‖(z i : K)‖ ≤ ‖z i‖ := by simpa using norm_zsmul_le (z i) (1 : K)
  exact this.trans hi

/-- Inverse norm bound for slow integers (including the inverse of zero). -/
theorem Horizon.Slow.inv_cast [Ground K] {z : ℕ → ℤ} (h : s.Slow z) :
    s.Slow (fun i ↦ (z i : K)⁻¹) := by
  intro a ha
  filter_upwards [h a ha] with i hi
  apply le_trans _ hi
  rw [norm_inv]
  by_cases e : z i = 0
  · simp [e]
  have hp : 0 < ‖z i‖ := norm_pos_iff.mpr e
  have hb : 1 ≤ ‖(z i : K)‖ * ‖z i‖ := Ground.bound _ e
  have hk : 0 < ‖(z i : K)‖ := by nlinarith
  exact (inv_le_iff_one_le_mul₀ hk).mpr (by rwa [mul_comm])

namespace Mirror

variable {F : Type} [Field F] (M : Mirror s K F)

/-- Integer lift. -/
structure Pen (z : ℕ → ℤ) (p : F) : Prop where
  slow : s.Slow z
  lifts : M.Lifts (fun i ↦ z i) p

theorem pen_zero : M.Pen (fun _ ↦ 0) 0 :=
  ⟨s.slow_const _,by simpa using M.zero_lifts⟩

theorem pen_one : M.Pen (fun _ ↦ 1) 1 :=
  ⟨s.slow_const _,by simpa using M.one_lifts⟩

namespace Pen

variable {M} {z w : ℕ → ℤ} {p q : F}

theorem add (h : M.Pen z p) (k : M.Pen w q) :
    M.Pen (fun i ↦ z i + w i) (p + q) :=
  ⟨h.slow.add k.slow,by simpa only [Int.cast_add] using h.lifts.add k.lifts⟩

theorem mul (h : M.Pen z p) (k : M.Pen w q) :
    M.Pen (fun i ↦ z i * w i) (p * q) :=
  ⟨h.slow.mul k.slow,by simpa only [Int.cast_mul] using h.lifts.mul k.lifts⟩

theorem neg (h : M.Pen z p) : M.Pen (fun i ↦ -z i) (-p) :=
  ⟨h.slow.neg,by simpa only [Int.cast_neg] using h.lifts.neg⟩

theorem sub (h : M.Pen z p) (k : M.Pen w q) :
    M.Pen (fun i ↦ z i - w i) (p - q) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {X : Type} {z : X → ℕ → ℤ} {p : X → F}
    (h : ∀ j, M.Pen (z j) (p j)) (t : Finset X) :
    M.Pen (fun i ↦ ∑ j ∈ t, z j i) (∑ j ∈ t, p j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using M.pen_zero
  | @insert j t ne ih =>
    simp_rw [sum_insert ne]
    exact (h j).add ih

theorem nonzero (h : M.Pen z p) (hp : p ≠ 0) :
    ∀ᶠ i in fog, z i ≠ 0 := by
  filter_upwards [h.lifts.nonzero hp] with i hi
  intro e; exact hi (by rw [e,Int.cast_zero])

theorem vanishes [Ground K] (h : M.Pen z p) (hp : p = 0) :
    ∀ᶠ i in fog, z i = 0 := by
  have tiny := h.lifts.zero.mp hp
  filter_upwards [tiny.lt (-1), h.slow 1 zero_lt_one] with i hi hwidth
  by_contra ne
  have gap : ‖(z i : K)‖ * ‖z i‖ < 1 := by
    apply lt_of_lt_of_eq (mul_lt_mul hi hwidth (norm_pos_iff.mpr ne) (exp_pos _).le)
    rw [← exp_add]; simp
  exact not_le_of_gt gap (Ground.bound _ ne)

theorem equal [Ground K] (h : M.Pen z p) (k : M.Pen w q) (e : p = q) :
    ∀ᶠ i in fog, z i = w i := by
  simpa only [sub_eq_zero] using (h.sub k).vanishes (sub_eq_zero.mpr e)
end Pen

def ink : Subring F where
  carrier := {p | ∃ z, M.Pen z p}
  zero_mem' := ⟨_,M.pen_zero⟩
  one_mem' := ⟨_,M.pen_one⟩
  add_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_,h.add k⟩
  mul_mem' := by rintro _ _ ⟨_,h⟩ ⟨_,k⟩; exact ⟨_,h.mul k⟩
  neg_mem' := by rintro _ ⟨_,h⟩; exact ⟨_,h.neg⟩

/-- Low-rational field. -/
def low : Subfield F := Subfield.closure (M.ink : Set F)

theorem ink_low {p : F} (hp : p ∈ M.ink) : p ∈ M.low := Subfield.subset_closure hp

theorem realize {z : ℕ → ℤ} (h : s.Slow z) :
    ∃ p : M.low, M.Pen z p := by
  obtain ⟨p,hp⟩ := M.lift_tame h.cast.tame
  have t : M.Pen z p := ⟨h,hp⟩
  exact ⟨⟨p,M.ink_low ⟨_,t⟩⟩,t⟩

theorem denominator (p : M.low) :
    ∃ d ∈ M.ink, d ≠ 0 ∧ d * (p : F) ∈ M.ink := by
  rcases p with ⟨p,hp⟩
  rw [low,Subfield.mem_closure_iff,Subring.closure_eq] at hp
  obtain ⟨y,hy,z,hz,rfl⟩ := hp
  by_cases e : z = 0
  · exact ⟨1,M.ink.one_mem,one_ne_zero,by simp [e]⟩
  · exact ⟨z,hz,e, by simpa [mul_div_cancel₀ _ e] using hy⟩

theorem common {X : Type} [Fintype X] (p : X → M.low) :
    ∃ d : M.low, d ≠ 0 ∧ (d : F) ∈ M.ink ∧ ∀ i, ((d * p i : M.low) : F) ∈ M.ink := by
  classical
  choose a ha ne clear using fun i ↦ M.denominator (p i)
  have mem (t : Finset X) : (∏ i ∈ t, a i) ∈ M.ink :=
    prod_mem (fun i _ ↦ ha i)
  let d : M.low := ⟨∏ i, a i,M.ink_low (mem _)⟩
  have dn : (d:F) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ ne i
  refine ⟨d,fun e ↦ dn (by simp [e]),mem _,fun i ↦ ?_⟩
  change (∏ j, a j) * (p i : F) ∈ M.ink
  rw [← prod_erase_mul _ _ (mem_univ i), mul_assoc]
  exact M.ink.mul_mem (mem _) (clear i)

def slowRing : Subring F where
  carrier := {p | ∃ x, s.Slow x ∧ M.Lifts x p}
  zero_mem' := ⟨_,s.slow_const _,M.zero_lifts⟩
  one_mem' := ⟨_,s.slow_const _,M.one_lifts⟩
  add_mem' := by rintro _ _ ⟨_,h,a⟩ ⟨_,k,b⟩; exact ⟨_,h.add k,a.add b⟩
  mul_mem' := by rintro _ _ ⟨_,h,a⟩ ⟨_,k,b⟩; exact ⟨_,h.mul k,a.mul b⟩
  neg_mem' := by rintro _ ⟨_,h,a⟩; exact ⟨_,h.neg,a.neg⟩

theorem incl_slowRing (x : K) : M.incl x ∈ M.slowRing := ⟨_,s.slow_const _,M.const_lifts _⟩

theorem low_slowRing [Ground K] (p : M.low) : (p:F) ∈ M.slowRing := by
  obtain ⟨d,⟨z,hz⟩,ne,y,hy⟩ := M.denominator p
  obtain ⟨q,hq⟩ := M.lift_tame hz.slow.inv_cast.tame
  have eq : q*d = 1 := by
    rw [(hq.mul hz.lifts).eq M.one_lifts]
    apply s.tiny_of_zero
    filter_upwards [hz.lifts.nonzero ne] with i hi
    rw [inv_mul_cancel₀ hi, sub_self]
  rw [← one_mul (p:F), ← eq, mul_assoc]
  exact M.slowRing.mul_mem ⟨_,hz.slow.inv_cast,hq⟩ ⟨_,hy.slow.cast,hy.lifts⟩

end Mirror
end OAI.ArithmeticGeometry.Langlands.Pack.Sim

namespace OAI.ArithmeticGeometry.Langlands.Pack.Sim.Mirror

theorem char_zero {K F : Type} [NormedField K] [CharZero K] [Field F]
    {s : Horizon} (M : Mirror s K F) : CharZero F :=
  ⟨fun m n e ↦ by
    rw [← map_natCast M.incl m, ← map_natCast M.incl n] at e
    exact_mod_cast M.incl.injective e⟩

end OAI.ArithmeticGeometry.Langlands.Pack.Sim.Mirror
