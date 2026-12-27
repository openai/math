module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Arithmetic of the quadratic lattice
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

namespace Braid

abbrev L := QuadraticAlgebra ℤ (-2) (-1)

abbrev Turn (F : Type*) [CommRing F] := {r : F // r^2 + r + 2 = 0}

variable {F : Type*} [CommRing F]

def rd (r : Turn F) : L →+* F :=
  (QuadraticAlgebra.lift ⟨r.val, by
    simp only [zsmul_eq_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_one]
    linear_combination r.property⟩).toRingHom

theorem rd_eq (r : Turn F) (x : L) :
    rd r x = x.re + x.im * r.val := by
  simp [rd,zsmul_eq_mul]

def eb : L →+* ℂ := rd ⟨root,root_sq⟩

variable (x : L)

theorem eb_eq : eb x = x.re + x.im * root := rd_eq ..

theorem eb_re : (eb x).re = x.re - x.im / 2 := by
  simp [eb_eq,root_re]; ring

theorem eb_im : (eb x).im = x.im * (√7 / 2) := by
  simp [eb_eq,root_im]

theorem eb_inj : Function.Injective eb := by
  rw [injective_iff_map_eq_zero]
  intro x h
  have i : x.im = 0 := by simpa [eb_im] using congrArg Complex.im h
  have r : x.re = 0 := by simpa [eb_re,i] using congrArg Complex.re h
  exact QuadraticAlgebra.ext r i

theorem eb_star : eb (star x) = conj (eb x) := by
  apply Complex.ext
  · simp [eb_re]; ring
  · simp [eb_im]

def wt (x : L) : ℕ := x.norm.toNat

theorem wt_cast : (wt x : ℤ) = x.norm := by
  rw [wt,Int.toNat_of_nonneg]
  rw [QuadraticAlgebra.norm_def]
  nlinarith [sq_nonneg (x.re-x.im),sq_nonneg x.re,sq_nonneg x.im]

theorem wt_mul (y : L) : wt (x*y) = wt x * wt y := by
  apply (Nat.cast_injective (R := ℤ))
  rw [Nat.cast_mul,wt_cast,wt_cast,wt_cast,map_mul]

theorem wt_neg : wt (-x) = wt x := by simp [wt]
theorem wt_cast_nat (n : ℕ) : wt n = n^2 := by
  rw [wt,QuadraticAlgebra.norm_natCast, ← Nat.cast_pow, Int.toNat_natCast]

theorem wt_zero : wt 0 = 0 := by simp [wt]
theorem wt_one : wt 1 = 1 := by simp [wt]

theorem wt_quad : (wt x : ℤ) = x.re^2 - x.re*x.im + 2*x.im^2 := by
  rw [wt_cast,QuadraticAlgebra.norm_def]
  ring

theorem wt_in : (wt x : L) = x*star x := by
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, ← wt_cast,map_natCast]

theorem wt_rd (r : Turn F) : (wt x : F) = rd r x * rd r (star x) := by
  rw [← map_mul, ← wt_in,map_natCast]

theorem wt_eb : (wt x : ℝ) = ‖eb x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.sq_norm, ← Complex.mul_conj, ← eb_star, ← map_mul,
      ← wt_in,map_natCast,Complex.ofReal_natCast]

theorem wt_eq_zero : wt x = 0 ↔ x = 0 := by
  rw [← Nat.cast_eq_zero (R := ℝ),wt_eb,sq_eq_zero_iff,norm_eq_zero]
  exact (map_eq_zero_iff _ eb_inj)

variable {x}

theorem wt_pos (h : x ≠ 0) : 0 < wt x := Nat.pos_of_ne_zero ((wt_eq_zero x).not.mpr h)

theorem eb_ne (h : x ≠ 0) : eb x ≠ 0 := (map_eq_zero_iff _ eb_inj).not.mpr h

theorem cancel (h : x ≠ 0) : Function.Injective (x * ·) := by
  intro y z k
  apply eb_inj
  apply mul_left_cancel₀ (eb_ne h)
  rw [← map_mul, ← map_mul]
  exact congrArg eb k

theorem cancel_wt (h : 0 < wt x) : Function.Injective (x * ·) :=
  cancel ((wt_eq_zero _).not.mp h.ne')

theorem dvd_nat {p : ℕ} :
    (p : L) ∣ x ↔ (p : ℤ) ∣ x.re ∧ (p : ℤ) ∣ x.im := by
  constructor
  · rintro ⟨y,rfl⟩
    simp
  · rintro ⟨⟨a,h⟩,⟨b,g⟩⟩
    exact ⟨⟨a,b⟩,by ext <;> simp [h,g]⟩

theorem wt_eq_one (h : wt x = 1) : x = 1 ∨ x = -1 := by
  have e := wt_quad x
  rw [h,Nat.cast_one] at e
  have i : x.im^2 < 1 := by nlinarith [sq_nonneg (2*x.re-x.im)]
  have i0 : x.im = 0 := by nlinarith
  rw [i0] at e
  have : x.re^2 = (1:ℤ)^2 := by simpa using e.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with r|r
  exact .inl (QuadraticAlgebra.ext r i0)
  exact .inr (QuadraticAlgebra.ext r i0)

theorem cover (z : ℂ) : ∃ q, ‖z-eb q‖^2 < 1 := by
  let c := √7/2
  have hc : 0 < c := by unfold c; positivity
  have c2 : c^2 = 7/4 := by norm_num [c,div_pow]
  let b := round (z.im/c)
  let a := round (z.re+b/2)
  let q : L := ⟨a,b⟩
  refine ⟨q,?_⟩
  have ir : |(z-eb q).im| ≤ 1/2*c := by
    rw [Complex.sub_im,eb_im]
    change |z.im - b*c| ≤ _
    rw [show z.im - b*c = (z.im/c-b)*c by field_simp, abs_mul,abs_of_pos hc,mul_le_mul_iff_left₀ hc]
    exact abs_sub_round _
  have rr : |(z-eb q).re| ≤ 1/2 := by
    rw [Complex.sub_re,eb_re,sub_sub_eq_add_sub]
    exact abs_sub_round _
  rw [Complex.sq_norm,Complex.normSq_apply]
  nlinarith only [sq_le_sq' (abs_le.mp ir).1 (abs_le.mp ir).2,
    sq_le_sq' (abs_le.mp rr).1 (abs_le.mp rr).2, c2]

theorem euclid (hx : x ≠ 0) (y : L) : ∃ q, wt (y-x*q) < wt x := by
  obtain ⟨q,h⟩ := cover (eb y / eb x)
  refine ⟨q, (Nat.cast_lt (α := ℝ)).mp ?_⟩
  rw [wt_eb,wt_eb,map_sub,map_mul]
  have k := mul_lt_mul_of_pos_left h (pow_pos (norm_pos_iff.mpr (eb_ne hx)) 2)
  rwa [← mul_pow, ← norm_mul,mul_sub,mul_div_cancel₀ _ (eb_ne hx),mul_one] at k

theorem generates (r : Turn F) (hx : x ≠ 0) (hx0 : rd r x = 0)
    (hm : ∀ y : L, y ≠ 0 → rd r y = 0 → wt x ≤ wt y)
    (y : L) :
    rd r y = 0 ↔ x ∣ y := by
  constructor
  · intro hy
    obtain ⟨q,k⟩ := euclid hx y
    refine ⟨q,sub_eq_zero.mp (by_contra fun ne => k.not_ge (hm _ ne ?_))⟩
    rw [map_sub,map_mul,hx0,hy,zero_mul,sub_self]
  · rintro ⟨a,rfl⟩
    rw [map_mul,hx0,zero_mul]

variable {p : ℕ} (r : Turn (ZMod p))

theorem weight_dvd (h : rd r x = 0) : p ∣ wt x := by
  rw [← ZMod.natCast_eq_zero_iff, wt_rd x r, h, zero_mul]

theorem prime_generate (hx : wt x = p) (hp : 0 < p) (hx0 : rd r x = 0)
    (y : L) : rd r y = 0 ↔ x ∣ y :=
  generates r ((wt_eq_zero _).not.mp (by rw [hx]; exact hp.ne')) hx0
    (fun _ ne h => hx.le.trans (Nat.le_of_dvd (wt_pos ne) (weight_dvd r h))) y

theorem generator [Fact p.Prime] :
    ∃ x : L, wt x = p ∧ rd r x = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have nz : (p : L) ≠ 0 := (wt_eq_zero _).not.mp
    (by rw [wt_cast_nat]; exact pow_ne_zero _ hp.ne_zero)
  have z : rd r p = 0 := by simp
  have e : ∃ n, ∃ x : L, wt x = n ∧ x ≠ 0 ∧ rd r x = 0 := ⟨_,p,rfl,nz,z⟩
  obtain ⟨x,w,ne,h⟩ := Nat.find_spec e
  have m y (a : y ≠ 0) (b : rd r y = 0) : wt x ≤ wt y :=
    w.le.trans (Nat.find_min' e ⟨y,rfl,a,b⟩)
  have l := Nat.le_of_dvd (wt_pos ne) (weight_dvd r h)
  obtain ⟨t,ht⟩ := (generates r ne h m p).mp z
  have d : wt x ∣ p^2 := by rw [← wt_cast_nat,ht,wt_mul]; exact dvd_mul_right ..
  refine ⟨x, ?_, h⟩
  obtain ⟨k,le,g⟩ := (Nat.dvd_prime_pow hp).mp d
  interval_cases k
  · rw [g,pow_zero] at l; exact (hp.one_lt.not_ge l).elim
  · rw [g,pow_one]
  · have bad := generates r nz z (by rw [wt_cast_nat, ← g]; exact m)
    let y : L := ⟨-r.val.val, 1⟩
    have o : rd r y = 0 := by simp [y,rd_eq]
    have : (p : ℤ) ∣ 1 := (dvd_nat.mp ((bad y).mp o)).2
    have : p ∣ 1 := by exact_mod_cast this
    simp [hp.ne_one] at this

theorem rd_wt_quad :
    (wt x : F) = x.re^2 - (x.re:F)*x.im + 2*(x.im:F)^2 := by
  exact_mod_cast congrArg (Int.cast (R := F)) (wt_quad x)

variable [Fact p.Prime]

theorem hits_all (h : (p : L) ∣ x) : rd r x = 0 := by
  obtain ⟨y,rfl⟩ := h
  simp

theorem hits_one (h : p ∣ wt x) (k : ¬ (p : L) ∣ x) :
    ∃! s : Turn (ZMod p), rd s x = 0 := by
  rw [← ZMod.natCast_eq_zero_iff,rd_wt_quad] at h
  have hi : (x.im : ZMod p) ≠ 0 := by
    intro z
    have y : (x.re : ZMod p) = 0 := by simpa [z] using h
    exact k (dvd_nat.mpr ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp y,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z⟩)
  have sq : (-x.re / (x.im:ZMod p))^2 + (-x.re / (x.im:ZMod p)) + 2 = 0 := by
    field_simp
    linear_combination h
  refine ⟨⟨_,sq⟩, ?_, fun s e => ?_⟩
  · simp only [rd_eq,mul_div_cancel₀ _ hi,add_neg_cancel]
  · simp only [rd_eq] at e
    refine Subtype.ext ((eq_div_iff hi).mpr ?_)
    linear_combination e

end Braid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
