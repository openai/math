module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star.Flame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star.Scale.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star.Fan.Ribbon

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star
namespace Table
open Flame Disk

def triple (i : Fin 2) (f : Ray → Disk) :=
  let j := (if i=0 then 1 else 0 : Fin 2)
  f (i,true)*f (j,false)*f (j,true)

def spot (i : Fin 2) (k : ℕ) := base + vec (i,false)*Scale.scale k

def start (i : Fin 2) := (-(triple i (fun j => base-top j))).rad

def term (i a : Fin 2) (k : ℕ) :=
  let x := spot i k
  let y := start i * triple i (fun j => ((x-top j)*(base-top j).recip).rad)
  if a=0 then y.recip else x*y.recip

def chunk (i a : Fin 2) : ℕ → ℕ → Disk
  | 0, k => term i a k
  | d+1, k => chunk i a d k + chunk i a d (k+2^d)

def total (i a : Fin 2) :=
  let p := chunk i a 7 0
  p + ((p - term i a 0) + term i a 128)

theorem three (i : Fin 2) {f : Ray → Disk} {g : Ray → ℂ}
    (h : ∀ j, (f j).encl (g j)) :
    (triple i f).encl (∏ j ∈ Fan.others (i,false), g j) := by
  let j := (if i=0 then 1 else 0 : Fin 2)
  have n : i ≠ j := by unfold j; revert i; decide
  have set : Fan.others (i,false) = {(i,true), (j,false), (j,true)} := by
    unfold j; clear n; revert i; decide
  rw [set, Finset.prod_insert (by simp [n]), Finset.prod_insert (by simp),
    Finset.prod_singleton, ← mul_assoc]
  exact ((h _).mul (h _)).mul (h _)

theorem stem (i) : (start i).encl (fan.tailProd (i,false) fan.ρ).sqrt :=
  (three i (fun j => centerDisk.sub (topDisk j))).neg.rad

def target (i a : Fin 2) (k : ℕ) := fan.density (i,false) a (Scale.t k)

theorem sample (i a) {k} (h : k < 256) : (term i a k).encl (target i a k) := by
  have x : (spot i k).encl (fan.track (i,false) (Scale.t k)) := by
    rw [Fan.track, ← Complex.ofReal_sin, ← Complex.ofReal_pow]
    exact centerDisk.add ((vecDisk _).mul (Scale.scale_spec h))
  have y := ((stem i).mul (three i fun j =>
    ((x.sub (topDisk j)).mul (centerDisk.sub (topDisk j)).recip).rad)).recip
  simp only [term,target,Fan.density,Fan.sail,div_eq_mul_inv]
  split
  · rw [one_mul]; exact y
  exact x.mul y

theorem block (i a) {d k : ℕ} (h : k+2^d ≤ 256) :
    (chunk i a d k).encl (∑ j ∈ Finset.range (2^d), target i a (k+j)) := by
  induction d generalizing k with
  | zero =>
    simp only [pow_zero, Finset.sum_range_one, Nat.add_zero, chunk]
    exact sample i a (by simp at h; omega)
  | succ d ih =>
    rw [pow_succ] at h
    rw [chunk, pow_succ, mul_two, Finset.sum_range_add]
    simp_rw [← Nat.add_assoc]
    exact (ih (by omega)).add (ih (by omega))

open scoped Real in
theorem sum (i a) :
    (total i a).encl (∑ j ∈ Finset.range 256, target i a j) := by
  let f := target i a
  have p := block i a (d := 7) (k := 0) (by decide)
  simp only [zero_add] at p
  have e : ∑ j ∈ Finset.range 128, f (128+j) = ∑ j ∈ Finset.range 128, f (j+1) := by
    rw [← Finset.sum_range_reflect (fun j => f (128+j))]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold f target
    rw [show Scale.t (128+(128-1-j)) = π-Scale.t (j+1) by
      have := Finset.mem_range.mp hj
      unfold Scale.t
      rw [Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast; ring, Complex.ofReal_sub, Fan.mirror]
  change (total i a).encl (∑ j ∈ Finset.range (128+128), f j)
  rw [Finset.sum_range_add, e, eq_sub_of_add_eq (Finset.sum_range_succ' f 128).symm]
  rw [Finset.sum_range_succ f 128, add_sub_right_comm]
  exact p.add ((p.sub (sample i a (by decide))).add (sample i a (by decide)))

/-- Intermediate checkpoints: real parts of the sums, units 10⁻¹⁸. -/
def mark (i a : Fin 2) : ℤ :=
  if i = 0 then
    if a = 0 then 85002206016286246353 else -102899366089075420848
  else
    if a = 0 then 184048744317432545098 else -43556199502591251876

def test (i a : Fin 2) : Bool :=
  let d := total i a
  d.ok && (d.r:ℤ) + |d.x-mark i a * 10^27| ≤ 10^27

private theorem test0 : test 0 0 && test 0 1 := by decide +kernel

private theorem test1 : test 1 0 && test 1 1 := by decide +kernel

private theorem test_ok (i a) : test i a := by
  have x := Bool.and_eq_true_iff.mp test0
  have y := Bool.and_eq_true_iff.mp test1
  rcases (by revert i; decide : i=0 ∨ i=1) with rfl | rfl
  · rcases (by revert a; decide : a=0 ∨ a=1) with rfl | rfl
    · exact x.1
    · exact x.2
  rcases (by revert a; decide : a=0 ∨ a=1) with rfl | rfl
  · exact y.1
  · exact y.2

theorem checkpoint (i a) :
    |(∑ j ∈ Finset.range 256, target i a j).re - mark i a / 10^18| ≤ 1/10^18 := by
  have c := test_ok i a
  simp [test] at c
  have s := (sum i a).real c.1
  have b : ((total i a).r:ℝ) + |((total i a).x:ℝ) - mark i a * 10^27| ≤ 10^27 :=
    by exact_mod_cast c.2
  obtain ⟨m,n⟩ := abs_le.mp (le_sub_iff_add_le'.mpr b)
  norm_num only [u] at s
  rw [abs_le] at s ⊢
  constructor <;> linarith

end Table
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star
