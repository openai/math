module
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Separating two-by-two factors in a Lie algebra
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn

abbrev Square (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev Pack (ι K : Type*) := ι → Square K

variable {K : Type*} [Field K] {ι : Type*}

def flat (x : Pack ι K) : Pack ι K :=
  fun i => Matrix.diagonal (x i).diag

/-- Infinitesimal separation hypotheses on two-by-two rooms.
We will show the rooms give independent traceless directions. -/
structure Rooms (T T₀ : Submodule K (Pack ι K)) : Prop where
  le : T₀ ≤ T
  bracket {x y} : x ∈ T → y ∈ T → x*y - y*x ∈ T₀
  flats {x} : x ∈ T → flat x ∈ T
  trace {x} : x ∈ T → ∀ i j, (x i).trace = (x j).trace
  crosses (i) (a b : Fin 2) : a ≠ b → ∃ x ∈ T, x i a b ≠ 0
  apart (i j) (p : Square K) : (∀ x ∈ T, p * x i = x j * p) →
    p = 0 ∨ (i = j ∧ ∃ c : K, p = c • (1 : Square K))

namespace Rooms

variable {T T₀ : Submodule K (Pack ι K)} (H : Rooms T T₀)

private def z (x : Pack ι K) (r : ι × Fin 2) : K := x r.1 r.2 r.2.rev

private def op (r : ι × Fin 2) : ι × Fin 2 := (r.1, r.2.rev)

private def d (x : Pack ι K) (r : ι × Fin 2) : K := x r.1 r.2 r.2

/-- The weight of one root entry under the diagonal projection. -/
private def w (x : Pack ι K) (r : ι × Fin 2) : K :=
  d x r - d x (op r)

private theorem ne (a : Fin 2) : a ≠ a.rev := by fin_cases a <;> decide

private theorem two (a b : Fin 2) : a = b ∨ a = b.rev := by
  fin_cases a <;> fin_cases b <;> decide

private theorem mul_apply (x y : Square K) (a b c : Fin 2) :
    (x*y) a c = x a b * y b c + x a b.rev * y b.rev c := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases b
  · rfl
  · exact add_comm ..

private theorem dbr (x y : Pack ι K) (r) :
    d (x*y - y*x) r = z x r * z y (op r) - z y r * z x (op r) := by
  simp only [d, Pi.sub_apply, Pi.mul_apply, Matrix.sub_apply,
    mul_apply (K := K) (b := r.2), z, op, Fin.rev_rev]
  ring

private theorem zbr (x y : Pack ι K) (r) :
    z (x*y - y*x) r = w x r * z y r - w y r * z x r := by
  simp only [z, Pi.sub_apply, Pi.mul_apply, Matrix.sub_apply,
    mul_apply (K := K) (b := r.2), w, d, op]
  ring

private theorem opp (x : Pack ι K) (r) :
    w x (op r) = -w x r := by simp [w, op]

private theorem trace_eq (x : Pack ι K) (r) :
    (x r.1).trace = d x r + d x (op r) := by
  rw [Matrix.trace, Fin.sum_univ_two]
  obtain ⟨i, a⟩ := r
  fin_cases a
  · rfl
  · exact add_comm ..

private def push (x y : Pack ι K) := flat x * y - y * flat x

private theorem zpush (x y : Pack ι K) (r) : z (push x y) r = w x r * z y r := by
  rw [push, zbr]
  simp [z, w, d, flat, ne]

private theorem dpush (x y : Pack ι K) (r) : d (push x y) r = 0 := by
  rw [push, dbr]
  simp [z, flat, ne]

include H

private theorem mem_push {x y} (hx : x ∈ T) (hy : y ∈ T) :
    push x y ∈ T₀ :=
  H.bracket (H.flats hx) hy

private theorem zne (r) : ∃ x ∈ T, z x r ≠ 0 :=
  H.crosses _ _ _ (ne _)

variable [CharZero K]

private theorem share {r s} (eq : ∀ x ∈ T, w x r = w x s) {x} (hx : x ∈ T) :
    d x r = d x s ∧ d x (op r) = d x (op s) := by
  have h := eq x hx
  unfold w at h
  have t := H.trace hx r.1 s.1
  rw [trace_eq x r, trace_eq x s] at t
  constructor
  · linear_combination (h + t) / 2
  · linear_combination (t - h) / 2

/-- No zero root: else all at that factor would commute. -/
private theorem wne (r) : ∃ x ∈ T, w x r ≠ 0 := by
  by_contra! h
  have hz (a : Fin 2) (x) (hx : x ∈ T) : w x (r.1, a) = 0 := by
    rcases two a r.2 with rfl|rfl
    · exact h x hx
    · exact (opp x r).trans (by rw [h x hx, neg_zero])
  obtain ⟨x, hx, hn⟩ := H.zne r
  have comm (y) (hy : y ∈ T) : x r.1 * y r.1 = y r.1 * x r.1 := by
    let b := x*y - y*x
    rw [←sub_eq_zero]
    change b r.1 = 0
    ext i j
    rcases two j i with he|he <;> subst j
    · have hw := hz i b (H.le (H.bracket hx hy))
      have ht : (b r.1).trace = 0 := by
        simp [b, Matrix.trace_mul_comm (x r.1)]
      rw [trace_eq b (r.1, i)] at ht
      unfold w at hw
      change d b (r.1, i) = 0
      linear_combination (hw + ht)/2
    · change z (_ - _) (r.1, i) = 0
      rw [zbr, hz i x hx, hz i y hy]; ring
  apply hn
  unfold z
  rcases H.apart _ _ _ comm with e|⟨_, c, e⟩ <;> simp [e, ne]

private theorem duality {r s} (eq : ∀ x ∈ T, w x r = w x s)
    {x y} (hx : x ∈ T) (hy : y ∈ T) :
    z x r * z y (op r) = z x s * z y (op s) := by
  obtain ⟨a, ha, hn⟩ := H.wne r
  have h := (H.share eq (H.le (H.bracket hx hy))).1
  have k := (H.share eq (H.le (H.bracket (H.le (H.mem_push ha hx)) hy))).1
  rw [dbr, dbr] at h k
  simp only [zpush, opp, ←eq a ha] at k
  apply mul_left_cancel₀ hn
  linear_combination (k + w a r * h)/2

/-- No root collisions: duality of off-diagonals would give an intertwiner. -/
private theorem separates (r s) (hne : r ≠ s) :
    ∃ x ∈ T, w x r ≠ w x s := by
  by_contra! eq
  obtain ⟨y, hy, hn⟩ := H.zne (op r)
  let α := z y (op r)
  let β := z y (op s)
  have αne : α ≠ 0 := hn
  let p : Square K := Matrix.of fun i j =>
    if i = s.2 then if j = r.2 then α else 0
    else if j = r.2 then 0 else β
  have intertwine (x) (hx : x ∈ T) : p * x r.1 = x s.1 * p := by
    obtain ⟨d₁, d₂⟩ := H.share eq hx
    ext i j
    rw [mul_apply _ _ _ r.2, mul_apply _ _ _ s.2]
    rcases two i s.2 with rfl|rfl <;> rcases two j r.2 with rfl|rfl <;>
      simp [p, (ne s.2).symm, (ne r.2).symm]
    · exact (congrArg (α*·) d₁).trans (mul_comm ..)
    · exact (mul_comm ..).trans (H.duality eq hx hy)
    · suffices β * z x (op r) = z x (op s) * α by simpa only [op, z, Fin.rev_rev] using this
      obtain ⟨u, hu, hne⟩ := H.zne r
      apply mul_left_cancel₀ hne
      unfold α β
      linear_combination
        z y (op s) * H.duality eq hu hx - z x (op s) * H.duality eq hu hy
    · exact (congrArg (β*·) d₂).trans (mul_comm ..)
  have nz : p s.2 r.2 ≠ 0 := by simp [p, αne]
  rcases H.apart _ _ _ intertwine with e|⟨e, c, hc⟩
  · simp [e] at nz
  · have ne : s.2 ≠ r.2 := fun he => hne (Prod.ext e he.symm)
    simp [hc, ne] at nz

/-- Single root components via diagonal brackets. -/
private theorem isolate (r) (s : Finset (ι × Fin 2)) (ne : r ∉ s) :
    ∃ x ∈ T₀, (∀ i, d x i = 0) ∧ z x r ≠ 0 ∧ ∀ i ∈ s, z x i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx, xn⟩ := H.wne r
    obtain ⟨y, hy, yn⟩ := H.zne r
    exact ⟨_, H.mem_push hx hy, dpush x y, by rw [zpush]; exact mul_ne_zero xn yn, by simp⟩
  | @insert i s _ ih =>
    simp only [Finset.mem_insert, not_or] at ne
    obtain ⟨x, hx, xn⟩ := H.separates r i ne.1
    obtain ⟨y, hy, dy, yn, ys⟩ := ih ne.2
    refine ⟨_, T₀.sub_mem (H.mem_push hx (H.le hy)) (T₀.smul_mem (w x i) hy), ?_, ?_, ?_⟩
    · intro j
      change d (push x y) j - _ * d y j = 0
      rw [dpush, dy, mul_zero, sub_zero]
    · change z (push x y) r - _ * z y r ≠ 0
      rw [zpush, ←sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr xn) yn
    · intro j hj
      change z (push x y) j - _ * z y j = 0
      rw [zpush, ←sub_mul, mul_eq_zero]
      exact (Finset.mem_insert.mp hj).imp (by rintro rfl; exact sub_self _) (ys _)

private theorem off [Finite ι] (v : (ι × Fin 2) → K) :
    ∃ x ∈ T₀, (∀ r, d x r = 0) ∧ ∀ r, z x r = v r := by
  classical
  have step (s : Finset (ι × Fin 2)) :
      ∃ x ∈ T₀, (∀ r, d x r = 0) ∧ ∀ r ∈ s, z x r = v r := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, T₀.zero_mem, fun _ => rfl, by simp⟩
    | @insert r s ne ih =>
      obtain ⟨x, hx, dx, xs⟩ := ih
      obtain ⟨y, hy, dy, yn, ys⟩ := H.isolate r s ne
      refine ⟨_, T₀.add_mem (T₀.smul_mem ((v r - z x r) / z y r) hy) hx, ?_, ?_⟩
      · intro i
        change _ * d y i + d x i = 0
        rw [dy, dx, mul_zero, add_zero]
      · intro i hi
        change _ * z y i + z x i = _
        rcases Finset.mem_insert.mp hi with rfl|mem
        · rw [div_mul_cancel₀ _ yn, sub_add_cancel]
        · rw [ys i mem, mul_zero, zero_add, xs i mem]
  let := Fintype.ofFinite ι
  simpa using step Finset.univ

theorem filled [Finite ι] {x : Pack ι K} (hx : ∀ i, (x i).trace = 0) : x ∈ T₀ := by
  obtain ⟨a, ha, _, za⟩ := H.off (fun r => d x r / 2)
  obtain ⟨b, hb, _, zb⟩ := H.off (fun _ => 1)
  let c := a*b - b*a
  have hc : c ∈ T₀ := H.bracket (H.le ha) (H.le hb)
  have dc (r) : d c r = d x r := by
    have h := hx r.1
    rw [trace_eq x r] at h
    rw [dbr, za, za, zb, zb]
    linear_combination -h/2
  obtain ⟨y, hy, dy, zy⟩ := H.off (z (x-c))
  have : y = x-c := by
    ext i j k
    rcases two k j with rfl|rfl
    · change d y (i, k) = d x (i, k) - d c (i, k)
      rw [dy, dc, sub_self]
    · exact zy (i, j)
  exact (sub_add_cancel x c) ▸ T₀.add_mem (this ▸ hy) hc

end Rooms

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn
