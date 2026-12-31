module

public import OAI.NumberTheory.Langlands.BlochKato.Shade.Law.Metric
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Tactic.LinearCombination

/-!
# Solar prism

We need a version of the prism lemma (SW S9,R4). Assume the Euclidean
**sector** law for orthogonal generators (states on disjoint labels).
Then distances between arbitrary generators are preserved under attaching
an orthogonal spectator. This can be shown by a direct cloning argument;
for this form, we do not need vanishing of Busemann functions on hulls.
We also show the distance rule with spectator on only one side.

This lemma will be used *after* replication; at that level, the separate
work is of course proving the sector law, e.g. for exceptional rays.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Shade.Law

open _root_.Filter EN Lab
open scoped Topology

variable {X : Geo finiteKit} {A : Lab finiteKit}
variable {d : Shade X} (h : d.Law)
include h
variable (p : d.Prismatic)
include p

variable {B : Lab finiteKit}

omit p in
/-- If the off-diagonal pairs have exact distances before/after attachment,
attachment has exact distance too. -/
private theorem cross_eq (x : State X A) (y z : State X B)
    (e : d.D (x ⊗ₑ y) (0 ⊗ₑ z) = dist (x ⊗ₑ y) (0 ⊗ₑ z))
    (e' : d.D (x ⊗ₑ z) (0 ⊗ₑ y) = dist (x ⊗ₑ z) (0 ⊗ₑ y)) :
    d.D (x ⊗ₑ y) (x ⊗ₑ z) = dist (x ⊗ₑ y) (x ⊗ₑ z) := by
  apply h.exact_of_quad (0 ⊗ₑ y) (0 ⊗ₑ z)
  · rw [dist_tens_tens_left, dist_tens_tens_left]
  have less (w : State X B) : d.D (x ⊗ₑ w) (0 ⊗ₑ w) ^ 2 ≤ dist x 0 ^ 2 :=
    (h.le_sq ..).trans_eq (by rw [dist_tens_tens_right])
  rw [e, e', dist_tens_tens_left, dist_tens_sq, dist_tens_sq, dist_comm z y]
  linear_combination less y + less z

private theorem apart (x : State X A) (y : State X B) :
    d.D (x ⊗ₑ 0) (x ⊗ₑ y) = dist (x ⊗ₑ 0) (x ⊗ₑ y) :=
  h.cross_eq _ _ _ (p.sector ..) (by rw [zero_tens_zero, h.norm])

private theorem twin (x : State X A) (z : State X B) :
    d.D (x ⊗ₑ z ⊗ₑ 0) (x ⊗ₑ 0 ⊗ₑ z) = dist (x ⊗ₑ z ⊗ₑ 0) (x ⊗ₑ 0 ⊗ₑ z) := by
  apply h.cross_eq
  · rw [← push_assoc, ← push_assoc 0, h.gate, dist_push, zero_tens_zero, p.sector]
  · rw [← h.gate (Gate.swap12 ..), ← dist_push (Gate.swap12 ..),
      push_swap12, push_swap12, zero_tens_zero]
    rw [h.symm, dist_comm, p.sector]

/-- A discrepancy can be repeated with a smaller spectator (midpoint of
two clones). -/
private theorem reduce (x y : State X A) (z : State X B) :
    ∃ w : State X (B.prod B),
      d.D (x ⊗ₑ w) (y ⊗ₑ w) ≤ d.D (x ⊗ₑ z) (y ⊗ₑ z) ∧ dist w 0 ^ 2 ≤ dist z 0 ^ 2 / 2 := by
  refine ⟨interp (z ⊗ₑ 0) (0 ⊗ₑ z) (1/2), ?_, ?_⟩
  · have e := h.half_half (h.twin p x z) (h.twin p y z)
    rw [interp_tens, interp_self, interp_tens y, interp_self] at e
    apply e.trans
    rw [← push_assoc x z, ← push_assoc y z, h.gate, h.pad]
    rw [← h.gate (Gate.swap12 ..) (x ⊗ₑ 0 ⊗ₑ z), push_swap12, push_swap12,
      ← h.gate (Gate.swap ..) (0 ⊗ₑ x ⊗ₑ z), push_swap, push_swap, h.pad]
    exact le_of_eq (by ring)

  · have e := dist_interp_sq_le (z ⊗ₑ 0) (0 ⊗ₑ z) 0 (t := 1/2) (by norm_num) (by norm_num)
    rw [dist_tens_zero_sq, dist_tens_zero_sq, dist_self, dist_tens_sq, dist_comm 0 z] at e
    linear_combination e

/-- No contraction on attaching a spectator. Use a norm infimum to
iterate the cloning argument. -/
private theorem lower (x y : State X A) (z : State X B) :
    d.D x y ≤ d.D (x ⊗ₑ z) (y ⊗ₑ z) := by
  by_contra! smaller
  set d₀ := d.D (x ⊗ₑ z) (y ⊗ₑ z)
  let S := {r | ∃ (C : Lab finiteKit) (w : State X C),
    d.D (x ⊗ₑ w) (y ⊗ₑ w) ≤ d₀ ∧ dist w 0 ^ 2 = r}
  have ne : S.Nonempty := ⟨_, B, z, le_rfl, rfl⟩
  have bd : BddBelow S := ⟨0, by rintro _ ⟨_,_,_,rfl⟩; exact sq_nonneg _⟩
  have pos : 0 < (d.D x y - d₀) / 2 := half_pos (sub_pos.mpr smaller)
  have gap : ((d.D x y - d₀) / 2)^2 ≤ sInf S := by
    apply le_csInf ne
    rintro _ ⟨C,w,hw,rfl⟩
    apply pow_le_pow_left₀ pos.le
    rw [← h.pad C x y]
    have t := h.triangle (x ⊗ₑ 0) (x ⊗ₑ w) (y ⊗ₑ 0)
    have u := h.triangle (x ⊗ₑ w) (y ⊗ₑ w) (y ⊗ₑ 0)
    rw [h.apart p, dist_tens_tens_left, dist_comm 0 w] at t
    rw [h.symm (y ⊗ₑ w), h.apart p, dist_tens_tens_left, dist_comm 0 w] at u
    linear_combination (t + u + hw) / 2
  have dec : sInf S * 2 ≤ sInf S := by
    apply le_csInf ne
    rintro _ ⟨C,w,hw,rfl⟩
    obtain ⟨v,hv,hsmall⟩ := h.reduce p x y w
    exact (le_div_iff₀ zero_lt_two).mp ((csInf_le bd ⟨_,v,hv.trans hw,rfl⟩).trans hsmall)
  linarith only [gap, dec, pow_pos pos 2]

variable [IsCone X]

omit h p in
private theorem step (x : State X A) (z : State X B) :
    interp (x ⊗ₑ 0) (x ⊗ₑ dilate 2 z) (1/2) = x ⊗ₑ z := by
  rw [interp_tens, interp_self, interp_zero_left _ (by norm_num) (by norm_num),
    dilate_dilate _ (by norm_num) (by norm_num)]
  norm_num

/-- The spectator rule. -/
theorem prism (x y : State X A) (z : State X B) :
    d.D (x ⊗ₑ z) (y ⊗ₑ z) = d.D x y := by
  apply le_antisymm _ (h.lower p ..)
  rw [← sub_nonpos]
  apply no_gain (fun w => d.D (x ⊗ₑ w) (y ⊗ₑ w) - d.D x y)
    (dist x y - d.D x y) (c := 2) _ (by norm_num) _ z
  · intro w
    gcongr
    exact (h.le ..).trans_eq (dist_tens_tens_right ..)
  · intro w
    use dilate 2 w
    have e := h.half_half (h.apart p x (dilate 2 w)) (h.apart p y (dilate 2 w))
    rw [step, step, h.pad] at e
    linear_combination 2 * e

theorem prism' (x : State X A) (y z : State X B) :
    d.D (x ⊗ₑ y) (x ⊗ₑ z) = d.D y z := by
  rw [← h.gate (Gate.swap ..), push_swap, push_swap, h.prism p]

private theorem oblique_upper (x y : State X A) (z : State X B) :
    d.D (x ⊗ₑ z) (y ⊗ₑ 0) ^ 2 ≤ d.D x y ^ 2 + dist z 0 ^ 2 := by
  rw [← sub_nonpos]
  apply no_gain (fun w => d.D (x ⊗ₑ w) (y ⊗ₑ 0) ^ 2 - (d.D x y ^ 2 + dist w 0 ^ 2))
    (dist x y ^ 2 - d.D x y ^ 2) (c := 2) _ (by norm_num) _ z
  · intro w
    have e := h.le_sq (x ⊗ₑ w) (y ⊗ₑ 0)
    rw [dist_tens_sq] at e
    linear_combination e
  · intro w
    use dilate 2 w
    have e := h.half (h.apart p x (dilate 2 w)) (y ⊗ₑ 0)
    rw [step, h.pad, dist_tens_tens_left, dist_comm 0, dist_dilate_zero _ (by norm_num)] at e
    rw [dist_dilate_zero _ (by norm_num)]
    linear_combination 2 * e

/-- Distance law with a spectator on just one side. -/
theorem prism_sq (x y : State X A) (z : State X B) :
    d.D (x ⊗ₑ z) (y ⊗ₑ 0) ^ 2 = d.D x y ^ 2 + dist z 0 ^ 2 := by
  apply le_antisymm (h.oblique_upper p ..)
  -- Compare the midpoints. Their distance is exact by prism.
  have width :
      d.D (interp (x ⊗ₑ 0) (x ⊗ₑ z) (1/2)) (interp (y ⊗ₑ 0) (y ⊗ₑ z) (1/2)) =
      d.D x y := by
    rw [interp_tens, interp_tens, interp_self, interp_self, h.prism p]
  have a := h.half (h.apart p x z) (interp (y ⊗ₑ 0) (y ⊗ₑ z) (1/2))
  rw [width, h.symm (x ⊗ₑ 0), h.symm (x ⊗ₑ z), dist_tens_tens_left, dist_comm 0] at a
  have b := h.half (h.apart p y z) (x ⊗ₑ 0)
  have c := h.half (h.apart p y z) (x ⊗ₑ z)
  have e := h.oblique_upper p y x z
  rw [h.prism p, h.symm y, dist_tens_tens_left, dist_comm 0] at b c
  rw [h.symm (y ⊗ₑ 0)] at c
  rw [h.symm y] at e
  linear_combination 4 * a + 2 * b + 2 * c + e

/-- One factor lower bounds solar product distance. -/
theorem prism_le (x y : State X A) (z w : State X B) :
    d.D x y ≤ d.D (x ⊗ₑ z) (y ⊗ₑ w) := by
  have e := h.quad (x ⊗ₑ z) (y ⊗ₑ w) (x ⊗ₑ 0) (y ⊗ₑ 0)
  rw [h.prism_sq p, h.prism_sq p, h.prism_sq p, h.prism_sq p, h.prism p,
    h.symm y x, h.self, h.self] at e
  apply le_of_sq_le_sq _ (h.nonneg ..)
  linear_combination e + sq_nonneg (d.D x y - d.D (x ⊗ₑ z) (y ⊗ₑ w))

end OAI.NumberTheory.Langlands.BlochKato.Shade.Law
