module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Locate
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Depth

/-!
# Graded congruence

`Deep p x f` says all lanes of the formal vector `x` have depth `f` (units c).

Two useful families of such predicates:
* `High p x S`: depth at least B⁴ on S.
* `l.Tight i x S`: depth at least the affine function for tangent `l`
  in degree `i`, plus precision ζ off S. In particular `S = Set.univ`
  gives the graded component and `S = ∅` its negligible subspace.

We never form quotient rings or actual spectra. Instead use congruence
`l.Cong i x y` in the graded component modulo negligible vectors. Track
possible shallowness via `S`: multiplication adds these sets; `High` allows
cutting them down, sometimes to `∅`, by the maximum rule.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

/-- A formal vector of `n` lanes in the depth model. -/
abbrev Vec (D : Depth q E) (n : ℕ) := Fin n → D.A

/-- Depth in units of `c` on every lane. -/
def Deep (p : Params q) (x : Vec D n) (f : Plane → ℝ) : Prop :=
  ∀ a, D.Has (x a) (fun P => p.c * f P)

variable {x y z : Vec D n} {f g : Plane → ℝ}

namespace Deep

theorem zero : Deep p (0 : Vec D n) f :=
  fun _ => D.zero _

theorem bot : Deep p x 0 := by
  simpa only [Deep, Pi.zero_apply, mul_zero] using! fun a => D.bottom (x a)

theorem mono (hx : Deep p x f) (h : ∀ P, g P ≤ f P) : Deep p x g :=
  fun a => (hx a).mono fun P => mul_le_mul_of_nonneg_left (h P) p.c_pos.le

theorem sup (hx : Deep p x f) (hx' : Deep p x g) :
    Deep p x (fun P => max (f P) (g P)) :=
  fun a => ((hx a).sup (hx' a)).mono fun _ =>
    (mul_max_of_nonneg _ _ p.c_pos.le).le

theorem neg (hx : Deep p x f) : Deep p (-x) f :=
  fun a => (hx a).neg

theorem add (hx : Deep p x f) (hy : Deep p y f) : Deep p (x + y) f :=
  fun a => (hx a).add_same (hy a)

theorem sub (hx : Deep p x f) (hy : Deep p y f) : Deep p (x - y) f :=
  fun a => (hx a).sub_same (hy a)

theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec D n}
    (h : ∀ i ∈ s, Deep p (x i) f) : Deep p (∑ i ∈ s, x i) f := by
  intro a
  rw [Finset.sum_apply]
  exact Depth.sum fun i hi => h i hi a

theorem conv {e : Plane → ℝ} (hx : Deep p x f) (hy : Deep p y g)
    (h : ∀ P Q, e (P + Q) ≤ f P + g Q) : Deep p (x * y) e := by
  intro a
  refine (hx a).mul (hy a) fun P Q => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h P Q) p.c_pos.le

end Deep

/-- Depth threshold for `High`. -/
def cap (p : Params q) (S : Set Plane) : Plane → ℝ :=
  S.indicator fun _ => p.B ^ 4

/-- High depth on `S`. -/
abbrev High (p : Params q) (x : Vec D n) (S : Set Plane) : Prop :=
  Deep p x (cap p S)

variable {S T U : Set Plane} {P : Plane}

theorem cap_on (h : P ∈ S) : cap p S P = p.B ^ 4 :=
  Set.indicator_of_mem h _

theorem cap_off (h : P ∉ S) : cap p S P = 0 :=
  Set.indicator_of_notMem h _

theorem cap_nonneg : 0 ≤ cap p S P := by
  by_cases h : P ∈ S
  · rw [cap_on h]; positivity
  · exact (cap_off h).ge

theorem Deep.high (hx : Deep p x f) (h : ∀ P ∈ S, p.B ^ 4 ≤ f P) : High p x S := by
  refine (hx.sup bot).mono fun P => ?_
  by_cases hs : P ∈ S
  · rw [cap_on hs]
    exact le_max_of_le_left (h P hs)
  · rw [cap_off hs]
    exact le_max_right _ _

namespace High

theorem restrict (hx : High p x S) (h : T ⊆ S) : High p x T :=
  hx.high fun _ ht => (cap_on (h ht)).ge

theorem union (hx : High p x S) (hx' : High p x T) : High p x (S ∪ T) :=
  (hx.sup hx').high fun _ h =>
    h.elim (fun hs => le_max_of_le_left (cap_on hs).ge)
      (fun ht => le_max_of_le_right (cap_on ht).ge)

theorem mul (hx : High p x S) (hy : High p y T)
    (h : ∀ P Q, P + Q ∈ U → P ∈ S ∨ Q ∈ T) : High p (x * y) U := by
  refine hx.conv hy fun P Q => ?_
  by_cases hu : P + Q ∈ U
  · rw [cap_on hu]
    rcases h P Q hu with hs | ht
    · rw [cap_on hs]
      exact le_add_of_nonneg_right cap_nonneg
    · rw [cap_on ht]
      exact le_add_of_nonneg_left cap_nonneg
  · rw [cap_off hu]
    exact add_nonneg cap_nonneg cap_nonneg

end High

open scoped Classical in
/-- Depth threshold for `Tight`. -/
def ask (l : Tangent p p.psi) (i : ℕ) (S : Set Plane) (P : Plane) : ℝ :=
  if P ∈ S then l.aff i P else l.aff i P + p.zeta

/-- Meets the affine bound everywhere, with an extra precision margin off `S`. -/
abbrev Tight (l : Tangent p p.psi) (i : ℕ) (x : Vec D n) (S : Set Plane) : Prop :=
  Deep p x (l.ask i S)

variable {i j : ℕ}

theorem ask_on (h : P ∈ S) : l.ask i S P = l.aff i P := ite_eq_left h

theorem ask_off (h : P ∉ S) : l.ask i S P = l.aff i P + p.zeta := ite_eq_right h

theorem aff_le_ask : l.aff i P ≤ l.ask i S P := by
  unfold ask
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right p.zeta_pos.le

theorem ask_le : l.ask i S P ≤ l.aff i P + p.zeta := by
  unfold ask
  split
  · exact le_add_of_nonneg_right p.zeta_pos.le
  · exact le_rfl

namespace Tight

theorem enlarge (hx : l.Tight i x S) (h : S ⊆ T) : l.Tight i x T := by
  refine hx.mono fun P => ?_
  by_cases ht : P ∈ T
  · rw [ask_on ht]
    exact aff_le_ask
  · rw [ask_off (mt (@h P) ht)]
    exact ask_le

theorem univ (hx : l.Tight i x S) : l.Tight i x Set.univ :=
  hx.enlarge (Set.subset_univ _)

theorem inter (hx : l.Tight i x S) (hx' : l.Tight i x T) : l.Tight i x (S ∩ T) := by
  refine (hx.sup hx').mono fun P => ?_
  by_cases hs : P ∈ S
  · apply le_max_of_le_right
    by_cases ht : P ∈ T
    · rw [ask_on (Set.mem_inter hs ht)]
      exact aff_le_ask
    · rw [ask_off ht]
      exact ask_le
  · rw [ask_off hs]
    exact le_max_of_le_left ask_le

theorem add (hx : l.Tight i x S) (hy : l.Tight i y S) : l.Tight i (x + y) S :=
  Deep.add hx hy

theorem sub (hx : l.Tight i x S) (hy : l.Tight i y S) : l.Tight i (x - y) S :=
  Deep.sub hx hy

theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec D n}
    (h : ∀ a ∈ s, l.Tight i (x a) S) : l.Tight i (∑ a ∈ s, x a) S :=
  Deep.sum h

theorem mul (hx : l.Tight i x S) (hy : l.Tight j y T)
    (h : ∀ P ∈ S, ∀ Q ∈ T, P + Q ∈ U) : l.Tight (i + j) (x * y) U := by
  refine hx.conv hy fun P Q => ?_
  by_cases hs : P ∈ S
  · by_cases ht : Q ∈ T
    · rw [ask_on (h _ hs _ ht), aff_add]
      exact add_le_add aff_le_ask aff_le_ask
    · refine ask_le.trans ?_
      rw [ask_off ht, aff_add, add_assoc]
      exact add_le_add aff_le_ask le_rfl
  · refine ask_le.trans ?_
    rw [ask_off hs, aff_add, add_right_comm]
    exact add_le_add le_rfl aff_le_ask

/-- Cut the possible shallowness set down when an alternative expression
gives high depth on the points to remove. -/
theorem cut (hx : l.Tight i x S) (hx' : High p x T)
    (h : ∀ P ∈ S, P ∉ U → P ∈ T ∧ l.aff i P + p.zeta ≤ p.B ^ 4) :
    l.Tight i x U := by
  refine (hx.sup hx').mono fun P => ?_
  by_cases hs : P ∈ S
  · by_cases hu : P ∈ U
    · rw [ask_on hu]
      exact le_max_of_le_left aff_le_ask
    obtain ⟨ht, hle⟩ := h P hs hu
    rw [cap_on ht]
    exact le_max_of_le_right (ask_le.trans hle)
  · rw [ask_off hs]
    exact le_max_of_le_left ask_le

end Tight

/-- Both in the graded component and equal there modulo negligible vectors. -/
structure Cong (l : Tangent p p.psi) (i : ℕ) (x y : Vec D n) : Prop where
  grade : l.Tight i x Set.univ
  err : l.Tight i (x - y) ∅

theorem Tight.reflCong (hx : l.Tight i x S) : l.Cong i x x :=
  ⟨hx.univ, by rw [sub_self]; exact Deep.zero⟩

/-- Patch two localized expressions when they agree to high depth on the
entire region of possible shallowness. -/
theorem Tight.patch (hx : l.Tight i x S) (hy : l.Tight i y S)
    (h : ∀ P ∈ S, l.aff i P + p.zeta ≤ p.B ^ 4) (hdiff : High p (x - y) S) :
    l.Cong i x y :=
  ⟨hx.univ, (hx.sub hy).cut hdiff fun P hs _ => ⟨hs, h P hs⟩⟩

namespace Cong

theorem tight (h : l.Cong i x y) (hx : l.Tight i x S) : l.Tight i y S := by
  simpa only [sub_sub_cancel] using hx.sub (h.err.enlarge (Set.empty_subset S))

theorem symm (h : l.Cong i x y) : l.Cong i y x :=
  ⟨h.tight h.grade, by simpa only [neg_sub] using h.err.neg⟩

theorem trans (h : l.Cong i x y) (h' : l.Cong i y z) : l.Cong i x z :=
  ⟨h.grade, by simpa only [sub_add_sub_cancel] using h.err.add h'.err⟩

variable {x' y' : Vec D n}

theorem sub (h : l.Cong i x x') (h' : l.Cong i y y') : l.Cong i (x - y) (x' - y') :=
  ⟨h.grade.sub h'.grade, by rw [sub_sub_sub_comm]; exact h.err.sub h'.err⟩

theorem mul (h : l.Cong i x x') (h' : l.Cong j y y') :
    l.Cong (i + j) (x * y) (x' * y') := by
  refine ⟨h.grade.mul h'.grade (by simp), ?_⟩
  rw [show x * y - x' * y' = (x - x') * y + x' * (y - y') by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]]
  exact Tight.add (h.err.mul h'.grade (by simp)) (h.symm.grade.mul h'.err (by simp))

theorem sum {ι : Type*} {s : Finset ι} {x y : ι → Vec D n}
    (h : ∀ a ∈ s, l.Cong i (x a) (y a)) :
    l.Cong i (∑ a ∈ s, x a) (∑ a ∈ s, y a) := by
  refine ⟨Tight.sum fun a ha => (h a ha).grade, ?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Tight.sum fun a ha => (h a ha).err

end Cong

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
