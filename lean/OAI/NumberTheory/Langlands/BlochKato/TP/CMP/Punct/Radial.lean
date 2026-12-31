module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct.Motion
public import Mathlib.LinearAlgebra.SModEq.Basic

/-!
# Radial input

Abstract setting for the Laurent rewrite argument. Exponent support on a Laurent module
and edge kernels satisfying a triangle law. Axioms at quadrants,
not a global law of conservation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct

section Coordinates

variable {ι : Type} {i j : ι} {s t : ι → ℝ}

/-- Coordinate. -/
def axis (i : ι) (p : ι → ℝ) := p i

/-- Subtotal of two. -/
def duo (i j : ι) (p : ι → ℝ) := p i + p j

/-- Subtotal. -/
def subtotal (S : Finset ι) := ∑ i ∈ S, axis i

/-- All-coordinate lower bound. -/
def quad (s : ι → ℝ) : Set (ι → ℝ) := {p | ∀ i, s i ≤ p i}

/-- Gate interval. -/
abbrev gate (i : ι) := window (axis i)

@[simp] theorem axis_apply (i : ι) (p) : axis i p = p i := rfl

@[simp] theorem duo_apply (i j : ι) (p) : duo i j p = p i + p j := rfl

theorem duo_comm (i j : ι) : duo i j = duo j i := funext fun _ => add_comm ..

theorem subtotal_apply (S : Finset ι) (p) : subtotal S p = ∑ i ∈ S, p i := by
  simp [subtotal]

theorem cont_axis (i : ι) : Continuous (axis i) := continuous_apply _

theorem cont_duo (i j : ι) : Continuous (duo i j) :=
  (cont_axis i).add (cont_axis j)

theorem cont_subtotal (S : Finset ι) : Continuous (subtotal S) := by
  simp only [funext (subtotal_apply S)]
  exact continuous_finsetSum _ (fun i _ => cont_axis i)

theorem subtotal_mono (S : Finset ι) (h : ∀ i ∈ S, s i ≤ t i) :
    subtotal S s ≤ subtotal S t := by
  rw [subtotal_apply, subtotal_apply]
  exact Finset.sum_le_sum h

theorem axis_subtotal [DecidableEq ι] {S : Finset ι} (hi : i ∈ S) :
    axis i + subtotal (S.erase i) = subtotal S := Finset.add_sum_erase S axis hi

/-- Erase both endpoints. -/
def aside (S : Finset ι) (i j : ι) : Finset ι :=
  by classical exact (S.erase i).erase j

@[simp] theorem mem_aside {S : Finset ι} {k} :
    k ∈ aside S i j ↔ k ≠ i ∧ k ≠ j ∧ k ∈ S := by
  classical
  simp only [aside, Finset.mem_erase]
  exact and_left_comm

theorem duo_subtotal (hij : i ≠ j) {S : Finset ι} (hi : i ∈ S) (hj : j ∈ S) :
    duo i j + subtotal (aside S i j) = subtotal S := by
  classical
  change axis i + axis j + subtotal ((S.erase i).erase j) = _
  rw [add_assoc, axis_subtotal (Finset.mem_erase.mpr ⟨hij.symm, hj⟩), axis_subtotal hi]

theorem quad_mono (h : s ≤ t) : quad t ⊆ quad s :=
  fun _ hp i => (h i).trans (hp i)

variable [Fintype ι]

/-- Total exponent. -/
def total : (ι → ℝ) → ℝ := subtotal Finset.univ

/-- Subtotal excluding a pair. -/
def rest (i j : ι) := subtotal (aside Finset.univ i j)

theorem cont_total : Continuous (total (ι := ι)) := cont_subtotal _

theorem cont_rest (i j : ι) : Continuous (rest i j) := cont_subtotal _

theorem total_mono (h : s ≤ t) : total s ≤ total t := subtotal_mono _ (fun i _ => h i)

theorem total_pair (h : i ≠ j) (p) : total p = p i + p j + rest i j p :=
  congrFun (duo_subtotal h (Finset.mem_univ _) (Finset.mem_univ _)).symm p

theorem window_total (s : ι → ℝ) (b : ℝ) (i : ι) :
    quad s ∩ low total b ⊆ gate i (s i) (b - total s) := by
  classical
  intro p hp
  let l := Finset.univ.erase i
  have eq (x) : total x = x i + subtotal l x :=
    congrFun (axis_subtotal (Finset.mem_univ i)).symm x
  refine ⟨hp.1 i, ?_⟩
  have ht : p i + subtotal l p < b := eq p ▸ hp.2
  change p i < s i + (b - total s)
  rw [eq s]
  linarith [subtotal_mono l (fun k _ => hp.1 k)]

end Coordinates

/-- Input for Laurent calculus.

* `K i j r`: the pair-edge kernel at thickness `r` (extended by ⊤
  for nonpositive thickness, and by ⊥ for repeated axes at every
  thickness).
* `send`: modulo one edge, rewrite at its
  leaf into an initial interval. `send_K` says this preserves
  edges omitting the leaf.
* `separate`: the representative with that gate bound is unique.
* `corner`: kernel supported beyond the diagonal intercept.
* Single spectator axis cuts preserve the edge relation.
-/
structure Radial (E : Point) (X : Type) [AddCommGroup X] [Module E.R X] [Loc E X]
    (ι : Type) [Fintype ι] extends Screen E X (ι → ℝ) where
  cover (x : X) : ∃ s, toScreen.On x (quad s)
  solid (s) : Solid (toScreen.part (quad s))
  finite (s b) : wt (toScreen.part (quad s ∩ low total b)) < ⊤
  K : ι → ι → ℝ → Submodule E.R X
  sym (i j r) : K i j r = K j i r
  selfK (i r) : K i i r = ⊥
  anti {i j} : Antitone (K i j)
  tri (i k j : ι) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    K i j (r+t) ≤ K i k r ⊔ K k j t
  solid_K (s i j r) : Solid (toScreen.part (quad s) ⊓ K i j r)
  separate {i j r a x} : toScreen.On x (gate i a r) → x ∈ K i j r → x = 0
  corner {s i j r x} : toScreen.On x (quad s) → x ∈ K i j r →
    toScreen.On x (high (duo i j) (s i + s j + r))
  send {i j} (h : i ≠ j) (r : ℝ) {s x} : toScreen.On x (quad s) →
    ∃ y, toScreen.On y (quad s ∩ gate i (s i) r) ∧ x ≡ y [SMOD K i j r]
  send_K {i j k l} (h : i ≠ j) (hk : i ≠ k) (hl : i ≠ l) (r : ℝ) {s x t} :
    toScreen.On x (quad s) → x ∈ K k l t →
    ∃ y ∈ K k l t, toScreen.On y (gate i (s i) r) ∧ x ≡ y [SMOD K i j r]
  cut_K {i j k} (hi : k ≠ i) (hj : k ≠ j) (a : ℝ) {x r} : x ∈ K i j r →
    toScreen.below (axis k) a x ∈ K i j r

namespace Screen

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] {ι : Type}
  (D : Screen E X (ι → ℝ)) {s : ι → ℝ} {x : X}

theorem mask_gate (i a r) : D.Mask (gate i a r) := D.mask_strip (cont_axis i) ..

variable {D}

theorem On.axis (h : D.On x (quad s)) (i) : D.On x (high (axis i) (s i)) :=
  h.mono (fun _ hp => hp i)

theorem On.total [Fintype ι] (h : D.On x (quad s)) : D.On x (high total (total s)) :=
  h.mono (fun _ hp => total_mono hp)

theorem On.quad {t} (h : D.On x (quad s)) (hle : t ≤ s) : D.On x (quad t) :=
  h.mono (quad_mono hle)

end Screen

namespace Radial

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] [Loc E X]
  {ι : Type} [Fintype ι] (D : Radial E X ι)
  {i j k l : ι} {s : ι → ℝ} {a b r t : ℝ} {x y : X}

theorem covered : D.Covered := fun x =>
  let ⟨s, h⟩ := D.cover x
  ⟨_, h, D.solid s⟩

theorem boxed_axis (h : D.On x (low total b)) (i) : D.Boxed x (axis i) :=
  let ⟨s, hs⟩ := D.cover x
  ((hs.inter h).mono (window_total s b i)).boxed

theorem solid_part {z : Set (ι → ℝ)} (h : z ⊆ quad s) : Solid (D.part z) :=
  (D.shut_part z).solid (D.solid s) (D.part_mono h)

theorem wt_finite {p : Submodule E.R X}
    (h : p ≤ D.part (quad s ∩ low total b)) : wt p < ⊤ :=
  (wt_mono h).trans_lt (D.finite s b)

theorem unique (hx : D.On x (gate i a r)) (hy : D.On y (gate i a r))
    (h : x ≡ y [SMOD D.K i j r]) : x = y :=
  sub_eq_zero.mp (D.separate (hx.sub hy) (SModEq.sub_mem.mp h))

end Radial
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Punct
