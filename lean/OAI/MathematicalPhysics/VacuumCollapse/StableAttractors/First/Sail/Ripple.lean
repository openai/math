module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Mul
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Run
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

/-!
# Averages on sticks

We use tagged discrete averages, which keeps commuting them with kernel
integrals lightweight. Two applications:

* The line tests give similar estimates for tagged averages on sticks
  of displacement scale `N^(-0.999)` with fine enough mesh (Spindrift).
* Conversely, controlling such averages for a derivative gives control
  of increments, by the mean value theorem — taking advantage of the
  freedom to choose tags (Compare).

Here we set up the basic notions on the unit interval. In particular:
a calculus of oscillations (bounded functions with tiny tagged mean);
"bounded" and "tiny" are always with respect to the N-scale gauge.

We also introduce the typeclass `Ride` late in this file: our model of a
stick (with associated variation vector) for the ray comparison proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance
open scoped Accelerate FastAdditive

/-- Unit interval parameter. -/
abbrev I := ↥unitInterval

/-- Tagged equal-mesh quadrature. -/
structure Quad where
  n : ℕ
  pos : 0 < n
  tag : Fin n → I
  intr (i : Fin n) : (tag i : ℝ) ∈ Set.Icc ((i : ℕ) / (n : ℝ)) (((i : ℕ)+1) / (n : ℝ))

/-- A choice of sufficiently fine quadrature. -/
class GaugeLine [Run] where
  q : ℋ Quad
  mesh : Ev (N.val^20 ≤ (q.n : ℝ))

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

section mean
variable [NormedSpace ℝ E] [NormedSpace ℝ F]

def Quad.mean (q : Quad) (f : I → E) : E :=
  (q.n : ℝ)⁻¹ • ∑ i, f (q.tag i)

theorem mean_add (q : Quad) (f g : I → E) :
    q.mean (fun t => f t + g t) = q.mean f + q.mean g := by
  simp only [Quad.mean, Finset.sum_add_distrib, smul_add]

theorem mean_map (q : Quad) (L : E →L[ℝ] F) (f : I → E) :
    q.mean (fun t => L (f t)) = L (q.mean f) := by
  simp only [Quad.mean, map_smul, map_sum]

theorem Quad.large (q : Quad) (f : Fin q.n → E) :
    ∃ i, ‖(q.n : ℝ)⁻¹ • ∑ j, f j‖ ≤ ‖f i‖ := by
  have : NeZero q.n := ⟨q.pos.ne'⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => ‖f i‖)
  refine ⟨i, ?_⟩
  have h := norm_sum_le_of_le Finset.univ (fun j _ => hi j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr q.pos)).mpr h

theorem Quad.exists_large (q : Quad) (f : I → E) :
    ∃ t, ‖q.mean f‖ ≤ ‖f t‖ := by
  obtain ⟨i, hi⟩ := q.large fun i => f (q.tag i)
  exact ⟨q.tag i, hi⟩

end mean

/-! ## Size, flatness, cancellation -/

variable [Run]

/-- Bounded at scale N (subpower). -/
abbrev Bound (x : ℋ E) := N.Bd 0 x
/-- Tiny at scale N (power gain). -/
abbrev Tiny (x : ℋ E) := ¬N.Lo 0 x

section
variable {x y : ℋ E}

theorem Tiny.bound (h : Tiny x) : Bound x := by dominance
theorem Tiny.add (h : Tiny x) (k : Tiny y) : Tiny (x+y) := by dominance
theorem Tiny.neg (h : Tiny x) : Tiny (-x) := by dominance
theorem Tiny.sub (h : Tiny x) (k : Tiny y) : Tiny (x-y) := by dominance
theorem Tiny.mono (h : Tiny x) (k : Ev (‖y‖ ≤ ‖x‖)) : Tiny y := by dominance
theorem Tiny.congr (h : Tiny x) (k : Ev (x = y)) : Tiny y := by dominance
theorem tiny_zero : Tiny (0 : ℋ E) := by dominance

theorem Bound.add (h : Bound x) (k : Bound y) : Bound (x+y) := by dominance

end

/-- Bounded on the unit interval. -/
def Mild (f : ℋ (I → E)) := ∀ t : ℋ I, Bound (f t)
/-- Tiny on the unit interval. -/
def Fine (f : ℋ (I → E)) := ∀ t : ℋ I, Tiny (f t)

/-- Bounded and stationary to within tiny errors. -/
structure Flat (f : ℋ (I → E)) : Prop where
  mild : Mild f
  move (s t : ℋ I) : Tiny (f s - f t)

/-- Bounded, with tiny mean for the given quadrature (GaugeLine). -/
structure Osc [GaugeLine] [NormedSpace ℝ E] (f : ℋ (I → E)) : Prop where
  mild : Mild f
  cancel : Tiny (GaugeLine.q.mean f)

variable {f g : ℋ (I → E)}

theorem Fine.mild (h : Fine f) : Mild f := fun t => (h t).bound
theorem Fine.flat (h : Fine f) : Flat f := ⟨h.mild, fun s t => (h s).sub (h t)⟩

theorem Fine.add (h : Fine f) (k : Fine g) : Fine (fun t => f t + g t) :=
  fun t => (h t).add (k t)

theorem Fine.neg (h : Fine f) : Fine (fun t => -f t) :=
  fun t => (h t).neg

theorem Fine.sub (h : Fine f) (k : Fine g) : Fine (fun t => f t - g t) :=
  fun t => (h t).sub (k t)

theorem Fine.congr (h : Fine f) (e : ∀ t : ℋ I, Ev (f t = g t)) :
    Fine g := fun t => (h t).congr (e t)

theorem fine_zero : Fine (fun _ => (0 : E)) := fun _ => tiny_zero
theorem flat_zero : Flat (fun _ => (0 : E)) := fine_zero.flat

theorem flat_const {x : ℋ E} (h : Bound x) : Flat (fun _ => x) :=
  ⟨fun _ => h, fun _ _ => by simp only [sub_self]; exact tiny_zero⟩

theorem bounded (x : E) : Bound x := by dominance
theorem flat (x : E) : Flat (fun _ => x) := flat_const (bounded x)

theorem Mild.add (h : Mild f) (k : Mild g) : Mild (fun t => f t + g t) :=
  fun t => Bound.add (h t) (k t)

theorem Mild.congr (h : Mild f) (e : ∀ t : ℋ I, Ev (f t = g t)) :
    Mild g := fun t => (h t).congr (e t)

theorem Flat.congr (h : Flat f) (e : ∀ t : ℋ I, Ev (f t = g t)) : Flat g := by
  refine ⟨h.mild.congr e, fun s t => (h.move s t).congr ?_⟩
  evt [e s, e t] with es et
  rw [es, et]

theorem Flat.add (h : Flat f) (k : Flat g) : Flat (fun t => f t + g t) := by
  refine ⟨h.mild.add k.mild, fun s t => ((h.move s t).add (k.move s t)).congr ?_⟩
  evt []
  abel

section
variable [GaugeLine] [NormedSpace ℝ E]

theorem Fine.osc (h : Fine f) : Osc f := by
  obtain ⟨t, ht⟩ := Ev.exists_iff.mp (Ev.all (GaugeLine.q.exists_large f))
  exact ⟨h.mild, (h t).mono ht⟩

theorem osc_zero : Osc (fun _ => (0 : E)) := fine_zero.osc

theorem Osc.congr (h : Osc f) (e : ∀ t : ℋ I, Ev (f t = g t)) :
    Osc g := by
  have e' : Ev (∀ t, f t = g t) := Ev.forall_iff.mpr e
  refine ⟨h.mild.congr e, h.cancel.congr ?_⟩
  evt [e']
  rw [funext e']

theorem Osc.add (h : Osc f) (k : Osc g) : Osc (fun t => f t + g t) :=
  ⟨h.mild.add k.mild, (h.cancel.add k.cancel).congr (Ev.all (mean_add _ _ _).symm)⟩

end

/-! ## Linear maps, products -/

section lin
variable [NormedSpace ℝ E] [NormedSpace ℝ F]
variable {L : ℋ (E →L[ℝ] F)} {x : ℋ E}

omit [Run] in
private theorem eval_bound (L : ℋ (E →L[ℝ] F)) (x : ℋ E) :
    Ev (‖L x‖ ≤ ‖L‖ * ‖x‖) := Ev.all (L.le_opNorm x)

theorem Tiny.image (h : Tiny x) (l : Bound L) : Tiny (L x) := by
  dominance only [h, l, eval_bound L x]

theorem Tiny.eval (l : Tiny L) (h : Bound x) : Tiny (L x) := by
  dominance only [l, h, eval_bound L x]

theorem Bound.eval (l : Bound L) (h : Bound x) : Bound (L x) := by
  dominance only [l, h, eval_bound L x]

variable {P : ℋ (I → E →L[ℝ] F)}

theorem Fine.eval (p : Fine P) (h : Mild f) : Fine (fun t => P t (f t)) :=
  fun t => (p t).eval (h t)

theorem Mild.eval_fine (p : Mild P) (h : Fine f) : Fine (fun t => P t (f t)) :=
  fun t => (h t).image (p t)

theorem Mild.eval (p : Mild P) (h : Mild f) : Mild (fun t => P t (f t)) :=
  fun t => Bound.eval (p t) (h t)

theorem Flat.eval (p : Flat P) (h : Flat f) : Flat (fun t => P t (f t)) := by
  refine ⟨p.mild.eval h.mild, fun s t =>
    (((p.move s t).eval (h.mild s)).add ((h.move s t).image (p.mild t))).congr ?_⟩
  evt []
  rw [sub_apply, map_sub]
  abel

section
variable [GaugeLine]

theorem Osc.image (h : Osc f) (l : Bound L) : Osc (fun t => L (f t)) :=
  ⟨(flat_const l).mild.eval h.mild, (h.cancel.image l).congr (Ev.all (mean_map _ _ _).symm)⟩

/-- Evaluation of an oscillation with flat coefficients is still
an oscillation. Freeze the coefficient. -/
theorem Flat.eval_osc (p : Flat P) (h : Osc f) : Osc (fun t => P t (f t)) := by
  have hp : Fine (fun t => P t - P 0) := fun t => p.move t 0
  refine ((hp.eval h.mild).osc.add (h.image (p.mild 0))).congr fun t => ?_
  evt []
  rw [sub_apply, sub_add_cancel]

end

theorem Fine.map (h : Fine f) (T : E →L[ℝ] F) : Fine (fun t => T (f t)) :=
  (Sail.flat T).mild.eval_fine h

theorem Mild.map (h : Mild f) (T : E →L[ℝ] F) : Mild (fun t => T (f t)) :=
  (flat T).mild.eval h

theorem Flat.map (h : Flat f) (T : E →L[ℝ] F) : Flat (fun t => T (f t)) :=
  (flat T).eval h

theorem Osc.map [GaugeLine] (h : Osc f) (T : E →L[ℝ] F) : Osc (fun t => T (f t)) :=
  h.image (bounded T)

variable [NormedSpace ℝ G] (T : E →L[ℝ] F →L[ℝ] G) {k : ℋ (I → F)}

theorem Mild.bilinear (h : Mild f) (j : Mild k) : Mild (fun t => T (f t) (k t)) :=
  (h.map T).eval j

theorem Flat.bilinear (h : Flat f) (j : Flat k) : Flat (fun t => T (f t) (k t)) :=
  (h.map T).eval j

theorem Fine.bilinear (h : Fine f) (j : Mild k) : Fine (fun t => T (f t) (k t)) :=
  (h.map T).eval j

theorem Osc.bilinear [GaugeLine] (h : Osc f) (j : Flat k) : Osc (fun t => T (f t) (k t)) :=
  (j.map T.flip).eval_osc h

end lin

section
open ContinuousLinearMap (lsmul)
variable [NormedSpace ℝ E] {v w : ℋ (I → ℝ)}

theorem Fine.smul (h : Fine v) (j : Mild f) : Fine (fun t => v t • f t) :=
  h.bilinear (lsmul ℝ ℝ) j

theorem Mild.smul_fine (h : Mild v) (j : Fine f) : Fine (fun t => v t • f t) :=
  j.bilinear (lsmul ℝ ℝ).flip h

theorem Mild.smul (h : Mild v) (j : Mild f) : Mild (fun t => v t • f t) :=
  h.bilinear (lsmul ℝ ℝ) j

theorem Flat.smul (h : Flat v) (j : Flat f) : Flat (fun t => v t • f t) :=
  h.bilinear (lsmul ℝ ℝ) j

theorem Fine.mul (h : Fine v) (j : Mild w) : Fine (fun t => v t * w t) := h.smul j
theorem Mild.mul_fine (h : Mild v) (j : Fine w) : Fine (fun t => v t * w t) := h.smul_fine j
theorem Mild.mul (h : Mild v) (j : Mild w) : Mild (fun t => v t * w t) := h.smul j
theorem Flat.mul (h : Flat v) (j : Flat w) : Flat (fun t => v t * w t) := h.smul j

variable [GaugeLine]

theorem Flat.smul_osc (h : Flat v) (j : Osc f) : Osc (fun t => v t • f t) :=
  j.bilinear (lsmul ℝ ℝ).flip h

theorem Osc.smul (h : Osc v) (j : Flat f) : Osc (fun t => v t • f t) :=
  h.bilinear (lsmul ℝ ℝ) j

theorem Flat.mul_osc (h : Flat v) (j : Osc w) : Osc (fun t => v t * w t) := h.smul_osc j
theorem Osc.mul (h : Osc v) (j : Flat w) : Osc (fun t => v t * w t) := h.smul j

theorem Osc.neg (h : Osc f) : Osc (fun t => -f t) :=
  h.map (-ContinuousLinearMap.id ℝ E)

theorem Osc.sub (h : Osc f) (k : Osc g) : Osc (fun t => f t - g t) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

end

/-! ## Sums with subpower number of terms -/

section
variable {α : Type} {s : ℋ (Finset α)}
variable {h : ℋ (α → E)}

omit [Run] in
private theorem sum_case :
    Ev ((∑ i ∈ s, h i) = 0) ∨
    ∃ i : ℋ α, Ev (i ∈ s) ∧ Ev (‖∑ j ∈ s, h j‖ ≤ (s.card : ℝ) * ‖h i‖) := by
  suffices k : Ev ((∑ i ∈ s, h i) = 0 ∨
      ∃ i ∈ s, ‖∑ j ∈ s, h j‖ ≤ (s.card : ℝ) * ‖h i‖) by
    simpa only [Ev.or_iff, Ev.exists_iff, Ev.and_iff] using k
  evt []
  rcases s.eq_empty_or_nonempty with e | n
  · left; rw [e, Finset.sum_empty]
  obtain ⟨i, hi, hm⟩ := s.exists_max_image (fun i => ‖h i‖) n
  right
  refine ⟨i, hi, ?_⟩
  simpa only [Finset.sum_const, nsmul_eq_mul] using norm_sum_le_of_le s hm

variable (hs : Bound (Nat.cast (R := ℝ) s.card))
include hs

theorem bound_sum (a : ∀ i : ℋ α, Ev (i ∈ s) → Bound (h i)) :
    Bound (∑ i ∈ s, h i) := by
  rcases sum_case (s := s) (h := h) with e | ⟨i, hi, e⟩
  · dominance only [e]
  dominance only [a i hi, e, hs]

theorem tiny_sum (a : ∀ i : ℋ α, Ev (i ∈ s) → Tiny (h i)) :
    Tiny (∑ i ∈ s, h i) := by
  rcases sum_case (s := s) (h := h) with e | ⟨i, hi, e⟩
  · dominance only [e]
  dominance only [a i hi, e, hs]

variable {a : ℋ (α → I → E)}

theorem fine_sum (l : ∀ i : ℋ α, Ev (i ∈ s) → Fine (a i)) :
    Fine (fun t => ∑ i ∈ s, a i t) :=
  fun t => tiny_sum hs fun i hi => l i hi t

theorem mild_sum (l : ∀ i : ℋ α, Ev (i ∈ s) → Mild (a i)) :
    Mild (fun t => ∑ i ∈ s, a i t) :=
  fun t => bound_sum hs fun i hi => l i hi t

theorem flat_sum (l : ∀ i : ℋ α, Ev (i ∈ s) → Flat (a i)) :
    Flat (fun t => ∑ i ∈ s, a i t) := by
  refine ⟨mild_sum hs fun i hi => (l i hi).mild, fun u v => ?_⟩
  simp only [← Finset.sum_sub_distrib]
  exact tiny_sum hs fun i hi => (l i hi).move u v

/-- Subpower sums preserve the oscillation estimate. -/
theorem osc_sum [GaugeLine] [NormedSpace ℝ E]
    (l : ∀ i : ℋ α, Ev (i ∈ s) → Osc (a i)) : Osc (fun t => ∑ i ∈ s, a i t) := by
  refine ⟨mild_sum hs fun i hi => (l i hi).mild,
    (tiny_sum (h := fun i => GaugeLine.q.mean (a i)) hs fun i hi => (l i hi).cancel).congr ?_⟩
  evt []
  unfold Quad.mean
  rw [← Finset.smul_sum, Finset.sum_comm]

end

/-! Fixed finite coordinates -/

section
variable {α : Type}
variable (s : Finset α)

omit [Run] in
theorem fixed_sum {A : Type} {a : ℋ (α → A → E)} (P : (ℋ (A → E)) → Prop)
    (zero : P (fun _ => 0)) (add : ∀ {f g : ℋ (A → E)}, P f → P g → P (fun t => f t + g t))
    (h : ∀ i ∈ s, P (a i)) : P (fun t => ∑ i ∈ s, a i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {a : ℋ (α → I → E)}

theorem Mild.sum (h : ∀ i ∈ s, Mild (a i)) : Mild (fun t => ∑ i ∈ s, a i t) :=
  fixed_sum s Mild fine_zero.mild Mild.add h

theorem Fine.sum (h : ∀ i ∈ s, Fine (a i)) : Fine (fun t => ∑ i ∈ s, a i t) :=
  fixed_sum s Fine fine_zero Fine.add h

theorem Flat.sum (h : ∀ i ∈ s, Flat (a i)) : Flat (fun t => ∑ i ∈ s, a i t) :=
  fixed_sum s Flat flat_zero Flat.add h

theorem Osc.sum [GaugeLine] [NormedSpace ℝ E]
    (h : ∀ i ∈ s, Osc (a i)) : Osc (fun t => ∑ i ∈ s, a i t) :=
  fixed_sum s Osc osc_zero Osc.add h

end

/-! ## Smooth maps -- keeping the argument in a safe set

Safety is like ranging over a slowly growing compact set in the domain
(see Calc.Safe). We can perturb a safe point in an open set by a tiny
amount without losing safety (assuming local compactness).
-/

section

open Set
variable [NormedSpace ℝ E] [NormedSpace ℝ F]

omit [Run] in
theorem segment_bound {x y z : ℋ E} (h : Ev (z ∈ segment ℝ x y)) :
    Ev (‖z-x‖ ≤ ‖y-x‖) := by
  evt [h]
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact (convex_closedBall x (dist y x)).segment_subset
    (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr le_rfl) h

theorem Tiny.segment {x y z : ℋ E} (h : Tiny (y-x)) (hz : Ev (z ∈ segment ℝ x y)) :
    Tiny (z-x) :=
  h.mono (segment_bound hz)

abbrev Safe (S : Set E) (x : ℋ E) := N.g.Safe S x

omit [NormedSpace ℝ E] in
theorem safe_near [LocallyCompactSpace E] {x y : ℋ E} {S : Set E}
    (h : Safe S x) (hS : IsOpen S) (hy : Tiny (y-x)) :
    Safe S y := by
  refine h.perturb hS ?_
  simp only [dist_eq_norm]
  dominance only [hy]

theorem dom_sub_of_deriv {u : ℋ (E → F)} {x y : ℋ E} {a : ℋ ℝ}
    (d : ∀ z : ℋ E, Ev (z ∈ segment ℝ x y) →
      Ev (DifferentiableAt ℝ u z) ∧ N.g.Dom (fderiv ℝ u z) a) :
    N.g.Dom (u y - u x) (a * ‖y-x‖) :=
  Gauge.dom_segment' fun z hz => by
    obtain ⟨h, d⟩ := d z hz
    refine ⟨h, ?_⟩
    exact d.eval Gauge.Dom.self_norm

def smoothSet (n : ℕ) (u : E → F) := {x | CAt n u x}

omit [Run] in
theorem smoothSet_open (n : ℕ) (u : E → F) : IsOpen (smoothSet n u) := by
  rw [isOpen_iff_mem_nhds]
  exact fun x (h : CAt n u x) => h.eventually (by simp)

variable [LocallyCompactSpace E]

theorem dom_sub_smooth {u : E → F} {x y : ℋ E} {S : Set E}
    (s : Safe S x) (d : COn 1 u S) (h : Tiny (y-x)) :
    N.g.Dom (u y - u x) ‖y-x‖ := by
  suffices N.g.Dom (u y - u x) (1*‖y-x‖) by simpa only [one_mul] using this
  apply dom_sub_of_deriv
  intro z hz
  have sz : Safe (smoothSet 1 u) z :=
    safe_near (s.mono d) (smoothSet_open 1 u) (h.segment hz)
  refine ⟨sz.mem.mono fun hx => (show CAt 1 u _ from hx).diff1,
    sz.dom_of_continuousOn fun x hx => ?_⟩
  exact ((show CAt 1 u _ from hx).continuousAt_fderiv (by simp)).continuousWithinAt

theorem tiny_sub_smooth {u : E → F} {x y : ℋ E} {S : Set E}
    (s : Safe S x) (d : COn 1 u S) (h : Tiny (y-x)) :
    Tiny (u y - u x) := by dominance only [h, dom_sub_smooth s d h]

theorem Flat.smooth {u : E → F} {S : Set E} (h : Flat f)
    (d : COn 1 u S) (s : ∀ t : ℋ I, Safe S (f t)) :
    Flat (fun t => u (f t)) :=
  ⟨fun t => Scale.Bd.zero_iff.mpr ((s t).dom_of_continuousOn fun x hx =>
      (d x hx).continuousAt.continuousWithinAt),
    fun _ t' => tiny_sub_smooth (s t') d (h.move _ _)⟩

end

/-! ## Riding a stick -/

/-- The phase space for directions, in world coordinates
(spacetime and momentum). -/
abbrev W := X 4 × X 3
/-- Spacetime + momentum axes. -/
abbrev Stem := Fin 4 ⊕ Fin 3

/-- A stick for testing ray comparison. Position `z` along the stick
and a vector `v` representing a variation. The horizontal variation
varies by a tiny amount; the vertical variation has no such condition.

The horizontal projection tracks a straight line, parametrized
at constant speed, up to a smaller error. Crucially, this doesn't have to
be *exactly* a segment; nor does the lift have to be an exact flow line. -/
class Ride where
  z : ℋ (I → W)
  v : ℋ (I → W)
  step : ℋ (X 4)
  shape : Ev (∀ t, len (X.tail (z t).1) ≤ 1 ∧ len (z t).2 = 1)
  stepMag : N.Mag (-0.999) step
  stepClose (t : ℋ I) : N.Bd (-1.5) ((z t).1 - (z 0).1 - (t : ℝ) • step)
  angle (t : ℋ I) : N.Bd (-0.999) ((z t).2 - (z 0).2)
  vf : Flat (fun t => (v t).1)
  vm : Mild v

section

variable [Ride]
open Ride

theorem Ride.base (t : ℋ I) : N.Bd (-0.999) ((z t).1 - (z 0).1) := by
  have h : Bound (Subtype.val t) := Scale.Bd.of_le (Ev.all (by
    intro
    simp only [Real.rpow_zero, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact t.2.2))
  dominance only [h, stepMag, stepClose t]

open Filter

/-- The stick-scale region (about `N^(-0.999)`, in full phase space).
Contrast `Halo`: a tiny neighborhood, in spacetime alone. -/
def Beach (x : ℋ W) := N.Bd (-0.999) (x-z 0)

theorem beach (t : ℋ I) : Beach (z t) := by
  unfold Beach
  have d : Ev (‖z t - z 0‖ = max ‖(z t).1 - (z 0).1‖ ‖(z t).2 - (z 0).2‖) := Ev.all rfl
  dominance only [d, Ride.base t, Ride.angle t]

namespace Beach
open scoped VDom
variable {x y u : ℋ W}

theorem near (hx : Beach x) (h : Ev (y ∈ Metric.ball x N.val⁻¹)) : Beach y := by
  have a : Ev (dist y x < N.val⁻¹) := h
  unfold Beach at *
  vdom [hx, a]

theorem sub (hx : Beach x) (hy : Beach y) : N.Bd (-0.999) (x-y) := by
  unfold Beach at *
  vdom [hx, hy]

theorem seg (hx : Beach x) (hy : Beach y) (hu : Ev (u ∈ segment ℝ x y)) :
    Beach u := by
  unfold Beach at *
  vdom [hx, hy, segment_bound hu]

/-- If a property holds throughout, then it holds on a neighborhood
at any single point. Used to equalize derivatives, etc. -/
theorem nhds (hx : Beach x) {q : ℋ (W → Prop)}
    (h : ∀ y : ℋ W, Beach y → Ev (q y)) :
    Ev (∀ᶠ y in nhds x, q y) := by
  have a : Ev (∀ y ∈ Metric.ball x N.val⁻¹, q y) := by
    simp only [Ev.forall_iff, Ev.imp_iff]
    exact fun _ hy => h _ (hx.near hy)
  evt [a]
  exact Eventually.mono (Metric.ball_mem_nhds _ (inv_pos.mpr N.pos)) a

theorem diff_tiny (hx : Beach x) (hy : Beach y) : Tiny (x-y) := by
  dominance only [hx.sub hy]

end Beach
end

/-! ## Some partial derivative identities

Including fields independent of momentum. Valid even with no regularity.
-/

section
omit [Run]
variable [NormedSpace ℝ E]

theorem pd_scale {ι : Type} [Axes E ι] (a : ℝ) (f : E → ℝ) (i : ι) (x : E) :
    pd i (fun y => a * f y) x = a * pd i f x := by
  change fderiv ℝ (a • f) x _ = _
  rw [fderiv_const_smul_field]
  rfl

theorem pd_shift (f : X 4 → ℝ) (v x : X 4) (i : Fin 4) :
    pd i (fun y => f (y+v)) x = pd i f (x+v) := by
  rw [pd, fderiv_comp_add_right]
  rfl

variable (u : X 4 → E) (x : W)

theorem pd_x (i : Fin 4) :
    pd (.inl i) (fun y => u y.1) x = pd i u x.1 := by
  by_cases d : DifferentiableAt ℝ (fun y => u y.1) x
  · exact pd_inl i (x := x.1) (y := x.2) d
  have k : ¬DifferentiableAt ℝ u x.1 := fun h => d (h.comp _ differentiableAt_fst)
  rw [pd, pd, fderiv_zero_of_not_differentiableAt d,
    fderiv_zero_of_not_differentiableAt k]
  rfl

theorem pd_p (i : Fin 3) :
    pd (.inr i) (fun y => u y.1) x = 0 := by
  by_cases d : DifferentiableAt ℝ (fun y => u y.1) x
  · exact (pd_inr i (x := x.2) (y := x.1) d).trans (pd_const i (u x.1))
  rw [pd, fderiv_zero_of_not_differentiableAt d]
  rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail
