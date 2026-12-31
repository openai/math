module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Glyph
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Rack
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Lift
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Plane rank

F D5, symbol proof, given a stress-span hypothesis on the reference
configuration. We work with an annihilator of the columns. Along
a joint-interaction edge the annihilator satisfies constraints
involving the action at all polarizations. Two important mechanisms:

* a sparse set of glancing ruling lines is peeled away using the
  constraints (a stripe containing just one remaining unknown,
  with the action of rank two at that leg);
* for a stress component of the annihilator, the constraints give
  a weighted identity on the values of a quadratic form on the
  ruling directions. We use this after clearing the denominator,
  with or without glancing.

This file develops the rank criterion and the finite-width
argument to arrange the stress hypothesis from a density property.
Together with `Symbol.graded` this gives what the differential solver
using minors needs; see the interface in `Minor.Plane`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Rank

open Place
open scoped Matrix

variable {d : Dim} {k : Kind}

@[expose] public section

abbrev V := Fin 4 → ℂ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

def quad (H : Mat) (k : V) :=
  ∑ u, ∑ v, H u v * (k u * k v)

def minor {L : Type} [Fintype L] [DecidableEq L] (d : L → ℂ) (i : L) :=
  ∏ j ∈ Finset.univ.erase i, d j

/-- Cleared stress constraint. -/
def load {L : Type} [Fintype L] [DecidableEq L] (ξ : V) (H : Mat) (s : Sample L ℂ) :=
  ∑ i, s.w i * quad H (s.k i) * minor (fun j => ξ ⬝ᵥ s.k j) i

def Metric (ξ : V) (H : Mat) : Prop :=
  ∀ u v, EE.pair H (EE.symbol eta eta ξ (Staff.unit u v)) = 0

/-- The stress constraints should detect H up to potential terms. -/
def HasSpan (s : Sample (d.Leg k) ℂ) : Prop :=
  ∀ (ξ : V) (H : Mat), ξ ≠ 0 → H.IsSymm → Metric ξ H →
    (∀ e, load ξ H (s.edge e) = 0) →
    ∃ l : V,
      (∀ i, quad H (s.k i) = (ξ ⬝ᵥ s.k i) * (l ⬝ᵥ s.k i)) ∧
      (l = 0 → H = 0)

/-- Hypotheses for symbol rank. -/
structure Strong (h : Staff d k ℂ) (stress : Bool) : Prop where
  kind : k = .square ∨ k = .loom
  loom : stress → k = .loom
  complex : h.I ≠ 0
  weight (i) : h.s.w i ≠ 0
  plus (e) : h.action e 0 ≠ 0
  det (e p) : (flat (h.action e) p).det ≠ 0
  four (f j) : (h.s.fiber f).four j ≠ 0
  conservation (e) :
    ∑ p, (h.s.edge e).w p • (h.s.edge e).k p = 0
  span : stress → HasSpan h.s

end

/-! ## Stripes of the cloth -/

public theorem dot_four {L : Type} (s : Sample L ℂ) (j : Fin 4 ↪ L)
    (hd : s.four j ≠ 0) {ξ : V} (h : ∀ i, ξ ⬝ᵥ s.k (j i) = 0) :
    ξ = 0 := by
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hd))
  rw [Matrix.mulVec_zero]
  exact funext (fun i => (dotProduct_comm (s.k (j i)) ξ).trans (h i))

theorem grid {α : Type} (P : α × α → Prop)
    (row : ∀ i j, (∀ j', j' ≠ j → P (i,j')) → P (i,j))
    (col : ∀ i j, (∀ i', i' ≠ i → P (i',j)) → P (i,j))
    (small : ∀ j : Fin 4 ↪ α × α, (∀ i, ¬ P (j i)) → False) :
    ∀ x, P x := by
  rintro ⟨i,j⟩
  by_contra h
  obtain ⟨k, hki, hkj⟩ : ∃ k, k ≠ i ∧ ¬ P (k,j) := by
    by_contra! H
    exact h (col i j H)
  have more x (hx : ¬ P (x,j)) : ∃ y, y ≠ j ∧ ¬ P (x,y) := by
    by_contra! H
    exact hx (row x j H)
  obtain ⟨y, hy, hy'⟩ := more i h
  obtain ⟨z, hz, hz'⟩ := more k hkj
  have hi : Function.Injective ![(i,j), (i,y), (k,j), (k,z)] := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [hki, hy, hz, Ne.symm hki, Ne.symm hy, Ne.symm hz]
  apply small ⟨_,hi⟩
  intro a
  fin_cases a
  · exact h
  · exact hy'
  · exact hkj
  · exact hz'

variable {h : Staff d k ℂ} {stress : Bool}

/-- Peeling. A property on legs follows if it holds away
from glancing and on every leg last on its edge. -/
theorem Strong.peel (g : Strong h stress) {ξ : V} (hξ : ξ ≠ 0)
    (P : d.Leg k → Prop)
    (start : ∀ i, ξ ⬝ᵥ h.s.k i ≠ 0 → P i)
    (step : ∀ e p, (∀ q, q ≠ p → P (d.hit e q)) → P (d.hit e p)) :
    ∀ i, P i := by
  have hk := g.kind
  intro i
  obtain ⟨f,x,rfl⟩ := d.leg_fill i (by rcases hk with rfl | rfl <;> decide)
    (by rcases hk with rfl | rfl <;> decide)
  refine grid (fun x => P (d.patch f x)) ?_ ?_ ?_ x
  · intro i j H
    have := step (d.stitch f (false,i)) (d.pointPart (i,j))
    simp only [Dim.hit_stitch, d.atStripe_row (i,j)] at this
    apply this
    intro q hq
    apply H
    change q - i ≠ j
    exact fun e => hq ((sub_eq_iff_eq_add.mp e).trans (add_comm ..))
  · intro i j H
    have := step (d.stitch f (true,j)) (d.pointPart (i,j))
    simp only [Dim.hit_stitch, d.atStripe_col (i,j)] at this
    apply this
    intro q hq
    apply H
    exact fun e => hq (sub_eq_iff_eq_add.mp e)
  · intro j H
    apply hξ
    exact dot_four _ _ (g.four f j) fun i =>
      not_ne_iff.mp fun h => H i (start _ h)

/-! ## Polarization flattening -/

abbrev Polar := Fin 2 → Fin 2 → ℂ

def diag (x : ℂ) : Polar := fun a b => if a = b then x else 0

/-- Contracting an action against an open polar matrix. -/
def read (h : Staff d k ℂ) (e : d.Edge k) (w : Word d) (p : d.Part) (t : Polar) : ℂ :=
  ∑ a, ∑ b, t a b * h.flatten e w p a b

theorem read_eq (e w p t) :
    read h e w p t = ∑ b, t (w p) b * h.action e (Function.update w p b) := by
  rw [read, Finset.sum_comm]
  simp [Staff.flatten]

theorem read_diag (e w p x) :
    read h e w p (diag x) = x * h.action e w := by
  rw [read_eq]; simp [diag]

@[simp] theorem read_zero (e w p) : read h e w p 0 = 0 := by simp [read]

theorem read_smul (e w p) (x : ℂ) (t) :
    read h e w p (x • t) = x * read h e w p t := by
  simp only [read, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The action constraints detect any matrix. -/
theorem Strong.detect (g : Strong h stress) (e p) {t t' : Polar}
    (hread : ∀ w, read h e w p t = read h e w p t') :
    t = t' := by
  funext a
  apply Matrix.vecMul_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (g.det e p)))
  funext c
  specialize hread (Function.update (fun _ => c) p a)
  simp only [read_eq, Function.update_self, Function.update_idem] at hread
  exact hread

/-! ## Equations for an annihilator -/

def layout (d : Dim) (k : Kind) :
    (d.Leg k × Jet × Fin 2 × Fin 2 ⊕ Fin 4 × Fin 4) ≃ Row d k where
  toFun := Sum.elim (fun (i,n,a,b) => .miss i a b n) (fun (u,v) => .stress u v)
  invFun
    | .miss i a b n => .inl (i,n,a,b)
    | .stress u v => .inr (u,v)
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

theorem rows (z : Row d k → ℂ) :
    ∑ r, z r =
      (∑ i, ∑ n, ∑ a, ∑ b, z (.miss i a b n)) + (∑ u, ∑ v, z (.stress u v)) := by
  rw [← Equiv.sum_comp (layout d k), Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  rfl

structure Dual (h : Staff d k ℂ) (stress : Bool) (y : Letters → ℂ) where
  strong : Strong h stress
  hy : y ≠ 0
  z : Row d k → ℂ
  kills (c : Col d k) : ∑ r, z r * h.entry stress y r c = 0

namespace Dual

variable {y : Letters → ℂ} (D : Dual h stress y)

def t (i : d.Leg k) (n : Jet) : Polar := fun a b => D.z (.miss i a b n)

def H : Mat := Matrix.of fun u v => D.z (.stress u v)

theorem eqn (c) :
    (∑ i, ∑ n, ∑ a, ∑ b, D.t i n a b * h.entry stress y (.miss i a b n) c) +
      (∑ u, ∑ v, D.H u v * h.entry stress y (.stress u v) c) = 0 :=
  (rows (fun r => D.z r * h.entry stress y r c)).symm.trans (D.kills c)

include D in
theorem covector : h.covector y ≠ 0 := by
  intro e
  apply D.hy
  funext i
  rcases i with _|i
  · simpa [Staff.covector, D.strong.complex] using congrFun e 0
  · simpa [Staff.covector] using congrFun e i.succ

theorem no (hs : stress = false) : D.H = 0 := by
  subst stress
  ext u v
  simpa [Staff.entry, Staff.pass, Matrix.single_apply, ite_and] using
    D.eqn (.pass u v)

theorem symm (hs : stress = true) : D.H.IsSymm := by
  subst stress
  ext u v
  simpa [Staff.entry, Staff.pass, mul_sub, Finset.sum_sub_distrib, Matrix.single_apply,
    ite_and, sub_eq_zero] using D.eqn (.pass v u)

theorem metric (hs : stress = true) : Metric (h.covector y) D.H := by
  subst stress
  intro u v
  simpa [Staff.entry, EE.pair] using D.eqn (.metric u v)

theorem pin_zero (hs : stress = true) (j) : D.t (pin d k j) none 0 0 = 0 := by
  subst stress
  simpa [Staff.entry, ite_and, -Fin.sum_univ_two, Finset.sum_ite_irrel] using D.eqn (.cushion j)

theorem missing (i : d.Leg k) (a b : Fin 2) (n : Jet) :
    (h.covector y ⬝ᵥ h.s.k i) * (2 * h.I * D.t i n a b) =
      if a = b ∧ n = none then h.s.w i * quad D.H (h.s.k i) else 0 := by
  have eqn := D.eqn (.miss i a b n)
  simp only [Staff.entry, ite_and, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero] at eqn
  have e : (∑ u, ∑ v, D.H u v * (-2 * h.s.w i ^ 2 * h.s.k i u * h.s.k i v)) =
      (-2 * h.s.w i ^ 2) * quad D.H (h.s.k i) := by
    simp only [quad, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e, ← ite_and (a = b)] at eqn
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (D.strong.weight i))
  by_cases hab : a = b ∧ n = none
  · rw [ite_eq_left hab]
    rw [ite_eq_left hab] at eqn
    cases stress
    · rw [D.no rfl]
      simp only [Bool.false_eq_true, ↓reduceIte] at eqn
      simp only [quad, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
      linear_combination eqn
    · simp only [↓reduceIte] at eqn
      linear_combination eqn
  · rw [ite_eq_right hab] at eqn ⊢
    rw [ite_self] at eqn
    linear_combination eqn

theorem joint (e w g t) :
    ∑ p, ∑ n, read h e w p (D.t (d.hit e p) n) * h.read e g t y p n = 0 := by
  have E := D.eqn (.joint e w g t)
  simp only [Staff.entry, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, add_zero] at E
  rw [← d.bill_eq] at E
  simpa only [Dim.bill, Dim.part_hit, read, Finset.sum_mul, mul_assoc] using E

/-! ## Normal jets and reduced constraint -/

theorem other (p : d.Part) : ∃ g : Duo d, p ≠ g.1.1 ∧ p ≠ g.1.2 := by
  obtain ⟨q,hq⟩ := exists_ne p
  have h : ({p,q} : Finset d.Part).card < Fintype.card d.Part := by
    simp [Dim.Part, Ne.symm hq]
    exact lt_of_lt_of_le (by decide) d.big
  have h' : 0 < (({p,q} : Finset d.Part)ᶜ).card := by
    rw [Finset.card_compl]
    exact Nat.sub_pos_of_lt h
  obtain ⟨r,hr⟩ := Finset.card_pos.mp h'
  simp at hr
  exact ⟨⟨(q,r),Ne.symm hr.2⟩, hq.symm, Ne.symm hr.1⟩

theorem jets : ∀ i n, D.t i (some n) = 0 := by
  refine D.strong.peel D.covector _ ?_ ?_
  · intro i hi n
    funext a b
    simpa [hi, D.strong.complex] using D.missing i a b (some n)
  · intro e p hp n
    apply D.strong.detect e p
    intro w
    obtain ⟨g,hg₁,hg₂⟩ := other p
    have E := D.joint e w g (some (p,n))
    simp only [Jet, Fintype.sum_option, Staff.read_base, Option.isSome_some, ite_true,
      mul_zero, zero_add, Staff.read_defect] at E
    rw [Finset.sum_eq_single p] at E
    · simpa [h.defect_only e g p _ hg₁ hg₂, -Fin.sum_univ_two] using E
    · intro q _ hq
      simp [hp q hq]
    · simp

/-- The remaining open-leg polar matrices, renormalized. -/
def value (i : d.Leg k) : Polar := (2 * h.I) • D.t i none

theorem times (i) :
    (h.covector y ⬝ᵥ h.s.k i) • D.value i =
      diag (h.s.w i * quad D.H (h.s.k i)) := by
  funext a b
  simpa only [value, diag, and_true, Pi.smul_apply, smul_eq_mul] using D.missing i a b none

theorem vanishes (e w) :
    ∑ p, read h e w p (D.value (d.hit e p)) = 0 := by
  obtain ⟨g,_⟩ := other d.mark
  have E := D.joint e w g none
  simp only [Jet, Fintype.sum_option, D.jets, read_zero, zero_mul, Finset.sum_const_zero,
    Staff.read_base, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, mul_one, add_zero] at E
  simp only [value, read_smul, ← Finset.mul_sum, E, mul_zero]

/-- Weighted constraints on H, by clearing against one product
of ruling frequencies. -/
theorem loaded (e) : load (h.covector y) D.H (h.s.edge e) = 0 := by
  let f (p : d.Part) := h.covector y ⬝ᵥ h.s.k (d.hit e p)
  have hp (p) : (∏ q, f q) = minor f p * f p :=
    (Finset.prod_erase_mul _ f (Finset.mem_univ p)).symm
  apply mul_left_cancel₀ (D.strong.plus e)
  calc
    _ = (∏ q, f q) * ∑ p, read h e 0 p (D.value (d.hit e p)) := by
      rw [load, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hp p, mul_assoc (minor _ _), ← read_smul]
      dsimp only [f]
      rw [D.times, read_diag]
      change h.action e 0 *
        (h.s.w (d.hit e p) * quad D.H (h.s.k (d.hit e p)) * minor f p)
        = minor f p * _
      ring
    _ = _ := by rw [D.vanishes, mul_zero, mul_zero]

/-! ## Return from the stress span to the open-leg values -/

/-- Identify remaining matrices by peeling towards a potential solution. -/
theorem potential (l : V)
    (hl : ∀ i, quad D.H (h.s.k i) = (h.covector y ⬝ᵥ h.s.k i) * (l ⬝ᵥ h.s.k i)) :
    ∀ i, D.value i = diag (h.s.w i * (l ⬝ᵥ h.s.k i)) := by
  let sol i := diag (h.s.w i * (l ⬝ᵥ h.s.k i))
  have joint (e w) : ∑ p, read h e w p (sol (d.hit e p)) = 0 := by
    have he := congrArg (l ⬝ᵥ ·) (D.strong.conservation e)
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at he
    change (∑ p, h.s.w (d.hit e p) * (l ⬝ᵥ h.s.k (d.hit e p))) = 0 at he
    simp only [sol, read_diag, ← Finset.sum_mul, he, zero_mul]
  refine D.strong.peel D.covector _ ?_ ?_
  · intro i hi
    have hx := D.times i
    rw [hl] at hx
    funext a b
    apply mul_left_cancel₀ hi
    have hy := congrFun (congrFun hx a) b
    simp only [diag, Pi.smul_apply, smul_eq_mul] at hy
    rw [hy, diag, mul_ite, mul_zero, mul_left_comm (h.s.w i)]
  · intro e p hp
    apply D.strong.detect e p
    intro w
    have hx := sub_eq_zero.mpr ((D.vanishes e w).trans (joint e w).symm)
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p] at hx
    · exact sub_eq_zero.mp hx
    · intro q _ hq
      exact sub_eq_zero.mpr (congrArg _ (hp q hq))
    · simp

theorem H_zero : D.H = 0 := by
  cases stress
  · exact D.no rfl
  obtain rfl := D.strong.loom rfl
  obtain ⟨l,hl,hzero⟩ := D.strong.span rfl _ _ D.covector
    (D.symm rfl) (D.metric rfl) D.loaded
  apply hzero
  apply dot_four _ _ (D.strong.four 0 (stars d))
  intro j
  have e := congrFun (congrFun (D.potential l hl (pin d .loom j)) 0) 0
  simp only [diag, value, Pi.smul_apply, smul_eq_mul, ite_true, D.pin_zero rfl, mul_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (D.strong.weight _)

theorem t_zero (i n) : D.t i n = 0 := by
  rcases n with _|n
  · have hv := D.potential 0 (by simp [D.H_zero, quad]) i
    have hz : D.value i = 0 := by rw [hv]; funext a b; simp [diag]
    exact (smul_eq_zero.mp hz).resolve_left (mul_ne_zero two_ne_zero D.strong.complex)
  · exact D.jets i n

theorem trivial : D.z = 0 := by
  funext r
  cases r with
  | stress u v => exact congrFun (congrFun D.H_zero u) v
  | miss i a b n => exact congrFun (congrFun (D.t_zero i n) a) b

end Dual

/-! ## Surjectivity -/

public theorem via_rows {m n R : Type} [Fintype m] [Fintype n] [Field R] (A : Matrix m n R)
    (h : ∀ z : m → R, (∀ c, ∑ r, z r * A r c = 0) → z = 0) :
    Function.Surjective A.mulVec := by
  classical
  have ht : (Matrix.toLin' Aᵀ).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun z hz => h z fun c => (dotProduct_comm z (Aᵀ c)).trans (congrFun hz c)
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ ht
  obtain ⟨B,rfl⟩ := Matrix.toLin'.surjective g
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_one, Matrix.toLin'.injective.eq_iff] at hg
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨Bᵀ, by simpa using congrArg Matrix.transpose hg⟩

public theorem Strong.surjective (g : Strong h stress)
    (y : Letters → ℂ) (hy : y ≠ 0) :
    Function.Surjective (Matrix.of (h.entry stress y)).mulVec :=
  via_rows _ fun z hz =>
    (show Dual h stress y from ⟨g, hy, z, hz⟩).trivial

/-! ## Stress span

Next we give a criterion for the stress hypothesis. First,
the metric columns detect any remaining pure trace.
-/

theorem half : (EE.half : ℂ) = 2⁻¹ := by simp [EE.half]

theorem pair_sym (ξ v : V) :
    EE.pair eta (EE.sym ξ v) = 2 * ((eta *ᵥ ξ) ⬝ᵥ v) := by
  rw [eta_mulVec]
  simp [EE.pair, EE.sym, eta, dotProduct, Fin.sum_univ_four]
  ring

theorem metric_diag (ξ : V) (u : Fin 4) :
    EE.pair eta (EE.symbol eta eta ξ (Staff.unit u u)) =
      2 * ((eta *ᵥ ξ) u ^ 2 - (ξ ⬝ᵥ (eta *ᵥ ξ)) * eta u u) := by
  have rev := (@eta_metric ℂ _).pair_rev (by simp)
  have raise := (@eta_metric ℂ _).pair_raise_self
  rw [Matrix.inv_eq_left_inv eta_sq] at rev raise
  have unit : (Staff.unit u u : Mat) = Matrix.single u u 1 := by
    ext i j; simp only [Staff.unit, Matrix.smul_apply, Matrix.add_apply, half, smul_eq_mul]; ring
  have pair : EE.pair eta (Matrix.single u u (1:ℂ)) = eta u u := by
    simp [EE.pair, Matrix.single_apply, ite_and]
  have vec (v : V) : Matrix.single u u 1 *ᵥ v = Pi.single u (v u) := by
    rw [Matrix.single_mulVec, one_mul]; rfl
  rw [EE.symbol, raise, rev, EE.ricciSymbol, EE.pair_sub, EE.pair_smul, pair_sym, unit,
    EE.gaugeSymbol, pair, half, dotProduct_sub, dotProduct_smul, smul_eq_mul, vec,
    dotProduct_single, dotProduct_comm ξ]
  ring

theorem Metric.trace {ξ : V} (hξ : ξ ≠ 0) (c : ℂ)
    (h : Metric ξ (c • eta)) : c = 0 := by
  by_contra hc
  let q := ξ ⬝ᵥ (eta *ᵥ ξ)
  have eq (u) : (eta *ᵥ ξ) u ^ 2 = q * eta u u := by
    have hu := h u u
    rw [EE.smul_pair, metric_diag] at hu
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hc)).resolve_left
      two_ne_zero)
  simp only [eta_mulVec] at eq
  have h0 : ξ 0 = 0 := by simpa [eta] using eq 3
  have h3 : ξ 3 = 0 := by simpa [eta] using eq 0
  have h1 : ξ 1 ^ 2 = q := by simpa [eta] using eq 1
  have h2 : ξ 2 ^ 2 = q := by simpa [eta] using eq 2
  have hq : q = ξ 1 ^ 2 + ξ 2 ^ 2 := by
    simp [q, dotProduct, Fin.sum_univ_four, eta_mulVec, h0, h3, sq]
  rw [h1, h2] at hq
  have : q = 0 := by linear_combination -hq
  apply hξ
  funext i
  fin_cases i
  · exact h0
  · exact sq_eq_zero_iff.mp (h1.trans this)
  · exact sq_eq_zero_iff.mp (h2.trans this)
  · exact h3

/-- Ruling vector at real slopes. -/
def rayR (x z : ℝ) : Fin 4 → ℝ :=
  ![-(EE.half * (z^2 + x^2)), -z, -x, -1]

def ray (x z : ℝ) : V := fun i => rayR x z i

theorem ray_eq (x z : ℝ) :
    ray x z =
      ![-(2⁻¹ * ((z : ℂ)^2 + (x : ℂ)^2)), -(z:ℂ), -(x:ℂ), -1] := by
  funext i
  fin_cases i <;> simp [ray, rayR, EE.half]

theorem quartic (a b c d e : ℂ)
    (h : ∀ t : ℝ, a/4 * (t:ℂ)^4 + b * (t:ℂ)^3 + c * (t:ℂ)^2 + 2*d*t + e = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have he : e = 0 := by simpa using h 0
  subst e
  have h₁ := h 1
  have h₂ := h (-1)
  have h₃ := h 2
  have h₄ := h (-2)
  push_cast at h₁ h₂ h₃ h₄
  have ha : a = 0 := by
    linear_combination (h₃ + h₄ - 4*(h₁ + h₂))/6
  have hb : b = 0 := by
    linear_combination (h₃ - h₄ - 2*(h₁ - h₂))/12
  subst a b
  exact ⟨rfl, rfl, by linear_combination (h₁+h₂)/2,
    by linear_combination (h₁-h₂)/4, rfl⟩

theorem pure {H : Mat} (s : H.IsSymm) (h : ∀ x z, quad H (ray x z) = 0) :
    H = (-H 0 3) • eta := by
  simp only [ray_eq, quad, Fin.sum_univ_four] at h
  -- Normalize all matrix entries to upper triangular.
  simp only [s.apply 0 1, s.apply 0 2, s.apply 0 3, s.apply 1 2,
    s.apply 1 3, s.apply 2 3] at h
  obtain ⟨h00,h01,h11,h13,h33⟩ :=
    quartic (H 0 0) (H 0 1) (H 1 1 + H 0 3) (H 1 3) (H 3 3) (by
      intro t
      have e := h 0 t
      simp at e
      linear_combination e)
  obtain ⟨_,h02,h22,h23,_⟩ :=
    quartic (H 0 0) (H 0 2) (H 2 2 + H 0 3) (H 2 3) (H 3 3) (by
      intro t
      have e := h t 0
      simp at e
      linear_combination e)
  replace h11 := eq_neg_of_add_eq_zero_left h11
  replace h22 := eq_neg_of_add_eq_zero_left h22
  have h12 : H 1 2 = 0 := by
    have e := h 1 1
    simp [h00, h01, h02, h11, h22, h13, h23, h33] at e
    linear_combination e / 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eta, s.apply 0 1, s.apply 0 2, s.apply 0 3, s.apply 1 2, s.apply 1 3,
      s.apply 2 3, h00, h01, h02, h11, h12, h22, h13, h23, h33]

/-! ### Interpolation criterion

Suppose that if the stress constraints hold on the available
edges, they hold on **any** one-edge conserving configuration
with spanning velocities. Use configurations consisting of
four anchors (with repetitions), plus the arbitrary velocity
we're interpolating at.
-/

variable {L : Type}

@[expose] public section

def embed (s : Sample L ℝ) : Sample L ℂ := algebraMap ℝ ℂ ∘ s

theorem embed_maps (s : Sample L ℝ) : Maps (algebraMap ℝ ℂ) s (embed s) :=
  fun _ => rfl

variable {R : Type} [Field R] [CharZero R]

def Conserving [Fintype L] (s : Sample L R) : Prop :=
  ∑ i, s.w i • s.k i = 0

def Spans (s : Sample L R) : Prop :=
  ∀ z, (∀ i, z ⬝ᵥ s.k i = 0) → z = 0

def Spreads (s : Sample (d.Leg k) ℝ) : Prop :=
  ∀ (ξ : V) (H : Mat), (∀ e, load ξ H (embed (s.edge e)) = 0) →
    ∀ u : Sample d.Part ℝ, Conserving u → Spans u → load ξ H (embed u) = 0

end

theorem embed_k (s : Sample L ℝ) (i : L) :
    (embed s).k i = ray (s.x i) (s.z i) :=
  funext fun a => ((embed_maps s).k i a).symm

public theorem Conserving.embed_sample [Fintype L] {s : Sample L ℝ} (h : Conserving s) :
    Conserving (embed s) := by
  funext a
  have e := congrArg (algebraMap ℝ ℂ) (congrFun h a)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    (embed_maps s).w, (embed_maps s).k, Pi.zero_apply, map_zero] using e

/-- Four anchors off glancing. -/
structure Anchors (ξ : V) where
  pt : Fin 4 → ℝ × ℝ
  clear (j) : ξ ⬝ᵥ ray (pt j).1 (pt j).2 ≠ 0
  det : (Matrix.of fun j a => ray (pt j).1 (pt j).2 a).det ≠ 0

theorem anchors [Fintype L] (big : 7 ≤ Fintype.card L)
    (s : Sample L ℝ) (hs : ∀ j, (embed s).four j ≠ 0)
    (ξ : V) (hξ : ξ ≠ 0) :
    Nonempty (Anchors ξ) := by
  classical
  let P i := ξ ⬝ᵥ (embed s).k i = 0
  have small : Fintype.card {i // P i} < 4 := by
    by_contra! h
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin 4) ((Fintype.card_fin _).le.trans h)
    exact hξ (dot_four _ _ (hs (j.trans (Function.Embedding.subtype P))) (fun i => (j i).2))
  have many : Fintype.card (Fin 4) ≤ Fintype.card {i // ¬ P i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    omega
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le many
  let j' := j.trans (Function.Embedding.subtype _)
  exact ⟨{
    pt i := (s.x (j' i), s.z (j' i))
    clear i := by
      dsimp only
      rw [← embed_k]
      exact (j i).2
    det := by
      simp only [← embed_k]
      exact hs j'
  }⟩

/-- Conserve with prescribed weight on one target leg if the
remaining columns span. -/
theorem at_target [Fintype L] (k : L → Fin 4 → ℝ) (r : L)
    (full : ∀ z, (∀ i, i ≠ r → z ⬝ᵥ k i = 0) → z = 0) :
    ∃ w : L → ℝ, w r = 1 ∧ ∑ i, w i • k i = 0 := by
  classical
  let A : Matrix (Option (Fin 4)) L ℝ :=
    Matrix.of fun n i => n.elim (if i = r then 1 else 0) (k i)
  have onto : Function.Surjective A.mulVec := by
    apply via_rows
    intro z hz
    simp only [Fintype.sum_option, A, Matrix.of_apply, Option.elim] at hz
    have h : z ∘ some = 0 :=
      full _ (fun i hi => by
        have := hz i
        rw [ite_eq_right hi, mul_zero, zero_add] at this
        exact this)
    have hs (i) : z (some i) = 0 := congrFun h i
    funext n
    rcases n with _|i
    · simpa [hs] using hz r
    · exact hs i
  obtain ⟨w,hw⟩ := onto (fun n => n.elim 1 (fun _ => 0))
  refine ⟨w, ?_, ?_⟩
  · simpa [Matrix.mulVec, dotProduct, A] using congrFun hw none
  · funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (dotProduct_comm w (A (some a))).trans (congrFun hw (some a))

namespace Anchors

variable {ξ : V} (a : Anchors ξ)

def basis (j : Fin 4) := ray (a.pt j).1 (a.pt j).2

def matrix : Mat := Matrix.of fun j => a.basis j

theorem unit : IsUnit a.matrix := (Matrix.isUnit_iff_isUnit_det _).mpr
  (isUnit_iff_ne_zero.mpr a.det)

/-- Specify the potential on the basis by the desired identity. -/
theorem potential (H : Mat) :
    ∃ l : V, ∀ j,
      quad H (a.basis j) = (ξ ⬝ᵥ a.basis j) * (l ⬝ᵥ a.basis j) := by
  have onto := Matrix.mulVec_surjective_iff_isUnit.mpr a.unit
  obtain ⟨l,hl⟩ := onto (fun j => quad H (a.basis j) / (ξ ⬝ᵥ a.basis j))
  refine ⟨l, fun j => ?_⟩
  have e : (a.basis j ⬝ᵥ l) = _ := congrFun hl j
  rw [dotProduct_comm l, e]
  exact (mul_div_cancel₀ _ (a.clear j)).symm

include a in
theorem complete (z : Fin 4 → ℝ)
    (hz : ∀ j, z ⬝ᵥ rayR (a.pt j).1 (a.pt j).2 = 0) :
    z = 0 := by
  let x : V := fun i => z i
  have hx : x = 0 := by
    apply Matrix.mulVec_injective_of_isUnit a.unit
    rw [Matrix.mulVec_zero]
    funext j
    show a.basis j ⬝ᵥ x = 0
    rw [dotProduct_comm]
    simpa only [x, basis, ray, dotProduct, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_zero] using congrArg Complex.ofReal (hz j)
  exact funext fun i => Complex.ofReal_eq_zero.mp (congrFun hx i)

/-- A testing edge. -/
theorem challenge [Fintype L] (hL : 5 ≤ Fintype.card L) (x z : ℝ) :
    ∃ (u : Sample L ℝ) (r : L),
      Conserving u ∧ Spans u ∧ (embed u).w r = 1 ∧
      (embed u).k r = ray x z ∧
      ∀ i, i ≠ r → ∃ j, (embed u).k i = a.basis j := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Option (Fin 4)) ≤ Fintype.card L by simpa using hL)
  let r := e none
  let f (i : L) := (Function.invFun e i).getD 0
  let v (i : L) := if i = r then (x,z) else a.pt (f i)
  let k i := rayR (v i).1 (v i).2
  have full (l) (hl : ∀ i, i ≠ r → l ⬝ᵥ k i = 0) : l = 0 := by
    apply a.complete l
    intro j
    have ne : e (some j) ≠ r := e.injective.ne (by simp)
    have he : f (e (some j)) = j := by
      dsimp only [f]
      rw [Function.leftInverse_invFun e.injective _]
      rfl
    simpa only [k, v, ite_eq_right ne, he] using hl _ ne
  obtain ⟨w,hw,hk⟩ := at_target k r full
  let u := Sample.make (fun i => (v i).1) (fun i => (v i).2) w
  have uk (i) : (embed u).k i = ray (v i).1 (v i).2 := embed_k u i
  refine ⟨u, r, hk, fun l hl => full l (fun i _ => hl i), ?_, ?_, ?_⟩
  · change algebraMap ℝ ℂ (w r) = 1
    rw [hw, map_one]
  · simpa [v] using uk r
  · intro i hi
    exact ⟨f i, by simpa only [v, basis, ite_eq_right hi] using uk i⟩

end Anchors

/-- Transfer an identity holding off one leg via a single load constraint. -/
theorem last_leg [Fintype L] [DecidableEq L] (u : Sample L ℂ)
    (r : L) (ξ : V) (H : Mat) (l : V)
    (hc : Conserving u) (hz : load ξ H u = 0)
    (hne : ∀ i, i ≠ r → ξ ⬝ᵥ u.k i ≠ 0) (hw : u.w r ≠ 0)
    (h : ∀ i, i ≠ r → quad H (u.k i) = (ξ ⬝ᵥ u.k i) * (l ⬝ᵥ u.k i)) :
    quad H (u.k r) = (ξ ⬝ᵥ u.k r) * (l ⬝ᵥ u.k r) := by
  let d (i : L) := ξ ⬝ᵥ u.k i
  let f (i : L) := (ξ ⬝ᵥ u.k i) * (l ⬝ᵥ u.k i)
  have e : (∑ i, u.w i * f i * minor d i) = 0 := calc
    _ = (∏ i, d i) * (l ⬝ᵥ ∑ i, u.w i • u.k i) := by
      rw [dotProduct_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_prod_erase _ d (Finset.mem_univ i), dotProduct_smul, smul_eq_mul]
      change u.w i * (d i * _) * minor d i = d i * minor d i * _
      ring
    _ = 0 := by rw [hc, dotProduct_zero, mul_zero]
  have m : minor d r ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => hne i (Finset.mem_erase.mp hi).1
  have t := sub_eq_zero.mpr (hz.trans e.symm)
  rw [load, ← Finset.sum_sub_distrib, Finset.sum_eq_single r] at t
  · exact mul_left_cancel₀ hw (mul_right_cancel₀ m (sub_eq_zero.mp t))
  · intro i _ hi; rw [h i hi]; exact sub_self _
  · simp

theorem interpolate [Fintype L] [DecidableEq L]
    (big : 5 ≤ Fintype.card L)
    (ξ : V) (H : Mat) (a : Anchors ξ)
    (hu : ∀ u : Sample L ℝ, Conserving u → Spans u → load ξ H (embed u) = 0) :
    ∃ l : V, ∀ x z, quad H (ray x z) = (ξ ⬝ᵥ ray x z) * (l ⬝ᵥ ray x z) := by
  obtain ⟨l,hl⟩ := a.potential H
  refine ⟨l, ?_⟩
  intro x z
  obtain ⟨u,r,hc,hs,hw,hr,he⟩ := a.challenge big x z
  rw [← hr]
  refine last_leg _ _ _ _ _ hc.embed_sample (hu u hc hs) ?_ (hw ▸ one_ne_zero) ?_
  · intro i hi
    obtain ⟨j,hj⟩ := he i hi
    rw [hj]
    exact a.clear j
  · intro i hi
    obtain ⟨j,hj⟩ := he i hi
    rw [hj]
    exact hl j

/-! ## Transfer to the actual plane matrix -/

theorem seven (d : Dim) : 7 ≤ Fintype.card d.Part := by
  rw [ZMod.card]
  exact le_trans (by decide) d.big

theorem weight_ne (hk : k = .square ∨ k = .loom) {s : Sample (d.Leg k) ℝ}
    (hr : Regular s) (i : d.Leg k) : s.w i ≠ 0 := by
  obtain ⟨f,x,rfl⟩ := d.leg_fill i (by rcases hk with rfl | rfl <;> decide)
    (by rcases hk with rfl | rfl <;> decide)
  let e := d.stitch f (false,x.1)
  let p := d.pointPart x
  let I : Subset₁ d.Part :=
    ⟨{p}, by rw [Finset.card_singleton]; exact ⟨le_rfl, le_trans (by decide) (seven d)⟩⟩
  have h := hr (.long e I)
  rw [gap] at h
  simp only [I, Sample.long, Finset.sum_singleton] at h
  change s.w (d.hit (d.stitch f (false,x.1)) (d.pointPart x)) ≠ 0 at h
  rwa [Dim.hit_stitch, Dim.atStripe_row] at h

theorem Spreads.span {s : Sample (d.Leg .loom) ℝ} (g : Spreads s)
    (hf : ∀ f j, (embed (s.fiber f)).four j ≠ 0) : HasSpan (embed s) := by
  intro ξ H hξ symm metric edges
  have big : 7 ≤ Fintype.card d.Point := by
    rw [Fintype.card_prod]
    exact le_trans (by decide) (Nat.mul_le_mul (seven d) (seven d))
  obtain ⟨a⟩ := anchors big _ (hf 0) ξ hξ
  obtain ⟨l,hl⟩ := interpolate (le_trans (by decide) (seven d)) ξ H a (g ξ H edges)
  refine ⟨l, fun i => ?_, ?_⟩
  · rw [embed_k]; exact hl _ _
  · rintro rfl
    have e := pure symm (fun x z => by simpa using hl x z)
    let c := -H 0 3
    have g : Metric ξ (c • eta) := e ▸ metric
    have z : -H 0 3 = 0 := g.trace hξ c
    exact e.trans (by rw [z, zero_smul])

theorem flat_ne [DecidableEq L] (A : Gen.Word L → ℝ) (p : L)
    (h : (flat A p).det ≠ 0) :
    (flat (algebraMap ℝ ℂ ∘ A) p).det ≠ 0 := by
  rw [← map_det (algebraMap ℝ ℂ) (flat A p) (flat (algebraMap ℝ ℂ ∘ A) p) (fun _ _ => rfl)]
  exact (map_ne_zero _).mpr h

theorem strong {s : Sample (d.Leg k) ℝ} (hk : k = .square ∨ k = .loom)
    (hr : Regular s) (hc : ∀ e, Conserving (s.edge e))
    (spread : k = .loom → Spreads s)
    (hs : stress → k = .loom) :
    Strong (witness s) stress := by
  let ι := algebraMap ℝ ℂ
  have hf (f j) : (embed (s.fiber f)).four j ≠ 0 := by
    rw [← (embed_maps _).four]
    exact (map_ne_zero ι).mpr (hr (.four f j))
  refine {
    kind := hk
    loom := hs
    complex := Complex.I_ne_zero
    weight i := (map_ne_zero ι).mpr (weight_ne hk hr i)
    plus e := (map_ne_zero ι).mpr (hr (.plus e))
    det e p := flat_ne (s.edge e).action p (hr (.flatten e p))
    four := hf
    conservation e := (hc e).embed_sample
    span h := ?_
  }
  obtain rfl := hs h
  exact (spread rfl).span hf

open MvPolynomial

public theorem rank [Boards] (s : Sample (d.Leg k) ℝ)
    (hk : k = .square ∨ k = .loom)
    (hr : Regular s) (hc : ∀ e, Conserving (s.edge e))
    (spread : k = .loom → Spreads s)
    (hs : stress → k = .loom) (y : Letters → ℂ) (hy : y ≠ 0) :
    Function.Surjective
      ((matrix d k stress).map (eval₂Hom (subst s).toRingHom y)).mulVec := by
  have hm : (matrix d k stress).map (eval₂Hom (subst s).toRingHom y) =
      Matrix.of ((witness s).entry stress y) :=
    Matrix.ext (eval_ref s (Boards.fires s hr) stress y)
  rw [hm]
  exact (strong hk hr hc spread hs).surjective y hy

/-! ## Finite tests for spreading

A finite-rank argument. Keep track of a separated presentation of
each expression as a function of symbol covector/stress dual and
edge sample: sums of coefficients in the former times real
polynomials in the latter. Then choose a basis of feature vectors.
-/

theorem thin {I α : Type} [Fintype I] [Nonempty α] (f : α → I → ℝ)
    {m : ℕ} (hm : Fintype.card I ≤ m) :
    ∃ v : Fin m → α, ∀ l : I → ℝ,
      (∀ i, l ⬝ᵥ f (v i) = 0) → ∀ a, l ⬝ᵥ f a = 0 := by
  obtain ⟨s,hs,he,ind⟩ := exists_linearIndependent ℝ (Set.range f)
  let : Finite s := ind.finite
  let : Fintype s := Fintype.ofFinite s
  have bound := ind.fintype_card_le_finrank
  rw [Module.finrank_pi] at bound
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    ((bound.trans hm).trans (Fintype.card_fin m).ge)
  choose w hw using (fun i : s => hs i.property)
  refine ⟨Function.extend e w (fun _ => Classical.ofNonempty), ?_⟩
  intro l hl a
  have h : f a ∈ Submodule.span ℝ s := he.symm ▸ Submodule.subset_span (Set.mem_range_self a)
  refine Submodule.span_induction (p := fun x _ => l ⬝ᵥ x = 0) ?_ ?_ ?_ ?_ h
  · intro x hx
    simpa [e.injective.extend_apply, hw] using hl (e ⟨x,hx⟩)
  · exact dotProduct_zero _
  · intro x y _ _ h k
    rw [dotProduct_add, h, k, add_zero]
  · intro c x _ h
    rw [dotProduct_smul, h, smul_zero]

def Separated (f : Sample L ℝ → V → Mat → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → Poly L) (c : V → Mat → I → ℂ),
    ∀ s ξ H, f s ξ H = ∑ i, (aeval s (p i)) • c ξ H i

namespace Separated

theorem const (g : V → Mat → ℂ) :
    Separated (L := L) (fun _ => g) :=
  ⟨Unit, inferInstance, fun _ => 1, fun ξ H _ => g ξ H, by simp⟩

theorem poly (p : Poly L) (u : Sample L ℝ → ℂ) (hu : ∀ s, u s = ↑(aeval s p)) :
    Separated (fun s _ _ => u s) :=
  ⟨Unit, inferInstance, fun _ => p, fun _ _ _ => 1, by simp [hu, Complex.real_smul]⟩

variable {f g : Sample L ℝ → V → Mat → ℂ}

theorem add (hf : Separated f) (hg : Separated g) :
    Separated (fun s ξ H => f s ξ H + g s ξ H) := by
  obtain ⟨I,_,p,c,h⟩ := hf
  obtain ⟨J,_,q,d,k⟩ := hg
  refine ⟨I ⊕ J, inferInstance, Sum.elim p q, fun ξ H => Sum.elim (c ξ H) (d ξ H), ?_⟩
  simp [h, k, Fintype.sum_sum_type]

theorem mul (hf : Separated f) (hg : Separated g) :
    Separated (fun s ξ H => f s ξ H * g s ξ H) := by
  obtain ⟨I,_,p,c,h⟩ := hf
  obtain ⟨J,_,q,d,k⟩ := hg
  refine ⟨I × J, inferInstance, fun i => p i.1 * q i.2,
    fun ξ H i => c ξ H i.1 * d ξ H i.2, ?_⟩
  intro s ξ H
  simp only [h, k, Fintype.sum_prod_type, map_mul, Finset.sum_mul_sum,
    Complex.real_smul, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

variable {α : Type} {u : Sample L ℝ → V → Mat → α → ℂ}

theorem sum (t : Finset α) (h : ∀ i, Separated (fun s ξ H => u s ξ H i)) :
    Separated (fun s ξ H => ∑ i ∈ t, u s ξ H i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem prod (t : Finset α) (h : ∀ i, Separated (fun s ξ H => u s ξ H i)) :
    Separated (fun s ξ H => ∏ i ∈ t, u s ξ H i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | insert i _ hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem load_expression [Fintype L] [DecidableEq L] :
    Separated (L := L) (fun s ξ H => load ξ H (embed s)) := by
  have hk (i : L) (a) : Separated (L := L) (fun s _ _ => (embed s).k i a) := by
    refine poly ((indets L).k i a) _ (fun s => ?_)
    rw [(maps_indets s).k]
    exact ((embed_maps s).k i a).symm
  have hw (i : L) : Separated (L := L) (fun s _ _ => (embed s).w i) := by
    refine poly ((indets L).w i) _ (fun s => ?_)
    rw [(maps_indets s).w]
    exact ((embed_maps s).w i).symm
  simp only [load, quad, minor, dotProduct]
  apply sum
  intro i
  apply mul
  · apply mul (hw i)
    apply sum
    intro a
    apply sum
    intro b
    exact (const (fun _ H => H a b)).mul ((hk i a).mul (hk i b))
  · apply prod
    intro j
    apply sum
    intro a
    exact (const (fun ξ _ => ξ a)).mul (hk j a)

end Separated

/-- A width bound depending only on the leg set. `f` can be a
distinguished edge read out from a configuration. -/
public theorem width (L : Type) [Fintype L] [DecidableEq L] :
    ∃ N : ℕ, ∀ (α : Type) [Nonempty α] (f : α → Sample L ℝ),
      (∀ P : Poly L, (∀ a, aeval (f a) P = 0) →
        ∀ u : Sample L ℝ, Conserving u → Spans u → aeval u P = 0) →
      ∀ m : ℕ, N ≤ m → ∃ v : Fin m → α,
        ∀ ξ H, (∀ i, load ξ H (embed (f (v i))) = 0) →
          ∀ u : Sample L ℝ, Conserving u → Spans u → load ξ H (embed u) = 0 := by
  obtain ⟨I,_,p,c,h⟩ := Separated.load_expression (L := L)
  refine ⟨Fintype.card I, ?_⟩
  intro α _ f density m hm
  obtain ⟨v,hv⟩ := thin (fun a i => aeval (f a) (p i)) hm
  refine ⟨v, ?_⟩
  intro ξ H e u uc us
  have component (r : ℂ →ₗ[ℝ] ℝ) : r (load ξ H (embed u)) = 0 := by
    let l := fun i => r (c ξ H i)
    let P := ∑ i, C (l i) * p i
    have evalP (s : Sample L ℝ) :
        aeval s P = l ⬝ᵥ (fun i => aeval s (p i)) := by
      simp [P, dotProduct]
    have value (s : Sample L ℝ) :
        r (load ξ H (embed s)) = l ⬝ᵥ (fun i => aeval s (p i)) := by
      dsimp only at h
      rw [h, dotProduct_comm]
      simp only [map_sum, map_smul, smul_eq_mul, l, dotProduct]
    rw [value, ← evalP]
    apply density P _ u uc us
    intro a
    rw [evalP]
    refine hv l (fun j => ?_) a
    rw [← value, e, map_zero]
  exact Complex.ext (component Complex.reLm) (component Complex.imLm)

end Rank
end

/-!
## Hauling plane witnesses

The last step at symbol level in F D5. Break the algebraic genericity
requirement into tests of two kinds:

* `OpenTest`: free velocities on a cloth;
* `StripeTest`: data on one edge, where we need plausibility even
  under conservation (and full velocity rank).

The action tests in this latter class can be given witnesses
using physical planar seeds (cf. F A3), including the perturbation
off the planar locus. Then we appeal to the simultaneous witness
principle (`Onion`) in the placement argument.
In particular, this leaves freedom to vary the configuration seen
on a single stripe through a Zariski-dense family. This is used to
reach symbol rank — via `Rank.width` we put enough different
configurations together to pass the stress test.
-/

namespace Haul

open Place Filter Topology MvPolynomial
open scoped Matrix

variable {L : Type}

/-! ## Planar test -/

section
variable [Fintype L] [DecidableEq L]

def Healthy (s : Sample L ℝ) : Prop :=
  (∀ I : Subset₁ L, s.long I.1 ≠ 0) ∧
  s.den ≠ 0 ∧
  s.action 0 ≠ 0 ∧
  ∀ i, (flat s.action i).det ≠ 0

variable [Quill]

def test (L : Type) [Fintype L] [DecidableEq L] : Poly L :=
  (∏ I : Subset₁ L, (indets L).long I.1) *
  (indets L).den *
  Quill.num 0 *
  ∏ i, (flat Quill.num i).det

lemma test_ne (s : Sample L ℝ) :
    eval s (test L) ≠ 0 ↔ Healthy s := by
  rw [← aeval_eq_eval]
  simp only [test, map_mul, map_prod, (maps_indets s).long, (maps_indets s).den,
    map_flat_det _ (Quill.eval_num s), Quill.eval_num, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨⟨⟨long,den⟩,-,act⟩,det⟩
    exact ⟨long,den,act,fun i => (det i).2⟩
  · rintro ⟨long,den,act,det⟩
    exact ⟨⟨⟨long,den⟩,pow_ne_zero _ den,act⟩,
      fun i => ⟨pow_ne_zero _ (pow_ne_zero _ den), det i⟩⟩
end

def tilt (w : L → ℝ) (t : L → Gen.V2 ℝ) : Sample L ℝ :=
  Sample.make (fun i => -t i 1) (fun i => -t i 0) w

lemma vel (w : L → ℝ) (t : L → Gen.V2 ℝ) :
    (tilt w t).velocity = t := by
  funext i a
  fin_cases a
  · exact neg_neg _
  · exact neg_neg _

lemma tilt_continuous (w : L → ℝ) : Continuous (tilt w) := by
  refine continuous_pi ?_
  rintro ⟨i,a⟩
  have ct : Continuous (fun t : L → Gen.V2 ℝ => t i) := continuous_apply i
  fin_cases a
  · exact ((continuous_apply 1).comp ct).neg
  · exact ((continuous_apply 0).comp ct).neg
  · exact continuous_const

lemma healthy [Fintype L] [DecidableEq L] {u w : L → ℝ}
    (g : Gen.Physical u w) :
    Healthy (tilt w (Gen.line u)) := by
  let s := tilt w (Gen.line u)
  have row : s.action = Gen.row 1 1 1 (Gen.line u) w Finset.univ := by
    unfold Sample.action s
    rw [vel]; rfl
  change Healthy s
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨I,hn,hc⟩ h
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hn
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < Iᶜ.card by
      rw [Finset.card_compl]; omega)
    let c : L → ℤ := fun k => if k ∈ I then 1 else 0
    have e : ∑ k, (c k : ℝ) * w k = 0 := by
      simpa [c, ite_mul] using (show ∑ k ∈ I, w k = 0 from h)
    have f := g.longitudinal c trivial e i j (by simp)
    simp [c, hi, Finset.mem_compl.mp hj] at f
  · apply Finset.prod_ne_zero_iff.mpr
    rintro ⟨I,hn,hc⟩ _
    rw [← Sample.momenta_sq, show s.velocity = Gen.line u from vel ..]
    exact g.hard I (Finset.subset_univ _) ⟨Finset.subset_univ _, by simpa⟩ hn
  · rw [row]
    exact g.test 0
  · intro i
    rw [Matrix.det_fin_two, row]
    simp only [flat, Matrix.of_apply, g.diagonal i (by decide : (1 : Fin 2) ≠ 0),
      zero_mul, sub_zero]
    convert mul_ne_zero (g.test 0) (g.test 1) using 2 <;> simp

variable {d : Dim}

lemma plausible [Quill] [Gen.Planar] (he : Even d.order) :
    d.Plausible (test d.Part) := by
  have eq : Fintype.card d.Part = d.order := ZMod.card _
  have big : 6 ≤ Fintype.card d.Part :=
    eq.symm ▸ le_trans (by decide) d.big
  obtain ⟨u,w,g⟩ := Gen.exists_physical (eq.symm ▸ he) big
  have cts := ((MvPolynomial.continuous_eval (test d.Part)).comp (tilt_continuous w)).continuousAt
    (x := Gen.line u)
  obtain ⟨t,⟨mom,inv⟩,ne⟩ := ((g.toGaps.lift big).and_eventually
    (cts.eventually_ne ((test_ne _).mpr (healthy g)))).exists
  have mat : d.stripeMat (tilt w t) = Gen.liftK t := by
    ext a i
    simp only [Dim.stripeMat, Matrix.of_apply, Gen.liftK, Gen.momenta,
      Gen.LiftTools.mom_format, Pi.one_apply, one_smul]
    change Dim.pitch (-t i 1) (-t i 0) a = _
    simp [Dim.pitch, add_comm]
  exact ⟨tilt w t, by rw [mat]; exact mom, by rwa [mat], ne⟩

/-! ## Free tests -/

def sep (p : d.Point × d.Point) : d.OpenTest :=
  X (p.1,0) - X (p.2,0)

def free {R : Type} [Zero R] (y : d.Point × Fin 2 → R) : Sample d.Point R :=
  Sample.make (fun i => y (i,0)) (fun i => y (i,1)) 0

def quad (j : Fin 4 ↪ d.Point) : d.OpenTest :=
  (free X).four j

lemma eval_quad (y : d.Point × Fin 2 → ℝ) (j : Fin 4 ↪ d.Point) :
    eval y (quad j) = (free y).four j := by
  have m : Maps (eval y) (free X) (free y) := by
    rintro ⟨i,a⟩
    fin_cases a
    · exact eval_X _
    · exact eval_X _
    · exact map_zero (eval y)
  exact m.four j

def xx : Fin 4 → ℝ := ![0, 1, -1, 0]
def zz : Fin 4 → ℝ := ![0, 0, 0, 1]

lemma quad_ne (j : Fin 4 ↪ d.Point) : quad j ≠ 0 := by
  let x := Function.extend j xx 0
  let z := Function.extend j zz 0
  let y := fun v : d.Point × Fin 2 => ![x v.1, z v.1] v.2
  suffices (free y).four j ≠ 0 by
    intro h
    exact this (by rw [← eval_quad, h, map_zero])
  let m := Matrix.of fun a => (free y).k (j a)
  have inv : ∃ e : Matrix (Fin 4) (Fin 4) ℝ, mᵀ * e = 1 := by
    apply Gen.LiftTools.right_inv
    intro v h
    rw [Matrix.transpose_transpose] at h
    have q (a) :
        -((zz a ^ 2 + xx a ^ 2) / 2) * v 0 + -zz a * v 1 + -xx a * v 2 + -v 3 = 0 := by
      have q := congrFun h a
      simp only [m, Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_four] at q
      change -(EE.half * (z (j a)^2 + x (j a)^2)) * v 0 + -z (j a) * v 1 +
        -x (j a) * v 2 + -1*v 3 = 0 at q
      simpa [EE.half, x, z, j.injective.extend_apply, div_eq_inv_mul] using q
    have e := And.intro (q 0) (And.intro (q 1) (And.intro (q 2) (q 3)))
    simp [zz, xx] at e
    funext a
    fin_cases a
    · show v 0 = 0; linarith only [e]
    · show v 1 = 0; linarith only [e]
    · show v 2 = 0; linarith only [e]
    · exact e.1
  obtain ⟨e,h⟩ := inv
  intro eq
  have s := congrArg Matrix.det h
  simp [show m.det = 0 from eq] at s

/-! ## Cloth density -/

def Sunny (v : d.Voice .square ℝ) : Prop := v.Hum ∧ Regular (head v)

lemma edge_eq (v : d.Voice .square ℝ) (e : d.Edge .square) :
    v.edge e = (head v).edge e := by
  funext ⟨i,a⟩
  fin_cases a <;> rfl

lemma sunny [Quill] [Gen.Planar] [Onion] (hw : d.Wide) (he : Even d.order)
    (P : d.StripeTest) :
    ∃ v : d.Voice .square ℝ, Sunny v ∧
      ∀ e : d.Edge .square, d.Plausible P → eval ((head v).edge e) P ≠ 0 := by
  classical
  let S : Finset d.OpenTest :=
    Finset.univ.image sep ∪ Finset.univ.image quad
  obtain ⟨v,hum,s,t⟩ := Onion.filler d hw S (fun _ => {P, test d.Part})
  have point (i i' : d.Point) (ne : i ≠ i') : v.x i ≠ v.x i' := by
    have p : sep (i,i') ≠ 0 :=
      sub_ne_zero.mpr (X_injective.ne (fun e => ne (congrArg Prod.fst e)))
    have h := s _ (by simp [S]) p
    simpa [sep, sub_eq_zero] using h
  have ok (e : d.Edge .square) : Healthy ((head v).edge e) := by
    rw [← edge_eq]
    exact (test_ne _).mp (t _ _ (by simp) (plausible he))
  refine ⟨v, ⟨hum, ?_⟩, ?_⟩
  · intro g
    cases g with
    | long e I => exact (ok e).1 I
    | square e I => exact ne_zero_of_dvd_ne_zero (ok e).2.1 (Sample.dvd_den _ I)
    | plus e => exact (ok e).2.2.1
    | flatten e i => exact (ok e).2.2.2 i
    | sep e i => exact sub_ne_zero.mpr (point _ _ ((d.hit_inj e).ne i.property))
    | four f j =>
      have h := s _ (by simp [S]) (quad_ne j)
      rw [eval_quad] at h
      exact h
  · intro e h
    rw [← edge_eq]
    exact t _ _ (by simp) h

lemma pitch (s : Sample L ℝ) (i) : Dim.pitch (s.x i) (s.z i) = s.p i := by
  simp [Dim.pitch, Sample.p, Sample.cost, EE.half, add_comm, div_eq_inv_mul]

lemma stripe_mul (s : Sample d.Part ℝ) :
    d.stripeMat s *ᵥ s.w = ∑ i, s.w i • s.p i := by
  funext a
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change Dim.pitch (s.x i) (s.z i) a * s.w i = s.w i * s.p i a
  rw [pitch, mul_comm]

lemma stripe_conserving (s : Sample d.Part ℝ) :
    Rank.Conserving s ↔ d.stripeMat s *ᵥ s.w = 0 := by
  have inv : Function.Injective (eta.mulVec : (Fin 4 → ℝ) → _) := by
    intro x y h
    simpa [eta_sq] using congrArg eta.mulVec h
  rw [stripe_mul, ← inv.eq_iff, Matrix.mulVec_zero, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, Sample.eta_p, Rank.Conserving]

lemma stripe_right {s : Sample d.Part ℝ} (spans : Rank.Spans s) :
    ∃ e : Matrix d.Part (Fin 4) ℝ, d.stripeMat s * e = 1 := by
  apply Gen.LiftTools.right_inv
  intro v h
  have z : eta *ᵥ v = 0 := by
    refine spans _ (fun i => ?_)
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← s.eta_p,
      ← Matrix.mulVec_transpose, eta_symm.eq, Matrix.mulVec_mulVec,
      eta_sq, Matrix.one_mulVec, ← pitch]
    exact congrFun h i
  simpa [eta_sq] using congrArg eta.mulVec z

variable {k : Kind}

lemma conserving {v : d.Voice k ℝ} (hum : v.Hum) (e) :
    Rank.Conserving ((head v).edge e) := by
  rw [stripe_conserving, stripe_mul]
  funext a
  rw [Finset.sum_apply]
  let x (i) := v.w .head i * (head v).p i a
  suffices d.bill x = fun _ => 0 from congrFun this e
  refine (d.balanced_bill x).eq (d.balanced_const 0) ?_
  intro r hr
  have mom := congrFun (hum.momentum .head) (.inl (⟨r,hr⟩,a))
  rw [d.bill_eq]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) mom
  simp only [Dim.Voice.m, Dim.moment, Matrix.of_apply, Dim.Holds, ite_true,
    Sum.elim_inl, x, ← pitch]
  split
  · exact mul_comm ..
  · exact (zero_mul _).symm

lemma density [Quill] [Gen.Planar] [Onion] (hw : d.Wide) (he : Even d.order)
    (e : d.Edge .square) (P : Poly d.Part)
    (h : ∀ v : {v : d.Voice .square ℝ // Sunny v}, aeval ((head v.1).edge e) P = 0)
    (s : Sample d.Part ℝ) (hc : Rank.Conserving s) (hs : Rank.Spans s) :
    aeval s P = 0 := by
  simp only [aeval_eq_eval] at *
  by_contra hn
  obtain ⟨v,hv,g⟩ := sunny hw he P
  exact g e ⟨s,(stripe_conserving s).mp hc, stripe_right hs,hn⟩ (h ⟨v,hv⟩)

/-! ## Finite loom width and rank -/

def lanes (n : ℕ) : ℕ :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    (Rank.width (ZMod n)).choose

lemma lanes_eq (d : Dim) : lanes d.order = (Rank.width d.Part).choose := by
  rw [lanes, dite_eq_right (NeZero.ne d.order)]

variable [Boards]

lemma ready {v : d.Voice k ℝ} (hk : k = .square ∨ k = .loom)
    (hum : v.Hum)
    (fuel : aeval (head v) (board d k).fuel ≠ 0)
    (spreads : k = .loom → Rank.Spreads (head v)) :
    ReadyVoice v := {
  hum := hum
  fuel := by rwa [← aeval_eq_eval]
  plane stress hs := {
    graded := ⟨rowGrade, colGrade, graded stress⟩
    rank := Rank.rank _ hk (Boards.works _ fuel).regular (conserving hum) spreads hs
  }
}

lemma found [Quill] [Gen.Planar] [Onion]
    (hw : d.Wide) (he : Even d.order) (hn : lanes d.order ≤ d.lanes)
    (hk : k = .square ∨ k = .loom) :
    ∃ v : d.Voice k ℝ, ReadyVoice v := by
  obtain ⟨v,sun,-⟩ := sunny hw he 0
  rcases hk with rfl | rfl
  · exact ⟨v,ready (.inl rfl) sun.1 (Boards.fires _ sun.2) (by simp)⟩
  rw [lanes_eq] at hn
  let A := {v : d.Voice .square ℝ // Sunny v}
  let e : d.Edge .square := Classical.ofNonempty
  have : Nonempty A := ⟨⟨v,sun⟩⟩
  obtain ⟨u,g⟩ := (Rank.width d.Part).choose_spec A
    (fun x => (head x.1).edge e) (density hw he e) _ hn
  refine ⟨Dim.Voice.loom (fun i => (u i).1), ready (.inr rfl)
    (Onion.joint _ _ (fun i => (u i).2.1)) ?_ ?_⟩
  · rw [Boards.combine]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => Boards.fires _ (u i).2.2)
  · intro _ ξ H h
    exact g ξ H (fun i => h (i,e))

public opaque makeRack [Quill] [Gen.Planar] [Onion] : Rack := by
  classical
  exact {
    lanes := lanes
    ref d k :=
      if h : ∃ v : d.Voice k ℝ, ReadyVoice v then h.choose
      else ⟨0,0,0⟩
    ready hw he hn hk := by
      have h := found hw he hn hk
      rw [dite_eq_left h]
      exact h.choose_spec
  }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Haul.makeRack

end Haul

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol
