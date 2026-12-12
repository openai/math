module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Cell
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds

/-!
# Low signals of the finite comparison

* `Low Q E`: one low signal and its data (apart from the centered label tensor).
* `V.withLows lows`: add residue copies (`V` and such extensions are used as
  **centered** labels, as in `p.center`).
* `charge lows`: the nominal price increase.
* `LowOK V n lows M B`: holdings, angular budget per lane ≤ M, size bounds B.

Relative to "Height and angular budgets":

* We ask for polynomial (rather than QP) bounds, but only on the
  quantities needed.
* We use a weighted angular budget (twice destination depth, normalized
  here by the undoubled depth). This also suffices: on the set where
  the unweighted angular integral at e.g. factor 1.5 is charged,
  this weight dominates half the horizontal coordinate.
* We allow holding in the convex-deterministic closure.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes MeasureTheory

variable {K : Type} [Field K] [NumberField K]

/-- Data of a low signal. -/
structure Low (Q : DigitPrime K) (E : Type) where
  /-- Signal itself, indexed by labels. -/
  x : E → 𝓞 K
  /-- Log width bound. -/
  h : ℝ
  /-- Holding polytope. -/
  cell : Cell
  /-- Frequency band. -/
  S : Band
  /-- Frequency lower bound. -/
  s : ℝ
  /-- Depth of destination (positive). -/
  v : ℝ
  h_nonneg : 0 ≤ h
  width (e : E) : WidthLE (x e) h
  fundamental : S.Fundamental Q.q
  s_pos : 0 < s
  s_le {f : ℝ} : f ∈ S.carrier → s ≤ f
  v_pos : 0 < v

variable {Q : DigitPrime K} {E ι : Type}

namespace Low

variable (a : Low Q E)

/-- Destination of residue copy. -/
def dest : Plane := a.v • axis

/-- Residue copied there. -/
def res : E → ZMod Q.q := Q.res ∘ a.x

/-- Charged cost for copying this residue. -/
def charge : ℝ :=
  (Real.log Q.q) * ∫ P : Plane, max (a.v * P 0 - a.cell.support P) 0 ∂angular

/-- Weighted angular budget term. -/
def budget : ℝ :=
  (1 + a.h) / a.s *
    ((∫ P : Plane, max (2 * a.v * P 0 - a.cell.support P) 0 ∂angular) / a.v)

/-- Pull back a low signal along a map on labels. -/
def comap {E' : Type} (f : E' → E) : Low Q E' :=
  { a with x := a.x ∘ f, width := fun e => a.width (f e) }

end Low

/-- View after low residue copies. -/
def View.withLows (V : View Plane E) [Finite ι] (lows : ι → Low Q E) : View Plane E :=
  V ⊔ View.join (fun i => View.copy (lows i).dest (lows i).res)

/-- Total low charge. -/
def charge [Fintype ι] (lows : ι → Low Q E) : ℝ :=
  ∑ i, (lows i).charge

/-- Bounds on the low signals in an `n`-lane configuration. -/
structure LowOK (V : View Plane E) (n : ℕ) [Fintype ι] (lows : ι → Low Q E)
    (M B : ℝ) : Prop where
  holds (i : ι) : V.center.HoldsOn (lows i).cell (lows i).x
  budget : ∑ i, (lows i).budget ≤ n * M
  card : Fintype.card ι ≤ n * B
  v_le (i : ι) : (lows i).v ≤ B
  inv_s_le (i : ι) : (lows i).s⁻¹ ≤ B
  card_S_le (i : ι) : (lows i).S.card ≤ B

namespace Low

variable (a : Low Q E) {E' : Type} (f : E' → E)

lemma charge_nonneg : 0 ≤ a.charge := by
  apply mul_nonneg
  · exact Real.log_nonneg (by exact_mod_cast Q.prime_q.one_lt.le)
  · exact integral_nonneg (fun _ => le_max_right ..)

lemma budget_nonneg : 0 ≤ a.budget :=
  mul_nonneg
    (div_nonneg (add_nonneg zero_le_one a.h_nonneg) a.s_pos.le)
    (div_nonneg (integral_nonneg (fun _ => le_max_right ..)) a.v_pos.le)

@[simp] lemma x_comap : (a.comap f).x = a.x ∘ f := rfl
@[simp] lemma h_comap : (a.comap f).h = a.h := rfl
@[simp] lemma cell_comap : (a.comap f).cell = a.cell := rfl
@[simp] lemma S_comap : (a.comap f).S = a.S := rfl
@[simp] lemma s_comap : (a.comap f).s = a.s := rfl
@[simp] lemma v_comap : (a.comap f).v = a.v := rfl
@[simp] lemma dest_comap : (a.comap f).dest = a.dest := rfl
@[simp] lemma res_comap : (a.comap f).res = a.res ∘ f := rfl
@[simp] lemma charge_comap : (a.comap f).charge = a.charge := rfl
@[simp] lemma budget_comap : (a.comap f).budget = a.budget := rfl

end Low

@[simp]
lemma charge_comap [Fintype ι] (lows : ι → Low Q E) {E' : Type} (f : E' → E) :
    charge (fun i => (lows i).comap f) = charge lows := rfl

namespace LowOK
variable [Fintype ι] {lows : ι → Low Q E} {V : View Plane E} {M B : ℝ} {n : ℕ}

lemma mono (h : LowOK V n lows M B) {M' B' : ℝ} (hM : M ≤ M') (hB : B ≤ B') :
    LowOK V n lows M' B' where
  holds := h.holds
  budget := h.budget.trans (by gcongr)
  card := h.card.trans (by gcongr)
  v_le i := (h.v_le i).trans hB
  inv_s_le i := (h.inv_s_le i).trans hB
  card_S_le i := (h.card_S_le i).trans hB

/-- Extend the estimates after pulling back low signals to any extended label context. -/
lemma pull (h : LowOK V n lows M B) {E' : Type} {f : E' → E} {W : View Plane E'}
    (hw : V.comap f ≤ W.center) :
    LowOK W n (fun i => (lows i).comap f) M B where
  holds i := (h.holds i).pull_center hw
  budget := h.budget
  card := h.card
  v_le := h.v_le
  inv_s_le := h.inv_s_le
  card_S_le := h.card_S_le

lemma mono_view (h : LowOK V n lows M B) {W : View Plane E}
    (hw : V ≤ W.center) : LowOK W n lows M B :=
  h.pull (f := id) hw

end LowOK

namespace View

variable (V : View Plane E) [Finite ι] (lows : ι → Low Q E)

@[simp]
lemma rel_withLows (u : Plane) (x y : E) :
    (V.withLows lows).rel u x y ↔
      V.rel u x y ∧ (∀ i, u = (lows i).dest → (lows i).res x = (lows i).res y) :=
  Iff.rfl

lemma le_withLows : V ≤ V.withLows lows :=
  le_sup_left

lemma has_withLows (i : ι) :
    (V.withLows lows).Has (lows i).dest (lows i).res :=
  fun _ _ h => h.2 i rfl

lemma comap_withLows {E' : Type} (f : E' → E) :
    (V.withLows lows).comap f = (V.comap f).withLows (fun i => (lows i).comap f) :=
  rfl

lemma sup_withLows (W : View Plane E) :
    V ⊔ W.withLows lows = (V ⊔ W).withLows lows :=
  (sup_assoc ..).symm

lemma withLows_sup (W : View Plane E) :
    V.withLows lows ⊔ W = (V ⊔ W).withLows lows :=
  sup_right_comm ..

lemma center_withLows :
    (V.withLows lows).center = V.center.withLows lows :=
  withLows_sup ..

variable {V}

lemma withLows_mono {W : View Plane E} (h : V ≤ W) :
    V.withLows lows ≤ W.withLows lows :=
  sup_le_sup h le_rfl

end View

end OAI.NumberTheory.ExtendedRiemannHypothesis
