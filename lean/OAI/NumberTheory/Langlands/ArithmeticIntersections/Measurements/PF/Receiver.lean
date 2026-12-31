module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Plane
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Sensor syntax: geometry

Paper 1, Part IV, arithmetic comparison section. Here are the sensor profiles,
tariffs and gauges used in the formalization. Some simplifications from the manuscript:

* An entire sensor group is a unit (a receiver).
* Nonempty side clauses, each a **single** affine form. Likewise gauges are
  specialized to monic integral univariate polynomials, with a possible change at
  each non-root sensor (subtracting a multiple of the root sensor).
* We allow one exceptional zero-tariff signed side clause (per sensor); all other
  tariffs are the same.

These specializations suffice in downstream proofs on the way to the main results.

See `PF.Budget` for the arithmetic side.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

/-- Support function (off-spec for the empty set). -/
def roof (w : Finset Plane) (q : Plane) : ℝ := ⨆ v : w, ⟪(v : Plane), q⟫

/-- Receiver geometry. Chart centered at 0. Sensor index `I`, nonempty side clause index `J`.
Use finite types; not necessary for all definitions. -/
structure Receiver (I J : Type) where
  /-- Record sites. -/
  w : Finset Plane
  /-- Mark (head site). -/
  point : Plane
  /-- Root. -/
  root : I
  /-- Head intercept. -/
  h : I → ℝ
  /-- Site & intercept of each side clause. -/
  side : I → J → Plane × ℝ

variable {I J : Type}

namespace Receiver

variable (r : Receiver I J)

/-- Record support. -/
def g : Plane → ℝ := roof r.w

def head (i : I) (q : Plane) : ℝ := ⟪r.point, q⟫ + r.h i

def clause (i : I) (j : J) (q : Plane) : ℝ :=
  ⟪(r.side i j).1, q⟫ + (r.side i j).2

/-- Profile (for use with nonempty finite `J`). -/
def f (i : I) (q : Plane) : ℝ := min (r.head i q) (⨅ j, r.clause i j q)

def contactSet (i : I) : Set Plane := {q | r.g q ≤ r.f i q}

def headSet (i : I) : Set Plane := {q | r.g q ≤ r.head i q}

/-- Full contact mass. -/
def exposure (i : I) : ℝ := (Λ Plane).real (r.contactSet i)

/-- Head contact mass. -/
def aperture (i : I) : ℝ := (Λ Plane).real (r.headSet i)

structure Valid : Prop where
  zero_mem : 0 ∈ r.w
  h_neg : ∀ i, r.h i < 0
  excess_lt : ∀ i, ∫⁻ q, ENNReal.ofReal (r.f i q - r.g q) ∂Λ Plane < ⊤

end Receiver

/-- Tariffs. One signed clause (the exception) costs zero, the others
cost `-log τ`; at `τ = 0`, interpret as the limit from the right. -/
structure Tariff (J : Type) where
  τ : ℝ
  /-- True: exception in upper half-plane. False: in lower half-plane. -/
  upper : Bool
  exception : J

namespace Tariff

variable (t : Tariff J)

/-- Disk enlargement. -/
def factor : ℝ := 1 + (2 * (Nat.card J : ℝ) - 1) * t.τ

def wrong (q : Plane) : Prop := if t.upper then q.im < 0 else 0 < q.im

variable (r : Receiver I J) (i : I)

/-- Head contact in the wrong half-plane; also head contact where the
exceptional clause reaches the record support if there are several clauses. -/
def leakSet : Set Plane :=
  (r.headSet i) ∩ {q | t.wrong q ∨ (1 < Nat.card J ∧ r.g q ≤ r.clause i t.exception q)}

def leakage : ℝ := (Λ Plane).real (t.leakSet r i)

/-- Tariff charge. At valid `τ = 0` the leakage is zero. -/
def charge : ℝ := -Real.log t.τ * t.leakage r i

structure Valid : Prop where
  range : t.τ ∈ Set.Icc 0 1
  null_of_zero : t.τ = 0 → t.leakage r i = 0

end Tariff

/-- Gauge of the form `P_i(V_i − c_i V_root)`. -/
@[ext] structure Gauge (I K : Type) [CommRing K] where
  P : I → Polynomial K
  c : I → K

namespace Gauge
variable {K L M : Type} [CommRing K] [CommRing L] [CommRing M]
variable (g : Gauge I K)

def map (f : K →+* L) : Gauge I L where
  P i := (g.P i).map f
  c i := f (g.c i)

@[simp] theorem map_P (f : K →+* L) (i) : (g.map f).P i = (g.P i).map f := rfl
@[simp] theorem map_c (f : K →+* L) (i) : (g.map f).c i = f (g.c i) := rfl

@[simp] theorem map_id : g.map (RingHom.id K) = g := by
  apply Gauge.ext <;> funext i <;> simp

theorem map_comp (f : K →+* L) (h : L →+* M) :
    g.map (h.comp f) = (g.map f).map h := by
  apply Gauge.ext <;> funext i <;> simp [Polynomial.map_map]

def n (i : I) : ℕ := (g.P i).natDegree

def eval (root i : I) (z : I → K) : K := (g.P i).eval (z i - g.c i * z root)

theorem map_eval (f : K →+* L) (root i : I) (z) :
    f (g.eval root i z) = (g.map f).eval root i (fun j => f (z j)) := by
  rw [eval, ← Polynomial.eval_map_apply, map_sub, map_mul]
  rfl

def trivial : Gauge I K := ⟨fun _ => Polynomial.X, fun _ => 0⟩

@[simp] theorem trivial_eval (root i : I) (z : I → K) :
    trivial.eval root i z = z i := by simp [trivial, eval]

@[simp] theorem map_trivial (f : K →+* L) :
    (trivial : Gauge I K).map f = trivial := by
  simp [map, trivial]

end Gauge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
