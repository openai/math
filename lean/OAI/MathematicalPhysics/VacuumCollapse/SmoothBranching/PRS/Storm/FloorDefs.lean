module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cable

/-!
# Transposition data for the outward comparison waves

See III.G1 of *Radiation and prescribed singular sets...*. We keep acceleration
normalization throughout (`LC`: tt coefficient −1 inside the sign, including
when we write the divergence). Formal transpose is for coordinate density.

* `DivLC` divergence-form local part of a linear wave. `lc` converts to
  non-divergence form. `back` is formal transpose run in reversed time.
* `FIR`: feedback part (finite channels, displacement sensors); `back`
  for these data switches sensors/senders as well as reversing time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ha Ground WJ MeasureTheory Set

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped ContDiff ENat

sb_fix_matrix

/-- Represents −∂(a∂u) − b∂u − cu, a symmetric. -/
structure DivLC (I : Type) where
  a : Ground (Mat 4 4)
  b : Ground (Fin 4 → Matrix I I ℝ)
  c : Ground (Matrix I I ℝ)
deriving Inhabited

def divA (a : Ground (Mat 4 4)) : Ground (Fin 4 → ℝ) :=
  fun t x j => ∑ i, pd i a.uncurry (tx t x) i j

/-- Derivative signs for reversal of time. -/
def revSign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

def flipA (a : Mat 4 4) : Mat 4 4 :=
  Matrix.of fun i j => revSign i * revSign j * a i j

variable {I : Type}

namespace DivLC
variable (q : DivLC I)

/-- Convert to non-divergence form. -/
def lc [DecidableEq I] : Ground (LC I ℝ) :=
  fun t x => (q.a t x, (fun i => q.b t x i + divA q.a t x i • 1), q.c t x)

/-- Reverse-time conjugation. -/
def flip : DivLC I where
  a t x := flipA (q.a (-t) x)
  b t x i := revSign i • q.b (-t) x i
  c t x := q.c (-t) x

variable [Fintype I]

def divB : Ground (Matrix I I ℝ) :=
  fun t x => ∑ i, pd i q.b.uncurry (tx t x) i

/-- Formal transpose with respect to coordinate density. -/
def adj : DivLC I where
  a := q.a
  b t x i := -(q.b t x i)ᵀ
  c t x := (q.c t x - q.divB t x)ᵀ

/-- Formal transpose run in reversed time. -/
def back := q.adj.flip

/-- Spacetime-periodic with k derivatives. -/
structure Nice (P : ℝ) (k : ℕ∞) : Prop where
  profileA : Profile k q.a
  profileB : Profile k q.b
  profileC : Profile k q.c
  periodicA : Function.Periodic q.a P
  periodicB : Function.Periodic q.b P
  periodicC : Function.Periodic q.c P

end DivLC

/-- Convert non-divergence to divergence form. -/
def toDiv [DecidableEq I] (L : Ground (LC I ℝ)) : DivLC I where
  a t x := (L t x).a
  b t x i := (L t x).b i - divA (fun t x => (L t x).a) t x i • 1
  c t x := (L t x).c

theorem toDiv_lc [DecidableEq I] (L : Ground (LC I ℝ)) :
    (toDiv L).lc = L := by
  funext t x
  simp only [DivLC.lc, toDiv, sub_add_cancel]

/-- Displacement feedback channels. -/
structure FIR (I : Type) where
  count : ℕ
  sensor : ℕ → Ground (I → ℝ)
  sender : ℕ → Ground (I → ℝ)
deriving Inhabited

namespace FIR
variable (d : FIR I)

def toDelay (P : ℝ) : Delay I where
  count := d.count
  span := P
  sensor i t x := (d.sensor i t x, 0)
  sender := d.sender

/-- Formal transpose run in reversed time. -/
def back : FIR I where
  count := d.count
  sensor i t := d.sender i (-t)
  sender i t := d.sensor i (-t)

structure Nice [Fintype I] (P : ℝ) (k : ℕ∞) : Prop where
  profileSensor : ∀ i, Profile k (d.sensor i)
  profileSender : ∀ i, Profile k (d.sender i)
  periodicSensor : ∀ i, Function.Periodic (d.sensor i) P
  periodicSender : ∀ i, Function.Periodic (d.sender i) P
  early : ∀ i, ∃ pad > 0, Early P pad (d.sensor i)
  late : ∀ i, ∃ pad > 0, Late P pad (d.sender i)
  zero : ∀ i ≥ d.count, d.sensor i = 0 ∧ d.sender i = 0

structure Held (Ω : Set (V 4)) : Prop where
  sensor : ∀ i, footprint (d.sensor i) ⊆ Ω
  sender : ∀ i, footprint (d.sender i) ⊆ Ω

variable [Fintype I]

structure Close (d' : FIR I) (ε : ℝ) : Prop where
  count : d'.count = d.count
  sensor : ∀ i t x, ‖d'.sensor i t x - d.sensor i t x‖ ≤ ε
  sender : ∀ i t x, ‖d'.sender i t x - d.sender i t x‖ ≤ ε

structure Bounded (C : ℝ) : Prop where
  count : d.count ≤ C
  sensor : ∀ i t x, ‖d.sensor i t x‖ ≤ C
  sender : ∀ i t x, ‖d.sender i t x‖ ≤ C

/-- Reading on a period slab. The whole slab can be used due to
the early support constraint on `sensor`. -/
def reading (P : ℝ) (u : Ground (I → ℂ)) (n : ℤ) (i : ℕ) : ℂ :=
  ∫ t in Icc (n * P) (n * P + P), ∫ x in cube,
    (Complex.ofReal ∘ d.sensor i t x) ⬝ᵥ u t x

/-- Delayed feedback on complex fields. -/
def act (P : ℝ) (u : Ground (I → ℂ)) : Ground (I → ℂ) :=
  fun t x => ∑ i ∈ Finset.range d.count,
    d.reading P u (slabNo P t) i • (Complex.ofReal ∘ d.sender i t x)

end FIR

/-- Vertical lines may be cut out of the sensor/sender region. -/
def actRegion (r : ℝ) (X : Set (V 3)) : Set (V 4) :=
  {p | rad (sp p) < r ∧ sp p ∉ X}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
