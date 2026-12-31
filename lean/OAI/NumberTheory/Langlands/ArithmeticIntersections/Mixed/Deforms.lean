module

public import OAI.NumberTheory.Langlands.MarkingBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Ramp
public import OAI.NumberTheory.Langlands.Cyc.Disk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SoloLeg.Leg

/-!
# Cyclotomic disk deformation (mixed:deform)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Cyc

/-- Scalar leg on the kth translate of the band. -/
def SoloLeg.ramp (m : SoloLeg) {R : Arith} (s : Spindle R) (p : ℕ) (w : ℝ) (k : ℤ) :
    LayerRamp (s.X w) where
  mass := (m.a - m.b/2) * m.ℓ
  level u := s.slot w ⊥ (Profile.slab (m.x + k * Real.log p)
    (m.x + k * Real.log p + m.ℓ) (m.a - m.b * u))

variable [LMS.RevalueAPI.{0}] {B : Base}

/-- The deformation laws at one width, evaluation, and scalar leg parameters.
Through an ordinary-valued representative family. Equality claims are after evaluation,
as in the manuscript. Marker `M` should be joint, containing the physical motions. -/
structure Deformation (s : Spindle B.R) (M : Marking B)
    (w : ℝ) (p : Nat.Primes) (e : (B.prime p).Eval) (m : SoloLeg) where
  pos : 0 < (s.X w).rank
  Y : K p → ℝ → (B.prime p).Lat (s.X w)
  window z t : 0 ≤ t → 0 ≤ Y z t ∧ Y z t ≤ (B.prime p).scalarLat (s.X w) t
  value {z t} : Disk z → 0 ≤ t → e.value (Y z t) = t * ((m.a - m.b/2) * m.ℓ)
  agreement {z z' q t} : Disk z → Disk z' → 0 ≤ t → Contact q z z' →
    t < m.b * Real.exp m.x * q →
    e.pt (A := (s.X w).row pos) (Y z t) = e.pt (Y z' t)
  good k : (m.ramp s p w k).Good
  sample k {t} : 0 ≤ t →
    e.pt (A := (s.X w).row pos) (Y (base p k) t) =
      (m.ramp s p w k).pt e pos t
  /-- Joint primitives. As usual, required locally (disk parameters in a
  closed subdisk, heights bounded). -/
  marked {S : Study (K p)} {U f t} :
    S.Domain U → S.RegOn U f → BLine.HarmOn U t →
    ∀ r H : ℝ, 0 < r → r < 1 → 0 < H →
    (∀ z, BLine.pt z ∈ U → ‖f z‖ ≤ r ∧ t z ∈ Set.Icc 0 H) →
    (fun z => e.pt (Y (f z) (t z))) ∈ M p e S U ((s.X w).row pos)

/-- The spindle deformation conclusion (`mixed:deform`), relative to
a marking containing the other joint primitives.
Here we allow every prime, any band length ℓ in (0,P] and just ℓ·a < w. -/
def Deforms (s : Spindle B.R) (M : Marking B) : Prop :=
  ∀ (w : ℝ) (p : Nat.Primes) (e : (B.prime p).Eval) (m : SoloLeg),
  m.Fits p w → Nonempty (Deformation s M w p e m)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
