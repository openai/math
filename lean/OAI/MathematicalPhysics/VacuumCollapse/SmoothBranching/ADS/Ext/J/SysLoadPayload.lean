module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysLoadArmor

/-!
# Conversion of loads at a junction

In ADS jbelt and dstations we have a precision-raising calculation
both on fields in computational Cartesian and (in part of the
region) on profiles in Penrose coordinates. For the junction
equations of relatively low precision, split the Penrose problem
into two sides as in janchor. Side −1 active, +1 quiet. Each problem
extends a bit beyond the middle.

* `marshalG`, `marshalD`: mount fields or densities for use in
  the computational problem. Includes a tail cutoff.
* `extra`: data for that problem without junction corrections.
* `encode`: insert a pair of metric terms computed on the two sides,
  these being corrections relative to two through solutions on the
  respective sides.
* `decodeD`, `decodeB`: from a working pair of densities (before
  and during the junction computation), supply the part to be
  included on each side of the Penrose problems. On the quiet side,
  this uses a depth cutoff toward the desired handoff.

Beat readout in decoding uses rotations of a field, suitable for
the WKB studio. Those rotations are not included as a parameter
of the load problem itself.

Here also some elementary linearity lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc D
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

namespace Stage

variable (s : Stage)

/-- The tapers use the slice's adjusted coordinate. -/
abbrev overlapCoord (u : K4) := u 2 / s.ξ (u 3)

def half (e : ℤˣ) (u : K4) : Prop :=
  -2 ≤ ((e : ℤ) : K) * s.overlapCoord u

/-- Quiet weight. -/
def hush (u : K4) := snap (s.overlapCoord u)

/-- Metric in Penrose coordinates (from unscaled). -/
def wash (g : Metric) : MF :=
  fun u => (dilate s.α g u).map (algebraMap K KC)

theorem wash_gc (G : Rest) : s.wash G.g = (G.pen s.α).gc := rfl

end Stage

namespace Chamber

abbrev VF := K4 → Fin 4 → KC

def vectorPull (i : Rotate.Iso) (f : VF) : VF :=
  fun X => i.mcᵀ *ᵥ f (i.pos X)

variable (c : Chamber) (s : Stage)

def marshalG (g : MF) : MF :=
  fun X => s.χtail (c.ann.level X) • c.mount s (fun u => c.fromPenG s u (g u)) X

def marshalD (g : MF) : MF :=
  fun X => s.χtail (c.ann.level X) • c.mount s (fun u => c.fromPenD s u (g u)) X

/-- Switch between throughs. -/
def tiptoe : MF :=
  c.marshalG s (fun u => s.hush u • (s.wash c.shh u - c.pullG s (c.lead.g 0) u))

/-- Exterior term (including the switch when `true`). -/
def extra (t : Bool) : MF :=
  (c.lead.g 0 - c.full.venue 0) + if t then c.tiptoe s else 0

variable {b : Book} (v : Speed b) (m : Ink b.Wave)

/-- Insert corrections at a given ink. -/
def encode (f : ℤˣ → Beat → MF) : MF :=
  c.marshalG s fun u =>
    (1 - s.hush u) • v.pour s m (f (-1)) u + s.hush u • v.pour s m (f 1) u

open Classical in
/-- Cut a Penrose field according to the two-side decoding rule. -/
def hew {A : Type} [AddCommGroup A] [Module K A] (e : ℤˣ) (u : K4) (h : Bool → A) : A :=
  if u ∈ s.U then
    if e = -1 then shade (-s.overlapCoord u) • (h true - h false)
    else (shade (s.overlapCoord u) * s.χ (c.ann.level (c.pen s u))) • h true
  else 0

/-- Beat projection for a field in a moving frame, at the given ink.
The argument is its response to rotations in time. -/
def pollen {A : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [SMul KC A]
    (u : K4) (f : K → A) (j : Beat) : A :=
  s.readBeat (fun t =>
    KC.phase (-((b.charge m.word).1 * t + v.phase s m.word (s.frame.t u + t))) • f t) j

/-- Density readback for a side. -/
def decodeD (g : Bool → MF) (e : ℤˣ) (j : Beat) : MF :=
  fun u => pollen s v m u (fun t => c.hew s e u (fun k =>
    c.toPenD s u ((Rotate.Iso.az t 0).pull (g k) (c.pen s u)))) j

/-- Vector density readback for a side. -/
def decodeB (g : Bool → VF) (e : ℤˣ) (j : Beat) : VF :=
  fun u => pollen s v m u (fun t => c.hew s e u (fun k =>
    c.toPenB s u (vectorPull (Rotate.Iso.az t 0) (g k) (c.pen s u)))) j

/-- Field on the tape for this ink. Rotations also suffice for densities. -/
def Bundled (k : ℕ) (r l : ℝ) (g : Bool → MF) : Prop :=
  ∀ i j, c.Plank s v k r l m fun t z => (Sky.turn z.1).pull (g t) z.2 i j

/-- Vector analogue. -/
def Tied (k : ℕ) (r l : ℝ) (g : Bool → VF) : Prop :=
  ∀ i, c.Plank s v k r l m fun t z => vectorPull (Sky.turn z.1) (g t) z.2 i

/-! ## Linearity -/

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

private theorem marshal_linear (L : K4 → KM →ₗ[KC] KM) :
    IsLinearMap KC (fun (g : MF) X =>
      s.χtail (c.ann.level X) • c.mount s (fun u => L u (g u)) X) where
  map_add f g := by
    funext X
    simp only [Pi.add_apply, map_add, Room.mount]
    split
    · exact smul_add ..
    · simp only [smul_zero, add_zero]
  map_smul a f := by
    funext X
    simp only [Pi.smul_apply, map_smul, Room.mount]
    split
    · exact smul_comm ..
    · simp only [smul_zero]

theorem marshalG_linear : IsLinearMap KC (c.marshalG s) := marshal_linear ..

theorem marshalD_linear : IsLinearMap KC (c.marshalD s) := marshal_linear ..

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [Module KC A] [IsScalarTower K KC A]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Speed.pour_linear :
    IsLinearMap KC (v.pour (A := A) s m) where
  map_add f g := funext (v.pour_add s m f g)
  map_smul a f := funext fun X =>
    (v.map_pour s m f X (LinearMap.lsmul KC A a)).symm

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Speed.sumAll_linear (k : ℕ) :
    IsLinearMap KC (v.sumAll (A := A) s k) where
  map_add f g := funext (v.sumAll_add s k f g)
  map_smul a f := funext fun X =>
    (v.map_sumAll s k f X (LinearMap.lsmul KC A a)).symm

omit [IsScalarTower K KC A] in
theorem pollen_add (u : K4) (f g : K → A) (j : Beat) :
    pollen s v m u (fun t => f t + g t) j =
      pollen s v m u f j + pollen s v m u g j := by
  unfold pollen Stage.readBeat Clk.pick
  split
  · simp only [smul_add, integralZ_add]
  · rw [add_zero]

theorem pollen_smul (u : K4) (a : KC) (f : K → A) (j : Beat) :
    pollen s v m u (fun t => a • f t) j =
      a • pollen s v m u f j := by
  unfold pollen Stage.readBeat Clk.pick
  split
  · simp only [smul_comm (KC.phase _) a]
    exact (map_integralZ _ _ ((LinearMap.lsmul KC A a).restrictScalars K)).symm
  · rw [smul_zero]

end

theorem encode_linear : IsLinearMap KC (c.encode s v m) where
  map_add f g := by
    unfold encode
    rw [← (c.marshalG_linear s).map_add]
    congr 1
    funext u
    simp only [Pi.add_apply, (v.pour_linear s m).map_add, smul_add]
    exact add_add_add_comm ..
  map_smul a f := by
    unfold encode
    rw [← (c.marshalG_linear s).map_smul]
    congr 1
    funext u
    simp only [Pi.smul_apply, (v.pour_linear s m).map_smul, smul_comm _ a, smul_add]

section

variable {A : Type} [AddCommGroup A] [Module K A] (e : ℤˣ) (u : K4)

theorem hew_add (f g : Bool → A) :
    c.hew s e u (fun t => f t + g t) = c.hew s e u f + c.hew s e u g := by
  unfold hew
  split
  · split
    · rw [add_sub_add_comm, smul_add]
    · exact smul_add ..
  · rw [add_zero]

theorem hew_smul [Module KC A] [SMulCommClass K KC A] (a : KC) (f : Bool → A) :
    c.hew s e u (fun t => a • f t) = a • c.hew s e u f := by
  unfold hew
  split
  · split
    · rw [← smul_sub]; exact smul_comm ..
    · exact smul_comm ..
  · rw [smul_zero]

end

omit [Request] [Design] [Forecast] in
theorem pull_linear (i : Rotate.Iso) : IsLinearMap KC i.pull where
  map_add := turn_add_field i
  map_smul a f := by
    funext x
    simp [Rotate.Iso.pull, Rotate.Iso.unmat]

omit [Request] [Design] [Forecast] in
theorem vectorPull_linear (i : Rotate.Iso) : IsLinearMap KC (vectorPull i) where
  map_add f g := funext fun X => Matrix.mulVec_add i.mcᵀ (f (i.pos X)) (g (i.pos X))
  map_smul a f := funext fun X => Matrix.mulVec_smul i.mcᵀ a (f (i.pos X))

theorem decodeD_linear : IsLinearMap KC (c.decodeD s v m) where
  map_add f g := by
    funext e j u
    simp only [Pi.add_apply, decodeD, (pull_linear _).map_add, map_add, hew_add, pollen_add]
  map_smul a f := by
    funext e j u
    simp only [Pi.smul_apply, decodeD, (pull_linear _).map_smul, map_smul, hew_smul, pollen_smul]

theorem decodeB_linear : IsLinearMap KC (c.decodeB s v m) where
  map_add f g := by
    funext e j u
    simp only [Pi.add_apply, decodeB, (vectorPull_linear _).map_add, map_add, hew_add, pollen_add]
  map_smul a f := by
    funext e j u
    simp only [Pi.smul_apply, decodeB, (vectorPull_linear _).map_smul, map_smul,
      hew_smul, pollen_smul]

end Chamber

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
