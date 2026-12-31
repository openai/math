module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync.Dial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pass.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.FolioTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BYearPrice

/-!
# Both halves of one simultaneous correction

Compare ADS breact, one simultaneous improvement through the use
of this step for localization and successive passes. We specify
what we want out of one correction, **one half at a time**:

1. brush: aim the optical Hamiltonian at a graph;
2. paint: aim the effective vacuum density at zero, with optical
   neutrality.

These are sales (bids with correction guarantees) with explicit gates.
This format should allow adjusting trim, waste, region of engagement
and so on between the halves: e.g., for the erosion attributable
to the optical step. The aim can also come from a plate: we can hold
that fixed through many steps, rather than tracking cumulative Poisson
errors.

In particular, we do have to pay for the optical step's impact on
the density. But we can simply read the new effective density and use
it in painting; no need to predict that contribution in advance.
A Ward hypothesis there, for recovering accuracy of the divergence
of the density, is explicitly part of the requirements of that half.

See `BrushTheory`. No geometry of passes (for keeping the gears
engaged, gaining accuracy cumulatively, etc.) is assumed here, but
we do need coverage and workspace hypotheses (`Pass.Manifest`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix

open Credit
open Pass (Tray Manifest)
open Rotate (Iso)

section

variable [Request] [Design] [Forecast] [Zoom]

/-! ## The lease clock

Think of playing many corrections. We use full and half-integer
times. The keys through the current step open already at the half
time. The radial width fee goes up twice.
-/

abbrev mark (e : Venue) (air : K → Set K4) (n : ℕ) : Lease where
  u := e.y.uRich
  S := radial e.y e.j n
  h := n
  air := air

abbrev half (e : Venue) (air : K → Set K4) (i : Fin e.y.steps) : Lease where
  u := e.y.uRich
  S := radial e.y e.j i.val + e.y.step / 2
  h := i.val + 1
  air := air

theorem mark_good (e : Venue) {air : K → Set K4} {n : ℕ}
    (ho : ∀ v x, x ∉ air v → NearZ x (air v)ᶜ)
    (hn : n ≤ e.y.steps) :
    (mark e air n).Good e.y e.j where
  u_lo := by change _ ≤ e.y.uRich; yearprice []
  u_hi := le_rfl
  S_lo := by simp only [radial]; yearprice []
  S_hi := by
    have h : (n : ℝ) ≤ e.y.steps := Nat.cast_le.mpr hn
    simp only [radial]; yearprice [h]
  h := hn
  open_compl := ho

theorem widens_brush (e : Venue) (air : K → Set K4) (i : Fin e.y.steps) :
    (mark e air i.val).Widens (half e air i) where
  u := le_rfl
  S := le_add_of_nonneg_right (by yearprice [])
  h := Nat.le_succ _
  air _ := Set.Subset.rfl

theorem widens_paint (e : Venue) (air : K → Set K4) (i : Fin e.y.steps) :
    (half e air i).Widens (mark e air (i.val + 1)) where
  u := le_rfl
  S := by
    simp only [radial, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    exact add_le_add_right (by yearprice []) _
  h := le_rfl
  air _ := Set.Subset.rfl

theorem good_brush {e : Venue} {air : K → Set K4} (i : Fin e.y.steps)
    (h : (mark e air i.val).Good e.y e.j) :
    (half e air i).Good e.y e.j where
  u_lo := h.u_lo
  u_hi := le_rfl
  S_lo := h.S_lo.trans (widens_brush ..).S
  S_hi := (widens_paint ..).S.trans (mark_good e h.open_compl i.isLt).S_hi
  h := i.isLt
  open_compl := h.open_compl

theorem good_paint {e : Venue} {air : K → Set K4} {i : Fin e.y.steps}
    (h : (half e air i).Good e.y e.j) :
    (mark e air (i.val + 1)).Good e.y e.j :=
  mark_good _ h.open_compl i.isLt

/-! ## Geometry and masking -/

/-- Hamiltonian at the graph. -/
abbrev invoice (H : Head) (F : Point → K) (z : Point) : KC :=
  H.2 z.1.1 (z.1.2, covector F z)

def Gap (e : Venue) (F : Point → K) (z : Point) : Prop :=
  Price (e.y.x * c 178) (F z - energy e.nom z)

/-- Common hypotheses. `T` is a trim mask; it or waste, when high,
will restrict where we issue a correction. `F` gives the graph, which
we need to be close to nominal at the queries. -/
structure Setup (e : Venue) (r : Tray) (T : Scene → K) (F : Point → K) : Prop where
  manifest : Manifest r e
  range (z) : T z ∈ Set.Icc 0 1
  uniform : UniformZ (1e6 * e.y.B0) T
  jumps ⦃v v' t z⦄ : e.group.Jump v v' t z → ∀ x,
    T (v', (Iso.az t z).pos x) = T (v, x)
  need (z) : r.waste z < 0.99 → T z < 0.99 → z ∈ r.need
  gap {z} : z ∈ r.query → Gap e F z

/-- Regularity and symmetry on the sky. -/
structure Clear (e : Venue) (F : Point → K) : Prop where
  aperture : Aperture (e.y.aim e.j 1000) (e.y.aim e.j 1000) F
  jumps ⦃v v' t z⦄ : e.group.Jump v v' t z →
    ∀ x P P', P ∈ Tone.sphere → P' ∈ Tone.sphere →
      (Iso.az t z).m *ᵥ ktx 0 P = ktx 0 P' →
      F ((v', (Iso.az t z).pos x), P') = F ((v, x), P)

/-- Additional hypotheses when *aiming* at that graph. `G` is an
angular mask. We also need access to the tone. -/
structure View (e : Venue) (r : Tray) (air : K → Set K4)
    (T : Scene → K) (F G : Point → K) (H : Head) (d : ℝ) : Prop where
  target : Clear e F
  mask : Clear e G
  range (z) : z ∈ sky → G z ∈ Set.Icc 0 1
  wedge (z) : z ∈ sky → r.waste z.1 < 0.99 → T z.1 < 0.99 → G z < 0.99 →
    Gap e F z ∧ Price d (invoice H F z)
  safe (v x) : (v, x) ∈ r.safe → x ∈ air v

/-- Additional hypotheses for the density correction. A region with
density accuracy and occupancy; extra accuracy on a trim collar. -/
structure Body [Pen.Press] (e : Venue) (r : Tray)
    (T : Scene → K) (s : OrderSheet e.y) (H : Head) (d : ℝ) : Prop where
  core (v) : ∃ U, e.Ward s v U (d + e.y.x * c 177) ∧
    (∀ x, r.waste (v, x) < 0.99 → x ∈ U) ∧
    Raw.PriceOn U (d - e.y.x * c 160) (H.1 v)
  collar (v x) : r.waste (v, x) < 0.99 → 0.9 < T (v, x) → T (v, x) < 0.99 →
    Price (d + e.y.x * c 178) (H.1 v x)

/-! ## Sales -/

/-- A funded bid, screened off the safe region and (away from
waste) with drive control. -/
structure Tender {e : Venue} {k : Bool} (r : Tray) (l : Lease)
    (i : Fin e.y.steps) (d : ℝ) (b : Bid e k) : Prop where
  funded : b.Funded l i d
  screened (v) : b.Screened v {x | (v, x) ∉ r.safe}
  idles (v x) : r.waste (v, x) ≤ 0.1 → b.Idles v x

end

class BrushTheory [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] : Prop where
  /-- Optical correction. At the queries we get the accuracy boost,
  modulo carrying over the old defect where the shutter is closed or
  partially closed. -/
  brush [Zoom] {e : Venue} {r : Tray} {T F G a d} {i : Fin e.y.steps} {g s} :
    Setup e r T F →
    e.Campaign g (mark e a i.val) s → e.Fresh s i.val true →
    52 * e.y.p e.j ≤ d →
    View e r a T F G (e.earn g s) d →
    ∃ b : Bid e true, Tender r (half e a i) i d b ∧
      ∀ z ∈ r.query, Price (d + e.y.x)
        (invoice (e.earn g (b.add i s)) F z - invoice (e.earn g s) F z
          + shutter 97 r.waste T G z • invoice (e.earn g s) F z)

  /-- Density correction. At low waste we get the accuracy boost up to
  carryover at the trim. At the queries we preserve optical accuracy. -/
  paint [Zoom] {e : Venue} {r : Tray} {T F a d} {i : Fin e.y.steps} {g s} :
    Setup e r T F →
    e.Campaign g (half e a i) s → e.Fresh s i.val false →
    52 * e.y.p e.j ≤ d →
    g.FolioReady → Body e r T s (e.earn g s) d →
    ∃ b : Bid e false, Tender r (mark e a (i.val + 1)) i d b ∧
      (∀ z ∈ r.query, Price (d + e.y.x)
        (invoice (e.earn g (b.add i s)) F z - invoice (e.earn g s) F z)) ∧
      ∀ v x, r.waste (v, x) ≤ 0.05 → Price (d + e.y.x)
        ((e.earn g (b.add i s)).1 v x - (e.earn g s).1 v x
          + gate 97 (T (v, x)) • (e.earn g s).1 v x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Sync
