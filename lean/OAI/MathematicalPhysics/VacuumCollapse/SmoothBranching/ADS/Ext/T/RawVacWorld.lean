module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Phase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Vortex.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Cup

/-!
# Raw torus: global solution with stationary input; local Ward restoration

ADS `ttorus`, “From transverse states to a vacuum metric”; `tprivate`
on restoration.

We solve with extra stationary inputs near glider seams (or zero).
No hard field in Cartesian coordinates is needed here:

* The global soft metric comes from the compact solver. Its total source
  density includes, besides the stationary input, the `core` density
  supported at the rings.
* At each ring we give a hard field, in Atlas coordinates, as a Page
  (argument Z in ring units; argument ψ the phases **after** fiber
  translation, **before** angular winding). `detune` fixes the phase rates.
  For each φ we *fill* this field into the vacuum equations.
* `Theory` gives recovery of the **full** equations across each ring
  whenever the stationary input conserves. The core by itself also
  conserves then.
* Given an active disk (private campaign), `Theory` also gives the local,
  Lipschitz restoration solver, at this solution *without retuning
  phases*, through the Ward criterion `Ward.Ready`.

This file: contract at the level of K.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

variable [Request] [Design] [Block]

namespace RawVac

open Ell

structure Flock where
  core : KFieldM
  hard : Center → Ward.Tensor
  detune : Center → KV 2

structure Close (p : ℝ) (x y : Flock) : Prop where
  core (a : KV 4) : Price p (x.core a - y.core a)
  hard (j : Center) (Z ψ : KV 2) : Price p (x.hard j Z ψ - y.hard j Z ψ)
  detune (j : Center) : Price p (x.detune j - y.detune j)

structure Flying (x : K → Flock) : Prop where
  core (a : KV 4) : Arc (fun t => (x t).core a)
  hard (j : Center) (Z ψ : KV 2) : Arc (fun t => (x t).hard j Z ψ)
  detune (j : Center) : Arc (fun t => (x t).detune j)

variable [Ridge]

/-- Region in Cartesian coordinates, on a meridian (using toricity). -/
def region (j : Center) (D : Set (KV 2)) : Set (KV 4) :=
  (fun Z => Mer.point (place j Z)) '' D

/-- Hard-wave support region, in compact Cartesian coordinates. -/
def rings : Set (KV 4) := {x ∈ Mer.tube | ∃ j, Luma.Ring (pinpoint j (Mer.project x))}

/-- Region protected from stationary inputs. Five ring radii are ample:
for the vacuum equation one just needs to cover the hard support in
each Atlas chart, and for edit invariance also the center. -/
def shore : Set (KV 4) := ⋃ j, region j {Z | ∀ i, |Z i| ≤ 5}

structure Valid (w : ℝ) (θ : KV 2) (S : KFieldM) (H : KFieldV) : Prop where
  lower : (s 471 : ℝ) ≤ w
  upper : w ≤ s 474
  tune : High (s 275) θ
  sourceS : KSourceM w S
  sourceH : KSourceV w H
  priceS : ∀ x, Price (s 510) (S x)
  priceH : ∀ x, Price (s 510) (H x)
  shoreS : Set.EqOn S 0 shore
  shoreH : Set.EqOn H 0 shore

/-- Broad disk, includes sibling sites for purpose of regularity estimates. -/
def broad : Set (KV 2) := {Z | Price 0 (εZ • Z)}

abbrev diskW : ℝ := (s 477 : ℝ) - DVal

def disk (c : Soft.Cup) : Set (KV 2) := {Z | εZ • Z ∈ c.through diskW}

/-- A pupil of global placement compatible with this ring. -/
def Fits (j : Center) (c : Soft.Cup) : Prop :=
  c.Good diskW ∧
    ∀ Z ∈ disk c, ∀ l ≠ j, ¬ Luma.Ring (pinpoint l (place j Z))

section Compact

variable [KRespond] (x : Flock) (S : KFieldM) (H : KFieldV)

def Flock.soft : KFieldM :=
  kcr hZ Atlas.spin 0 (x.core + S) H

def Flock.active (j : Center) : Ward.Tensor :=
  fun Z ψ => Soft.here j (Mer.pullG (x.soft S H)) Z + x.hard j Z ψ

def Conserving : Prop :=
  Set.EqOn (EE.Spot.divDen (x.soft S H) S) 0 kBelt

end Compact

variable [Radii.Spec]

/-- Sharp presentation of the effective stress. The mass controls
point-log approximations on the glider scale. -/
def Seal (x : Flock) (θ : KV 2) : Prop :=
  ∃ p, ∃ f : Center → Soft.Shapes, ∃ J : Center → Soft.Currents,
    x.core = Soft.payload p ∧
    (∀ j, Soft.Packet (p j)) ∧
    (∀ j, Soft.Reversed (p j)) ∧
    (∀ j, Soft.Sharp (p j) (f j) (J j)) ∧
    (∀ j, Price (s 290) (Soft.mass (f j) - Round.goal θ j))

structure Quality [KRespond] (x : Flock) (w : ℝ) (θ : KV 2) (S : KFieldM) (H : KFieldV) : Prop where
  source : KSourceM (rVal + 2 * τVal) x.core
  support : Function.support x.core ⊆ rings
  core : KY hZ (0.45 * hVal - s 330) x.core
  sharp : Seal x θ
  light : Light w hZ Atlas.spin 0 (x.core + S) H
  detune (j : Center) : Price 0 (x.detune j)
  hard (j : Center) :
    Ward.Page (space j (x.detune j) Set.univ) (rVal + s 250) (x.hard j)
  symm (j : Center) (Z ψ : KV 2) : (x.hard j Z ψ).IsSymm
  vanishes (j : Center) {Z : KV 2} (h : ¬ Luma.Ring Z) : x.hard j Z = 0
  peak (j : Center) (Z ψ : KV 2) : Price (2 * hVal + 2 * τVal) (x.hard j Z ψ)
  rev (j : Center) (Z ψ : KV 2) :
    x.hard j (Mer.swap Z) (-ψ) = Mer.switch (x.hard j Z ψ)
  active (j : Center) :
    Ward.Page (space j (x.detune j) broad) w (x.active S H j)
  mean (j : Center) (Z : KV 2) : (∫ᶻ ψ, x.hard j Z ψ ∂unitZ) = 0
  mixed (j : Center) (Z : KV 2) (a b : Fin 4) {k : KV 2} (h : CartInt k)
      (hA : k 0 ≠ 0) (hB : k 1 ≠ 0) :
    Price (3 * hVal) (fourierCoeffZ (fun ψ => KC.ofK (x.hard j Z ψ a b)) k)

section Recovery

variable [KRespond]
open EE.Spot

/-- Local vacuum settlement, and Ward eligibility on any compatible Cup. -/
structure Recovery (x : Flock) (S : KFieldM) (H : KFieldV) : Prop where
  core : Set.EqOn (divDen (x.soft S H) x.core) 0 kBelt
  gauge : Set.EqOn (DeT.w (x.soft S H) (KerrK.bl Atlas.spin)) H kBelt
  vacuum (j : Center) (φ : KV 2) {p : KV 4} (hp : ∀ i, |pinpoint j (bot2 p) i| ≤ 4) :
    let g := fill j (x.detune j) (x.active S H j) φ
    IsMetricAt g p ∧ density 0 (vol g) g p = 0
  ward (j : Center) (c : Soft.Cup) (hc : Fits j c) :
    Set.EqOn S 0 (region j (disk c)) →
    Ward.Ready (space j (x.detune j) (disk c)) (s 477) (x.active S H j)

end Recovery

end RawVac

open Ell

/-- Raw response family. -/
class RawFamily [Ridge] [Radii.Spec] where
  solve : KV 2 → KFieldM → KFieldV → RawVac.Flock

namespace RawVac

open RawFamily

/-- The recovery statement has the stationary conservation hypothesis.
There is none in the size, support, edit, Lipschitz and regularity statements.

Edit says: if changing stationary inputs while keeping core gives a stationary
metric agreeing on shore, there is no need to resolve the ring problem.
Metadata (`Flock`) stays *exactly* fixed. -/
class Theory [Ridge] [Radii.Spec] [RawFamily] [KRespond] : Prop where
  quality {w : ℝ} {θ : KV 2} {S : KFieldM} {H : KFieldV} :
    Valid w θ S H → Quality (solve θ S H) w θ S H
  recovery {w : ℝ} {θ : KV 2} {S : KFieldM} {H : KFieldV} :
    Valid w θ S H →
    Conserving (solve θ S H) S H →
    Recovery (solve θ S H) S H
  edit {w : ℝ} {θ : KV 2} {S S' : KFieldM} {H H' : KFieldV} :
    Valid w θ S H → Valid w θ S' H' →
    Set.EqOn ((solve θ S H).soft S' H') ((solve θ S H).soft S H) shore →
    solve θ S' H' = solve θ S H
  lip {w q : ℝ} {θ : KV 2} {S S' : KFieldM} {H H' : KFieldV} :
    Valid w θ S H → Valid w θ S' H' →
    (∀ x, Price q (S x - S' x)) →
    (∀ x, Price q (H x - H' x)) →
    Close (q - s 475) (solve θ S H) (solve θ S' H')
  arc {w : ℝ} {θ : K → KV 2} {S : K → KFieldM} {H : K → KFieldV} :
    (∀ t ∈ delta, Valid w (θ t) (S t) (H t)) →
    Arc θ → (∀ x, Arc (fun t => S t x)) → (∀ x, Arc (fun t => H t x)) →
    Flying (fun t => solve (θ t) (S t) (H t))

open Vortex

/-- Leading optical potentials of the active ring. This is for the
ray construction; it mentions the particular models in the Book. -/
structure Shoal [Ridge] [Radii.Spec] [Book] (j : Center) (δ Z : KV 2)
    (g : KMat 4 4) : Prop where
  thin : Price hVal (g - Soft.eta)
  shift (i a : Fin 2) : Price (2 * hVal) (g (Soft.fiber i) (Soft.mer a))
  potential (i : Hand) :
    Price (s 260) (Soft.potential i g - δ i -
      Round.S j i * (Vortex.V Book.f i Z - Book.E i))

class Island [Ridge] [Radii.Spec] [RawFamily] [KRespond] [Book] : Prop where
  shoal {w : ℝ} {θ : KV 2} {S : KFieldM} {H : KFieldV} :
    Valid w θ S H → ∀ (j : Center), ∀ {Z : KV 2}, Price 0 Z → ∀ ψ,
      Shoal j ((solve θ S H).detune j) Z ((solve θ S H).active S H j Z ψ)

end RawVac

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T
