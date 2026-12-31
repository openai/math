module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Final
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Hull

/-!
# Substitution of a *disk* source for private activity

Interface just after the private bridge, before the determinant
adjustment (ADS *tglide*).

One and the same compact-response metric is becoming the common
reference on the exposed side of the private disks, and for running
the main bridge. Hidden in the disks is a relatively low-price (but
conserved) source. We let this source be edited in the determinant
adjustment; perhaps more surprisingly, it can survive the main bridge
by further edits, staying in the same disks. Vertical filling is
important here. Meanwhile the width cost keeps growing. In extracting
real solutions with uniform control, we take advantage of the
hierarchy: high frequency disturbances are tiny.

Here are the first two levels (plus a fixed supporting disk region).
The base level is the soft solution for bare rings, before private
junction insertion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Glide Ell EE.Spot

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop]

/-- Positive (into a private disk); unit gap below our quiet-side seam. -/
def edge : K := mon (s 472)

/-- A raw terminal region; we only need hull guarantees. -/
structure Pit [DiskBase] [BareDisk] (D : Hy (Set (V 4))) : Prop where
  terminal : Ev (Terminal D)
  outer {x} : x ∈ hull D → ∃ i, edge ≤ (BareDisk.naked i).ann.level x
  inner (i) {x} : 1.05 * edge ≤ (BareDisk.naked i).ann.level x → x ∈ hull D

variable [KRespond]

abbrev ice (S : KFieldM) (H : KFieldV) : KFieldM :=
  kcr hZ Atlas.spin 0 S H

/-- Disk fuel at one level of the hierarchy. -/
structure Gem (D : Hy (Set (V 4))) (w : ℝ) (S : KFieldM) (H : KFieldV) : Prop where
  light : Light w hZ Atlas.spin 0 S H
  conserved : divDen (ice S H) S = 0
  disk_s : Function.support S ⊆ hull D
  disk_h : Function.support H ⊆ hull D
  size_s : Price (-(s 340 : ℝ)) S
  size_h : Price (s 550) H
  ky : KY hZ (0.45 * hVal - s 340) S

abbrev diskBill : ℝ := charge (.disk 0) 1.722

variable [Gold] [Tuned] [DiskBase] [BareDisk]

class Hidden where
  D : Hy (Set (V 4))
  Sd0 : KFieldM
  Sd1 : KFieldM
  H : KFieldV
  pit : Pit D
  gem0 : Gem D (3 * hVal) Sd0 0
  gem1 : Gem D (s 473) Sd1 H
  jump_s : Price diskBill (Sd1 - Sd0)
  jump_h : Price diskBill H
  zero : Set.EqOn (ice Sd0 0) (Gold.g Tuned.θ) kBelt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
