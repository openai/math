module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KSlotSpot

/-!
# Ordinary payment in a slot

We expose how single-lane chirp programs enter the leading asymptotics
(ADS bchirp, phase prescription and effective payment).

* `plot`: anchor spot for a slot coordinate. We vary that coordinate in
  `bank`, slightly wider than the active slots, and use integral `wash`.
* `wage` in a transaction includes both the weighted phase charged by
  all the leaves and the contribution from one marker. This is a
  convenient normalization: we have pulled out the product of the
  amplitude factors and any scale used for the ink.
* Solo waves have simpler wages, using `glow` and `reg`.

These are total definitions; actual usage will be at the appropriate
apertures.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

set_option autoImplicit false

@[expose] public section

noncomputable section

open Pen ZoomCalc DSL

variable [Zoom] {n : ℕ}

def bank : Set K :=
  Set.Icc (-3) 3

def wash {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (f : K → A) : A :=
  ∫ᶻ v in (-3 : K)..3, f v

def bell (i : Fin n) (v : K) : K :=
  Badge.center i + Badge.step n * v

def plot (i : Fin n) (z : K) (a : Coord K) (v : K) : Spot :=
  (z, a, bell i v)

variable {s : Staff} (p : Snap s K) (e : Bool) (i : s.Lane) (q : Spot)

def glow : KC :=
  (((p.wing e).fringe q.a * p.stave.glow e q.z q.l * (p.badge e i q).glow : K) : KC)

/-- Read this ink, with the flare factor (used also for solos). -/
def reg (ink : K × K4 → KC) : KC :=
  let g := p.record e i q
  g.flare * ink g.take

/-- Include Legendre phase. -/
def tint (neg : Bool) (ink : K × K4 → KC) : KC :=
  KC.phase ((sign neg : K) * (p.record e i q).leg) * reg p e i q ink

/-- Phase for all the leaves together. -/
def bill (neg : Bool) : KC :=
  KC.phase ((sign neg : K) * contract ((p.wing e).w q.z q.a) (p.mix e i q))

/-- Transaction with one marker; all signs in agreement (`neg`). -/
def wage (neg : Bool) (ink : K × K4 → KC) : KC :=
  bill p e i q neg * glow p e i q ^ 24 * tint p e i q neg ink

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo
