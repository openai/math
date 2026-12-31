module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.FrameEstimatesForStrongStrokes
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Protocol

/-!
# Transport and reversal

Paper III §§RO.s–v.

The script will insert many terminal stress probes, and also
insert probes through shorter prefixes of the very same
script. In all cases we must bill them *as passed back through
the preceding strokes*. We'll need this calculation along
both journeys. Here are our bookkeeping rules.

The probe fares show a fourth-power decay in depth. (Here this works
even for oblique slopes; elsewhere the expense of those
slopes must be taken into account.)
We keep this decay for freight passed back through the script.
The pass equation uses a column and its integral (feed).
In depth gauges, these retain third-power decay.

On the common suffix the frames agree. This lets us track
through passes, on temporal arcs there, small journey
discrepancies from integration through different histories.
Feed collected up to the synchronization gate is actually
very cheap. This gives the gap account in `Matches`.
We save an extra gate-depth denominator for these discrepancies.

Finally, a special feature of planar stresses: the correction
for reversing the error integral through a strong stroke.
Suppose they came very close to paying for a circle. Then from
the small errors on one side we must get—not just a fourth-power
decay estimate on the other side—but again *small* errors,
perhaps for the next pass back. Here we insert a specially
priced probe on that same stroke's key to reset the integral.

So we keep the prefactors for decay and those for sup errors
quite distinct, as in the manuscript. And rather than extend
from value estimates after these calculations, we operate
right on arcs throughout.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.CoupledStages.Reserve

open PressureFeedback PolarPhase Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise FastMatrix

open Journey Pulse Material Geo
variable [Scale]
variable {j : Journey} {fast : Bool} {l : Line} {r A B C : ℝ}


theorem fare_cov_transfer {v : 𝓡 → AsymptoticVector3} {d} (hr : 1 ≤ r) (hd : r ≤ d)
    (hv : Fare (fun z => cov d (v z)) B) :
    Fare (fun z => cov r (v z)) ((d / r) ^ 2 * B) :=
  (((LineExtensionBound.const _ _).mono (cov_rate hr hd)).mulVec hv).congr
    (fun _ _ => cov_shift ..)

variable [p : Params] {w : Key} {s : Shear}

section Freight
variable {F S : History}

namespace Shear
variable (s : Shear)

def column (F S : History) (x) := (s.stroke F x).column (S x)

def feed (j : Journey) (F S : History) (x) := (s.stroke F x).feed j.start (S x)

def echoTerm (F : History) (x) (t) (v) :=
  DifferentialLayer.odot ((s.stroke F x).N t) (echo F s.key x t v)

theorem column_eq (F S x t) :
    s.column F S x t =
      (F x t)ᵀ *ᵥ (S x t *ᵥ dual F s.key x t) := rfl

theorem cov_column (F S x t r) :
    cov r (s.column F S x t) =
      (bar r (F x t))ᵀ *ᵥ (S x t *ᵥ dual F s.key x t) := by
  rw [cov, column_eq, mulVec_mulVec, ← transpose_mul]; rfl

/-- Push a tangent response into current physical coordinates. -/
theorem echo_eq {x t} (hd : (F x t).det = 1) (v) :
    echo F s.key x t v = F x t *ᵥ ((s.stroke F x).L t *ᵥ v) :=
  (Stroke.push_L (s := s.stroke F x) hd v).symm

theorem pass_eq (S) {x t} (hd : (F x t).det = 1) :
    s.pass j F S x t = S x t + s.echoTerm F x t (s.feed j F S x t) := by
  rw [echoTerm, s.echo_eq hd]
  rfl

end Shear

variable [Farm]

/-- A stress history priced through a journey. -/
structure Freight (j : Journey) (fast : Bool) (S : History) (B : ℝ) : Prop where
  joint : j.Joint S
  nonneg : 0 ≤ B
  fare {l : Line} {r : ℝ} : Ticket j fast l r →
    Fare (fun z => S (l.X z) (l.T z)) (B / r ^ 4)

/-- Spatial arcs for pricing label allocations, compatible with tickets. -/
abbrev ground := land (ball 406.2)

namespace Freight

theorem mono (h : Freight j fast S B) (h' : B ≤ C) : Freight j fast S C :=
  ⟨h.joint, h.nonneg.trans h', fun k =>
    (h.fare k).mono (by trop [k.one, h.nonneg, h'])⟩

theorem add {T} (h : Freight j fast S B) (k : Freight j fast T C) :
    Freight j fast (fun x t => S x t + T x t) (max B C) :=
  ⟨h.joint.add k.joint, le_max_of_le_left h.nonneg, fun l =>
    ((h.fare l).add (k.fare l)).mono (by trop [l.one, h.nonneg, k.nonneg])⟩

variable [Separated p] [YardLaws]

theorem weighted (h : Freight j fast S B) {c : AsymptoticVector3 → 𝓡}
    (hc : MovingDomain.LineExtensionBound ground c C) :
    Freight j fast (fun x t => c x • S x t) (C * B) := by
  refine ⟨hc.ni.liftLeft.smul h.joint,
    mul_nonneg hc.nonneg h.nonneg, ?_⟩
  intro l r k
  have a : Fare (fun z => c (l.X z)) C :=
    hc.fare ⟨.inl k.small, fun _ hz => k.in_space hz⟩
  rw [mul_div_assoc]; exact a.smul (h.fare k)

end Freight

variable [Plan] [Planned] [Separated p] [Kit]

namespace Track
variable (hf : Track j fast F)

section
variable (hs : Strong s) (hS : Freight j fast S B)
include hf hs hS

theorem column_joint : j.Joint (s.column F S) :=
  (hf.family.staff (s := fun _ => s) hs.lit.family).column (f := S) hS.joint

theorem cov_feed (r) {x t} (hx : x ∈ Journey.W) (ht : t ∈ j.U) :
    cov r (s.feed j F S x t) = intervalIntegral j.start t (fun u => cov r (s.column F S x u)) :=
  (intervalIntegral_const_mulVec
    (((hf.column_joint hs hS).along hx).mono (hf.toTrip.before ht)) _).symm

end

variable [YardLaws]

section
variable (k : Ticket j fast l r)
include hf k

theorem column_fee (hs : s.key.Firm)
    (hS : Fare (fun z => S (l.X z) (l.T z)) B) :
    Fare (fun z => cov r (s.column F S (l.X z) (l.T z))) (roof ^ 4 * r * B) := by
  simp only [Shear.cov_column]
  jets [(hf.frame k).fare, (hf.wave k hs.toGood).fare]
  rw [hs.fee_eq k.one]
  trop [k.one, hS.nonneg]

variable [SectorTheory]

theorem echoTerm (hs : Strong s) {v : 𝓡 → AsymptoticVector3}
    (hv : Fare (fun z => cov r (v z)) B) :
    Fare (fun z => s.echoTerm F (l.X z) (l.T z) (v z)) (roof ^ 45 / r ^ 2 * B) := by
  unfold Shear.echoTerm DifferentialLayer.odot
  jets [hf.echo_price k hs.key.toGood hv, hf.N_price k hs.lit]
  trop [k.one, hv.nonneg]

end

variable (hs : Strong s) (hS : Freight j fast S B)
include hf hs hS

theorem column (k : Ticket j fast l r) :
    Fare (fun z => cov r (s.column F S (l.X z) (l.T z))) (roof ^ 4 * B / r ^ 3) :=
  (hf.column_fee k hs.key (hS.fare k)).mono
    (by trop [k.one, hS.nonneg])

/-- Feed at observation depth. In `fare_intervalIntegral`, when pricing spatially,
one integrates arc prices the whole way; on temporal arcs,
one comes up to the center then integrates out along the arc. -/
theorem feed (k : Ticket j fast l r) :
    Fare (fun z => cov r (s.feed j F S (l.X z) (l.T z))) (roof ^ 4 * B / r ^ 3) := by
  have n : j.Joint (fun x t => cov r (s.column F S x t)) :=
    (NearlyInternalOn.const _).mulVec (hf.column_joint hs hS)
  refine (k.fare_intervalIntegral k.ok.start n (hf.column hs hS k) ?_).congr
    fun _ hz => hf.cov_feed hs hS _ (k.in_space hz) (k.in_time hz)
  intro t ht
  have hd : r ≤ j.depth t := k.depth ▸ hf.ok.early k.time ht
  have h := hf.column hs hS (k.freeze (hf.toTrip.before k.time ht))
  simp only [Line.freeze_X, Line.freeze_T] at h
  exact (fare_cov_transfer k.one hd h).mono (by trop [hS.nonneg, k.one, hd])

variable [SectorTheory]

theorem pass :
    Freight j fast (s.pass j F S) (roof ^ 50 * B) := by
  refine ⟨hf.family.pass (S := fun _ => S) (s := fun _ => s) hs.lit.family hS.joint,
    by trop [hS.nonneg], ?_⟩
  intro l r k
  exact (((hS.fare k).add (hf.echoTerm k hs (hf.feed hs hS k))).mono
    (by trop [hS.nonneg, k.one])).congr
    fun z hz => s.pass_eq _ (hf.det_arc k hz)

end Track

variable [YardLaws] [SectorTheory]

theorem Track.probe (hf : Track j fast F) (hw : w.Good) :
    Freight j fast (unitProbe F w) (roof ^ 44) :=
  ⟨hf.family.probe (w := fun _ => w) (.const _ hw), by tfast, fun k =>
    hf.probe_price k hw⟩

end Freight

section Both
variable [Farm] [Plan] {x : AsymptoticVector3} {t : 𝓡}

/-! ## The shared suffix -/

/-- Price test at a label from gate onwards. -/
structure Stamp (fast : Bool) (l : Line) (r : ℝ) : Prop where
  ticket : Ticket long fast l r
  after : gate ≤ l.t
  fixed : l.v = 0

namespace Stamp
variable (h : Stamp fast l r)
include h

theorem one : 1 ≤ r := h.ticket.one

variable [Planned]

theorem shared : l.t ∈ common := Planned.suffix _ h.ticket.time h.after

theorem other : Ticket short fast l r := by
  have ht := Planned.short_cross.common h.shared
  exact ⟨short_trip, ⟨h.ticket.space, ht, .inr ⟨h.fixed,
    (Planned.width fast h.shared).subset h.ticket.width⟩⟩,
    (Planned.depth h.shared).symm.trans h.ticket.depth⟩

theorem segment : uIcc gate l.t ⊆ common :=
  Planned.common_ord.uIcc_subset Planned.gate_mem h.shared

theorem freeze (ht : t ∈ uIcc gate l.t) :
    Stamp fast (l.freeze t) (long.depth t) :=
  ⟨h.ticket.freeze (Planned.long_cross.common (h.segment ht)),
   (uIcc_of_le h.after ▸ ht : t ∈ Icc gate l.t).1, h.fixed⟩

theorem early (ht : t ∈ uIcc gate l.t) : r ≤ long.depth t := by
  refine h.ticket.depth ▸ Planned.long_ok.early h.ticket.time ?_
  have hs := Planned.long_cross.start
  rw [uIcc_of_le h.after] at ht
  rw [uIcc_of_le (hs.trans h.after)]
  exact ⟨hs.trans ht.1, ht.2⟩

variable [Separated p]

theorem stays {z} (hz : z ∈ MovingDomain.slit) : l.T z ∈ common :=
  Planned.long_cross.stable h.shared (h.ticket.same hz)

end Stamp

section
variable [Planned]

/-- A feed in common territory, in the observation gauge, with the entrance price. -/
structure Transit (f v : 𝓡 → AsymptoticVector3) (B : ℝ) : Prop where
  ni : NearlyInternalOn f common
  law : ∀ t ∈ common, v t = v gate + intervalIntegral gate t f
  entrance : ‖v gate‖ ≤ B

theorem Transit.sub {f g v w} (hf : Transit f v B) (hg : Transit g w B) :
    Transit (fun u => f u - g u) (fun u => v u - w u) B := by
  refine ⟨hf.ni.sub hg.ni, ?_, um_sub hf.entrance hg.entrance⟩
  intro t ht
  have k := Planned.common_ord.uIcc_subset Planned.gate_mem ht
  rw [intervalIntegral_sub (hf.ni.mono k) (hg.ni.mono k), hf.law t ht, hg.law t ht, add_sub_add_comm]

theorem Crosses.gate_mem (h : Crosses j) : gate ∈ j.U := h.common Planned.gate_mem

variable [Separated p]

theorem Stamp.transit {g v} (h : Stamp fast l r) (k : Transit g v A)
    (here : Fare (fun z => g (l.T z)) A)
    (early : ∀ t ∈ uIcc gate l.t, ‖g t‖ ≤ A) :
    Fare (fun z => v (l.T z)) A := by
  have d := long_trip.short_diff (Planned.long_cross.common Planned.gate_mem) h.ticket.time
  have u := TwinFare.primitive Planned.common_ord
    Planned.gate_mem k.ni here (fun _ => h.stays)
    early d le_rfl h.ticket.cheap
  exact (((LineExtensionBound.const _ _).mono k.entrance).add_same u.fare).congr
    fun _ hz => k.law _ (h.stays hz)

variable [YardLaws] [Kit]
variable {F S : History}

/-- Price of feed carried up to the gate, in gate or shallower depth units. -/
theorem Track.transit (hf : Track j fast F) (hs : Strong s) (hS : Freight j fast S B)
    (c : Crosses j) (hx : x ∈ Journey.W) (hr : 1 ≤ r) (hd : r ≤ j.depth gate) :
    Transit (fun t => cov r (s.column F S x t)) (fun t => cov r (s.feed j F S x t))
      (roof ^ 4 * B / (pr 403 * r ^ 2)) := by
  have n : NearlyInternalOn (fun u => cov r (s.column F S x u)) j.U :=
    (NearlyInternalOn.const _).mulVec ((hf.column_joint hs hS).along hx)
  refine ⟨n.mono c.common, ?_, ?_⟩
  · intro t ht
    rw [hf.cov_feed hs hS r hx (c.common ht), hf.cov_feed hs hS r hx c.gate_mem]
    exact (n.intervalIntegral_adjacent hf.ok.ord hf.ok.start c.gate_mem (c.common ht)).symm
  · have b := (fare_cov_transfer hr hd (hf.feed hs hS (hf.toTrip.center _ hx c.gate_mem))).bound
      MovingDomain.zero_mem_slit
    simp only [Line.centerX, Line.centerT, Line.day] at b
    exact b.trans (by trop [hr, hd, c.deep _ c.gate_mem le_rfl, hS.nonneg])

end

/-! ## Pricing through both journeys (Paper III §RO.v)

With a frame synchronization already in force, we compare
through passes. To compare feeds, at the gate already save
a denominator of gate depth (give up a power of current depth;
see `Track.transit`). This property readily subtracts and
by integration prices the discrepancy the rest of the way,
given such a price on the column discrepancy. In the pass equation
the echo term still contributes two powers of depth decay relative
to the feed, restoring all four.
-/

/-- A history through both journeys. -/
abbrev PairHistory := Journey → History

def Coincides (F : PairHistory) : Prop :=
  ∀ x ∈ Journey.W, ∀ t ∈ common, F long x t = F short x t

/-- Synchronized frames. -/
structure Twin (fast : Bool) (F : PairHistory) : Prop where
  far : Track long fast (F long)
  near : Track short fast (F short)
  agrees : Coincides F

/-- Fourth-power decay, with an extra saving of gate depth
for the through-suffix discrepancy. -/
structure Matches (fast : Bool) (S : PairHistory) (B : ℝ) : Prop where
  far : Freight long fast (S long) B
  near : Freight short fast (S short) B
  gap {l : Line} {r : ℝ} : Stamp fast l r →
    Fare (fun z => S long (l.X z) (l.T z) - S short (l.X z) (l.T z))
      (B / (pr 403 * r ^ 4))

variable {F S : PairHistory}

namespace Matches

theorem nonneg (h : Matches fast S B) : 0 ≤ B := h.far.nonneg

theorem mono (h : Matches fast S B) (h' : B ≤ C) : Matches fast S C :=
  ⟨h.far.mono h', h.near.mono h', fun k => (h.gap k).mono (by trop [k.one, h.nonneg, h'])⟩

theorem add {T} (h : Matches fast S B) (k : Matches fast T C) :
    Matches fast (fun j x t => S j x t + T j x t) (max B C) :=
  ⟨h.far.add k.far, h.near.add k.near, fun l =>
    (((h.gap l).add (k.gap l)).mono (by trop [l.one, h.nonneg, k.nonneg])).congr
      fun _ _ => add_sub_add_comm ..⟩

variable [Separated p] [YardLaws]

theorem weighted (h : Matches fast S B) {c : AsymptoticVector3 → 𝓡}
    (hc : MovingDomain.LineExtensionBound ground c C) :
    Matches fast (fun j x t => c x • S j x t) (C * B) := by
  refine ⟨h.far.weighted hc, h.near.weighted hc, ?_⟩
  intro l r k
  have a : Fare (fun z => c (l.X z)) C :=
    hc.fare ⟨.inl k.ticket.small, fun _ hz => k.ticket.in_space hz⟩
  rw [mul_div_assoc]
  exact (a.smul (h.gap k)).congr fun _ _ => (smul_sub ..).symm

variable [Planned]

theorem of_eq (h : Freight long fast (S long) B) (k : Freight short fast (S short) B)
    (e : Coincides S) :
    Matches fast S B := by
  refine ⟨h, k, ?_⟩
  intro l r v
  exact ((LineExtensionBound.zero _).mono (by trop [v.one, h.nonneg])).congr
    fun _ hz => sub_eq_zero.mpr (e _ (v.ticket.in_space hz) _ (v.stays hz))

end Matches

namespace Twin
variable (hf : Twin fast F)
include hf
variable [Planned]

theorem probes_agree (w) : Coincides (fun j => unitProbe (F j) w) := by
  intro x hx t ht
  dsimp only
  rw [unitProbe_eq (hf.far.det _ hx _ (Planned.long_cross.common ht)),
      unitProbe_eq (hf.near.det _ hx _ (Planned.short_cross.common ht))]
  simp only [unitN, echo, dual, hf.agrees _ hx _ ht]

private theorem echo_gap (s : Shear) (hx : x ∈ Journey.W)
    (ht : t ∈ common) (v w : AsymptoticVector3) :
    s.echoTerm (F long) x t v - s.echoTerm (F short) x t w =
      s.echoTerm (F long) x t (v - w) := by
  unfold Shear.echoTerm Shear.stroke
  simp only [light_N _ (hf.far.det _ hx _ (Planned.long_cross.common ht)),
    light_N _ (hf.near.det _ hx _ (Planned.short_cross.common ht)),
    unitN, echo, dual, hf.agrees _ hx _ ht, mulVec_sub]
  unfold DifferentialLayer.odot
  rw [vecMulVec_sub, sub_vecMulVec, add_sub_add_comm]

variable [Separated p] [Kit] [YardLaws]

section
variable [SectorTheory]

theorem probe (hw : w.Good) : Matches fast (fun j => unitProbe (F j) w) (roof ^ 44) :=
  .of_eq (hf.far.probe hw) (hf.near.probe hw) (hf.probes_agree _)

end

variable (hs : Strong s) (hS : Matches fast S B)
include hs hS

theorem column_gap (h : Stamp fast l r) :
    Fare (fun z => cov r
        (s.column (F long) (S long) (l.X z) (l.T z) -
          s.column (F short) (S short) (l.X z) (l.T z)))
      (roof ^ 4 * B / (pr 403 * r ^ 2)) := by
  have a := hf.far.column_fee h.ticket (S := fun x t => S long x t - S short x t)
    hs.key (hS.gap h)
  refine (a.mono (by trop [h.one, hS.nonneg])).congr ?_
  intro z hz
  simp only [Shear.column_eq, dual, hf.agrees _ (h.ticket.in_space hz) _ (h.stays hz),
    sub_mulVec, mulVec_sub]

theorem feed_gap (h : Stamp fast l r) :
    Fare (fun z => cov r
        (s.feed long (F long) (S long) (l.X z) (l.T z) -
          s.feed short (F short) (S short) (l.X z) (l.T z)))
      (roof ^ 4 * B / (pr 403 * r ^ 2)) := by
  have hd := h.early left_mem_uIcc
  have hx := h.ticket.space
  have a := hf.far.transit hs hS.far Planned.long_cross hx h.one hd
  have b := hf.near.transit hs hS.near Planned.short_cross hx h.one
    (hd.trans_eq (Planned.depth Planned.gate_mem))
  have lin (v w) : cov r v - cov r w = cov r (v - w) := (mulVec_sub ..).symm
  have d := a.sub b
  simp only [lin] at d
  simp only [l.temporal h.fixed]
  apply h.transit d
  · simpa only [l.temporal h.fixed] using hf.column_gap hs hS h
  · intro t ht
    have b := (fare_cov_transfer h.one (h.early ht) (hf.column_gap hs hS (h.freeze ht))).bound
      MovingDomain.zero_mem_slit
    simp only [Line.freeze_X, Line.freeze_T, l.centerX] at b
    exact b.trans (by trop [h.one, hS.nonneg, h.early ht])

variable [SectorTheory]

theorem pass :
    Matches fast (fun j => s.pass j (F j) (S j)) (roof ^ 50 * B) := by
  refine ⟨hf.far.pass hs hS.far, hf.near.pass hs hS.near, ?_⟩
  intro l r h
  have e := hf.far.echoTerm h.ticket hs (hf.feed_gap hs hS h)
  refine (((hS.gap h).add e).mono (by trop [hS.nonneg, h.one])).congr ?_
  intro z hz
  dsimp only
  rw [s.pass_eq _ (hf.far.det_arc h.ticket hz),
    s.pass_eq _ (hf.near.det_arc h.other hz), add_sub_add_comm,
    hf.echo_gap _ (h.ticket.in_space hz) (h.stays hz)]

end Twin

end Both

/-! ## Planar stress

Paper III §RO.s. In the plane transverse to the axis,
the shear passes stress almost unchanged. It adds a scalar
multiple of its own probe, with the scalar driven only by
the deviation from circular stress. We can correct for
the final value of this scalar by changing the allocation
at the shear's own key: then only an integral *from* that
endpoint remains. This reversal pays when estimating the
effect of passing a near-circular quadrature through the
previous strokes.
-/

section Planar
variable {F S : History} {x : AsymptoticVector3} {t : 𝓡}

namespace Shear
variable (s : Shear)

/-- The label leg `x + b y` (in the E flag), weighted
for contracting against a column or feed.

In this calculation we're on a strong key: the leg pairs
to zero with the phase, and that's true also of the axis. -/
def leg (x) :=
  (2 * s.a x) • ((E.frame x).x + grid.b s.key.j • (E.frame x).y)

/-- Scalar source (our version of B in §RO.s2). We only need its structure,
in particular that it's insensitive to circular stress;
no need for moving orthonormal coordinate formulas. -/
def source (F S x t) := s.column F S x t ⬝ᵥ s.leg x

/-- Scalar coefficient through the pass. -/
def portion (j F S x t) := s.feed j F S x t ⬝ᵥ s.leg x

/-- Weight to add at this same key, to reset the coefficient
at the finish. Doesn't depend on the running time! -/
def correction (j : Journey) (F S x) :=
  -s.portion j F S x j.finish

end Shear

variable [Farm]

section
omit p

/-- Stress with range in the plane off the axis. -/
def Plane (j : Journey) (S : History) : Prop :=
  ∀ x ∈ Journey.W, ∀ t ∈ j.U, (S x t)ᵀ *ᵥ j.axis x t = 0

theorem Plane.add {T} (h : Plane j S) (k : Plane j T) :
    Plane j (fun x t => S x t + T x t) :=
  fun _ hx _ ht => by rw [transpose_add, add_mulVec, h _ hx _ ht, k _ hx _ ht, add_zero]

theorem Plane.weighted (h : Plane j S) (c : AsymptoticVector3 → 𝓡) :
    Plane j (fun x t => c x • S x t) :=
  fun _ hx _ ht => by rw [transpose_smul, smul_mulVec, h _ hx _ ht, smul_zero]

end

variable [Plan] [Planned] [Separated p] [Kit]

theorem Key.Firm.tangent (hw : w.Firm) (hx : x ∈ Journey.W) :
    w.k x ⬝ᵥ ((E.frame x).x + grid.b w.j • (E.frame x).y) = 0 :=
  grid.tangent hw.ν_ne (frame_valid hx) _

/-- On axial-plane input the whole echo term is a multiple of the probe.
Indeed both velocities are tangent slips for this slope. -/
theorem Shear.echo_plane (hx : x ∈ Journey.W) (hw : s.key.Firm) (hd : (F x t).det = 1)
    {v : AsymptoticVector3} (hv : v ⬝ᵥ (E.frame x).d = 0) :
    s.echoTerm F x t v = (v ⬝ᵥ s.leg x) • unitProbe F s.key x t := by
  let R := leanBy (E.frame x) (grid.b s.key.j)
  have valid : R.Valid := leanBy_valid _ _ (frame_valid hx)
  have kx : R.kx = (E.frame x).kx := leanBy_kx ..
  let T := R.push (F x t)
  have slip {v} (hg : v ⬝ᵥ R.d = 0) :
      echo F s.key x t v = ((v ⬝ᵥ R.x) * T.shape.Q) • T.X := by
    have a : Stroke.Axis R (s.stroke F x).k v :=
      ⟨valid, hw.ne hx, hw.tangent hx, Key.off hw.straight hx, hg⟩
    exact (s.echo_eq hd v).trans (a.slip hd)
  have e : echo F s.key x t v = (v ⬝ᵥ R.x) • unitN F s.key x t := by
    rw [slip hv, unitN, ← kx, slip R.kx_d, valid.kx_x, one_mul, smul_smul]
  rw [echoTerm, e, stroke, light_N _ hd, unitProbe_eq hd,
    show s.leg x = (2 * s.a x) • R.x from rfl, dotProduct_smul]
  simp only [DifferentialLayer.odot, smul_vecMulVec, vecMulVec_smul, smul_eq_mul]
  module

namespace Track
variable (hf : Track j fast F)
include hf

theorem probe_plane (hc : w.c = 0) : Plane j (unitProbe F w) := by
  intro x hx t ht
  let s := Stroke.flash (F x) (w.k x) (E.frame x).kx
  change (vecMulVec (s.N t) (s.N t))ᵀ *ᵥ _ = 0
  have hr := Stroke.test_L (s := s) (hf.det _ hx _ ht) (Key.off hc hx) (E.frame x).kx
  rw [Stroke.G_dot, dotProduct_comm _ (E.frame x).kx, GramTriple.kx_d] at hr
  have h : j.axis x t ⬝ᵥ s.N t = 0 := hf.axis _ hx _ ht ▸ hr
  rw [transpose_vecMulVec, GramTriple.outer_mulVec, dotProduct_comm, h, zero_smul]

variable (hs : Strong s)
include hs

/-- Circular stress drops out pointwise: its column would simply
pair the key against its leg. -/
theorem source_error (S) (hx : x ∈ Journey.W) (ht : t ∈ j.U) (c : 𝓡) :
    s.source F S x t =
      s.source F (fun x t => S x t - c • j.circle x t) x t := by
  have hd := hf.det _ hx _ ht
  have e : j.axis x t ⬝ᵥ dual F s.key x t = 0 := by
    rw [dotProduct_comm, ← hf.axis _ hx _ ht, dual, GramTriple.duality hd,
      Key.off hs.key.straight hx]
  rw [Shear.source, Shear.source, Shear.column_eq, Shear.column_eq,
    sub_mulVec, smul_mulVec, mulVec_sub, sub_dotProduct, eq_sub_iff_add_eq, add_eq_left]
  rw [circle, smul_mulVec, Stroke.projector_fix e,
    dotProduct_comm, dotProduct_transpose_mulVec,
    smul_dotProduct, smul_dotProduct, dual, GramTriple.duality hd,
    Shear.leg, dotProduct_smul, hs.key.tangent hx]
  simp

variable (hS : Freight j fast S B)
include hS

theorem pass_portion (hp : Plane j S) (hx : x ∈ Journey.W) (ht : t ∈ j.U) :
    s.pass j F S x t = S x t + s.portion j F S x t • unitProbe F s.key x t := by
  have hd := hf.det _ hx _ ht
  have hv : s.feed j F S x t ⬝ᵥ (E.frame x).d = 0 := by
    rw [dotProduct_comm]
    refine (hf.stroke s hx).feed_plane hf.ok.start (hS.joint.along hx) (fun u hu => ?_) ht
    rw [Shear.stroke, light_F, hf.axis _ hx _ hu, hp _ hx _ hu]
  rw [s.pass_eq S hd, Shear.echo_plane hx hs.key hd hv]
  rfl

theorem pass_plane (hp : Plane j S) : Plane j (s.pass j F S) := by
  intro x hx t ht
  rw [hf.pass_portion hs hS hp hx ht, transpose_add, transpose_smul, add_mulVec, smul_mulVec,
      hp _ hx _ ht, hf.probe_plane hs.key.straight _ hx _ ht, smul_zero, add_zero]

end Track

/-! ## Setting the correction -/

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {D : Set X}

variable {y : X → AsymptoticVector3} {G T : X → History} {u : X → Shear}

theorem ShearNI.leg (hs : ShearNI D y u) (hy : Labels D y) :
    NearlyInternalOn (fun i => (u i).leg (y i)) D :=
  let b := (hs.key.index.div (.const _) (fun _ _ => grid_good.pos.ne')).div hs.key.ν
    (fun i hi => (hs.key.good i hi).ν_ne)
  ((NearlyInternalOn.const _).mul hs.amp).smul
    (hy.tri.fst.fst.add (b.smul hy.tri.fst.snd))

theorem FrameNI.correction (hf : FrameNI j D y G) (hs : ShearNI D y u)
    (hS : PathsNI j D y T) :
    NearlyInternalOn (fun i => (u i).correction j (G i) (T i) (y i)) D := by
  have f : PathsNI j D y (fun i => (u i).feed j (G i) (T i)) :=
    (hf.staff hs).feed hf.ok.start (f := fun i => T i (y i)) hS
  have feed := f.at_time hf.ok.finish
  exact (feed.dot (hs.leg hf.toLabels)).neg

end

namespace Track
variable (hf : Track j fast F) (hs : Strong s) (hS : Freight j fast S B)
include hf hs hS

theorem source_joint : j.Joint (s.source F S) :=
  (hf.column_joint hs hS).dot
    (hs.lit.family.leg hf.family.toLabels).liftLeft

/-- After correction, the portion is driven from the final endpoint. -/
theorem corrects (hx : x ∈ Journey.W) (ht : t ∈ j.U) :
    s.portion j F S x t + s.correction j F S x =
      intervalIntegral j.finish t (s.source F S x) := by
  have e {t} (ht : t ∈ j.U) :
      s.portion j F S x t = intervalIntegral j.start t (s.source F S x) := by
    rw [Shear.portion, dotProduct_comm]
    have hn := ((hf.column_joint hs hS).along hx).mono (hf.toTrip.before ht)
    exact (Stroke.dot_intervalIntegral _ hn).trans
      (intervalIntegral_congr fun _ _ => dotProduct_comm ..)
  have n := (hf.source_joint hs hS).along hx
  rw [Shear.correction, e ht, e hf.ok.finish,
    ← n.intervalIntegral_adjacent hf.ok.ord hf.ok.start hf.ok.finish ht]
  abel

end Track

variable [YardLaws]

theorem Strong.test (hs : Strong s) (k : Ticket j fast l r) {v : 𝓡 → AsymptoticVector3}
    (h : Fare (fun z => cov r (v z)) B) :
    Fare (fun z => v z ⬝ᵥ s.leg (l.X z)) (B * (roof ^ 2 * r ^ 2)) := by
  have e (x) : arg r (s.leg x) =
      (2 * s.a x) • (arg r Polar.Z + (s.key.slope / s.key.ν) • arg r (E.frame x).y) := by
    rw [arg, Shear.leg, mulVec_smul, mulVec_add, mulVec_smul]
    rfl
  have w : MovingDomain.LineExtensionBound (land (ball 405))
    (fun x => arg r (s.leg x)) (roof ^ 2 * r ^ 2) := by
    simp only [e]
    jets [y_arg k.one, hs.amp]
    trop [k.one, norm_arg_Z (zero_lt_one.trans_le k.one), hs.key.ν, hs.key.mild]
  simpa only [cov_arg] using h.dot (k.borrow w).fare

theorem Track.portion (hf : Track j fast F)
    (hs : Strong s) (hS : Freight j fast S B)
    (k : Ticket j fast l r) :
    Fare (fun z => s.portion j F S (l.X z) (l.T z)) (roof ^ 6 * B) :=
  (hs.test k (hf.feed hs hS k)).mono (by trop [k.one, hS.nonneg])

theorem Track.correction (hf : Track short fast F)
    (hs : Strong s) (hS : Freight short fast S B) :
    MovingDomain.LineExtensionBound ground (s.correction short F S) (roof ^ 6 * B) := by
  refine LineExtensionBound.mk' (by trop [hS.nonneg])
    (hf.family.correction (u := fun _ => s) (T := fun _ => S) hs.lit.family hS.joint) ?_
  intro x v hv
  have hd : v ∈ short.cap := by
    rcases hv.dir with h | rfl
    · exact Planned.ball_eq.symm.subset h
    · exact short_trip.zero
  let l : Line := ⟨x, short.finish, v, 0⟩
  have k : Ticket short fast l (short.depth short.finish) :=
    ⟨short_trip, ⟨hv.mem, hf.ok.finish, .inl ⟨rfl, hd⟩⟩, rfl⟩
  exact (hf.portion hs hS k).neg.congr fun _ _ => by
    dsimp only
    rw [l.spatial rfl]
    rfl

end Planar

variable [Farm] [Plan]

/-! ## Balance -/

/-- Matched stress. On the short journey it is planar and has
an absolute error estimate against `c` copies of the circle. -/
structure Balance (fast : Bool) (S : PairHistory) (c : 𝓡) (B e : ℝ) : Prop
    extends Matches fast S B where
  planar : Plane short (S short)
  err : 0 ≤ e
  accurate {l : Line} {r : ℝ} : Ticket short fast l r → l.v = 0 →
    Fare (fun z => S short (l.X z) (l.T z) - c • short.circle (l.X z) (l.T z)) e

variable {F S : PairHistory} {c : 𝓡} {e ε : ℝ}

namespace Balance

theorem mono (h : Balance fast S c B e) (h' : B ≤ C) (h'' : e ≤ ε) :
    Balance fast S c C ε :=
  ⟨h.toMatches.mono h', h.planar, h.err.trans h'', fun k hv => (h.accurate k hv).mono h''⟩

theorem add {T d} (h : Balance fast S c B e) (k : Balance fast T d C ε) :
    Balance fast (fun j x t => S j x t + T j x t) (c + d) (max B C) (max e ε) :=
  ⟨h.toMatches.add k.toMatches, h.planar.add k.planar, le_max_of_le_left h.err,
   fun v hv => ((h.accurate v hv).add (k.accurate v hv)).congr
     fun _ _ => by simp only [add_smul]; exact add_sub_add_comm ..⟩

end Balance

/-- Undo the shear, with its own-key correction.
On both journeys it is the *same* correction, chosen
on the short journey. -/
def Shear.reverse (s : Shear) (F S : PairHistory) : PairHistory :=
  fun j x t => s.pass j (F j) (S j) x t +
    s.correction short (F short) (S short) x • unitProbe (F j) s.key x t

variable [Planned] [Separated p] [Kit] [YardLaws]

namespace Twin
variable (hf : Twin fast F) (hs : Strong s)
variable (hS : Balance fast S c B e)
include hf hs hS

theorem source (k : Ticket short fast l r) (hv : l.v = 0) :
    Fare (fun z => s.source (F short) (S short) (l.X z) (l.T z)) (roof ^ 6 * e * r ^ 3) := by
  have a := hf.near.column_fee k hs.key
    (S := fun x t => S short x t - c • short.circle x t)
    (hS.accurate k hv)
  exact ((hs.test k a).mono (by trop [k.one, hS.err])).congr fun _ hz =>
    hf.near.source_error hs _ (k.in_space hz) (k.in_time hz) c

/-- The source bound scales with the absolute error price; the
positive power of depth is why we integrate from the finish. -/
theorem reversed_integral (k : Ticket short fast l r) (hv : l.v = 0) :
    Fare (fun z => intervalIntegral short.finish (l.T z) (s.source (F short) (S short) (l.X z)))
      (roof ^ 6 * e * r ^ 3) := by
  refine k.fare_intervalIntegral k.ok.finish (hf.near.source_joint hs hS.near)
    (hf.source hs hS k hv) ?_
  intro t ht
  have d : short.depth t ≤ r := (k.ok.late k.time ht).trans_eq k.depth
  have kt := k.freeze (k.ok.ord.uIcc_subset k.ok.finish k.time ht)
  have b := hf.source hs hS kt hv
  simp only [Line.freeze_X, Line.freeze_T] at b
  exact b.mono (by trop [d, kt.one, hS.err])

variable [SectorTheory]

theorem reverse :
    Balance fast (s.reverse F S) c (roof ^ 50 * B) (roof ^ 50 * e) := by
  have b₁ := hf.pass hs hS.toMatches
  have b₂ := (hf.probe hs.key.toGood).weighted (hf.near.correction hs hS.near)
  refine ⟨(b₁.add b₂).mono (by trop [hS.nonneg]),
    (hf.near.pass_plane hs hS.near hS.planar).add
      ((hf.near.probe_plane hs.key.straight).weighted _),
    by trop [hS.err], ?_⟩
  intro l r k hv
  have a := (hf.reversed_integral hs hS k hv).smul
    (hf.near.probe_price k hs.key.toGood)
  refine (((hS.accurate k hv).add a).mono
    (by trop [hS.err, k.one])).congr ?_
  intro z hz
  have hx := k.in_space hz
  have ht := k.in_time hz
  dsimp only [Shear.reverse]
  rw [hf.near.pass_portion hs hS.near hS.planar hx ht,
      add_assoc, ← add_smul, hf.near.corrects hs hS.near hx ht]
  abel

end Twin

end PressureFeedback.CoupledStages.Reserve

end

end OAI.MathematicalPhysics.NavierStokes
