module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.MetreDefinitions

/-!
# Monochromatic probes

Having defined the fields that should be extracted, we now state the
expansions which should produce them from the derivatives of the action.

* Current waves, conjugate-pair effect at zero.
* Guest waves, conjugate-pair effect at a nonzero base.
* Cubic term at zero for each current slot.

Normalization: in the first two cases we use the wave as for pending
debt, including the amplitude and mask Fourier coefficient. In the
third case we normalize before taking variations (so the coefficient
readily applies also to an unplayed wave).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Respond Profile Bell Metre
open scoped FastInstances FastAdd

variable [Zoom]

section
variable {F : Type}

/-- At physical angle `θ`. -/
abbrev view (R : Report F) (θ : Ang) : Reply F :=
  (R.1 θ,R.2.1 θ,R.2.2 θ)

/-- Pull out the two error fields. -/
abbrev Reply.errors (u : Reply F) : Smog F := (u.E,u.O)

variable [AddCommGroup F] [Module K F] [Prices F] [Batched F]

/-- Soft part. -/
def mean (R : Report F) : Reply F :=
  batch unitZ (view R)

theorem smog_eq [Arcs F] [Cart F] (R : Report F) :
    smog R = (mean R).errors := by
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · exact (batch_integral unitZ (fun θ => R.E θ x)).symm
  · exact (batch_integral unitZ (fun θ => R.O θ x)).symm

end

abbrev pitch (m : WSlot K) (i : Fin 3) (j : K) : Label K := (m,i.val,j)

/-! ## Conjugate pairs -/

abbrev labelSet (d : Day) := (d.now.labels d.booth.beats).set

structure Solo (d : Day) (r : Label K → Doublet) : Prop where
  book : ∀ l ∈ labelSet d,
    Doublet.Book d (nominal d) yardCurtain .solo l.slot.chord
      (0.98 * d.k) (d.currentPhase l) (d.booth.wavelet d.now 1 d.k l) (r l)
  calm : ∀ l ∈ labelSet d, Calm d yardCurtain (Tint.wash (r l).soft)
  lift : Doublet.Lift d (labelSet d) r
  link : ∀ m ∈ d.nowGrid.set, ∀ i,
    mean (debt d.topAct 0 (d.chordCmd m i)) =
      ∫ᴮ j, (r (pitch m i j)).soft ∂d.now.harmonics

def active (d : Day) (W : Cmd K) : Base :=
  ⟨(d.topAct W).y 0, (d.topAct W).g 0, (d.topAct W).a 0, clean (d.seed.loft + W.q)⟩

structure Guest (d : Day) (W : Cmd K) (r : Label K → Doublet) : Prop where
  book : ∀ l ∈ d.guestGrid.set,
    Doublet.Book d (active d W) yardCurtain .guest l.slot.chord
      (0.98 * (HG * d.height)) (d.guestPhase l)
      (d.booth.wavelet d.soon HG d.height l) (r l)
  leg : ∀ l ∈ d.guestGrid.set, ∀ s x p,
    (∀ θ, Price p ((d.guestHead W l).E θ x)) → Price p (((r l).leg s).E x)
  lift : Doublet.Lift d d.guestGrid.set r
  link : ∀ l ∈ d.guestGrid.set, (r l).soft = view (d.guestDebt W l) 0

/-! ## Triads -/

abbrev Clocks := K × K × K

abbrev clocks (J : Clocks) : Fin 3 → K := ![J.1, J.2.1, J.2.2]

def clockBox (d : Day) : MeasureZ Clocks :=
  gridBoxZ (-d.now.band, -d.now.band, -d.now.band)
    (d.now.band,d.now.band,d.now.band)

def resonant (d : Day) : Set Clocks :=
  {J | (∀ i, clocks J i ∈ d.now.harmonics.set) ∧ ∑ i, clocks J i = 0}

/-- Weight to get from normalized to physical input at a harmonic
(before mask centering). -/
def weight (d : Day) (m : WSlot K) (i : Fin 3) (j : K) : KC :=
  (mon (stake d.k m.index) : KC) * (d.now.amp m.z i : KC) * maskHat 1 j

/-- Replace copy number only. -/
abbrev copy (m : WSlot K) (c : K) : WSlot K :=
  (m.1,m.bandlet,m.mirror,m.dil,c)

/-- Cubic expansion. In `link` the coefficient from centering the mask
disappears thanks to resonance. -/
structure Trio (d : Day) (r : WSlot K → Clocks → Triad) : Prop where
  book : ∀ m ∈ d.nowGrid.set, ∀ J ∈ resonant d,
    Triad.Book d yardCurtain m.chord (-2 * d.tickCost)
      (fun i => d.currentPhase (pitch m i (clocks J i)))
      (fun i => d.chordRaw (pitch m i (clocks J i)) 0) (r m J)
  foam : ∀ m ∈ d.nowGrid.set, ∀ J ∈ resonant d, ∀ x ∈ d.booth.Ice d.ret, x ∈ Foam 1 →
    (r m J).soft.E x = 0
  lift : Triad.Lift d (d.nowGrid.set ×ˢ resonant d) (Function.uncurry r)
  same : ∀ m ∈ d.nowGrid.set, ∀ J ∈ resonant d, ∀ c, copy m c ∈ d.nowGrid.set →
    (r (copy m c) J).soft = (r m J).soft
  link : ∀ m ∈ d.nowGrid.set,
    mean (var3 d.topAct 0 (d.chordCmd m 0) (d.chordCmd m 1) (d.chordCmd m 2)) =
      ∫ᴮ J, if ∑ i, clocks J i = 0 then
        (∏ i, weight d m i (clocks J i)) • (r m J).soft else 0 ∂clockBox d

/-! ## Contract -/

class Theory : Prop where
  solo : ∀ [Zoom] {d : Day},
    d.Sound → 10^200 ≤ d.k → ∃ r, Solo d r
  guest : ∀ [Zoom] {d : Day} {W : Cmd K},
    d.Sound → 10^200 ≤ d.k → Ordered d (.top false) 0 W → W.Tiled d →
    ∃ r, Guest d W r
  trio : ∀ [Zoom] {d : Day},
    d.Sound → 10^200 ≤ d.k → ∃ r, Trio d r

/-! ## Reading off errors -/

variable {d : Day}

theorem Solo.smog_link {r} (h : Solo d r) (m : WSlot K) (hm : m ∈ d.nowGrid.set) (i) :
    smog (debt d.topAct 0 (d.chordCmd m i)) =
      ∫ᴮ j, (r (pitch m i j)).soft.errors ∂d.now.harmonics := by
  rw [smog_eq, h.link m hm i]; rfl

theorem Trio.smog_link {r} (h : Trio d r) (m : WSlot K) (hm : m ∈ d.nowGrid.set) :
    d.cubeChord 0 m =
      ∫ᴮ J, if ∑ i, clocks J i = 0 then
        (∏ i, weight d m i (clocks J i)) • (r m J).soft.errors else 0 ∂clockBox d := by
  rw [Day.cubeChord, smog_eq, h.link m hm]
  change ∫ᴮ J, Reply.errors (if ∑ i, clocks J i = 0 then
    (∏ i, weight d m i (clocks J i)) • (r m J).soft else 0) ∂clockBox d = _
  exact batch_congr fun J _ => by split <;> rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe
