module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.AngularRank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.AngularDonor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Sample
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Frost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PaletteAngle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock.Law
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeIncline
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# From angular donors to synthesis on the slot grid

Reflecting proof, angular synthesis at fixed increments (ADS `iprice`).

Use the shifts supplied at cell endpoints. First, their angular outputs
have good bandwidth, and in particular those due to satellite activations
can be compared sharply to the reference dose. Next we have to sample
those shifts with slots rotated to the appropriate longitudes. We use
*frozen* donors: close enough to the actual cells in slot interiors,
and giving simple output functions: rotated copies of fixed prototypes
at each latitude. In particular, the activation and bandwidth constraints
are paid exactly; packet equations and moment outputs are as predicted
up to positive gain.

* `Source` with its three leaves: main donor, level correction donor,
  torque donor. Ideal angular outputs and actual shifts.
* `Source.Good`: validity for angular synthesis.
* `Source.Planted`: actual outcomes in slots.
* `exists_source`.

Each channel spans its latitude and spin grid. Its main radiation leaf is
the core. Applying coefficients to the leaf requires a *level* payment to
keep the local equations, and the channel output has to include radiation
from this payment. Here this fee is given in terms of coefficients already
grouped by latitude and spin.

In addition, we have to pay a two-component torque across channels.
We use the torque leaf of channel zero to create a linear actuator.
It gives exact torque and, in the angular equation, is cheap enough to
apply (by linearity) separately in each channel. The radiation it costs
goes into the auxiliary output of that channel in the angular inverse.
This way we don't have to augment the actual moment equation in that
inverse by an extra torque row.

* `FeeOK`: needed properties of the level correction charge.
* `Order`, `net`: two sets of coefficients and their effect in a copy,
  at channel normalization.
* `place`: generate an order for radiation and torque target.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Angular

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Angle Motif

variable [Request] [Design] [Block] [Loom]

open scoped Matrix

theorem joint_ite {X S : Type} [Reps X S] {U : Set X} {p : X → Prop}
    [DecidablePred p] (h : Patch U p) {v w : X → Shift}
    (hv : Shift.Joint v {x ∈ U | p x}) (hw : Shift.Joint w {x ∈ U | ¬p x}) :
    Shift.Joint (fun x => if p x then v x else w x) U :=
  .glue₂ h.1 h.2 (fun _ _ => em _)
    (hv.congr fun _ hx => (ite_eq_left hx.2).symm)
    (hw.congr fun _ hx => (ite_eq_right hx.2).symm)

abbrev chans : Set K := (chanZ a₁).set

omit [Loom] in
theorem ch0 : 0 ∈ chans := zero_chanZ (by price [])

/-- Indicator of a channel without activation. -/
def old (m : K) : K := if satellite m then 0 else 1

structure Leaf where
  /-- Angular radiation prototype in body coordinates. -/
  body : K → K → KS2 → K
  /-- Torque before azimuth rotation. -/
  tau : K → K → Axis
  /-- Realizing cell shifts. -/
  v : Site → Shift

namespace Leaf
variable (f : Leaf)

def beam (m k a : K) : KS2 → K := push k a (f.body m k)

def turn (m k a : K) : Axis := yaw (spin a) *ᵥ f.tau m k

structure Good : Prop where
  lifts : LiftsOn (fun p => f.body p.1 p.2.1 p.2.2) (chans ×ˢ pitchZ.set ×ˢ Set.univ)
  lifts_tau : LiftsOn (fun p => f.tau p.1 p.2) (chans ×ˢ pitchZ.set)
  band {m k} : m ∈ chans → k ∈ pitchZ.set → Band (width m) (f.body m k)
  even {m k} : m ∈ chans → k ∈ pitchZ.set → ∀ n, f.body m k (-n) = f.body m k n
  price {m k} : m ∈ chans → k ∈ pitchZ.set → Price (-(c 58 : ℝ)) (f.body m k)
  price_tau {m k} : m ∈ chans → k ∈ pitchZ.set → Price (-(c 58 : ℝ)) (f.tau m k)
  sharp {m k} : m ∈ chans → k ∈ pitchZ.set → satellite m = false → Price 0 (f.tau m k)

end Leaf

/-- Main, level and torque leaves. -/
structure Source where
  D : Leaf
  A : Leaf
  B : Leaf

def normSq (z : Axis) : K := z 0 ^ 2 + z 1 ^ 2

structure Source.Good (s : Source) : Prop where
  D : s.D.Good
  A : s.A.Good
  B : s.B.Good
  ordinary {m} : m ∈ chans → satellite m = false →
    ∃ F, Ground (width m) F ∧ ∀ k ∈ pitchZ.set,
      Clean false (width m) (vert k) F (s.D.body m k)
  satellite_profile {m} : m ∈ chans → satellite m = true →
    ∃ F, Ground (width m) F ∧ ∀ k ∈ pitchZ.set,
      ∃ f g h, Clean true (width m) (vert k) F f ∧ Wide (mon 1) g ∧ Leak h ∧
        s.D.body m k = f + g + h
  level {m k} : m ∈ chans → k ∈ pitchZ.set → satellite m = false →
    Lint (width m) (s.A.body m k)
  kick {k} : k ∈ pitchZ.set → Lint (mon 1) (s.B.body 0 k)
  power {k} : k ∈ pitchZ.set → donor k = true → ExactPrice 0 (normSq (s.B.tau 0 k))

/-- Active part of a slot (run coordinates). -/
abbrev middle (u : K) : Prop := 3 * leg ≤ u ∧ u < 6 * leg

open Script (chan node run)

abbrev az (i : Site) : K := azIndex i

section
variable [Script]

/-- Active sites. -/
abbrev active (R : Room) (e : ℝ) : Set Site :=
  {i | Selected e R i ∧ middle (run i)}

variable [Loft] [Vapor] [Tide] [Through] [Keys]

structure Leaf.Planted (f : Leaf) (R : Room) (e : ℝ) (mass lam b : K → K) : Prop where
  joint : Shift.Joint f.v (active R e)
  fits {i} : i ∈ active R e → (f.v i).Fits (Loft.tray i) false (1+e)
  price {i} : i ∈ active R e → Price (-(c 57 : ℝ)) (f.v i)
  activation {i} : i ∈ active R e → (f.v i).lam = lam (chan i)
  drift {i} : i ∈ active R e →
    Price (0.01 * Jj)
      ((panel i).ship (f.v i) (b (chan i)) -
        (0, f.beam (chan i) (node i) (az i), mass (chan i), f.turn (chan i) (node i) (az i)))

structure Source.Planted (s : Source) (R : Room) (e : ℝ) : Prop where
  D : s.D.Planted R e old (1 - old) 0
  A : s.A.Planted R e 0 0 old
  B : s.B.Planted R e 0 0 0

end

end
end

noncomputable section

-- Private construction at fixed theory assumptions.

set_option linter.unusedSectionVars false

open scoped KArith
open ZoomCalc Angle Motif Mem WGeo Donors
open Script (chan node run)

variable [Request] [Design] [Block] [Loom]

/-! ## Endpoint consoles over the channel-pitch grid -/

def P (m k : K) : Port := port (satellite m) m k

theorem road1 : (1 : K) ∈ road := ⟨by norm_num, by norm_num⟩

abbrev grid := chans ×ˢ pitchZ.set

theorem liftP : LiftsOn (Function.uncurry P) grid := lifts_repair_port _

variable {m k : K}

theorem sat {m k} (hm : m ∈ chans) (hs : satellite m = true) :
    (P m k).ell = mon 1 ∧ (P m k).ts ≠ 0 ∧ (P m k).ts * (P m k).ell = width m := by
  rw [P, hs]
  exact ⟨rfl, (sat_ts_pos hm).ne', sat_width⟩

theorem ord (hs : satellite m = false) : (P m k).ell = width m ∧ (P m k).ts = 0 := by
  rw [P, hs]; exact ⟨rfl, rfl⟩

theorem low_ell {r} (hm : m ∈ chans) (hr : Low r (width m)) :
    Low r (P m k).ell := by
  cases hs : satellite m with
  | false => rwa [(ord hs).1]
  | true =>
    rw [(sat hm hs).1]
    exact (ExactPrice.mon 1).low.mono ((width_price hm).le hr)

variable [Vapor] [Lock.Ice] [Palette]

def M (m k) := Lock.Ice.mass (P m k) 1

def dye (m k) := Palette.go (P m k) 1 (M m k) 0

def pod (d : Donors) (m k : K) : Console :=
  ⟨(dye m k).stem, false, d.probe (P m k)⟩

variable [Book] [Through] [Tide] [Prime] [Script] [Keys]
variable [Lock.IceLaw] [PaletteOK]

theorem liftM : LiftsOn (Function.uncurry M) grid :=
  Lock.IceLaw.lifts.comp (liftP.pair (.const 1))
    fun _ h => ⟨port_repair h.1 h.2, road1⟩

theorem pondM {z} (hz : Price 1 (z - M m k))
    (hm : m ∈ chans) (hk : k ∈ pitchZ.set) :
    z ∈ pond := by
  have h₁ : |M m k - 1| ≤ Vapor.light / 10 :=
    Lock.IceLaw.bound (port_repair hm hk) road1
  have h₂ : Vapor.light < 1 := by
    simpa only [map_one] using K.real_strictMono (show p₀ < 1 by price [])
  have h₃ : |z - M m k| < 1/10 := by zprice +sign [hz]
  constructor <;> karith [h₂, abs_le.mp h₁, abs_lt.mp h₃]

theorem inM (hm : m ∈ chans) (hk : k ∈ pitchZ.set) : M m k ∈ pond :=
  pondM (by rw [sub_self]; exact .zero) hm hk

theorem jointDye : Dye.Joint (Function.uncurry dye) grid :=
  PaletteOK.joint (fun _ h => ⟨port_repair h.1 h.2, road1, inM h.1 h.2⟩)
    liftP (.const _) liftM (.const _)

variable {d : Donors}

theorem jointPod (hd : d.OK) : Console.Joint (Function.uncurry (pod d)) grid := by
  refine ⟨jointDye.stem, fun i => ?_⟩
  exact (hd.lifts i).comp ((liftP.comp (.fst .id) (fun _ h => h)).pair (.snd .id))
    fun _ h => ⟨port_repair h.1 h.2, trivial⟩

section
variable (hm : m ∈ chans) (hk : k ∈ pitchZ.set)
include hm hk

theorem runDye : (dye m k).Run Prime.stem.W (P m k) (M m k) 0 :=
  PaletteOK.run (port_repair hm hk) road1 (inM hm hk) _

theorem widthDye {r} (hr : Low r (width m)) : (dye m k).stem.can.Fits r := by
  refine (runDye hm hk).width.mpr ⟨low_ell hm hr, fun hn => ?_⟩
  cases hs : satellite m with
  | false => exact (hn (ord hs).2).elim
  | true => rwa [(sat hm hs).2.2]

theorem ok (hd : d.OK) {r} (hr : Low r (P m k).ell) (hr' : r ≤ auxTop) :
    (pod d m k).OK r :=
  ⟨(runDye hm hk).perfect hr hr', hd.broad (port_repair hm hk) r hr⟩

end

theorem top_low (hm : m ∈ chans) : Low auxTop (width m) :=
  (width_low hm).mono (by price [])

theorem okTop (hd : d.OK) (hm : m ∈ chans) (hk : k ∈ pitchZ.set) :
    (pod d m k).OK auxTop :=
  ok hm hk hd (low_ell hm (top_low hm)) le_rfl

/-! ## A family of donors -/

def vSite (u : K → K → Shift) (i : Site) : Shift :=
  (u (chan i) (node i)).act (KS3.az i.spin) (i.spin • (dye (chan i) (node i)).wind)

def leaf (d : Donors) (u : K → K → Shift) : Leaf where
  body m k := d.emission (P m k) (M m k) (u m k)
  tau m k := (pod d m k).face.axis (u m k)
  v := vSite u

structure Harvest (d : Donors) (u : K → K → Shift) (mass lam b : K → K) : Prop where
  joint : Shift.Joint (Function.uncurry u) grid
  earns {m k : K} : m ∈ chans → k ∈ pitchZ.set →
    d.Earns (P m k) (M m k) (mass m) (lam m) (b m) (u m k)
  level {m : K} : m ∈ chans → Price 0 (b m)

variable [CellarTheory] [HighCellarTheory] [FloodLaw] [FitTheory] [KmanTheory]

namespace Harvest
variable {u : K → K → Shift} {mass lam b : K → K}
  (h : Harvest d u mass lam b) (hd : d.OK)
include h hd

section
variable (hm : m ∈ chans) (hk : k ∈ pitchZ.set)
include hm hk

theorem fits {r} (hr : Low r (width m)) (hr' : r ≤ auxTop) :
    (u m k).Fits (dye m k).stem.can false r := by
  have e := h.earns hm hk
  exact (ok hm hk hd (low_ell hm hr) hr').narrow rfl e.fits e.solves
    (fun hn => ⟨(e.fits.mobile hn).1, widthDye hm hk hr⟩)

theorem reg {r} (hr : Low r (width m)) : EvenZ r ((leaf d u).body m k) := by
  have h' : EvenZ r ((pod d m k).face.ρ (u m k)) := by
    rcases le_total r auxTop with hr' | hr'
    · exact (ok hm hk hd (low_ell hm hr) hr').radiation (h.fits hd hm hk hr hr')
    · exact ((okTop hd hm hk).radiation (h.earns hm hk).fits).weaken hr'
  refine ⟨fun n => ?_, h'.reg.pre (tightZ_ks2_rotate.comp₂_univ (.const _) .id)
    (zero_le_one.trans ((width_price hm).le hr)) (Set.mapsTo_univ ..)⟩
  rw [leaf]
  simp only [emission, KS2.rotate_neg]
  exact h'.even _

theorem priceShip :
    Price (-(c 58 : ℝ)) ((pod d m k).face.ship (u m k) (b m)) :=
  ((okTop hd hm hk).price (h.earns hm hk).fits (h.earns hm hk).price
    ((h.level hm).mono (by price []))).mono (by price [])

end

theorem good : (leaf d u).Good where
  lifts := by
    have l := (jointPod hd).ρ (fun _ hx => okTop hd hx.1 hx.2) h.joint
      (fun _ hx => (h.earns hx.1 hx.2).fits) (fun _ hx => (h.earns hx.1 hx.2).price)
    let U := chans ×ˢ pitchZ.set ×ˢ Set.univ (α := KS2)
    have lm : LiftsOn (fun p => (p.1, p.2.1)) U := (.pair (.fst .id) (.fst (.snd .id)))
    have hh := l.comp (lm.pair (tightZ_ks2_rotate.lifts_univ.comp₂_univ
      (jointDye.stem.frm.comp lm fun _ hx => ⟨hx.1, hx.2.1⟩) (.snd (.snd .id))))
      fun _ hx => ⟨hx.1, hx.2.1⟩
    exact hh
  lifts_tau := by
    have hh := (jointPod hd).axis (fun _ hx => okTop hd hx.1 hx.2) h.joint
    exact hh
  band hm hk _ hr := (h.reg hd hm hk hr).reg
  even hm hk := (h.reg hd hm hk (top_low hm)).even
  price hm hk _ := (h.priceShip hd hm hk).2.1 _
  price_tau hm hk := (h.priceShip hd hm hk).2.2.2
  sharp hm hk hs := (h.earns hm hk).axis (ord hs).2

end Harvest

/-! ## The three leaves -/

def main (d : Donors) (m k) := d.main (P m k) (M m k)

def adjust (d : Donors) (m k) := if satellite m then 0 else d.scalar (P m k) (M m k)

def kick (d : Donors) (m k) :=
  if m = 0 ∧ donor k then d.kick (P m k) (M m k) else 0

def source (d : Donors) : Source :=
  ⟨leaf d (main d), leaf d (adjust d), leaf d (kick d)⟩

theorem main_harvest (hd : d.OK) :
    Harvest d (main d) old (1-old) 0 where
  joint := hd.main_joint.comp (liftP.pair liftM)
    fun _ h => ⟨port_repair h.1 h.2, inM h.1 h.2⟩
  earns {m k} hm hk := by
    have hp : P m k ∈ all := port_repair hm hk
    have hg := inM hm hk
    cases hs : satellite m with
    | false => simpa [main, old, hs] using hd.mass ⟨hp, (ord hs).2⟩ hg
    | true => simpa [main, old, hs] using hd.sat hp (sat hm hs).2.1 hg
  level _ := .zero

theorem zero_shift (hd : d.OK) (hm : m ∈ chans) (hk : k ∈ pitchZ.set) :
    d.Earns (P m k) (M m k) 0 0 0 0 ∧ d.emission (P m k) (M m k) 0 = 0 := by
  have h := (okTop hd hm hk).zero
  change (d.atTip (P m k) (M m k)).ship 0 0 = 0 at h
  rw [Panel.ship, Prod.mk_eq_zero, Prod.mk_eq_zero, Prod.mk_eq_zero] at h
  exact ⟨⟨.zero, .zero, h.1, h.2.2.1, rfl, fun _ => h.2.2.2.symm ▸ Price.zero⟩,
    funext fun _ => congrFun h.2.1 _⟩

theorem inOrd (hm : m ∈ chans) (hk : k ∈ pitchZ.set) (hs : satellite m = false) :
    P m k ∈ ordinary :=
  ⟨port_repair hm hk, (ord hs).2⟩

theorem adjust_harvest (hd : d.OK) : Harvest d (adjust d) 0 0 old where
  joint := by
    refine joint_ite ((patch_sat _).comp (.fst .id) (fun _ h => h.1)) .zero ?_
    exact hd.scalar_joint.comp ((liftP.pair liftM).mono fun _ h => h.1)
      fun _ h => ⟨inOrd h.1.1 h.1.2 (Bool.eq_false_iff.mpr h.2), inM h.1.1 h.1.2⟩
  earns {m k} hm hk := by
    rw [adjust, old]
    split
    · exact (zero_shift hd hm hk).1
    · exact (hd.level (inOrd hm hk (Bool.eq_false_iff.mpr ‹_›)) (inM hm hk)).1
  level _ := by
    unfold old
    split
    · exact .zero
    · exact .one

variable [GridLaw]

theorem inBelt (hk : k ∈ pitchZ.set) (hb : m = 0 ∧ donor k = true) :
    P m k ∈ belt := by
  obtain ⟨rfl, h⟩ := hb
  obtain ⟨hv, hp⟩ := GridLaw.donor_node hk h
  exact ⟨inOrd ch0 hk ordinary_zero, (ord ordinary_zero).1.trans width_zero, hp, hv⟩

theorem kick_harvest (hd : d.OK) : Harvest d (kick d) 0 0 0 where
  joint := by
    have h : Patch grid (fun p => p.1 = 0) :=
      Patch.eq (.fst .id) (.const _) (fun _ h => (mem_chanZ.mp h.1).1) (fun _ _ => .zero)
    refine joint_ite (h.and (GridLaw.donor_patch.comp (.snd .id) fun _ h => h.2)) ?_ .zero
    exact hd.kick_joint.comp ((liftP.pair liftM).mono fun _ h => h.1)
      fun _ h => ⟨inBelt h.1.2 h.2, inM h.1.1 h.1.2⟩
  earns hm hk := by
    rw [kick]
    split
    · exact (hd.torque (inBelt hk ‹_›) (inM hm hk)).1
    · exact (zero_shift hd hm hk).1
  level _ := .zero

/-! ### Satellite radiation -/

section
variable [DoseComparison]

theorem leak (hd : d.OK) (hm : m ∈ chans) (hk : k ∈ pitchZ.set)
    (hs : satellite m = true) :
    Leak ((source d).D.body m k - (dye m k).doseRead) := by
  obtain ⟨h₁, h₂, -⟩ := sat (k := k) hm hs
  have hv := hd.sat (port_repair hm hk) h₂ (inM hm hk)
  have hp := ok hm hk hd (show Low 1 _ from h₁ ▸ (ExactPrice.mon 1).low) (by price [])
  exact DoseComparison.leak hp.perfect (okTop hd hm hk).perfect (hv.fits.data 0)
    ((Shift.price_data hv.price .zero).mono (by price [])) hv.activation .zero
    (hp.fits_core hv.solves) _

theorem good [PaletteAngle] (hd : d.OK) : (source d).Good where
  D := (main_harvest hd).good hd
  A := (adjust_harvest hd).good hd
  B := (kick_harvest hd).good hd
  ordinary hm hs := by
    obtain ⟨F, hF, h⟩ := hd.clean (inOrd hm zero_pitchZ hs)
    rw [(ord hs).1] at hF h
    exact ⟨F, hF, fun _ hk => h _ (inOrd hm hk hs) (ord hs).1 _ (inM hm hk)⟩
  satellite_profile {m} hm hs := by
    have h0 : (P m 0).Admits := port_repair hm zero_pitchZ
    have hF := PaletteAngle.seed_good h0 (sat hm hs).2.1
    rw [(sat hm hs).2.2] at hF
    refine ⟨_, hF, fun k hk => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := sat (k := k) hm hs
    obtain ⟨f, g, hf, hg, he⟩ := PaletteAngle.dose
      (show (P m k).Admits from port_repair hm hk) h₂ (inM hm hk)
    rw [h₃] at hf
    rw [h₁] at hg
    refine ⟨f, g, _, hf, hg, leak hd hm hk hs, ?_⟩
    change (dye m k).doseRead = _ at he
    rw [← he, add_sub_cancel]
  level {m k} hm hk hs := by
    have h := (hd.level (inOrd hm hk hs) (inM hm hk)).2
    rw [(ord hs).1] at h
    change Lint _ (d.emission _ _ (adjust d m k))
    rw [adjust, hs]
    exact h
  kick {k} hk := by
    change Lint _ (d.emission (P 0 k) (M 0 k) (kick d 0 k))
    rw [kick]
    split
    · have hb := inBelt hk (m := 0) ‹_›
      rw [← hb.2.1]
      exact (hd.torque hb (inM ch0 hk)).2.1
    · rw [(zero_shift hd ch0 hk).2]
      exact .zero _
  power {k} hk hb := by
    change ExactPrice _ (normSq ((pod d 0 k).face.axis (kick d 0 k)))
    rw [kick, ite_eq_left (And.intro rfl hb)]
    exact (hd.torque (inBelt hk ⟨rfl, hb⟩) (inM ch0 hk)).2.2

end

/-! ## Turning and planting -/

def globe (d : Donors) (m k θ σ : K) : Console :=
  ⟨(Palette.go (P m k) 1 σ θ).stem, false,
    fun j => Tide.rot (KS3.az θ) (d.probe (P m k) j)⟩

/-- Move from frozen to actual mass by a very short arc. -/
theorem trace (hd : d.OK) (hm : m ∈ chans) (hk : k ∈ pitchZ.set)
    (θ : K) {σ} (hs : Price (0.03 * Jj) (σ - M m k))
    {r} (hr : Low r (width m)) (hr' : r ≤ auxTop) :
    ∃ g t, Console.Trace g r ∧
      t ∈ delta ∧ Price (0.02 * Jj) t ∧
      g 0 = (pod d m k).act (KS3.az θ) (θ • (dye m k).wind) ∧
      g t = globe d m k θ σ := by
  have hp : (P m k).Admits := port_repair hm hk
  let f (t : K) := M m k + t * mon (c 34)
  let u := (σ - M m k) / mon (c 34)
  have hu : Price (0.02 * Jj) u := by unfold u; zprice [hs]
  have f0 : f 0 = M m k := by simp [f]
  have fu : f u = σ := by
    unfold f u
    rw [div_mul_cancel₀ _ (mon_pos _).ne', add_sub_cancel]
  have pd (t) (ht : t ∈ delta) : Price (c 34) (f t - M m k) := by
    unfold f
    rw [add_sub_cancel_left]
    zprice [(mem_delta.mp ht).price]
  have pf (t) (ht : t ∈ delta) : f t ∈ pond :=
    pondM ((pd t ht).mono (by price [])) hm hk
  have pc (t) (ht : t ∈ delta) : Price (c 34) ((1 : K)-1, f t-f 0, θ-θ) := by
    rw [sub_self, sub_self, f0]
    exact ⟨.zero, pd t ht, .zero⟩
  refine ⟨fun t => globe d m k θ (f t), u, ?_, hu.high (by price []), hu, ?_,
    congrArg (globe d m k θ) fu⟩
  · refine ⟨fun t ht => ?_, fun _ => rfl, fun _ => rfl, ?_, fun t ht => ?_⟩
    · exact ⟨(PaletteOK.run hp road1 (pf t ht) θ).perfect (low_ell hm hr) hr',
        fun j => (hd.broad hp r (low_ell hm hr) j).rot _⟩
    · exact (PaletteOK.arc hp (fun t ht => ⟨road1, pf t ht⟩) (.const _) (.line ..) (.const θ)
        (fun t ht => (pc t ht).mono (by price []))).2.2.1
    · exact (PaletteOK.lip hp road1 road1 (pf t ht) (pf _ zero_mem_delta)
        (pc t ht)).2.2.1.mono (by price [])
  · beta_reduce
    rw [globe, f0]
    have he := PaletteOK.turn hp road1 (inM hm hk) 0 θ
    rw [zero_add] at he
    rw [he]
    rfl

theorem yaw_az (i : Site) : yaw (spin (az i)) = yaw i.spin := by
  obtain ⟨z, hz, h⟩ := GridLaw.spin_az i.int
  simp only [yaw, az, h, mul_comm (2*K.pi) z,
    K.sin_add_int_mul_two_pi _ hz, K.cos_add_int_mul_two_pi _ hz]
  rfl

variable [FrostLaw]

/-- Rotation to actual site azimuth gives the grid radiation sample. -/
theorem beam_eq (d : Donors) (u : K → K → Shift)
    (hm : m ∈ chans) (hk : k ∈ pitchZ.set) (i : Site) (x) :
    (leaf d u).beam m k (az i) x =
      (pod d m k).face.ρ (u m k) (KS2.rotate (KS3.az i.spin)⁻¹ x) := by
  have e : (dye m k).stem.can.frm = pitchFrame k := by
    simpa only [← KS3.exp_az, zero_div, zero_smul, KS3.exp_zero, one_mul]
      using! FrostLaw.frame (k := k) 0 (port_repair hm hk) rfl (inM hm hk)
  change push k _ (fun n => (pod d m k).face.ρ (u m k) (KS2.rotate (dye m k).stem.can.frm n)) x = _
  rw [e]
  exact FrostLaw.push_az k _ x i.int

variable [ArcTheory]

/-- Rotation followed by a move from frozen to actual mass.
The rotation is by site angle: any extra whole turns have no effect
on the radiation and torque identities. -/
theorem Harvest.atSite {u : K → K → Shift} {mass lam b}
    (h : Harvest d u mass lam b) (hd : d.OK)
    (hm : m ∈ chans) (hk : k ∈ pitchZ.set) (i : Site)
    {σ} (hs : Price (0.03 * Jj) (σ - M m k))
    {r} (hr : Low r (width m)) (hr' : r ≤ auxTop) :
    let f := leaf d u
    let v := (u m k).act (KS3.az i.spin) (i.spin • (dye m k).wind)
    let w := globe d m k i.spin σ
    v.Fits w.s.can false r ∧
      Price (0.01 * Jj)
        (w.face.ship v (b m) - (0, f.beam m k (az i), mass m, f.turn m k (az i))) := by
  intro f v w
  let q := KS3.az i.spin
  let φ := i.spin • (dye m k).wind
  have E := h.earns hm hk
  have F := h.fits hd hm hk hr hr'
  have hp := ok hm hk hd (low_ell hm hr) hr'
  obtain ⟨g, t, hg, ht, pt, g0, gt⟩ := trace hd hm hk i.spin hs hr hr'
  change g t = w at gt
  have F0 : v.Fits (g 0).s.can false r := by
    rw [g0]
    exact F.act hp.buffer q φ
  have eq0 : (g 0).face.ship v (b m) = (0, f.beam m k (az i), mass m, f.turn m k (az i)) := by
    rw [g0]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · have e : (pod d m k).face.cell (u m k) (b m) = 0 := E.solves
      exact (hp.cell_act F q φ (b m)).trans (by rw [e, Sheaf.act_zero])
    · funext n
      have e := hp.ρ_act F q φ (KS2.rotate q⁻¹ n)
      rw [KS2.rotate_inverse] at e
      exact e.trans (beam_eq d u hm hk i n).symm
    · exact (hp.σ_act F q φ).trans E.weight
    · exact (hp.axis_az _ i.spin φ).trans (by
        change _ = f.turn m k (az i)
        rw [Leaf.turn, yaw_az]
        rfl)
  rw [← gt, ← eq0]
  exact ⟨hg.fit F0 _ ht, (hg.drift F0 (Shift.price_act E.price q φ)
    ((h.level hm).mono (by price [])) ht pt).mono (by price [])⟩

variable [Loft] [Lock.Foundry] [ScriptOK] [Lock.FoundryLaw] [LoftLinks]
variable {R : Room} {e : ℝ}

theorem identify (hd : d.OK) {i} (hi : i ∈ active R e) :
    console i = globe d (chan i) (node i) i.spin (Lock.Foundry.mass i) ∧
      Price (0.03 * Jj) (Lock.Foundry.mass i - M (chan i) (node i)) := by
  have hs := hi.1
  obtain ⟨lo, hi⟩ := hi.2
  have ht := GridLaw.plateau hs
    (by karith [lo, leg_pos]) (by karith [hi, leg_pos])
  have hp := hs.port_eq
  have hk := hd.probe_at hs.ne_zero ht
  rw [hp] at hk
  constructor
  · rw [console, LoftLinks.ordinary hs.ne_zero, Loft.dye, hp, ht, decide_eq_false hs.ne_zero]
    exact congrArg (Console.mk _ false) (funext fun j => funext (hk j))
  · have he : mon (-0.7 * Jj) ≤ Script.inset i := by
      have h₁ : mon (-0.7 * Jj) ≤ leg := by zprice +sign [leg_exact, leg_pos]
      have h₂ : 1 ≤ leg := by zprice +sign [leg_exact, leg_pos]
      rw [hs.inset_eq]
      exact le_min (by karith [lo, h₁, h₂]) (by karith [hi, h₁, h₂])
    have h := Lock.FoundryLaw.freeze i hs.ne_zero he
    rw [hp, ht] at h
    exact h

theorem Harvest.planted {u : K → K → Shift} {mass lam b}
    (h : Harvest d u mass lam b) (hd : d.OK) (he : e ≤ a₁) :
    (leaf d u).Planted R e mass lam b := by
  let p (i) := (chan i, node i)
  have hm : Set.MapsTo p (active R e) grid :=
    fun _ hi => ⟨chanZ_mono he hi.1.channel, hi.1.node_mem⟩
  have E {i} (hi : i ∈ active R e) := h.earns (hm hi).1 (hm hi).2
  have D {i} (hi : i ∈ active R e) := h.atSite hd (hm hi).1 (hm hi).2 i
    (identify hd hi).2 (width_low hi.1.channel) (by price [he])
  constructor
  · have lp : LiftsOn p (active R e) :=
      (ScriptOK.lifts_chan.pair ScriptOK.lifts_node).restrict _
    have ls : LiftsOn Site.spin (active R e) := (LiftsOn.const _).mul (Site.lifts_val.restrict _)
    exact (h.joint.comp lp hm).act (ls.post KS3.lifts_az)
      (ls.smul (jointDye.wind.comp lp hm))
  · intro i hi
    change Shift.Fits (console i).s.can _ _ _
    rw [(identify hd hi).1]
    exact (D hi).1
  · exact fun hi => Shift.price_act (E hi).price _ _
  · exact fun hi => (E hi).activation
  · intro i hi
    rw [← console_face, (identify hd hi).1]
    exact (D hi).2

set_option linter.unusedSectionVars true in
/-- Supply of local variations for angular synthesis. -/
public theorem exists_source [PaletteAngle] [DoseComparison] [DonorLaw]
    (R : Room) (he : e ≤ a₁) :
    ∃ s, Source.Good s ∧ s.Planted R e := by
  obtain ⟨d, hd⟩ := DonorLaw.donors
  exact ⟨source d, good hd, (main_harvest hd).planted hd he,
    (adjust_harvest hd).planted hd he, (kick_harvest hd).planted hd he⟩

end

@[expose] public section
noncomputable section

open ZoomCalc Angle Motif

variable [Request] [Design] [Block] [Loom]

/-! ## Coordinates and targets -/

/-- Pitch-spin coefficients. -/
abbrev Coeff := K → K → K

/-- Coefficients in each copy and channel. -/
abbrev Chart := K → K → Coeff

/-- Copy- and channel-dependent coefficients for level correction. -/
abbrev Fee := K → K → Coeff → Coeff

structure FeeOK (fee : Fee) : Prop where
  linear {r m y z} (t : K) :
    r ∈ copyZ.set → m ∈ chans → NodeLifts y → NodeLifts z →
    fee r m (t • y + z) = t • fee r m y + fee r m z
  zero {r m y} : r ∈ copyZ.set → m ∈ chans → NodeLifts y → satellite m = true →
    fee r m y = 0
  price {r m y p} : r ∈ copyZ.set → m ∈ chans → NodeLifts y → NodePrice p y →
    NodePrice p (fee r m y)
  joint {X S : Type} [Reps X S] {U : Set X} {r m y p} :
    LiftsOn r U → LiftsOn m U →
    (∀ t ∈ U, r t ∈ copyZ.set ∧ m t ∈ chans) →
    NodeJoint y U → (∀ t ∈ U, NodePrice p (y t)) →
    NodeJoint (fun t => fee (r t) (m t) (y t)) U

def unitScale : K := mon (c 59)

abbrev table (e : ℝ) := copyZ.set ×ˢ (chanZ e).set

structure ChartOK (e : ℝ) (y : Chart) : Prop where
  joint : NodeJoint (Function.uncurry y) (table e)
  price {r m} : r ∈ copyZ.set → m ∈ (chanZ e).set → NodePrice (-(c 61 : ℝ)) (y r m)

/-- A scalar output depending on channel, pitch and spin. -/
abbrev Item := K → Coeff

def readout (y x : Coeff) : K :=
  nodeAvg (fun k a => y k a * x k a)

def net (e : ℝ) (fee : Fee) (y w : Chart) (r : K) (D A B : Item) : K :=
  ∫ᶻ m,
    readout (y r m) (D m) + readout (fee r m (y r m)) (A m) + readout (w r m) (B m)
    ∂chanZ e

def massItem : Item := fun m _ _ => old m
def Leaf.ax (f : Leaf) (j : Fin 2) : Item := fun m k a => f.turn m k a j
def Leaf.ray (f : Leaf) (n : KS2) : Item := fun m k a => f.beam m k a n

structure Order (s : Source) (e : ℝ) (fee : Fee) (Y : K → KS2 → K) (a : Axis)
    (y w : Chart) : Prop where
  main : ChartOK e y
  torque : ChartOK e w
  satellite_nonneg {r m k j} : r ∈ copyZ.set → m ∈ (chanZ e).set →
    satellite m = true → k ∈ pitchZ.set → j ∈ spinZ.set → 0 ≤ y r m k j
  mass {r} : r ∈ copyZ.set → net e fee y w r massItem 0 0 = 0
  axis {r} : r ∈ copyZ.set → ∀ j, net e fee y w r (s.D.ax j) (s.A.ax j) (s.B.ax j) =
    unitScale * a j
  radiation {r} : r ∈ copyZ.set → ∃ t, ∀ n, Price (c 61.5)
    (net e fee y w r (s.D.ray n) (s.A.ray n) (s.B.ray n) - unitScale * Y r n - t)

/-! ## Liftable scalar outputs -/

omit [Loom] in
theorem lifts_old : LiftsOn old chans :=
  (patch_sat _).ite (.const _) (.const _)

omit [Loom] in
theorem joint_mass : NodeJoint massItem chans :=
  lifts_old.left

omit [Loom] in
theorem lifts_yaw : Lifts yaw := by
  refine LiftsOn.pi fun i => LiftsOn.pi fun j => ?_
  fin_cases i <;> fin_cases j
  · exact .cos .id
  · exact .neg (.sin .id)
  · exact .sin .id
  · exact .cos .id

namespace Leaf.Good

variable {f : Leaf} (hf : f.Good)
include hf

theorem joint_turn : LiftsOn (fun p => f.turn p.1 p.2.1 p.2.2) (chans ×ˢ nodes) :=
  ((LiftsOn.id.snd.snd.post lifts_spin).post lifts_yaw).mulVec
    (hf.lifts_tau.comp₂ LiftsOn.id.fst LiftsOn.id.snd.fst fun _ h => ⟨h.1, h.2.1⟩)

theorem joint_ax (j) : NodeJoint (f.ax j) chans := hf.joint_turn.apply j

theorem joint_ray [KGeom] (n) : NodeJoint (f.ray n) chans := by
  have lk : LiftsOn (fun p => p.2.1) (chans ×ˢ nodes) := LiftsOn.id.snd.fst
  exact hf.lifts.comp₃ LiftsOn.id.fst lk
    (liftsOn_point lk LiftsOn.id.snd.snd (.const n) fun _ h => h.2.1)
    fun _ h => ⟨h.1, h.2.1, trivial⟩

end Leaf.Good

end
end

noncomputable section

open ZoomCalc Angle Motif

variable [Request] [Design] [Block] [Loom]
variable {X S : Type} [Reps X S] {U : Set X} {p q : ℝ} {m k : K}

-- Private development at common theory assumptions.

set_option linter.unusedSectionVars false

theorem price_yaw (θ) : Price 0 (yaw θ) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact .cos _
  · exact .neg (.sin _)
  · exact .sin _
  · exact .cos _

theorem Leaf.price_turn {f : Leaf} (h : Price p (f.tau m k)) (a) : Price p (f.turn m k a) := by
  simpa only [turn, zero_add] using (price_yaw (spin a)).mulVec h

theorem Leaf.Good.lifts_body {f : Leaf} (hf : f.Good) (hm : m ∈ chans) :
    LiftsOn (fun p => f.body m p.1 p.2) (pitchZ.set ×ˢ Set.univ) :=
  hf.lifts.comp₃ (.const _) LiftsOn.id.fst LiftsOn.id.snd (fun _ h => ⟨hm, h⟩)

/-! ## Axis actuator -/

def share : K := ∫ᶻ k, (if donor k then 1 else 0) ∂pitchZ

variable [GridLaw]

theorem share_low : Low 0 share := by
  have : 0.01 ≤ share := GridLaw.donor_mass
  zprice +sign [this]

namespace Source

variable (s : Source)

def factor (k : K) : K :=
  if donor k then (2 / normSq (s.B.tau 0 k)) / share else 0

def force : Axis →ₗ[K] Coeff where
  toFun z k a := s.factor k * (z ⬝ᵥ s.B.turn 0 k a)
  map_add' z w := funext fun _ => funext fun _ => by
    rw [add_dotProduct, mul_add]; rfl
  map_smul' t z := funext fun _ => funext fun _ => by
    rw [smul_dotProduct, mul_smul_comm]; rfl

theorem force_eq (z k a) : s.force z k a = s.factor k * (z ⬝ᵥ s.B.turn 0 k a) := rfl

/-- Radiation from paying torque. -/
def leak : Axis →ₗ[K] (KS2 → K) :=
  (spray (s.B.body 0)).comp s.force

namespace Good

variable {s} (hs : s.Good)
include hs

theorem lift_factor : LiftsOn s.factor pitchZ.set := by
  refine GridLaw.donor_patch.ite ?_ (.const 0)
  let V := {k ∈ pitchZ.set | donor k = true}
  have h : LiftsOn (s.B.tau 0) V :=
    hs.B.lifts_tau.comp₂ (.const 0) .id (fun _ hx => ⟨ch0, hx.1⟩)
  exact ((LiftsOn.const (2 : K)).div (((h.apply 0).pow 2).add ((h.apply 1).pow 2))
    (fun _ hx => (hs.power hx.1 hx.2).ne_zero)).div (.const _) fun _ _ => share_low.ne_zero

theorem price_factor (hk : k ∈ pitchZ.set) : Price 0 (s.factor k) := by
  unfold factor
  split
  · zprice [share_low, hs.power hk ‹_›]
  · exact .zero

theorem joint_force {z : X → Axis} (hz : LiftsOn z U) :
    NodeJoint (fun x => s.force (z x)) U := by
  have h : LiftsOn (fun p => s.B.turn 0 p.2.1 p.2.2) (U ×ˢ nodes) :=
    hs.B.joint_turn.comp₃ (.const 0) LiftsOn.id.snd.fst LiftsOn.id.snd.snd
      fun _ hx => ⟨ch0, hx.2⟩
  exact (hs.lift_factor.comp LiftsOn.id.snd.fst (fun _ hx => hx.2.1)).mul
    (LiftsOn.sum fun i _ => (hz.left.apply i).mul (h.apply i))

theorem lift_force (z : Axis) : NodeLifts (s.force z) :=
  (hs.joint_force (.const z)).slice (Set.mem_univ (0 : K))

theorem price_force {z : Axis} (hz : Price p z) : NodePrice p (s.force z) := by
  intro k hk a _
  have pt := Leaf.price_turn (hs.B.sharp ch0 hk ordinary_zero) a
  have h := (hs.price_factor hk).mul
    (Price.sum (s := Finset.univ) (fun i _ => (hz i).mul (pt i)))
  simpa only [force_eq, add_zero, zero_add] using! h

omit hs in
theorem harmonic (x y u v : K) :
    (∫ᶻ a, (x*K.cos (spin a) + y*K.sin (spin a)) * (u*K.cos (spin a) + v*K.sin (spin a))
      ∂spinZ) = (x*u + y*v)/2 := by
  calc
    _ = ∫ᶻ a, (x*u) * K.cos (spin a)^2 + (y*v) * K.sin (spin a)^2 +
        (x*v + y*u) * (K.sin (spin a)*K.cos (spin a)) ∂spinZ :=
      integralZ_congr fun a _ => by ring
    _ = _ := by
      rw [integralZ_add, integralZ_add, integralZ_const_mul, integralZ_const_mul,
        integralZ_const_mul, GridLaw.spin_cos_sq, GridLaw.spin_sin_sq, GridLaw.spin_sin_cos]
      ring

open scoped Matrix

omit hs in
theorem spin_hit (z t : Axis) (j : Fin 2) :
    (∫ᶻ a, (z ⬝ᵥ (yaw (spin a) *ᵥ t)) * (yaw (spin a) *ᵥ t) j ∂spinZ) =
      normSq t / 2 * z j := by
  let x := z 0 * t 0 + z 1 * t 1
  let y := z 1 * t 0 - z 0 * t 1
  let v : Axis := ![-t 1, t 0]
  have e (a) (i : Fin 2) : (yaw a *ᵥ t) i = t i * K.cos a + v i * K.sin a := by
    fin_cases i <;> simp [yaw, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have g (a) : z ⬝ᵥ (yaw a *ᵥ t) = x * K.cos a + y * K.sin a := by
    simp [dotProduct, Fin.sum_univ_two, e, v, x, y]
    ring
  simp only [g, e]
  rw [harmonic]
  fin_cases j <;> simp [x, y, v, normSq] <;> ring

theorem hit (z : Axis) (j) : readout (s.force z) (s.B.ax j 0) = z j := by
  calc
    _ = ∫ᶻ k, (z j / share) * (if donor k then 1 else 0) ∂pitchZ := by
      refine integralZ_congr fun k hk => ?_
      simp only [force_eq, mul_assoc, Leaf.ax, Leaf.turn]
      rw [integralZ_const_mul, spin_hit, factor]
      split
      · have hn := (hs.power hk ‹_›).ne_zero
        field_simp
      · rw [zero_mul, mul_zero]
    _ = _ := by
      rw [integralZ_const_mul]
      exact div_mul_cancel₀ _ share_low.ne_zero

variable [KGeom] [GenericTheory] [IntegrationTheory]

theorem regular_leak (z : Axis) : EvenZ 1 (s.leak z) :=
  ⟨spray_even (fun _ hk => hs.B.even ch0 hk) _, regularZ_spray (hs.B.lifts_body ch0)
    (hs.lift_force _) zero_le_one fun _ hk =>
      hs.B.band ch0 hk 1 (by rw [width_zero]; exact (ExactPrice.mon _).low)⟩

theorem price_leak {z : Axis} (hz : Price p z) : Price (p + -(c 58 : ℝ)) (s.leak z) :=
  price_spray (hs.B.lifts_body ch0) (hs.lift_force _) (hs.price_force hz)
    (fun _ hk => hs.B.price ch0 hk)

theorem tiny {z : Axis} (hz : Price 0 z) : Tiny (mon 1) (s.leak z) :=
  tiny_spray (hs.B.lifts_body ch0) (hs.lift_force _) (hs.price_force hz)
    ((Price.mon 1).mono zero_le_one)
    (fun _ hk => width_zero ▸ hs.B.band ch0 hk) (fun _ hk => hs.kick hk)

theorem joint_leak {z : X → Axis} (hz : LiftsOn z U) :
    LiftsOn (fun p => s.leak (z p.1) p.2) (U ×ˢ Set.univ) :=
  have h := spray_joint (f₀ := fun _ => s.B.body 0)
    ((hs.B.lifts_body ch0).comp LiftsOn.id.snd fun _ h => h.2) (hs.joint_force hz)
  h

end Good
end Source

variable [GenericTheory] [IntegrationTheory]

theorem readout_combine (y z x : Coeff) (t : K) :
    readout (t • y + z) x = t * readout y x + readout z x := by
  simp only [readout, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    nodeAvg_add, nodeAvg_const_mul]

theorem price_readout {y x} (hy : NodeLifts y) (hx : NodeLifts x)
    (py : NodePrice p y) (px : NodePrice q x) :
    Price (p+q) (readout y x) :=
  NodePrice.avg (fun _ hk _ ha => (py _ hk _ ha).mul (px _ hk _ ha)) (hy.mul hx)

theorem as_price {y : Coeff} (h : ∀ k ∈ pitchZ.set, ∀ a ∈ spinZ.set, |y k a| ≤ 1) :
    NodePrice 0 y := by
  intro k hk a ha
  zprice +sign [h k hk a ha]

variable {r : K} {f : Fee}

theorem FeeOK.lifts (hf : FeeOK f) (hr : r ∈ copyZ.set) (hm : m ∈ chans)
    {y} (hy : NodeLifts y) :
    NodeLifts (f r m y) := by
  obtain ⟨_, py⟩ := hy.exists_price
  exact (hf.joint (.const r) (.const m) (fun _ _ => ⟨hr, hm⟩)
    hy.joint (fun _ _ => py)).slice (Set.mem_univ (0 : K))

/-! ## Channels -/

namespace Source

variable (s : Source)

/-- Axis output before applying the actuator. -/
def gain (f : Fee) (r m : K) (y : Coeff) : Axis :=
  fun j => readout y (s.D.ax j m) + readout (f r m y) (s.A.ax j m)

def channel (f : Fee) (r m : K) : Channel where
  core := s.D.body m
  rate _ _ := 1
  aux y := spray (s.A.body m) (f r m y) + s.leak (-s.gain f r m y)

namespace Good

variable {s} (hs : s.Good) (hf : FeeOK f)
include hs hf

section
variable (hr : r ∈ copyZ.set) (hm : m ∈ chans) {y : Coeff}
include hr hm

/-- Axis estimate, also in sharp form on ordinary channels. -/
theorem price_gain_of (hy : NodeLifts y) (py : NodePrice p y)
    (pd : ∀ k ∈ pitchZ.set, Price q (s.D.tau m k))
    (pa : ∀ k ∈ pitchZ.set, Price q (s.A.tau m k)) :
    Price (p+q) (s.gain f r m y) :=
  fun j =>
    (price_readout hy ((hs.D.joint_ax j).slice hm) py
      (fun _ hk _ _ => Leaf.price_turn (pd _ hk) _ j)).add
    (price_readout (hf.lifts hr hm hy) ((hs.A.joint_ax j).slice hm) (hf.price hr hm hy py)
      (fun _ hk _ _ => Leaf.price_turn (pa _ hk) _ j))

theorem price_gain (hy : NodeLifts y) (py : NodePrice p y) :
    Price (p + -(c 58 : ℝ)) (s.gain f r m y) :=
  hs.price_gain_of hf hr hm hy py (fun _ hk => hs.D.price_tau hm hk)
    (fun _ hk => hs.A.price_tau hm hk)

theorem valid [KGeom] : Channel.Valid (s.channel f r m) (satellite m) (width m) where
  band _ hk := hs.D.band hm hk
  even _ hk := hs.D.even hm hk
  ord := hs.ordinary hm
  sat_profile := hs.satellite_profile hm
  pos _ _ _ _ _ := zero_lt_one
  aux_linear t y z hy hz := by
    have h := hf.linear t hr hm hy hz
    have g : s.gain f r m (t • y + z) = t • s.gain f r m y + s.gain f r m z := by
      funext j
      simp only [gain, h, readout_combine, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
      rw [add_add_add_comm]
    simp only [channel, h, g, neg_add, ← smul_neg, map_add, map_smul, smul_add]
    rw [add_add_add_comm]
  aux_even y _ n := congrArg₂ (· + ·)
    (spray_even (fun _ hk => hs.A.even hm hk) (f r m y) n) ((hs.regular_leak _).even n)
  aux_ord ho y hy hb := by
    have py := as_price hb
    have pg := hs.price_gain_of hf hr hm hy py (fun _ hk => hs.D.sharp hm hk ho)
      (fun _ hk => hs.A.sharp hm hk ho)
    rw [zero_add] at pg
    exact ⟨_, _, tiny_spray (hs.A.lifts_body hm) (hf.lifts hr hm hy) (hf.price hr hm hy py)
      ((width_price hm).mono zero_le_one) (fun _ hk => hs.A.band hm hk)
      (fun _ hk => hs.level hm hk ho), hs.tiny pg.neg, rfl⟩
  aux_sat ht y hy hb := by
    simp only [channel, hf.zero hr hm hy ht, map_zero, zero_add]
    have pg := hs.price_gain hf hr hm hy (as_price hb)
    exact ⟨(hs.regular_leak _).reg, (hs.price_leak pg.neg).mono (by price [])⟩

end

section
variable {r m : X → K} {y : X → Coeff}
variable (lr : LiftsOn r U) (lm : LiftsOn m U)
    (h : ∀ t ∈ U, r t ∈ copyZ.set ∧ m t ∈ chans)
    (ly : NodeJoint y U) (py : ∀ t ∈ U, NodePrice p (y t))
include lr lm h ly py

theorem lift_gain : LiftsOn (fun t => s.gain f (r t) (m t) (y t)) U := by
  have hm : Set.MapsTo m U chans := fun _ hu => (h _ hu).2
  exact LiftsOn.pi fun j =>
    (ly.mul ((hs.D.joint_ax j).comp lm hm)).avg.add
      ((hf.joint lr lm h ly py).mul ((hs.A.joint_ax j).comp lm hm)).avg

theorem lift_aux [KGeom] :
    LiftsOn (fun z => (s.channel f (r z.1) (m z.1)).aux (y z.1) z.2) (U ×ˢ Set.univ) :=
  have hl := spray_joint (f₀ := fun t => s.A.body (m t))
    (hs.A.lifts.comp₃ lm.left LiftsOn.id.snd.fst LiftsOn.id.snd.snd
      fun _ hz => ⟨(h _ hz.1).2, hz.2⟩)
    (hf.joint lr lm h ly py)
  have ht := hl.add (hs.joint_leak (hs.lift_gain hf lr lm h ly py).neg)
  ht

end

theorem channels_joint [KGeom] {e} (he : e ≤ a₁) :
    Channel.Joint (Function.uncurry (s.channel f)) (table e) where
  core := by
    change LiftsOn (fun p : (K × K) × K × KS2 => s.D.body p.1.2 p.2.1 p.2.2) _
    exact hs.D.lifts.comp₃ LiftsOn.id.fst.snd LiftsOn.id.snd.fst LiftsOn.id.snd.snd
      fun _ h => ⟨chanZ_mono he h.1.2, h.2⟩
  rate := .const _
  aux _ _ _ hx hm hy py :=
    have h := hs.lift_aux hf hx.fst hx.snd
      (fun _ hu => ⟨(hm hu).1, chanZ_mono he (hm hu).2⟩) hy py
    h

end Good
end Source

/-! ## Balancing the torque budget -/

variable {e : ℝ}
namespace Source
variable (s : Source) (f : Fee)

/-- Treasury before balancing. -/
def tally (e : ℝ) (y : Chart) (r : K) : Axis :=
  ∫ᶻ m, s.gain f r m (y r m) ∂chanZ e

/-- Pay a torque target. -/
def offset (d : K → Axis) : Chart :=
  fun r m => if m = 0 then s.force (d r) else 0

theorem read_offset (d : K → Axis) (B : Item) (r) (he : 0 ≤ e) :
    (∫ᶻ m, readout (s.offset d r m) (B m) ∂chanZ e) =
      readout (s.force (d r)) (B 0) := by
  rw [gridBoxZ_eq_single (zero_chanZ he)]
  · rw [offset, ite_eq_left rfl]
  · intro m _ hm
    simp [offset, hm, readout]

theorem mass_step (r) (y w : Chart)
    (h : ∀ m ∈ (chanZ e).set, satellite m = false →
      (s.channel f r m).tally (y r m) = 0) :
    net e f y w r massItem 0 0 = 0 := by
  simp only [net, massItem, readout, Pi.zero_apply, mul_zero, nodeAvg_zero, add_zero]
  refine (integralZ_congr (g := fun _ => 0) (fun m hm => ?_)).trans (by simp)
  cases ho : satellite m with
  | true => simp [old, ho]
  | false => simpa [old, ho, Channel.tally, channel] using h m hm ho

theorem ray_step (r) (y : Chart) (d : K → Axis) (he : 0 ≤ e) (n : KS2) :
    net e f y (s.offset d) r (s.D.ray n) (s.A.ray n) (s.B.ray n) =
      emit e (s.channel f r) (y r) n + s.leak (s.tally f e y r + d r) n := by
  have g : s.leak (s.tally f e y r) n =
      ∫ᶻ m, s.leak (s.gain f r m (y r m)) n ∂chanZ e :=
    map_integralZ _ _ ((LinearMap.proj n).comp s.leak)
  rw [net, integralZ_add, s.read_offset _ _ _ he,
    map_add, Pi.add_apply, ← add_assoc, g, emit, ← integralZ_add]
  refine congrArg₂ (· + ·) (integralZ_congr fun m _ => ?_) rfl
  rw [Channel.send_eq]
  simp only [channel, map_neg, Pi.add_apply, Pi.neg_apply, add_assoc, neg_add_cancel, add_zero]
  rfl

namespace Good
variable {s} (hs : s.Good)
include hs

theorem torque_step (r) (y : Chart) (d : K → Axis) (he : 0 ≤ e) (j) :
    net e f y (s.offset d) r (s.D.ax j) (s.A.ax j) (s.B.ax j) =
      (s.tally f e y r + d r) j := by
  rw [net, integralZ_add, s.read_offset _ _ _ he, hs.hit, Pi.add_apply, tally, integralZ_apply]
  rfl

theorem offset_ok {d : K → Axis} (ld : LiftsOn d copyZ.set)
    (pd : ∀ r ∈ copyZ.set, Price (-(c 61 : ℝ)) (d r)) :
    ChartOK e (s.offset d) where
  joint := by
    have p : Patch (table e ×ˢ nodes) (fun p => p.1.2 = 0) :=
      Patch.eq LiftsOn.id.fst.snd (.const _)
        (fun _ h => (mem_chanZ.mp h.1.2).1) (fun _ _ => .zero)
    refine p.glue ?_ ?_
    · exact ((hs.joint_force ld).eval LiftsOn.id.fst.fst LiftsOn.id.snd.fst LiftsOn.id.snd.snd
        (fun _ h => ⟨h.1.1.1, h.1.2⟩)).congr fun _ h => by
          rw [Function.uncurry, offset, ite_eq_left h.2]
    · exact (LiftsOn.const (0 : K)).congr fun _ h => by
        rw [Function.uncurry, offset, ite_eq_right h.2]
        rfl
  price hr _ := by
    rw [offset]
    split
    · exact hs.price_force (pd _ hr)
    · exact fun _ _ _ _ => Price.zero

end Good
end Source

/-! ## Synthesis -/

variable [KGeom] [Synthesis]

set_option linter.unusedSectionVars true in
/-- Produce jointly liftable arrays of coefficients producing desired
outputs in each copy, in the ideal model at channel normalization. -/
public theorem place {s : Source} (hs : s.Good) (hf : FeeOK f)
    {w : ℝ} (hl : baseTier ≤ w) (hw : w < 1+e) (he : e ≤ a₁)
    {Y : K → KS2 → K} (ly : LiftsOn (fun p => Y p.1 p.2) (copyZ.set ×ˢ Set.univ))
    (ey : ∀ r ∈ copyZ.set, EvenZ w (Y r))
    (py : ∀ r ∈ copyZ.set, Price (-10) (Y r))
    {a : Axis} (pa : Price 0 a) :
    ∃ y z, Order s e f Y a y z := by
  have hw₁ := le_trans (by price [] : 1 ≤ baseTier) hl
  have he₀ : 0 ≤ e := by price [hw, hw₁]
  let b := unitScale • a
  let G (r) := unitScale • Y r - s.leak b
  have hu : Price (c 59) unitScale := Price.mon _
  have pb : Price (c 59 + (0 : ℝ)) b := hu.smul pa
  have eg (r) (hr : r ∈ copyZ.set) : EvenZ w (G r) :=
    ((ey _ hr).smul _).sub ((hs.regular_leak b).weaken hw₁)
  have pg (r) (hr : r ∈ copyZ.set) : Price 0 (G r) :=
    ((hu.smul (py _ hr)).mono (by price [])).sub ((hs.price_leak pb).mono (by price []))
  have lg : LiftsOn (Function.uncurry G) (copyZ.set ×ˢ Set.univ) :=
    have h := ((LiftsOn.const unitScale).mul ly).sub (hs.joint_leak (.const b))
    h
  obtain ⟨y, ly₀, hy⟩ := Synthesis.repair copyZ.set w e (s.channel f) G hl hw he
    (hs.channels_joint hf he) (fun _ hr _ hm => hs.valid hf hr (chanZ_mono he hm))
    lg (fun _ hr => (eg _ hr).reg) (fun _ hr => (eg _ hr).even) pg
  have ly' : NodeJoint (Function.uncurry y) (table e) :=
    ly₀.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd))
      fun _ h => ⟨h.1.1, h.1.2, h.2⟩
  have py' : ∀ t ∈ table e, NodePrice (-(c 60 : ℝ)) (Function.uncurry y t) :=
    fun _ h _ hk _ ha => (hy _ h.1).size _ _ _ h.2 hk ha
  have lk := hs.lift_gain hf LiftsOn.id.fst LiftsOn.id.snd
    (fun _ h => ⟨h.1, chanZ_mono he h.2⟩) ly' py'
  let d r := b - s.tally f e y r
  have ld : LiftsOn d copyZ.set :=
    have lt : LiftsOn (s.tally f e y) copyZ.set := LiftsOn.integralZ_finite lk
    (LiftsOn.const b).sub lt
  have pd (r) (hr : r ∈ copyZ.set) : Price (-(c 61 : ℝ)) (d r) := by
    have l := lk.comp ((LiftsOn.const r).pair .id) (fun _ (hm : _ ∈ (chanZ e).set) => ⟨hr, hm⟩)
    have h : Price (0 + (-(c 60 : ℝ) + -(c 58 : ℝ))) (s.tally f e y r) :=
      price_integralZ_finite (chanZ_mass_exact he₀).price l
        (fun m hm =>
          have h : (r, m) ∈ table e := ⟨hr, hm⟩
          hs.price_gain hf hr (chanZ_mono he hm) (ly'.slice h) (py' _ h))
    exact (pb.mono (by price [])).sub (h.mono (by price []))
  have balance (r) : s.tally f e y r + d r = b := add_sub_cancel ..
  refine ⟨y, s.offset d, ⟨ly', ?_⟩, hs.offset_ok ld pd, ?_, ?_, ?_, ?_⟩
  · exact fun {r m} hr hm _ hk _ ha =>
      (py' (r, m) ⟨hr, hm⟩ _ hk _ ha).mono (by price [])
  · exact fun hr hm ht hk ha => (hy _ hr).sat_nonneg _ _ _ hm hk ha ht
  · exact fun hr => s.mass_step _ _ _ _ (hy _ hr).lock
  · intro r _ j
    rw [hs.torque_step _ _ _ _ he₀, balance]; rfl
  · intro r hr
    obtain ⟨t, h⟩ := (hy r hr).error
    refine ⟨t, fun n => ?_⟩
    rw [s.ray_step _ _ _ _ he₀, balance, ← sub_sub_eq_add_sub]
    exact h n

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Angular
