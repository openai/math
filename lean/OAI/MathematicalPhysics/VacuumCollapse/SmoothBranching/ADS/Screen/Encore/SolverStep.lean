module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Encore.SolverRoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.BridgeTheory

/-!
# Increment for the nonlinear solve

ADS qscreen. Builds the step of the matching iteration, given the
appropriate matched linear operations (represented by a `Stitch`
and its `Grade`).

We first do wall-end analysis (`Trial`), then construct an increment
(`patch` and `finish`) using the match and verify accuracy (`Pass.step`).
At the end we have a specification (`Strides`) used in both the nonlinear
and linear iterations.

# Trial and exact correction of the wall and screen conditions

For both startup and increments. We produce a raw outfit, correct
for induced-metric matching at the screen, and snap at the wall. This
is exact; we need good price estimates for the change, so especially
good price of the initial matching defect. At the wall, we arrange
that the increment itself satisfies the desired conditions at the linear
level (at the regular solution), so nonlinear correction is cheap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Encore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext Wave Wave.Lab Echo Kin Hear Band
open scoped Matrix
variable [Request] [Design] [Block] [Loom]

/- Internal file of the solver; use uniform contract contexts. -/

set_option linter.unusedSectionVars false

open Kiosk

variable {X Rx : Type} [Reps X Rx]

-- For arithmetic on scores (nested products)

set_option synthInstance.maxSize 256

section Trial

variable [PhasePaletteTheory] [ToneTheory] [HearTheory]
  [BandTheory] [HearReelTheory] [Kin.BridgeTheory]

variable [WinderTheory] [BraceTheory] [LinearTheory]

def packet (g : LabTen) (f : Dials) (α : K → KV 2) : Act := ⟨(g, f), α⟩

def song (g : X → LabTen) (f : X → Dials) (α : X → K → KV 2) : Songbook X :=
  fun x => packet (g x) (f x) (α x)

namespace Booth

def wing (B : Booth) (a : Act) : LabTen :=
  Hear.outer B.b.Q (brace B.N.q (here B.b.Q a.sound)).1

def finish (B : Booth) (a : Act) : Act :=
  packet (snap B.s B.σ (a.sound.1 + B.wing a)) a.sound.2 a.alpha

end Booth

namespace Room

variable (R : Room X)

def wing (a : Songbook X) : X → LabTen := fun x => (R.booth x).wing (a x)

def finish (a : Songbook X) : Songbook X := fun x => (R.booth x).finish (a x)

theorem finish_knob (a) : knob (R.finish a) = knob a := rfl

def cabinWing (a : Songbook X) (x : X) : Inn := (brace R.q (R.localPair a x)).1

/-- Metric cost on one or both bands. -/
def Out (v : ℝ) (g : X → LabTen) : Prop :=
  ∀ x ∈ R.F.dom, ∀ θ, ∀ y ∈ outerBand R.D, Price v (g x θ y)

def All (v : ℝ) (g : X → LabTen) : Prop :=
  ∀ x ∈ R.F.dom, ∀ θ, ∀ y ∈ fieldSet ftn, Price v (g x θ y)

/-- Zero toward the wall. -/
def Off (g : X → LabTen) : Prop :=
  ∀ x ∈ R.F.dom, ∀ θ, ∀ y ∈ fieldSet ftn, 1 ≤ rhoDisk y → g x θ y = 0

abbrev bottom := 2 * life - margin R.D

variable {R} {v w j : ℝ} {g f h : X → LabTen} {x : X} {a : Songbook X}

namespace Out

theorem zero : R.Out v 0 := fun _ _ _ _ _ => .zero

theorem mono (hg : R.Out v g) (hw : w ≤ v) : R.Out w g :=
  fun x hx θ y hy => (hg x hx θ y hy).mono hw

theorem add (hg : R.Out v g) (hf : R.Out v f) : R.Out v (g + f) :=
  fun x hx θ y hy => (hg x hx θ y hy).add (hf x hx θ y hy)

theorem trans (hgf : R.Out v (g - f)) (hfh : R.Out v (f - h)) :
    R.Out v (g - h) := by simpa only [sub_add_sub_cancel] using hgf.add hfh

theorem half (hg : R.Out v g) : R.Margin ftn 15 (1 / 2) v g :=
  fun _ hx θ y hy hX => hg _ hx θ y (R.half R.valid.heat hx hy.2.2 hX)

end Out

namespace All

theorem zero : R.All v 0 := fun _ _ _ _ _ => .zero

theorem mono (hg : R.All v g) (hw : w ≤ v) : R.All w g :=
  fun x hx θ y hy => (hg x hx θ y hy).mono hw

theorem add (hg : R.All v g) (hf : R.All v f) : R.All v (g + f) :=
  fun x hx θ y hy => (hg x hx θ y hy).add (hf x hx θ y hy)

theorem trans (hgf : R.All v (g - f)) (hfh : R.All v (f - h)) :
    R.All v (g - h) := by simpa only [sub_add_sub_cancel] using hgf.add hfh

theorem out (hg : R.All v g) : R.Out v g :=
  fun _ hx θ y hy => hg _ hx θ y ((R.seat hx).out hy)

theorem inner (hg : R.All v g) (hx : x ∈ R.F.dom) :
    IP R.D v (fromLab (R.range x) (g x)) :=
  fun _ hy => ((R.seat hx).lab_price hy).mpr (hg _ hx _ _ ((R.seat hx).into hy))

theorem inner_sub (hg : R.All v (g - f)) (hx : x ∈ R.F.dom) :
    IP R.D v (fromLab (R.range x) (g x) - fromLab (R.range x) (f x)) := by
  rw [← fromLab_sub]; exact hg.inner hx

end All

theorem all (hg : R.Full j v g) (hj : Heat j) : R.All v g :=
  fun _ hx => (hg.eval (R.scope hj) full _ hx).price

theorem Off.add (hf : R.Off f) (hg : R.Off g) : R.Off (f + g) :=
  fun x hx θ y hy hρ => (add_eq_zero_iff_eq_neg).mpr
    (by rw [hf x hx θ y hy hρ, hg x hx θ y hy hρ, neg_zero])

/-! ## Stability -/

theorem Outfit.change (ha : R.Outfit j a) (hg : R.Line ftn j 0 0 (g - R.bg))
    (he : R.All R.bottom (g - bookG a)) :
    R.Outfit j (Encore.song g (knob a) (tilt a)) :=
  { ha with
    line := hg
    bands := fun x hx =>
      { ha.bands x hx with
        inner := fun y hy =>
          (he.inner_sub hx y hy).sub_trans ((ha.bands x hx).inner y hy)
        outer := fun θ y hy =>
          ((he.out x hx θ y hy).mono (by price [])).sub_trans ((ha.bands x hx).outer θ y hy)
      }
  }

/-! ## Transport of the wing -/

section
variable (a) (hx : x ∈ R.F.dom)
include hx

theorem wing_local (y) (hy : y ∈ cabin) :
    fromLab (R.range x) (R.wing a x) y = R.cabinWing a x y := by
  let s := R.seat hx
  have hz := s.z_exact (s.cabin_test hy)
  have hb : srad (toLab ftn (R.range x).Q y) ≤ 2 * ftn := by
    rw [s.ship.lab_srad]
    nlinarith only [hy.2, pm]
  let C := cabinMat (R.range x).Q
  rw [fromLab_apply]
  change _ • wrap _ (Hear.outer (R.range x).Q (R.cabinWing a x) 0 _) = _
  rw [Hear.outer, ite_eq_left hb, s.ship.cabin_lab]
  change _ • wrap C (_ • wrap C⁻¹ _) = _
  rw [map_smul, inv_smul_smul₀ (pow_ne_zero _ hz.ne_zero), wrap_wrap, s.inv_mul, wrap_id]

theorem cabin_here {y} (hy : y ∈ fieldSet ftn) (hb : srad y ≤ 2 * ftn) :
    toCabin ftn (R.range x).Q y ∈ cabin := by
  refine ⟨(R.seat hx).back_screen hy.2.1, ?_⟩
  rw [(R.seat hx).srad_cabin, rho_eq, div_le_iff₀ pm]
  linarith only [hb]

theorem wing_far (θ) {y} (hy : y ∈ outerBand R.D) : R.wing a x θ y = 0 := by
  have hr := (R.seat hx).far hy
  rw [rho_eq] at hr
  exact ite_eq_right (by linarith only [hr])

end

theorem wing_off : R.Off (R.wing a) :=
  fun _ hx θ _ hy hρ => wing_far a hx θ ((R.seat hx).outer_wall hy.2.2 hρ)

theorem wing_lyric (ha : R.Outfit j a)
    (hc : ∀ x ∈ R.F.dom, CostF v (R.cabinWing a x)) :
    R.Lyric ftn j 0 v (R.wing a) where
  field := by
    rw [pitch_zero]
    apply ha.scope.of_inner (ha.wind.bulk.reprice (fun x y hy => hc x hy.2 y hy.1))
    intro x _ y hy hr
    exact neg_eq_zero.mpr (BraceTheory.wing_short _ y hy
      ((by norm_num : (7 : K) / 2 ≤ 3.9).trans hr))
  symm x hx θ y hy := by
    change (Hear.outer _ _ θ y).IsSymm
    rw [Hear.outer]
    split
    next hb =>
      have hs := (R.braceOps.base (ha.reliable hx)).wide.sym _ (cabin_here hx hy hb)
      exact (wrap_symm _ hs).smul _
    exact Matrix.isSymm_zero

  invt x hx := by
    rw [invt_iff]
    intro θ y hy
    change Hear.outer (R.range x).Q (brace R.q (R.localPair a x)).1 θ _ =
      mirror (Hear.outer (R.range x).Q (brace R.q (R.localPair a x)).1 θ _)
    rw [Hear.outer, Hear.outer, srad_parity]
    split
    next hb =>
      have he := ((R.braceOps.base (ha.reliable hx)).even (ha.sheet.local_even ha.heat hx)).1
      let C := cabinMat (R.range x).Q
      rw [z_parity, (R.seat hx).cabin_parity, even_iff.mp (he _ (cabin_here hx hy hb))]
      change _ • wrap C⁻¹ (mirror _) = mirror (_ • wrap C⁻¹ _)
      rw [(R.seat hx).cabin_inv_fixed.wrap_mirror, map_smul]
    rw [map_zero]

/-! ## Snap away from the wing -/

theorem inner_snap (hx : x ∈ R.F.dom) {y} (hy : y ∈ innerBand R.D) :
    fromLab (R.range x) (R.snap g x) y = fromLab (R.range x) (g x) y := by
  have hz : (R.F.strip x).fringe (toLab ftn (R.range x).Q y) = 0 := by
    by_contra h
    zprice [(R.seat hx).z_exact hy, (R.valid.family.plan x hx).strip.fringe_depth h]
  rw [fromLab_apply, fromLab_apply]
  have e : R.snap g x 0 (toLab ftn (R.range x).Q y) = _ :=
    snap_out hz (R.σ x) (g x) 0
  rw [e]

variable [WidthTheory]

theorem finish_fits (hx : x ∈ R.F.dom) :
    Fits R.q (R.localPair (R.finish a) x) := by
  intro T n
  have hy := face_mem T n
  rw [gap]
  change cut n (fromLab (R.range x) (R.snap (bookG a + R.wing a) x) (face T n)) - _ = _
  rw [inner_snap hx ((R.seat hx).cabin_test hy), Pi.add_apply, fromLab_add, Pi.add_apply,
      wing_local a hx _ hy]
  exact R.braceOps.fits (R.localPair a x) T n

/-! ## The trial -/

structure Trial (R : Room X) (j v w : ℝ) (g : X → LabTen) (a : Songbook X)
    (h : X → LabTen) : Prop extends R.Outfit j a where
  gain : 0 ≤ w
  enough : w ≤ v
  tall : toll R.k ≤ v
  high : R.bottom ≤ v + w - R.bend
  base : R.Song ftn j (toll R.k) g
  hot : R.Song ftn 15 (toll R.k) g
  tuned : R.OnTune g
  near : R.Out w (g - R.G)
  hold : R.Hold ftn j 0 0 R.G h
  patch : R.Off (bookG a - g - h)
  cost : R.Out v h
  predicts : R.Out (v + w) (bookG a - g - h)
  fits : ∀ x ∈ R.F.dom, CostF (v + w) (R.cabinWing a x)

namespace Trial

def hem (R : Room X) (a : Songbook X) : Songbook X :=
  Encore.song (bookG a + R.wing a) (knob a) (tilt a)

def change (R : Room X) (g : X → LabTen) (a : Songbook X) :=
  bookG (hem R a) - g

variable (t : R.Trial j v w g a h)
include t

theorem wing_line : R.Line ftn j 0 (v + w) (R.wing a) :=
  (t.tones.child (wing_lyric t.toOutfit t.fits) wing_off R.G).1.toLine

theorem hem_cost : R.All (v + w) (bookG (hem R a) - bookG a) := by
  change R.All _ (bookG a + R.wing a - bookG a)
  rw [add_sub_cancel_left]
  exact all t.wing_line.field_zero t.heat

theorem hemmed : R.Outfit j (hem R a) := by
  refine t.toOutfit.change ?_ (t.hem_cost.mono (by price [t.high, R.dollars]))
  change R.Line _ _ _ _ (bookG a + R.wing a - R.bg)
  rw [add_sub_right_comm]
  exact t.tones.add_line t.line (t.wing_line.mono (by price [t.high, R.dollars]))

theorem line_change : R.Line ftn j 0 0 (change R g a) := by
  simpa only [sub_sub_sub_cancel_right, change] using t.tones.sub_line t.hemmed.line t.base.line

theorem child :
    R.Hold ftn j 0 0 R.G (change R g a - h) ∧
    ∀ x ∈ R.F.dom, R.dmom R.G (change R g a - h) x = 0 ∧ R.dDrive (change R g a - h) x = 0 := by
  apply t.tones.child (t.tones.sub_lyric t.line_change.toLyric t.hold.toLyric)
  change R.Off (bookG a + R.wing a - g - h)
  rw [add_sub_right_comm, add_sub_right_comm]
  exact t.patch.add wing_off

theorem change_hold : R.Hold ftn j 0 0 R.G (change R g a) := by
  simpa only [sub_add_cancel] using t.tones.add_hold t.child.1 t.hold

theorem drive (hx : x ∈ R.F.dom) :
    R.drive (bookG (R.finish a)) x - R.drive g x = R.dDrive h x := by
  change R.drive (R.snap (bookG (hem R a))) _ - _ = _
  rw [(t.tones.snap t.hemmed.song R.toll_le).2.2 x hx, Scope.drive, Scope.drive, drive_sub]
  rw [Scope.dDrive, ← sub_eq_zero, ← dDrive_sub]
  exact (t.child.2 x hx).2

theorem match_out : R.Out (v + w) (change R g a - h) := by
  have q := t.hem_cost.out.add t.predicts
  rw [← add_sub_assoc, ← add_sub_assoc, sub_add_cancel] at q
  exact q

theorem out : R.Out v (change R g a) := by
  simpa only [sub_add_cancel] using (t.match_out.mono (by price [t.gain])).add t.cost

theorem sec (hx : x ∈ R.F.dom) :
    PriceT (v + w - R.bend) (bookG (R.finish a) x - bookG (hem R a) x) ∧
    (∀ θ, ∀ y ∈ R.hotSet x, Price (v + w - R.bend)
      (Lab.res (R.σ x).ν (bookG (R.finish a) x) θ y - Lab.res (R.σ x).ν (g x) θ y -
        R.linRes R.G h x θ y)) ∧
    Price (v + w - R.bend)
      (R.mom (bookG (R.finish a)) x - R.mom g x - R.dmom R.G h x) := by
  have M := R.tones R.valid.heat
  have G := (R.Gsong R.valid.heat).mono R.toll_le
  have C := R.ref.master.onTune
  have H := t.line_change.reheat t.scope full R.valid.heat t.heat.2
  obtain ⟨s, l, m⟩ := M.snap_sec t.hot G t.tuned C H (by decide)
    t.near.half t.out.half t.tall t.enough
  obtain ⟨-, l', m'⟩ := M.dsnap_compare G G C C H (by decide)
    (t.hold.toLine.reheat t.scope full R.valid.heat t.heat.2) (by decide)
    (w := w) (by rw [sub_self]; exact Out.zero.half) t.cost.half t.match_out.half

  have ec : R.dsnap R.G (change R g a) x = bookG (hem R a) x - g x :=
    dsnap_clean _ _ (C x hx) (t.change_hold.clean x hx)
  have eh : R.dsnap R.G h x = h x :=
    dsnap_clean _ _ (C x hx) (t.hold.clean x hx)
  have es : R.snap (g + change R g a) = bookG (R.finish a) := by
    rw [change, add_sub_cancel]; rfl
  rw [es] at s l m
  refine ⟨?_, ?_, ?_⟩
  · simpa only [ec, sub_sub_sub_cancel_right] using s x hx
  · intro θ y hy
    have hp := (l x hx θ y hy.1 hy.2).add (l' x hx θ y hy.1 hy.2)
    simp only [Pi.sub_apply, sub_add_sub_cancel, Scope.linRes, eh] at hp
    exact hp
  · have hp := (m x hx).add (m' x hx)
    simp only [sub_add_sub_cancel, Scope.dmom, eh] at hp
    exact hp

theorem close : R.All (v + w - R.bend) (bookG (R.finish a) - bookG a) := by
  refine All.trans ?_ (t.hem_cost.mono (by price [R.dollars]))
  exact fun x hx θ y hy => (t.sec hx).1 θ y hy.2.2

theorem finished : R.Outfit j (R.finish a) :=
  t.toOutfit.change (t.tones.snap t.hemmed.song R.toll_le).1.line (t.close.mono t.high)

theorem state (cal : ∀ x ∈ R.F.dom, Cal R.N (R.localPair (R.finish a) x)) :
    R.State j (R.finish a) :=
  ⟨t.finished, (t.tones.snap t.hemmed.song R.toll_le).2.1,
    fun _ hx => finish_fits hx, cal⟩

end Trial

theorem cost_pair {b : Songbook X} (hg : R.All v (bookG a - bookG b))
    (hx : x ∈ R.F.dom) (hk : Price v (knob a x - knob b x)) :
    Cost v (R.localPair a x - R.localPair b x) :=
  ⟨fun y hy => hg.inner_sub hx y ((R.seat hx).cabin_test hy), costK_iff.mpr hk⟩

theorem Trial.cost_finish (t : R.Trial j v w g a h) (hx : x ∈ R.F.dom) :
    Cost (v + w - R.bend) (R.localPair (R.finish a) x - R.localPair a x) :=
  cost_pair t.close hx (show Price _ (knob a x - knob a x) by rw [sub_self]; exact .zero)

end Room

end Trial

/-!
# Stitch for an increment

Given a compatible score to hit by linearization of the residual,
there is a patch returned by a matched inner-outer solve. It gives
a bulk metric change, a knob change, a *tilt velocity*, and an outer
prediction. This file: specification and raw change in the state;
the latter includes actual tilt change and corresponding model change.

We pay for number-scale operations via the band budget. This is small
even on the scale of the gain. The startup price is `initial`, an
increment for value v is accurate at value v+gain, and an intermediate
price we work with during that step is `reduced v`.
-/

section Stitch

variable [PhasePaletteTheory] [ToneTheory] [HearTheory]
  [BandTheory] [HearReelTheory] [Kin.BridgeTheory]

variable [WinderTheory] [BraceTheory] [LinearTheory] [WidthTheory]
variable [BellTheory]

structure Stitch where
  metric : LabTen
  forecast : LabTen
  knob : Dials
  vel : K → KV 2

abbrev Stitches (X : Type) := X → Stitch

abbrev gain : ℝ := lumen / 100
abbrev pay : ℝ := lumen / 10
abbrev part : ℝ := lumen / 8

namespace Booth

def speed (u : Stitch) (t : K) := ftn⁻¹ • u.vel t

def bend (B : Booth) (u : Stitch) := Bell.lute B.b.omega (speed u)

def turn (B : Booth) (j : ℝ) (a : Act) (u : Stitch) : LabTen :=
  Band.turn B.N.q B.s j B.b a.alpha (a.alpha + B.bend u)

def patch (B : Booth) (j : ℝ) (a : Act) (u : Stitch) : Act :=
  packet (a.sound.1 + (u.metric + B.turn j a u))
    (a.sound.2 + u.knob) (a.alpha + B.bend u)

end Booth

def piece (u : Stitches X) := fun x => (u x).metric
def pred (u : Stitches X) := fun x => (u x).forecast
def button (u : Stitches X) := fun x => (u x).knob
def vel (u : Stitches X) := fun x => (u x).vel
def speed (u : Stitches X) := fun x => Booth.speed (u x)

namespace Room
variable (R : Room X)

abbrev initial := 2 * life - (c 140 : ℝ) * R.D
abbrev reduced (v : ℝ) := v - (c 142 : ℝ) * R.D
abbrev tolling (v : ℝ) := R.reduced v - life - lumen

structure Tall (v : ℝ) : Prop where
  high : R.initial ≤ v
  mark : R.N.marks ≠ none → PierceCost / 4 ≤ v

def patch (j : ℝ) (a : Songbook X) (u : Stitches X) :=
  fun x => (R.booth x).patch j (a x) (u x)

def change (u : Stitches X) := fun x => (R.booth x).bend (u x)
def turn (j : ℝ) (a : Songbook X) (u : Stitches X) :=
  fun x => (R.booth x).turn j (a x) (u x)

/-- Stationary witness for a step, frozen at time T (cabinet clock).
`H` is a stationary inner picture of the nontilt change.
-/
structure Part (x : X) (T : K) (d : ℝ) (task : Burden)
    (s : Stitch) (H : Pair) : Prop where
  wide : Wide cycle R.q.width H
  notes : Notes (R.range x) H.1
  cost : IP R.D d H.1
  short : LocalIP R.D T (d + part) (fromLab (R.range x) s.metric - H.1)
  knob (t) : Price 0 (t - T) → Price (d + part) (s.knob t - H.2 t)

  inner : ∀ y ∈ innerBand R.D, y 0 = T → Price (d + part)
    (Tip.chop R.q.g H.1 y + Tip.tilt R.q (s.vel (ftn * T)) y - fromLoad (R.range x) task.1 y)
  fit : (dBrace R.q (restPair R.q) H).1 = 0
  reply : (dBrace R.q (restPair R.q) H).2 T = task.2 T

structure Grade (j d : ℝ) (τ : Tune X) (u : Stitches X) : Prop where
  bulk : R.Lyric ftn j 0 d (piece u)
  knows : R.Knows d (button u)
  even : ∀ x ∈ R.F.dom, EvenK (button u x)
  fast : R.Bell d (vel u)
  part : ∀ x ∈ R.F.dom, ∀ T, ∃ H, R.Part x T d (τ x).1 (u x) H
  forecast : R.Hold ftn j 0 d R.G (pred u)
  off : R.Off (piece u - pred u)
  close : R.Out (d + Encore.part) (piece u - pred u)
  outer : ∀ x ∈ R.F.dom, ∀ θ, ∀ y ∈ R.hotSet x,
    Price (d + Encore.part) (R.linRes R.G (pred u) x θ y - strings τ x θ y)
  wall : ∀ x ∈ R.F.dom, R.dmom R.G (pred u) x = brass τ x

structure Pass (j v : ℝ) (a : Songbook X) (τ : Tune X) (u : Stitches X) : Prop
    extends R.Grade j (R.reduced v) τ u, R.Tall v where
  state : R.State j a
  reserve : j < 15
  score : R.Score j v τ

/-! ## Rate equation -/

variable [ArcTheory]

theorem spin_ne : ∀ x ∈ R.F.dom, R.ω x ≠ 0 :=
  fun _ hx => (R.ref.scale _ hx).ne_zero

theorem spin_item : R.F.Item 1 R.ω :=
  { R.ref.var.item with price := fun _ hx => by zprice [R.ref.scale _ hx] }

theorem spin_inv : R.F.Item (-lumen) (fun x => (R.ω x)⁻¹) where
  price _ hx := by zprice [R.ref.scale _ hx]
  lifts := R.ref.var.item.lifts.inv R.spin_ne
  arc hp := (R.ref.var.item.arc hp).inv
    (fun _ hz => (R.ref.scale _ (R.valid.family.mapsTo hp hz)).price)
    (R.ref.scale _ (R.valid.family.mapsTo hp zero_mem_delta)).low

variable {R} {v w j : ℝ} {a : Songbook X} {τ : Tune X} {u : Stitches X} {x : X}

section
variable {f g : X → K → KV 2}

theorem bell_mono (h : R.Bell v f) (hw : w ≤ v) : R.Bell w f :=
  ⟨h.rings.mono hw, h.agree⟩

theorem bell_add (h : R.Bell v f) (k : R.Bell v g) : R.Bell v (f + g) :=
  ⟨h.rings.add k.rings, fun hp => congrArg₂ (· + ·) (h.agree hp) (k.agree hp)⟩

theorem bell_congr (h : R.Bell v f) (e : Set.EqOn f g R.F.dom) : R.Bell v g :=
  ⟨h.rings.congr R.valid.family (fun _ hx => congrFun (e hx)),
   fun hp => (e (R.valid.sync hp).left).symm.trans ((h.agree hp).trans (e (R.valid.sync hp).right))⟩

theorem bell_price (h : R.Bell v f) (hx : x ∈ R.F.dom) : Price v (f x) :=
  (h.rings.bell _ hx).price

theorem bell_hol (h : R.Bell v f) (hx : x ∈ R.F.dom) (t) : HolAt (f x) t :=
  ⟨_, ((h.rings.bell _ hx).regularZ (R.valid.family.plan _ hx)).hol t trivial⟩

def cross (z : KV 2) : KV 2 := ![-z 1, z 0]

theorem cross_add (z y : KV 2) : cross (z + y) = cross z + cross y := by
  ext i
  fin_cases i <;> simp [cross, add_comm]

theorem rate_eq (b α t) : leadRate b α t = difZ α t 1 + b.omega • cross (α t) := rfl

theorem rate_add (h : R.Bell v f) (k : R.Bell w g) (hx : x ∈ R.F.dom) :
    leadRate (R.b x) (f x + g x) = leadRate (R.b x) (f x) + leadRate (R.b x) (g x) := by
  funext t
  rw [Pi.add_apply, rate_eq, rate_eq, rate_eq, Pi.add_apply, cross_add, smul_add,
      add_add_add_comm (difZ (f x) t 1)]
  exact congrArg (· + _) ((bell_hol h hx t).difZ_add (bell_hol k hx t) 1)

end

namespace Pass

variable (p : R.Pass j v a τ u)
include p

theorem reduced_high :
    1.99 * life ≤ R.reduced v ∧
    R.bottom ≤ R.reduced v ∧
    life - lumen - margin R.D ≤ R.tolling v ∧
    life - margin R.D ≤ R.reduced v - life := by price [p.high, R.dollars]

theorem speed : R.Bell (R.reduced v - life) (Encore.speed u) := by
  have f : Rings R.F (-life) (fun _ _ => ftn⁻¹) := .const (by zprice [])
  exact ⟨(f.smul p.fast.rings).mono (by price []),
    fun hp => congrArg (ftn⁻¹ • ·) (p.fast.agree hp)⟩

theorem change : R.Bell (R.tolling v) (R.change u) :=
  ⟨p.speed.rings.lute R.valid.family R.spin_item R.spin_ne R.spin_inv,
   fun hp => congrArg₂ Bell.lute (R.ref.var.agree hp) (p.speed.agree hp)⟩

theorem angle : R.Bell 0 (tilt (R.patch j a u)) :=
  bell_add p.state.angle (bell_mono p.change (by price [p.reduced_high]))

theorem rate (hx : x ∈ R.F.dom) :
    leadRate (R.b x) (R.change u x) = Encore.speed u x :=
  funext ((p.speed.rings.bell _ hx).lute_spec (R.valid.family.plan _ hx)
    (R.spin_ne _ hx) (R.spin_item.price _ hx))

theorem beat_eq (hx : x ∈ R.F.dom) :
    R.rate (R.patch j a u) x = R.rate a x + Encore.speed u x := by
  rw [← p.rate hx]
  unfold Room.rate
  have e : tilt (R.patch j a u) x = tilt a x + R.change u x := rfl
  rw [e]
  exact rate_add p.state.angle p.change hx

theorem flick (hx : x ∈ R.F.dom) :
    Flick (R.range x) (R.b x) (R.reduced v) (R.change u x) (vel u x) where
  bell := (bell_mono p.change (by price [p.reduced_high])).rings.bell _ hx
  rate := (bell_mono p.fast (by price [p.reduced_high])).rings.bell _ hx
  size t := ((bell_price p.change hx) t).mono (by price [])
  cost := bell_price p.fast hx
  eqn t := by rw [p.rate hx]; exact smul_inv_smul₀ pm.ne' _

theorem tilt_cost (hx : x ∈ R.F.dom) :
    Price (life - lumen - margin R.D) (tilt (R.patch j a u) x) :=
  Price.add (show Price _ (tilt a x) from (p.state.bands x hx).tilt)
    ((bell_price p.change hx).mono (by price [p.reduced_high]))

theorem angleAt (hx : x ∈ R.F.dom) :
    Angle (R.range x) (tilt a x + R.change u x) :=
  ⟨p.angle.rings.bell _ hx, (p.tilt_cost hx).mono (by price [R.dollars])⟩

theorem tilt_change (hx : x ∈ R.F.dom) (t) :
    Price (R.tolling v) ((tilt a x + R.change u x) t - tilt a x t) := by
  rw [Pi.add_apply, add_sub_cancel_left]
  exact bell_price p.change hx t

/-! ## The turn -/

omit p in
theorem turn_eq : R.turn j a u = fun x =>
    Band.turn R.q (R.F.strip x) j (R.b x) (tilt a x) (tilt a x + R.change u x) :=
  rfl

theorem turn : R.Lyric ftn j 0 (R.tolling v) (R.turn j a u) := by
  rw [turn_eq]
  exact BandTheory.turn_lyric (b := R.b) (α' := tilt a + R.change u) R.worthy p.state.scope
    (fun _ _ => rfl) R.width R.ref.var R.bell
    p.state.angle p.angle (fun _ => p.tilt_change)

theorem band (hx : x ∈ R.F.dom) : Band.Tones R.q (R.range x) j R.D (R.b x) :=
  R.band p.state.heat hx

theorem turn_far : R.Out (R.reduced v + Encore.part) (R.turn j a u) := by
  rw [turn_eq]
  intro x hx θ y hy
  exact ((p.band hx).outer (p.state.angleAt hx) (p.angleAt hx) (p.tilt_change hx)
    θ y hy).mono (by price [R.dollars])

theorem turn_off : R.Off (R.turn j a u) := by
  rw [turn_eq]
  exact fun _ hx θ y hy hρ => (p.band hx).wall _ _ θ y hρ hy

theorem piece_cost : R.All (R.reduced v) (Encore.piece u) :=
  all p.bulk.field_zero p.state.heat

omit p in
theorem move : bookG (R.patch j a u) - bookG a = piece u + R.turn j a u := by
  change bookG a + (piece u + R.turn j a u) - bookG a = _
  exact add_sub_cancel_left _ _

theorem off_patch : R.Off (bookG (R.patch j a u) - bookG a - pred u) := by
  rw [move, add_sub_right_comm]
  exact Off.add p.toGrade.off p.turn_off

theorem close_patch :
    R.Out (R.reduced v + Encore.part) (bookG (R.patch j a u) - bookG a - pred u) := by
  rw [move, add_sub_right_comm]
  exact p.toGrade.close.add p.turn_far

theorem near : R.Out (R.reduced v) (bookG (R.patch j a u) - bookG a) := by
  rw [move]
  exact p.piece_cost.out.add (p.turn_far.mono (by price []))

theorem bulk_move : R.All (R.tolling v) (bookG (R.patch j a u) - bookG a) := by
  rw [move]
  exact (p.piece_cost.mono (by price [])).add (all p.turn.field_zero p.state.heat)

theorem inside (hx : x ∈ R.F.dom) {y} (hy : y ∈ innerBand R.D) :
    fromLab (R.range x) (bookG (R.patch j a u) x) y -
    fromLab (R.range x) (bookG a x) y =
    fromLab (R.range x) (piece u x) y +
    (model R.q (R.b x) (tilt a x + R.change u x) y -
      model R.q (R.b x) (tilt a x) y) := by
  rw [← Pi.sub_apply, ← fromLab_sub, ← Pi.sub_apply, move, Pi.add_apply, fromLab_add,
      Pi.add_apply, turn_eq]
  exact congrArg (_ + ·) ((p.band hx).inner _ _ y hy)

theorem button_cost (hx : x ∈ R.F.dom) : Price (R.reduced v) (button u x) :=
  (p.knows.knows x hx).price (R.valid.range x hx)

theorem knob_move (hx : x ∈ R.F.dom) :
    Price (R.reduced v) (knob (R.patch j a u) x - knob a x) := by
  change Price _ (knob a x + button u x - knob a x)
  rw [add_sub_cancel_left]
  exact p.button_cost hx

theorem bands (hx : x ∈ R.F.dom) :
    Bands R.q R.D (R.G x) (R.b x) (R.patch j a u x) where
  lap := (p.state.bands x hx).lap
  tilt := p.tilt_cost hx
  rate t := by
    change Price _ (R.rate (R.patch j a u) x t)
    rw [p.beat_eq hx, Pi.add_apply]
    exact ((p.state.bands x hx).rate t).add
      (((bell_price p.speed hx) t).mono (by price [p.reduced_high]))
  knob t n := by
    let d := (t, n)
    have h : Price R.bottom (readK (knob (R.patch j a u) x) d - readK (knob a x) d) :=
      costK_iff.mpr ((p.knob_move hx).mono p.reduced_high.2.1) d
    have k : Price R.bottom (readK (knob a x) d - readK (R.b x).setting d) :=
      (p.state.bands x hx).knob t n
    exact h.sub_trans k
  outer θ y hy :=
    ((p.near x hx θ y hy).mono (by price [p.reduced_high])).sub_trans
      ((p.state.bands x hx).outer θ y hy)

  inner y hy := by
    let z := model R.q (R.b x) (tilt a x + R.change u x) y
    change Price _ (fromLab (R.range x) (bookG (R.patch j a u) x) y - z)
    have e := sub_eq_iff_eq_add.mp (p.inside hx hy)
    rw [e, add_assoc, add_sub_assoc, sub_add_eq_add_sub, add_comm z, sub_right_comm,
        add_sub_cancel_right]
    exact ((p.piece_cost.inner hx y hy).mono p.reduced_high.2.1).add
      ((p.state.bands x hx).inner y hy)

theorem line : R.Line ftn j 0 0 (bookG (R.patch j a u) - R.bg) := by
  let T := p.state.tones
  have hv : 0 ≤ R.reduced v := by price [p.reduced_high]
  have ly := T.add_lyric (p.bulk.mono hv) (p.turn.mono (by price [p.reduced_high]))
  rw [← move] at ly
  have hf := p.forecast.toLine.mono hv
  have l := (T.child (T.sub_lyric ly hf.toLyric) p.off_patch R.G).1.toLine
  simpa only [sub_add_cancel, sub_add_sub_cancel] using T.add_line (T.add_line l hf) p.state.line

theorem outfit : R.Outfit j (R.patch j a u) where
  heat := p.state.heat
  line := p.line
  bands _ := p.bands
  angle := p.angle
  beat := bell_congr (bell_add p.state.beat (bell_mono p.speed (by price [p.reduced_high])))
    (fun _ hx => (p.beat_eq hx).symm)
  knows := p.state.knows.add (p.knows.mono (by price [p.reduced_high])) R.valid
  even x hx := evenK_add (p.state.even x hx) (p.even x hx)

theorem cabin (hx : x ∈ R.F.dom) {y} (hy : y ∈ Kin.cabin) :
    (R.localPair (R.patch j a u) x).1 y - (R.localPair a x).1 y =
    fromLab (R.range x) (piece u x) y := by
  have h := p.inside hx ((R.seat hx).cabin_test hy)
  rw [(p.band hx).model_cabin (p.angleAt hx) (p.state.angleAt hx) y hy, sub_self, add_zero] at h
  exact h

theorem local_cost (hx : x ∈ R.F.dom) :
    Cost (R.reduced v) (R.localPair (R.patch j a u) x - R.localPair a x) := by
  refine ⟨fun y hy => ?_, costK_iff.mpr (p.knob_move hx)⟩
  rw [Prod.fst_sub, Pi.sub_apply, p.cabin hx hy]
  exact p.piece_cost.inner hx y ((R.seat hx).cabin_test hy)

end Pass

/-! ## Screen estimate by the stationary inner reply -/

theorem short_add {T} {c d : Pair}
    (hc : Kin.Short T v c) (hd : Kin.Short T v d) : Kin.Short T v (c + d) :=
  ⟨fun y hy ht => (hc.bulk y hy ht).add (hd.bulk y hy ht),
   fun t ht n => (hc.screen t ht n).add (hd.screen t ht n)⟩

namespace Pass

variable (p : R.Pass j v a τ u)
include p

theorem short_match (hx : x ∈ R.F.dom) {T H}
    (h : R.Part x T (R.reduced v) (τ x).1 (u x) H) :
    Kin.Short T (R.reduced v + Encore.part)
      (R.localPair (R.patch j a u) x - R.localPair a x - H) where
  bulk y hy ht := by
    rw [Prod.fst_sub, Prod.fst_sub, Pi.sub_apply, Pi.sub_apply, p.cabin hx hy]
    exact h.short y ((R.seat hx).cabin_test hy) ht
  screen t ht n := by
    have k := h.knob t ht
    have e : (R.localPair (R.patch j a u) x - R.localPair a x).2 = (u x).knob :=
      add_sub_cancel_left _ _
    rw [Prod.snd_sub, e]
    exact ⟨k.fst n, k.snd⟩

theorem short_reply (hx : x ∈ R.F.dom) {T H}
    (h : R.Part x T (R.reduced v) (τ x).1 (u x) H) :
    Kin.Short T (R.reduced v + pay)
      (brace R.q (R.localPair (R.patch j a u) x) - brace R.q (R.localPair a x) -
        dBrace R.q (restPair R.q) H) := by

  let o := R.braceOps
  have b := p.state.reliable hx
  have c := p.outfit.reliable hx
  have k := Kin.Short.of_cost (p.local_cost hx) T
  have q := (o.base b).quad c (by price [p.reduced_high]) k
  have l := ((o.lin b (c.wide.sub b.wide)).lip o.rest h.wide
    (show 0 ≤ Encore.part by price [])
    ((Kin.Short.of_cost (p.state.rest hx) T).mono (by price [])) k (p.short_match hx h)).1
  have g := short_add
    (q.mono (show R.reduced v + pay ≤ _ by price [p.reduced_high, R.cash]))
    (l.mono (by price [R.cash]))
  rwa [sub_add_sub_cancel] at g

theorem raw_fit (hx : x ∈ R.F.dom) :
    CostF (R.reduced v + pay) (R.cabinWing (R.patch j a u) x) := by
  intro y hy
  obtain ⟨H, h⟩ := p.part x hx (y 0)
  have k := (p.short_reply hx h).bulk y hy (by rw [sub_self]; exact .zero)
  rwa [Prod.fst_sub, Prod.fst_sub, h.fit, Coda.brace_bulk (p.state.fits x hx),
       sub_zero, sub_zero] at k

theorem raw_reply (hx : x ∈ R.F.dom) :
    Price (R.reduced v + pay)
      ((brace R.q (R.localPair (R.patch j a u) x)).2 -
        (brace R.q (R.localPair a x)).2 - winds τ x) := by
  apply costK_iff.mp
  rintro ⟨T, n⟩
  obtain ⟨H, h⟩ := p.part x hx T
  have k := (p.short_reply hx h).screen T (by rw [sub_self]; exact .zero) n
  rw [Prod.snd_sub, readK, Pi.sub_apply, h.reply] at k
  exact k

theorem trial : R.Trial j (R.reduced v) pay (bookG a) (R.patch j a u) (pred u) where
  toOutfit := p.outfit
  gain := by price []
  enough := by price [p.reduced_high]
  tall := by price [p.reduced_high, R.dollars]
  high := by price [p.reduced_high, R.dollars]
  base := p.state.tollSong
  hot := (p.state.reheat R.valid.heat p.reserve.le).tollSong
  tuned := p.state.tuned
  near x hx θ y hy := ((p.state.bands x hx).outer θ y hy).mono (by price [R.dollars])
  hold := p.forecast.mono (by price [p.reduced_high])
  patch := p.off_patch
  cost := (all p.forecast.field_zero p.state.heat).out
  predicts := p.close_patch.mono (by price [])
  fits _ := p.raw_fit

end Pass
end Room

end Stitch

/-!
# Improvement of the score

For an increment built using a stitch, the full residual changes by
the desired amount to higher precision than the stitch price. In
particular the tilt equation on the inner band is used at velocity
precision, not just tilt precision.
-/

section Step

variable [PhasePaletteTheory] [ToneTheory] [HearTheory]
  [BandTheory] [HearReelTheory] [Kin.BridgeTheory]

variable [WinderTheory] [BraceTheory] [LinearTheory] [WidthTheory]
  [BellTheory] [ArcTheory] [KmanTheory] [Neck.ExpansionTheory]
variable [Feedback] [RelayTheory] [CollarTheory]

namespace Room

variable {R : Room X} {j j' v w : ℝ} {a b : Songbook X} {p : X → WallTen} {x : X}

/-! ## Oscillation estimates -/

abbrev baseCost (v : ℝ) := v - 3 / 2 * life
abbrev highCost (R : Room X) (v : ℝ) := R.reduced v - R.bend

structure Osc (R : Room X) (v : ℝ) (a b : Songbook X) : Prop where
  field : R.All (baseCost v) (bookG a - bookG b)
  out : R.Out (R.highCost v) (bookG a - bookG b)
  tilt : ∀ x ∈ R.F.dom, Price (baseCost v) (tilt a x - tilt b x)
  knob : ∀ x ∈ R.F.dom, Price (baseCost v) (knob a x - knob b x)
  drive : ∀ x ∈ R.F.dom,
    Price (R.highCost v) (R.drive (bookG a) x - R.drive (bookG b) x)

namespace Osc

theorem refl : R.Osc v a a where
  field := by rw [sub_self]; exact All.zero
  out := by rw [sub_self]; exact Out.zero
  tilt _ _ := by rw [sub_self]; exact .zero
  knob _ _ := by rw [sub_self]; exact .zero
  drive _ _ := by rw [sub_self]; exact .zero

theorem mono (h : R.Osc v a b) (hw : w ≤ v) : R.Osc w a b where
  field := h.field.mono (by price [hw])
  out := h.out.mono (by price [hw])
  tilt x hx := (h.tilt x hx).mono (by price [hw])
  knob x hx := (h.knob x hx).mono (by price [hw])
  drive x hx := (h.drive x hx).mono (by price [hw])

theorem trans {c} (h : R.Osc v a b) (g : R.Osc v b c) : R.Osc v a c where
  field := h.field.trans g.field
  out := h.out.trans g.out
  tilt x hx := (h.tilt x hx).sub_trans (g.tilt x hx)
  knob x hx := (h.knob x hx).sub_trans (g.knob x hx)
  drive x hx := (h.drive x hx).sub_trans (g.drive x hx)

theorem local_cost (h : R.Osc v a b) (hx : x ∈ R.F.dom) :
    Cost (baseCost v) (R.localPair a x - R.localPair b x) :=
  cost_pair h.field hx (h.knob x hx)

end Osc

theorem Tall.mono (h : R.Tall v) (hw : v ≤ w) : R.Tall w :=
  ⟨h.high.trans hw, fun e => (h.mark e).trans hw⟩

/-! ## Calibration -/

theorem blank (hm : R.N.marks = none) (c) : Cal R.N c := by
  intro M e
  rw [hm] at e
  contradiction

theorem stable (ha : R.State j a) (hb : R.Outfit j' b) (hx : x ∈ R.F.dom)
    (hc : R.N.marks ≠ none → Cost postage (R.localPair b x - R.localPair a x)) :
    Cal R.N (R.localPair b x) := by
  by_cases hm : R.N.marks = none
  · exact blank hm _
  exact ((console (ha.ready hx)).stable (hb.wide hx) (hc hm)).cal

/-! ## Feed and bare residual -/

def bare (R : Room X) (a : Songbook X) : Tune X :=
  fun x => ((R.res (bookG a) x, (brace R.q (R.localPair a x)).2), R.mom (bookG a) x)

theorem residual_eq (R : Room X) (a p x) :
    R.residual a p x =
    R.bare a x + (R.feedOf a R.χ x, 0) - (0, p x) := by
  simp only [bare, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero]
  rfl

theorem feed_blank (hm : R.N.marks = none) (a κ x) : R.feedOf a κ x = 0 := by
  have e := Coda.outer_sub (R.Q x) 0 0
  simp only [sub_self] at e
  simp only [feedOf, feed, Kiosk.impulse, hm, e, smul_zero]

/-- Testing an increment (or a continuity estimate):
it suffices to test the bare residual with a cheaper oscillation test. -/
theorem audible (ha : R.State j a) (hb : R.State j' b)
    (hx : x ∈ R.F.dom) (hv : R.N.marks ≠ none → postage ≤ v)
    (hc : Cost v (R.localPair b x - R.localPair a x))
    (hw : w ≤ v + 10 * life) {t : Burden × WallTen}
    (h : R.Audible x w (R.bare b x - R.bare a x - t)) (p) :
    R.Audible x w (R.residual b p x - R.residual a p x - t) := by
  rw [residual_eq, residual_eq, sub_sub_sub_cancel_right, add_sub_add_comm, add_sub_right_comm]
  apply h.add
  rw [Prod.mk_sub_mk, sub_self]
  refine .of_cost hx ?_ Price.zero
  change Coda.CostB _ (R.feedOf b R.χ x - R.feedOf a R.χ x)
  by_cases hm : R.N.marks = none
  · rw [feed_blank hm, feed_blank hm, sub_self]; exact .zero
  exact ((ha.coda hx).lip_feed (hb.wide hx) (hv hm) hc).mono (by price [hw])

/-! ## Result of the step -/

structure Step (R : Room X) (j v : ℝ) (a b : Songbook X) (τ : Tune X) : Prop where
  new : R.State j b
  osc : R.Osc v b a
  accurate : ∀ p, R.Hymn 0 p → R.Score j (v + gain) (R.residual b p - R.residual a p - τ)

def next (R : Room X) (j : ℝ) (a : Songbook X) (u : Stitches X) : Songbook X :=
  R.finish (R.patch j a u)

namespace Pass
variable {τ : Tune X} {u : Stitches X} (s : R.Pass j v a τ u)
include s

theorem osc : R.Osc v (R.next j a u) a where
  field := (s.trial.close.mono (by price [R.dollars])).trans
    (s.bulk_move.mono (by price [R.dollars]))
  out := (s.trial.close.out.mono (by price [])).trans (s.near.mono (by price [R.dollars]))
  tilt x hx := by
    change Price _ (tilt a x + R.change u x - tilt a x)
    rw [add_sub_cancel_left]
    exact (bell_price s.change hx).mono (by price [R.dollars])
  knob _ hx := by
    rw [next, finish_knob]
    exact (s.knob_move hx).mono (by price [R.dollars])
  drive x hx := by
    rw [next, s.trial.drive hx]
    exact (s.state.tones.dDrive s.forecast.toLine (by decide)).face.price x hx

theorem new : R.State j (R.next j a u) :=
  s.trial.state (fun _ hx => stable s.state s.trial.finished hx
    (fun hm => (s.osc.local_cost hx).mono (by price [s.mark hm])))

/-! ## Accuracy of the reply -/

theorem reply (hx : x ∈ R.F.dom) :
    Price (v + 2 * gain)
      ((brace R.q (R.localPair (R.next j a u) x)).2 -
        (brace R.q (R.localPair a x)).2 - winds τ x) := by
  have c := costK_iff.mp (Coda.brace_lip R.braceOps (s.new.reliable hx)
    (s.outfit.reliable hx) (s.trial.cost_finish hx)).screen
  rw [Prod.snd_sub] at c
  have t := (c.mono (show v + 2 * gain ≤ _ by price [R.cash])).add
    ((s.raw_reply hx).mono (by price [R.dollars]))
  rwa [← add_sub_assoc, sub_add_sub_cancel] at t

/-! ## Inner-band equation -/

theorem short (hx : x ∈ R.F.dom) {T H}
    (h : R.Part x T (R.reduced v) (τ x).1 (u x) H) :
    LocalIP R.D T (R.reduced v + pay / 2)
      (fromLab (R.range x) (bookG (R.next j a u) x) -
       fromLab (R.range x) (bookG a x) -
       (model R.q (R.b x) (tilt a x + R.change u x) - model R.q (R.b x) (tilt a x)) -
       H.1) := by
  intro y hy ht
  have k := s.trial.close.inner_sub hx y hy
  rw [Pi.sub_apply] at k
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      ← sub_add_sub_cancel (fromLab _ (bookG (R.next j a u) x) y)
        (fromLab (R.range x) (bookG (R.patch j a u) x) y)
        (fromLab (R.range x) (bookG a x) y),
      s.inside hx hy, add_sub_assoc, add_sub_cancel_right, add_sub_assoc]
  exact (k.mono (by price [R.dollars])).add ((h.short y hy ht).mono (by price []))

theorem well (hx : x ∈ R.F.dom) :
    WellTempered R.q (R.range x) j R.D (R.b x)
      (bookG (R.next j a u) x) (tilt a x + R.change u x) :=
  s.new.well hx

theorem inner (hx : x ∈ R.F.dom) :
    IP R.D (v + 2 * gain)
      (sound (R.range x) (R.σ x).ν (bookG (R.next j a u) x) -
       sound (R.range x) (R.σ x).ν (bookG a x) -
       fromLoad (R.range x) (strings τ x)) := by
  intro y hy
  obtain ⟨H, h⟩ := s.part x hx (y 0)
  have g := (s.state.wave hx).step (by price [s.reduced_high]) (by price []) (by price [])
    hy (s.flick hx) (s.well hx) h.notes (fun z hz _ => h.cost z hz) (s.short hx h) (R.σ x).ν
  rw [Pi.sub_apply, Pi.sub_apply]
  exact (g.mono (by price [R.dollars])).sub_trans
    ((h.inner y hy rfl).mono (by price [R.dollars]))

theorem audible (hx : x ∈ R.F.dom) :
    R.Audible x (v + 2 * gain) (R.bare (R.next j a u) x - R.bare a x - τ x) where
  inner := by
    rw [Prod.fst_sub, Prod.fst_sub, fromLoad_sub,
        Prod.fst_sub, Prod.fst_sub, fromLoad_sub]
    exact s.inner hx
  outer θ y hy :=
    ((s.trial.sec hx).2.1 θ y hy).mono (show v + 2 * gain ≤ _ by price [R.dollars])
      |>.sub_trans ((s.outer x hx θ y hy).mono (by price [R.dollars]))
  knob := s.reply hx
  brass := by
    have k := (s.trial.sec hx).2.2
    rw [s.wall x hx] at k
    exact k.mono (by price [R.dollars])

theorem step : R.Step j v a (R.next j a u) τ where
  new := s.new
  osc := s.osc
  accurate p hp := by
    have ht := ((s.new.score hp).sub (s.state.score hp)).sub
      (s.score.mono (by price [s.high, R.dollars]))
    exact (ht.test s.reserve (fun x hx => Room.audible s.state s.new hx
      (fun hm => by price [s.mark hm]) (s.osc.local_cost hx) (by price [])
      (s.audible hx) p)).mono (by price [R.dollars])

end Pass

end Room

/-! ## Step operator -/

/-- Individual algorithm at input heat j₀ and output heat j₁.
The budget and price aren't needed. -/
abbrev Stride := Booth → ℝ → ℝ → Act → Burden × WallTen → Act

def Room.stride (R : Room X) (s : Stride) (j j' : ℝ) (a : Songbook X) (τ : Tune X) :
    Songbook X :=
  fun x => s (R.booth x) j j' (a x) (τ x)

structure Strides (s : Stride) : Prop where
  step {X Rx : Type} [Reps X Rx] {R : Room X} {j j' v a τ} :
    R.State j a → R.Tall v → R.Score j v τ → R.Compatible a τ →
    j < j' → j' < 15 → R.Step j' v a (R.stride s j j' a τ) τ

end Step

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Encore
