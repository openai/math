module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.PreludePlus
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FocusingFixedPoint.Radius

/-!
# The actual flux adjustment and old pressure defect

Complete the prelude to focusing. The previous module set up
the inputs with a free parameter (the adjustment to base flux).
We determine it here without implicit equations. This gives:

* the input for solving on the cylinder;
* the raw pressure defect for gauge reconstruction, for which
  we can take the pressure mismatch using just the old incoming
  traces in the vacua (plus through-pressure increment).

Paper II, A14/A16.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.ThroughLayer
open Analysis.AsymptoticField Gauge ContinuationToEmission Segment ExteriorPotential
open scoped FastPack

/-!
## Computing the old base flux adjustment

Work at an admissible Note.

First, dropping the adjustment entirely, data are already good
enough to form the old cylinder profiles, including area graphs
and moments N, J (hence current), with solver estimates. These
graphs and moments are the same for **any** adjustment.

Without adjustment, the old self flux would be `bracket + corr`
(nominal plus inner current, plus incoming graph correction).
Thus add its negative as adjustment: then we serve all vacuum
traces by incoming alone, rather than by solving for a new
self-field. Require exact cancellation only on Keep: outside
that region, damp the bracket part of the adjustment since
we don't have adequate smallness everywhere.
-/

namespace Start

section
variable [Scale]

def fade : Beat := ⟨_, quietBrake.regular_fade, fun _ => quietBrake.jet_fade _⟩

/-- Time cutoff localized to Dawn scale. -/
def dampen : FocusingFixedPoint.Sea →L[𝓒] FocusingFixedPoint.Sea :=
  fade.scale .pre

end

section
wvariable Notch FocusingFixedPoint.Nominal SkylineLaw

section
variable (n : Note)

/-- Old profile with zero adjustment. -/
abbrev test := (blow n 0).old

def crest := FocusingFixedPoint.nominal.oY + Notch.yD n

/-- Area graphs computed without adjustment. -/
def y : Side → FocusingFixedPoint.Sea
  | .inner => crest n - (test n).N
  | .outer => crest n

/-- Nominal outer flux, plus (on the inner side) current. -/
def bracket (e : Side) :=
  FocusingFixedPoint.nominal.oF +
    (if e = .inner then current (test n).N (test n).J else 0)

theorem bracket_outer : bracket n .outer = FocusingFixedPoint.nominal.oF :=
  add_zero _

def corr (e : Side) :=
  incCorr (y n e) (Packet.red (Notch.H n e)) (Notch.W n e)

/-- Signed adjustment. -/
def tune (e : Side) :=
  -(dampen (bracket n e) + corr n e)

end

abbrev wind (n) := blow n (tune n)

abbrev starting (n) := back n (tune n)

/-- Solo vacuum pressure, for the defect. -/
def pressure (n : Note) (e : Side) :=
  Solo.charge (y n e) (Notch.H n e) (Notch.W n e)

/-- Old raw defect. -/
def breakage (n : Note) :=
  pressure n .inner + (wind n).old.G - pressure n .outer

/-- Final data: use the same adjustment in both stages. -/
abbrev program [AxisymmetricTransport] : Prelude where
  wind := wind
  defect := breakage
  ebase n := last n (tune n)
  weight := stringE

end

/-! ## Old-state identities -/

section
variable [Scale]

theorem dampen_apply (p i) {x} (hx : x ∈ FocusingFixedPoint.win.slab.dom) :
    dampen p i x = (fade.val x.1 : 𝓒) * p i x :=
  fade.at_scale (s := .pre) p i hx

theorem dampen_keep (p) : Packet.Sync Plus.kept (dampen p) p := by
  intro i x hx _ ht
  rw [dampen_apply _ _ hx]
  change (quietBrake.fade x.1 : 𝓒) * _ = _
  rw [Keep.quiet (t := x.1) ht, map_one, one_mul]

-- The initial moments depend only on seed lanes, not the flux adjustment.
theorem moments {p q : FocusingFixedPoint.ProfileData}
    (h : p.seed = q.seed) : p.N = q.N ∧ p.J = q.J := by
  open FocusingFixedPoint.ProfileData in
  simp only [N, FocusingFixedPoint.ProfileData.J, m, u, h, and_self]

end

theorem cancel {A : Type} [AddCommGroup A] (p d c j : A) :
    p + -(d + c) + j + c = (p + j) - d := by
  abel

section
wvariable Notch FocusingFixedPoint.Nominal SkylineLaw
variable [Vacuum] (n : Note)

abbrev wall (f R) := (blow n f).old.wall R

theorem moments_test (f R) :
    (wall n f R).N = (test n).N ∧ (wall n f R).J = (test n).J :=
  moments (p := (blow n f).old) (q := test n) (Eq.refl (Notch.starter n))

theorem height (f R e) : (wall n f R).y (back n f) e = y n e := by
  have h : (back n f).y + Packet.red (wall n f R).X = crest n := by
    rw [show (wall n f R).X = 0 from rfl, map_zero, add_zero]
    rfl
  cases e
  · exact congrArg₂ (· - ·) h (moments_test n f R).1
  · exact h

abbrev initial := wall n (tune n) (breakage n)

theorem initial_height (e) :
    (initial n).y (starting n) e = y n e :=
  height ..

theorem fee_id (e) :
    (initial n).f (starting n) e = bracket n e - dampen (bracket n e) := by
  obtain ⟨hN, hJ⟩ := moments_test n (tune n) (breakage n)
  rw [Wall.f, initial_height, show (initial n).X = 0 from rfl,
    map_zero, map_zero, smul_zero, add_zero, add_zero, hN, hJ]
  exact cancel FocusingFixedPoint.nominal.oF _ (corr n e) _

theorem initial_flux (e) :
    Packet.Sync Plus.kept ((initial n).f (starting n) e) (0 : FocusingFixedPoint.Sea) := by
  rw [fee_id]
  exact .right (.sub .refl (dampen_keep _)) (.of_eq (sub_self _))

end

section
wvariable SkylineLaw Notch.Law FocusingFixedPoint.NominalLaw FocusingFixedPoint.IsFocusingSolution FarApart
variable [Memory.Theory] {n : Note} (h : n.OK)
include h

/-- Both graphs are valid vacuum inputs by solver estimates even with zero adjustment. -/
theorem valid_y (e) : Valid (y n e) := by
  rw [← height n 0 0]
  exact (FocusingFixedPoint.IsFocusingSolution.old (blow_good h .zero) |>.valid 0).wall e

theorem valid : (initial n).Valid (starting n) := by
  intro e
  rw [initial_height]
  exact valid_y h e

section
variable [Global] [SliceAPI]

theorem flat (e) :
    Packet.Sync Plus.kept ((initial n).flat (starting n) e) (0 : FocusingFixedPoint.Sea) :=
  Solo.flat_zero (valid h) (initial_flux n e)

theorem initial_raw (e) :
    Packet.Sync Plus.kept ((initial n).raw (starting n) e (Notch.H n e))
      (pressure n e) := by
  rw [pressure, ← initial_height]
  exact Solo.raw_sync (valid h) (initial_flux n e) rfl Keep.openSet

theorem complete :
    Complete Plus.kept (initial n) (starting n) (Plus.vacuum n) :=
  Complete.of_flat (H := Notch.H n) (fun _ => rfl) (flat h)
    (((initial_raw h .inner).add .refl).sub (initial_raw h .outer))

theorem gap : Packet.Sync FocusingFixedPoint.join (wind n).old.gap (Packet.red (breakage n)) := by
  rw [← (wind n).old.state_gap (breakage n)]
  exact ((complete h).gap Keep.openSet).mono (fun _ => Adjacent.keep)

end

end

/-! ## Budget and defect -/

section
variable [Scale]

/-- Smallness at Dawn scale suffices. Rates from `Coat` with any cost. -/
theorem dampen_coat {p : FocusingFixedPoint.Sea} {a b}
    (h : Coat .pre p b) (ha : 0 ≤ a)
    (seam : ∀ x ∈ pre.slab.dom, ‖x.1‖ = ‖Dawn‖ → ∀ i, ‖p i x‖ ≤ a) :
    Coat .pre (dampen p) a := by
  refine .mk' (fade.coat h).plain (fun i x hx => ?_)
  have ht := Segment.norm_le hx.1
  change ‖dampen p i x‖ ≤ a
  rw [dampen_apply _ _ hx, norm_mul]
  rcases le_total x.1 quietBrake.atRest with hle | hle
  · have hv := (fade.jet ht).ofReal.norm
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans
      (seam x hx (ht.antisymm (quietBrake.size_le hle)) i)
  · rw [show fade.val x.1 = 0 from quietBrake.fade_zero hle, map_zero, norm_zero, zero_mul]
    exact ha

theorem close_budget {f g : Side → pre.Part} (h : Budget .pre f)
    (k : ∀ e, Coat .pre (g e) room) : Budget .pre (fun e => -(f e + g e)) where
  inner := (h.inner.add (k _)).neg
  outer := (h.outer.add ((k _).mono (by tfast))).neg
  pane := by rw [map_neg, map_add]; exact (h.pane.add (k _).pane).neg

end

section
wvariable FocusingFixedPoint.NominalLaw FocusingFixedPoint.NomFacts
omit [Params]

theorem outer_f : Coat .pre FocusingFixedPoint.nominal.oF FocusingFixedPoint.thin :=
  .of_box FocusingFixedPoint.NominalLaw.law.single_oF.real
    (fun _ hx => (FocusingFixedPoint.NomFacts.baseline.edge hx).oF)

theorem outer_y : Coat .pre FocusingFixedPoint.nominal.oY 1 :=
  .of_box FocusingFixedPoint.NominalLaw.law.single_oY.real (fun _ hx =>
    FocusingFixedPoint.undouble (FocusingFixedPoint.at_one
      (FocusingFixedPoint.NomFacts.baseline.edge hx).oY FocusingFixedPoint.thin_lt.le))

end

wvariable SkylineLaw Notch.Law FocusingFixedPoint.NominalLaw FocusingFixedPoint.IsFocusingSolution FarApart
variable [Memory.Theory] {n : Note} (h : n.OK)
include h

theorem wall_coat {f} (k : Budget .pre f) (j) :
    Coat .pre (wall n f 0 j) FocusingFixedPoint.roof :=
  have m := FocusingFixedPoint.IsFocusingSolution.old (blow_good h k)
  .of_box (congrFun m.wall j) (fun _ hx => (m.surface hx).wall j)

theorem N_cost : Coat .pre (test n).N FocusingFixedPoint.roof :=
  wall_coat h .zero .N

wvariable FocusingFixedPoint.NomFacts

theorem y_cost (e) : Coat .pre (y n e) 1 := by
  have hc : Coat .pre (crest n) 1 := outer_y.add (h.yD_coat.mono (by tfast))
  cases e with
  | outer => exact hc
  | inner => exact ⟨hc.plain.sub (N_cost h).plain, (valid_y h .inner).norm⟩

/-- Damping exploits the improved initial inner-current estimate
`FocusingFixedPoint.IsFocusingSolution.current` for the combination with nominal outer flux. -/
theorem dampen_inner : Coat .pre (dampen (bracket n .inner)) room := by
  let N := N_cost h
  have J : Coat .pre (test n).J FocusingFixedPoint.roof := wall_coat h .zero .J
  have a : Coat .pre (bracket n .inner) FocusingFixedPoint.roof :=
    (outer_f.mono (by tfast)).add
      ((J.sub N.smul_U).mean.gz.sub (N.dt.add N.dz.smul_U).pane)
  exact dampen_coat a (by tfast) (fun _ hx ht i =>
    ((FocusingFixedPoint.IsFocusingSolution.current (blow_good h .zero) hx ht).norm i).trans (by tfast))

theorem muted : Budget .pre (fun e => dampen (bracket n e)) where
  inner := dampen_inner h
  outer := by
    rw [bracket_outer]
    exact dampen_coat outer_f (by tfast) fun _ hx ht =>
      ((FocusingFixedPoint.NomFacts.baseline.edge hx).oF_seam ht).norm
  pane := by
    have hp (p : FocusingFixedPoint.Sea) : Packet.pane (dampen p) = dampen (Packet.pane p) :=
      fade.pane_scale (s := .pre) p
    have e : Packet.pane (dampen (bracket n .outer)) = 0 := by
      rw [bracket_outer, hp, FocusingFixedPoint.NominalLaw.law.single_oF.sole.pane_eq, map_zero]
    exact e.symm ▸ (Coat.zero _).mono (by tfast)

wvariable LowQual LowSize

/-- The adjustment itself thus meets solver bounds. -/
theorem budget : Budget .pre (tune n) :=
  close_budget (muted h) (g := corr n) fun e =>
    ((Solo.coated (y_cost h e) (valid_y h e) (h.H_coat e).red (h.W_coat e)).incCorr).mono
      (by tfast)

theorem good : (wind n).Good :=
  blow_good h (budget h)

theorem price_charge (e) :
    Coat .pre (pressure n e) FocusingFixedPoint.roof :=
  (Solo.charge_coat (y_cost h e) (valid_y h e)
    ((h.H_coat e).mono (by tfast))
    ((h.W_coat e).mono (by tfast))).mono (by tfast)

theorem symbol :
    Symbol .pre (FocusingFixedPoint.cut * breakage n) (cost 2) :=
  have cut : Coat .pre FocusingFixedPoint.cut 1 :=
    .of_box FocusingFixedPoint.cut_real (fun _ hx => FocusingFixedPoint.cut_pays hx)
  have defect : Coat .pre (breakage n) FocusingFixedPoint.roof :=
    ((price_charge h .inner).add (wall_coat h (budget h) .G)).sub (price_charge h .outer)
  ((cut.mul defect).mono (by tfast)).symbol

end Start

/-!
## Prelude: analytic dependence
-/

namespace Start

wvariable SkylineLaw Notch.Law FocusingFixedPoint.NominalLaw FocusingFixedPoint.IsFocusingSolution FarApart
variable [Memory.Theory]
variable {n : 𝓡 → Note} (d : Disc n) (k : ∀ z, ‖z‖ < 1 → (n z).OK)
include d k

/-- Use analytic dependence of the old profile with any analytic,
adequately budgeted adjustment. First at zero to get `disc_tune`;
then at the actual adjustment to get the defect. -/
theorem disc_wall {f : 𝓡 → Fee} (df : ∀ e, Disc fun z => f z e)
    (h : ∀ z, ‖z‖ < 1 → Budget .pre (f z)) (j) :
    Disc (fun z => wall (n z) (f z) 0 j) :=
  have plays := FocusingFixedPoint.IsFocusingSolution.plays_old (disc_blow d k df)
    (fun z hz => blow_good (k z hz) (h z hz))
  (plays.wall _ (.const 0)).apply j

theorem disc_test (j) : Disc (fun z => wall (n z) 0 0 j) :=
  disc_wall d k (f := fun _ => 0) (fun _ => .const 0) (fun _ _ => .zero) j

theorem disc_y (e) : Disc (fun z => y (n z) e) := by
  have hc : Disc (fun z => crest (n z)) := (Disc.const _).add (Notch.rig_yD d k)
  cases e
  · exact hc.sub (disc_test d k .N)
  · exact hc

theorem disc_bracket (e) : Disc (fun z => bracket (n z) e) := by
  refine (Disc.const FocusingFixedPoint.nominal.oF).add ?_
  cases e
  · exact disc_current (disc_test d k .N) (disc_test d k .J)
  · exact Disc.const 0

theorem disc_tune (e) : Disc (fun z => tune (n z) e) := by
  have dc := (inc_disc (disc_y d k e) (((Notch.rig_H d k).apply e).cmap Packet.red)
    ((Notch.rig_W d k).apply e) (fun z hz => valid_y (k z hz) e)).incCorr
  exact (((disc_bracket d k e).cmap dampen).add dc).neg

theorem disc_pressure (e) : Disc (fun z => pressure (n z) e) :=
  Solo.disc_charge (disc_y d k e) ((Notch.rig_H d k).apply e)
    ((Notch.rig_W d k).apply e) (fun z hz => valid_y (k z hz) e)

theorem disc_wind : Disc (fun z => wind (n z)) :=
  disc_blow d k (disc_tune d k)

theorem disc_last [AxisymmetricTransport] : Disc (fun z => last (n z) (tune (n z))) :=
  disc_prime (disc_emit d k (disc_tune d k)) _

wvariable FocusingFixedPoint.NomFacts LowSize LowQual

theorem disc_breakage : Disc (fun z => breakage (n z)) :=
  have dg := disc_wall d k (disc_tune d k) (fun z hz => budget (k z hz)) .G
  ((disc_pressure d k .inner).add dg).sub (disc_pressure d k .outer)

end Start

/-! ## Preparing to focus -/

namespace Start
wvariable Notch.Law SkylineLaw FarApart FocusingFixedPoint.IsFocusingSolution
  FocusingFixedPoint.NominalLaw FocusingFixedPoint.NomFacts
      FocusingFixedPoint.NominalSync BedLaw ExteriorPotential.Global
        ExteriorPotential.SliceAPI ExteriorPotential.LowQual ExteriorPotential.LowSize
variable [Memory.Theory]
attribute [local instance] program

theorem finish : PreludeOK ∧ PreludePlus :=
  ⟨{
    supplies n h := {
      good := good h
      gap := gap h
      injection b i := ((Notch.fits h).boost_sync b i).mono (Set.subset_univ _)
      shallow := last_shallow h (budget h)
      base := last_sync (tune n) h
      weight := stringE_fit h
      weight_sync := sync_string n
    }
    wind := fun _ d k => disc_wind d k
    defect := fun _ d k => disc_breakage d k
    ebase := fun _ d k => disc_last d k
    weight := rig_stringE
  }, ⟨fun {n} h => {
    starter := rfl
    area := initial_height n .outer
    flat := flat h
    complete := complete h
    signs := ⟨fun _ => rfl, fun _ => rfl⟩
    e_P e := emit_sync n (tune n) (.pot e)
    e_W e := emit_sync n (tune n) (.normal e)
    kin := front_kin n (tune n)
    e_kin := last_kin n (tune n)
    symbol := symbol h
    backString := rfl
    frontString := rfl
    e_string := stringE_apply n
  }⟩⟩

end Start


public theorem prelude [Memory.Theory] : WStep
    (Notch.Law SkylineLaw FarApart FocusingFixedPoint.IsFocusingSolution
      FocusingFixedPoint.NominalLaw FocusingFixedPoint.NomFacts
      FocusingFixedPoint.NominalSync BedLaw ExteriorPotential.Global
        ExteriorPotential.SliceAPI ExteriorPotential.LowQual ExteriorPotential.LowSize)
    (Prelude PreludeOK : PreludePlus) := by
  filter_upwards
  intros
  exact ⟨Start.program, Start.finish.1, Start.finish.2⟩

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
