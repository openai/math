module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Text
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonCoordinatesForNominalSeam
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Return
import OAI.Analysis.AsymptoticField.MovingDomain.ClocksAsEstimateSheets

/-!
# Printing the atmosphere

For each leaf:

* `plain`: two regular vents plus a singular vent (sum the three).
* `full`: add in the played downbeat.

Billing per component: charge sharp arcs by finite-basis expansion
of the aperture jet, at fixed spatial position; use the real vent
estimates for the rest (see `Print.Credit`).

We collect smooth scores, with openings as needed, for the
chosen commands; we play and price the prints; we publish
the trial book (`publish`).

* Collect: `collect`, `clear`.
* Play: `plain`, `full`.
* Price: `Credit.bill`, `Writes.credit`.
* Publish: `Edition`, `publish`.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped Hyperfinite StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField
open Analysis.AsymptoticField
open scoped FastCol
variable [Scale] [p : Params]

open Function
open Main
open FrameRegistration (FieldsAt HighJet)

open StableCascade
open Guard (dSpan)
open ReturnCalibration Repinning Ports MovingDomain
open Coupon

open PressureFeedback Cage

section

/-!
## Collecting text with prescribed openings

On the time range of interest our sharp control histories come with
prices. We seek extensions, smooth globally and with
smooth *representative*, with literally prescribed behaviour in
the opening if needed. These will serve as inputs to regular and pole
extension operators.

Here's why this is easy. We already know the opening itself, globally
smooth (even cheap!); either this is the theme or it's zero. Take
an arbitrary smooth extension of the given sharp history, and switch
from opening to smooth extension over a short time interval where
the sharp histories agree.

For trial inputs we arrange also the precise shutoffs. The narrow
signal vanishes (sharply) even slightly before crossover ends,
by Taylor propagation; and the pole signal vanishes even slightly
after one, by startup. So we can impose literal cutoffs in these
regions too.
-/

/-- Control lines, sharp and real. -/
structure Leaf where
  line : Text
  reel : RepresentativeSequence (ℝ → Trio HighJet)

instance : Zero Leaf := ⟨⟨0, 0⟩⟩
instance : Sub Leaf := ⟨fun a b => ⟨a.line - b.line, a.reel - b.reel⟩⟩

namespace Leaf

structure Smooth (a : Leaf) : Prop where
  sm : SMRep a.reel a.line
  smooth : Ev i, ContDiff ℝ ∞ (a.reel i)

structure Writes (a : Leaf) (w : Text) : Prop extends Smooth a where
  eqn : EqOn a.line w Guard.dSpan

/-- Opens like another leaf. -/
def Opens (a b : Leaf) :=
  Ev i, ∀ t ≤ untilTime i, a.reel i =ᶠ[𝓝 t] b.reel i

/-- Narrow signal vanishes after crossover, pole through one. -/
structure Clear (a : Leaf) : Prop where
  wide {r R} : wideBegin ≤ r → Represents R r → (Ev i, ∀ t, R i ≤ t → (a.reel i t).1 = 0)
  early : Ev i, ∀ t, t ≤ 1 → (a.reel i t).2.2 = 0

variable {a b : Leaf} {v w : Text}

lemma Writes.sub (ha : a.Writes v) (hb : b.Writes w) : (a - b).Writes (v - w) :=
  ⟨⟨ha.sm.sub hb.sm, (ha.smooth.and hb.smooth).mono fun _ h => h.1.sub h.2⟩,
    fun _ ht => congrArg₂ (· - ·) (ha.eqn ht) (hb.eqn ht)⟩

def opening [Theme] : Leaf := ⟨melody, fun i t => (Theme.reel i t, 0, 0)⟩

private lemma opening_smooth [Theme] [Downbeat] [Theme.Schedule] : Smooth opening where
  sm := Theme.Schedule.smooth.prodMk (.const (Represents.zero.prod Represents.zero))
  smooth := Theme.Schedule.paid.mono fun _ h => h.2.smooth.prodMk contDiff_const

private lemma smooth_zero : Smooth 0 :=
  ⟨.const Represents.zero, holds_of_all fun _ => contDiff_const⟩

private lemma arbitrary (h : RegularOn w hours) : ∃ b : Leaf, b.Writes w := by
  obtain ⟨σ, hσ, i, e⟩ := exists_smooth_clamp (show (0 : 𝓡) < 0.13 by norm_num)
    (le_trans (by norm_num) Slot.one_lt_last.le) last_lt_endpoint
  obtain ⟨f, r, s⟩ := RegOn.exists_sMRep (h.comp hσ (fun t _ =>
    mem_hours.mpr ⟨.le (i t).1, .le (i t).2⟩))
  exact ⟨⟨_, f⟩, ⟨r, holds_of_all s⟩, fun t ht => congrArg w
    (e t (dSpan_eq ▸ ht)).eq_of_nhds⟩

lemma until_lt : untilMark < 0.30 :=
  sub_lt_self _ (mul_pos (by norm_num) margin_pos)

/-- Opacity mask with transition between any two prescribed sharp times.
Also correct for representatives of endpoints. -/
private structure Gate (l r : 𝓡) (f : 𝓡 → 𝓡) (g : RepresentativeSequence (ℝ → ℝ)) : Prop where
  sm : SMRep g f
  smooth (i) : ContDiff ℝ ∞ (g i)
  zero {t} : t ≤ l → f t = 0
  one {t} : r ≤ t → f t = 1
  left {x X} : x ≤ l → Represents X x → (Ev i, ∀ t ≤ X i, g i =ᶠ[𝓝 t] fun _ => 0)
  right {x X} : r ≤ x → Represents X x → (Ev i, ∀ t, X i ≤ t → g i t = 1)

omit p in
private lemma gate {l r : 𝓡} (h : l < r) : ∃ f g, Gate l r f g := by
  obtain ⟨a, la, h⟩ := exists_between h
  obtain ⟨b, ab, br⟩ := exists_between h
  obtain ⟨A, ha⟩ := exists_represents a
  obtain ⟨B, hb⟩ := exists_represents b
  have pos := sub_pos.mpr ab
  refine ⟨_, _, cramp.sm ha (hb.sub ha) pos.ne', fun _ => cramp.raw_smooth ..,
    fun ht => cramp.left pos (ht.trans la.le),
    fun ht => cramp.right pos (by rw [add_sub_cancel]; exact br.le.trans ht), ?_, ?_⟩
  · intro _ _ hx hx'
    filter_upwards [ha.lt hb ab, hx'.lt ha (hx.trans_lt la)] with i hi hi' t ht
    exact (gt_mem_nhds (ht.trans_lt hi')).mono fun _ hs => cramp.raw_left (sub_pos.mpr hi) hs.le
  · intro _ _ hx hx'
    filter_upwards [ha.lt hb ab, hb.lt hx' (br.trans_le hx)] with i hi hi' t ht
    exact cramp.raw_right (sub_pos.mpr hi) (by rw [add_sub_cancel]; exact hi'.le.trans ht)

private lemma collect [Coupon] [Pillar] [FarApart] {A}
    (h : paid w A) (ha : a.Smooth) (he : EqOn w a.line dawn) :
    ∃ b : Leaf, b.Writes w ∧ b.Opens a := by
  obtain ⟨b, hb⟩ := arbitrary (h.reg Pillar.dial_ok.clock.sheet)
  obtain ⟨_, _, g⟩ := gate until_lt
  have sm := ha.sm.add (g.sm.smul (hb.sm.sub ha.sm))
  refine ⟨⟨_, _⟩, ⟨⟨sm, ?_⟩, ?_⟩, ?_⟩
  · filter_upwards [ha.smooth, hb.smooth] with i ia ib
    exact ia.add ((g.smooth i).smul (ib.sub ia))
  · intro t ht
    dsimp only
    rw [hb.eqn ht]
    rcases le_total 0.30 t with ht' | ht'
    · rw [g.one ht', one_smul, add_sub_cancel]
    · rw [he ⟨((dSpan_eq ▸ ht) : _ ∈ Icc _ _).1, ht'⟩, sub_self, smul_zero, add_zero]
  · filter_upwards [g.left le_rfl until_represents] with i hi t ht
    filter_upwards [hi t ht] with s hs
    rw [hs, zero_smul, add_zero]

/-- The narrow signal is zero even slightly before crossover ends:
flatness to all orders with uniform jet. -/
private lemma hush :
    ∃ c ∈ Ioo untilMark wideBegin, ∀ t, c ≤ t → mix t = 0 := by
  have b := Metric.ball_mem_nhds wideBegin
    (show 0 < (cap 210)⁻¹ from inv_pos.mpr (Real.exp_pos _))
  obtain ⟨s, hs, h⟩ := ((frequently_gt_nhds _).and_eventually b).exists
  have l := until_lt.trans (MixLaw.times.1.trans MixLaw.times.2.1)
  obtain ⟨c, hc, sub⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds
    (inter_mem (lt_mem_nhds l) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball'.mpr h))))
  refine ⟨c, ⟨(sub ⟨le_rfl, hc.le⟩).1, hc⟩, fun t ht => ?_⟩
  rcases le_total wideBegin t with hw | hw
  · exact MixLaw.wide hw
  · exact MixLaw.reg.taylor_zero isOpen_univ
      (fun _ _ => (MixLaw.jet _).mono_set (fun _ => mem_closedBall_zero_iff.mp))
      (subset_univ _) ((dist_eq_norm t s).symm.trans_lt (sub ⟨ht, hw⟩).2)
      ((lt_mem_nhds hs).mono fun _ ht => MixLaw.wide ht.le)

private lemma clear [Coupon] [Theme] [Mist] [Downbeat] [Repinning.Base]
    {x} (mute : Mute (Pack.J x) startup) (h : b.Writes (Text.trial x))
    (ho : b.Opens opening) :
    ∃ b : Leaf, b.Writes (Text.trial x) ∧ b.Opens opening ∧ b.Clear := by
  obtain ⟨c, hc, hz⟩ := hush
  obtain ⟨_, _, f⟩ := gate hc.2
  obtain ⟨_, _, g⟩ := gate (Slot.phi_zero.symm.trans_lt (Slot.phi_strictMono startup_pos))
  have sm := (((SMRepOn.const Represents.one).sub f.sm).smul h.sm.fst).prodMk
    (h.sm.snd.fst.prodMk (g.sm.smul h.sm.snd.snd))
  refine ⟨⟨_, _⟩, ⟨⟨sm, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · filter_upwards [h.smooth] with i hi
    exact ((contDiff_const.sub (f.smooth _)).smul hi.fst).prodMk
      (hi.snd.fst.prodMk ((g.smooth _).smul hi.snd.snd))
  · intro t ht
    dsimp only
    rw [h.eqn ht]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · rcases le_total t c with ht' | ht'
      · rw [f.zero ht', sub_zero, one_smul]
      · simp [Text.trial, Text.lines, hz _ ht']
    · rcases le_total (Slot.phi startup) t with ht' | ht'
      · rw [g.one ht', one_smul]
      · simp [Text.trial, Text.lines, mute.child_eq_zero ht']
  · filter_upwards [ho, f.left hc.1.le until_represents] with i io iz t ht
    filter_upwards [io _ ht, iz _ ht] with s e z
    rw [e, z]
    simp [opening]
  · intro r R hr hR
    filter_upwards [f.right hr hR] with i hi t ht
    rw [hi _ ht, sub_self, zero_smul]
  · filter_upwards [g.left le_rfl Represents.one] with i hi t ht
    rw [(hi _ ht).eq_of_nhds, zero_smul]

end Leaf

end

/-!
## Pricing impressions

This section gives a criterion for paying a Print bill, convenient
because

* it's additive with ultrametric price;
* the sharp spatial bounds come for free from the real ones;
* regularity, support and solenoidality are tested on representatives.

Thus in practice we will only need arc pricing and the representative
estimates for each constituent of a Print. A mixed-derivative
tameness check can also be left at the level of smooth representation.

-/

section

open RankOneShear
open Real (exp)

omit p in
lemma wakes_col {T} (h : Ev i, T i ∈ PhysicalCascade.wakes i) :
    ∃ t ∈ Guard.dSpan, Represents T t :=
  Guard.dStart_represents.capture_Icc Slot.represents_physLast h

private lemma cube_fee {v : Reels}
    (h : TameOn (fun i => uncurry (v i)) (univ : Set (𝓡 × Ear))) (k : ℕ) :
    ∃ d : ℝ, Ev i, JetBoundOn k 1 1 (uncurry (v i))
      (PhysicalCascade.wakes i ×ˢ perBox (P i)) (scalePower d i) := by
  by_contra! hn
  obtain ⟨z, hz⟩ := saturation_decreasing (fun n i z =>
      z ∈ PhysicalCascade.wakes i ×ˢ perBox (P i) ∧
      ¬ JetBoundAt k 1 1 (uncurry (v i)) z (scalePower n i))
    (fun _ _ l i z bad => ⟨bad.1, fun j => bad.2 (j.weaken (scalePower_mono (by gcongr) i))⟩)
    (fun n => (hn n).mono fun i hi => by
      by_contra! hh
      exact hi (fun _ hm => hh _ hm))
  obtain ⟨t, _, ht⟩ := wakes_col ((hz 0).mono fun _ e => e.1.1)
  have g : (fun i => (z i).2) ≼ P :=
    Growth.of_le_scalePower ((hz 0).mono fun _ e =>
      (norm_le_of_mem_perBox_three (scalePower_pos ..).le e.1.2).trans
        (mul_le_of_le_one_left (scalePower_pos ..).le (by norm_num)))
  obtain ⟨d, j⟩ := h.jetOn trivial (ht.prod (represents_realiz g.polyGrowth)) k
  obtain ⟨m, hm⟩ := exists_nat_gt d
  obtain ⟨i, jj, e⟩ := (j.and (hz m)).exists
  exact e.2 ((jj (z i) (Metric.mem_closedBall_self (scalePower_pos ..).le)).weaken
    (scalePower_mono hm.le i))

open Raw (Casts casing)

private lemma room [FarApart] : Ev i, casing i < P i / 2 := by growth

lemma mixed_fee [FarApart] {u v : Reels}
    (h : TameOn (fun i => uncurry (u i)) (univ : Set (𝓡 × Ear)))
    (casts : Ev i, ∀ t, Casts i (u i t) (v i t)) (k : ℕ) :
    ∃ d : ℝ, Ev i, ∀ t ∈ PhysicalCascade.wakes i, ∀ x,
      JetBoundAt k 1 1 (uncurry (v i)) (t, x) (scalePower d i) := by
  obtain ⟨d, f⟩ := cube_fee h k
  refine ⟨d, ?_⟩
  filter_upwards [casts, f, room] with i casts hj fit t ht x
  obtain ⟨m, hm⟩ := exists_shift_mem_perBox (show 0 < P i from scalePower_pos ..) x
  have he : uncurry (v i) =ᶠ[𝓝 (t, x)] fun z => uncurry (u i) ((0, perShift (P i) m) + z) := by
    filter_upwards [continuousAt_snd (eventually_periodize_shift (E := R3)
      (scalePower_pos ..) fit hm)] with z hz
    rw [add_comm]
    simpa [uncurry, (casts _).per] using hz _ (casts z.1).supp
  apply JetBoundAt.congr _ he
  apply JetBoundAt.shift
  rw [add_comm]
  exact hj _ ⟨by simpa, hm⟩

namespace Print

instance : Add Print := ⟨fun f g => ⟨f.wind + g.wind, f.per + g.per⟩⟩

abbrev width (i) := (PhysicalCascade.big 23 i)⁻¹

structure Negative (i : ℕ) (u v : ℝ → Raw.Field) (A : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry u)
  casts (t) : Casts i (u t) (v t)
  fee {t} : t ∈ PhysicalCascade.wakes i → G2 (width i) (u t) A

variable [Coupon]

def Fares (f : Movie) (A : ℝ) :=
  ∀ s : Strip, s.center ∈ Guard.dSpan → s.width ∈
    dial.width s.center → s.I ⊆ Guard.dSpan → Priced s f A

structure Credit (w : Print) (c : ℝ) : Prop where
  backing : ∃ u, FieldRep u w.wind ∧ ∀ b : ℝ, c < b →
    (Ev i, Negative i (u i) (w.per i) (scalePower b i))
  fares : Fares w.wind (exp c)

section
omit [Coupon]
variable {i : ℕ} {u v r s : ℝ → Raw.Field} {A B C : ℝ}

namespace Negative

private lemma diff (h : Negative i u r A) (t) : Differentiable ℝ (u t) :=
  (h.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

private lemma compact (h : Negative i u r A) (t) : HasCompactSupport (u t) :=
  .of_support_subset_isCompact (isCompact_closedBall ..) (h.casts t).supp

private lemma add (h : Negative i u r A) (g : Negative i v s B) (l : A + B ≤ C) :
    Negative i (u + v) (r + s) C where
  smooth := h.smooth.add g.smooth
  casts t := {
    sol := by
      funext x
      rw [Pi.add_apply, coordDivergence_op.add_pi (h.diff t x)
        (g.diff t x), (h.casts t).sol, (g.casts t).sol]
      exact add_zero _
    supp := (support_add _ _).trans (union_subset (h.casts t).supp (g.casts t).supp)
    per := by simp [(h.casts t).per, (g.casts t).per,
      periodize_add (scalePower_pos ..) (h.compact t) (g.compact t)]
  }
  fee ht k := ((h.fee ht k).add (g.fee ht k)).weaken l

private lemma roll (h : Negative i u r A) (fit : casing i < P i / 2) : Roll i r A := by
  have supp t := (h.casts t).supp
  have pos : 0 < P i := scalePower_pos ..
  rw [funext fun t => (h.casts t).per]
  exact {
    smooth := periodize_contDiff_joint pos fit supp h.smooth
    per _ := isPer_periodize _ _
    sol t := by rw [coordDivergence_periodize pos fit (supp t), (h.casts t).sol, periodize_zero]
    price k {_} ht := JetBoundOn.periodize (hj := (h.fee ht k)) pos fit (supp _)
  }

end Negative
end

variable {a b : Print} {c d : ℝ}

lemma Credit.mono (h : a.Credit c) (l : c ≤ d) : a.Credit d := by
  obtain ⟨u, hu, t⟩ := h.backing
  exact ⟨⟨u, hu, fun _ r => t _ (l.trans_lt r)⟩,
    fun s x y i z => (h.fares s x y i z).mono (Real.exp_le_exp.mpr l)⟩

lemma Credit.add (h : a.Credit c) (g : b.Credit c) : (a + b).Credit c where
  backing := by
    obtain ⟨u, hu, f⟩ := h.backing
    obtain ⟨v, hv, g⟩ := g.backing
    refine ⟨u + v, hu.add hv, fun d l => ?_⟩
    obtain ⟨e, x, y⟩ := exists_between l
    have le := ((Growth.refl _).add (Growth.refl _)).lt_scalePower y
    filter_upwards [f _ x, g _ x, le] with i hi hj hk
    exact hi.add hj ((le_abs_self _).trans hk.le)
  fares := fun s x y i z => (h.fares s x y i z).add_same (g.fares s x y i z)

omit [Coupon] in
private lemma spatial {u} (hu : FieldRep u a.wind)
    (f : Ev i, Negative i (u i) (a.per i) (scalePower d i)) {t} (ht : t ∈ Guard.dSpan) (x) :
    JetBound {v | ‖v‖ ≤ printWidth⁻¹} (a.wind t) x (exp d) := by
  obtain ⟨T, h, r⟩ := Guard.dStart_represents.hit_Icc Slot.represents_physLast
    ((Guard.dStart_represents.lt Slot.represents_physLast
      ((by norm_num [Guard.dStart] : Guard.dStart ≤ 1).trans_lt Slot.one_lt_last)).mono
      fun _ h => h.le) ht
  have s : SMRep (fun i => u i (T i))
      (fun y : Ear => CEu.ofVc (a.wind t y.toVc)) :=
    hu.comp ((SMRepOn.const r).prodMk SMRepOn.id) (mapsTo_univ _ _)
  have j : JetBound {v | ‖v‖ ≤ printWidth⁻¹}
      (fun y : Ear => CEu.ofVc (a.wind t y.toVc)) (CEu.ofVc x) (exp d) := by
    rw [show printWidth⁻¹ = exp (-p.B 23) by rw [Real.exp_neg]]
    refine (SMRepOn.cjet_iff_jetAt s isOpen_univ trivial (represents_reprSeq _) 2).mpr fun k b l => ?_
    rw [scalePower_neg]
    filter_upwards [f, h] with i hi hw
    exact (hi.fee hw k _ trivial).weaken (scalePower_mono l.le i)
  exact ⟨(hu.reg.after ((RegularOn.const t).prod RegularOn.id)).regAt univ_mem, j.bound⟩

lemma Credit.bill [FarApart] (h : a.Credit c) (l : c < d) : a.Bill dial d := by
  obtain ⟨u, hu, f⟩ := h.backing
  have e := f d l
  have plays := e.mono fun _ hi => hi.casts
  refine ⟨hu.reg, ?_, hu.sol (plays.mono fun _ hi t => (hi t).sol), spatial hu e,
    (h.mono l.le).fares, (e.and room).mono fun _ hi => hi.1.roll hi.2,
    mixed_fee hu.tameOn plays, ?_⟩
  · intro t _ x hx
    obtain ⟨T, r⟩ := exists_represents t
    obtain ⟨X, s⟩ := exists_represents (CEu.ofVc x)
    have m := sharp_gt s (represents_cpowN (p.S 218.5))
      (by rw [norm_cpowN]; exact lt_trans (by tfast) hx)
    refine ((hu.plays r (show VRep X x from s)).congr ?_).eq VRep.zero
    filter_upwards [plays, m] with i hi hm
    exact of_not_not fun h => hm.not_ge (mem_closedBall_zero_iff.mp ((hi _).supp h))
  · intro T t Y y r s hy
    have m : Ev i, ‖Y i‖ < P i / 2 :=
      sharp_lt (show Represents Y (CEu.ofVc y) from s) ((represents_cpowN _).div
        (show Represents (fun _ => 2) (2 : 𝓡) from Represents.natCast _) (by norm_num))
        (fun _ => half_pos (scalePower_pos ..))
        (by simpa [norm_div, norm_cpowN])
    refine (hu.plays r s).congr ?_
    filter_upwards [plays, m, room] with i hi hm fit
    rw [(hi _).per, periodize_of_norm (scalePower_pos ..) (hi _).supp (by linarith)]

end Print

variable [Coupon] [Pillar] [FarApart]

open Print

lemma fares_of_lineExtensionBound {f : Movie} {A : ℝ}
    (h : ∀ x, ∃ g, LineExtensionBound dial.clock g A ∧
    EqOn g (fun t => f t x) Guard.dSpan) : Fares f A := by
  intro s hs hw hi x
  obtain ⟨g, r, e⟩ := h x
  refine (r.clock_fare Pillar.dial_ok.clock (span_hours hs) hw).congr fun u hu => ?_
  simp only [mul_comm u]
  exact (e (hi ⟨u, hu, rfl⟩)).symm

lemma lineExtensionBound_line {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] {f : Y → AsymptoticVector3} (h : Regular f) {A r : ℝ}
    (hj : ∀ y, JetBound {v | ‖v‖ ≤ r} f y A)
    (a b : Y) (l : sharpMargin * ‖b‖ ≤ r) :
    LineExtensionBound dial.clock (fun t : 𝓡 => f (a + t • b)) A := by
  refine lineExtensionBound_easy
    (h.after ((RegularOn.const a).add (RegularOn.id.smul (.const b)))) (fun t => ?_) le_rfl
  refine (hj _).comp_affine a (ContinuousLinearMap.toSpanSingleton 𝓡 b) fun v hv => ?_
  exact (norm_smul_le v b).trans ((mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans l)

namespace Down

open Downbeat
variable [Downbeat]

def page : Print := ⟨pulse, per⟩

lemma credit [Ready] : page.Credit (p.S 211.6) where
  backing := by
    refine ⟨V, cheap.1, fun b l => ?_⟩
    filter_upwards [band] with i hd
    have s := hd.spool
    have w : width i ≤ (price i)⁻¹ :=
      inv_anti₀ (scalePower_pos ..) (scalePower_mono (by separate) i)
    have le := scalePower_mono l.le i
    exact ⟨s.jet.smooth, hd.casts, fun _ => (s.jet.slice s.width.le _).mono w le⟩
  fares := by
    refine fares_of_lineExtensionBound fun x =>
      ⟨_, lineExtensionBound_line cheap.1.reg cheap.2 (0, x) (1, 0) ?_, fun t _ => ?_⟩
    · simp; tfast
    · simp [page]

end Down

end

/-! ## Publishing -/

open Slot Aperture Basin Louver Print
open Real (exp)

/-- The moving vent position. -/
def anchor (t : 𝓡) : Position := (1, Slot.center t)
def hook (i : ℕ) (t : ℝ) : Raw.Position := (1, FrameRegistration.Raw.center i t)

lemma hook_sm : SMRep hook anchor :=
  (SMRepOn.const Represents.one).prodMk
    (((SMRepOn.const Represents.one).sub SMRepOn.id).smul (.const PhysicalCascade.Home.boost))

section
variable [Louver]

variable [Vent]

def regular (a : Aperture) (l : Line) (r : RepresentativeSequence (ℝ → HighJet)) : Print :=
  ⟨fun t => Vent.flatReg a (l t), fun i t => perKey a high i (r i t)⟩

def piercing (l : Line) (r : RepresentativeSequence (ℝ → HighJet)) : Print :=
  ⟨fun t => Vent.flatPole (anchor t) (l t),
    fun i t => (spout i).pole (hook i t) (r i t)⟩

def narrate (t : 𝓡) (j : Trio FieldsAt) :=
  Vent.flatReg narrow j.1 + Vent.flatReg wide j.2.1 + Vent.flatPole (anchor t) j.2.2

def voice (i : ℕ) (t : ℝ) (j : Trio HighJet) :=
  (spout i).reg narrow high j.1 + (spout i).reg wide high j.2.1 +
    (spout i).pole (hook i t) j.2.2

namespace Leaf

def plain (a : Leaf) : Print :=
  ⟨fun t => narrate t (a.line t), fun i t => voice i t (a.reel i t)⟩

omit p [Vent] [Louver] in
private lemma same {u v : Print} (h : u.wind = v.wind) (g : u.per = v.per) : u = v := by
  cases u; cases v; congr

variable (a b : Leaf)

lemma plain_sub : a.plain - b.plain = (a - b).plain := by
  apply same
  · funext t
    change narrate _ _ - narrate _ _ = narrate _ (a.line t - b.line t)
    unfold narrate
    rw [Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub,
      map_sub, map_sub, map_sub, sub_add_sub_comm, sub_add_sub_comm]
  · funext i t
    change ⇑(voice i t _ - voice i t _) = ⇑(voice i t (a.reel i t - b.reel i t))
    unfold voice
    rw [Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub,
      map_sub, map_sub, map_sub, sub_add_sub_comm, sub_add_sub_comm]

variable [Downbeat]

def full (a : Leaf) := Down.page + a.plain

lemma full_sub : a.full - b.full = (a - b).plain := by
  rw [← plain_sub]
  exact same (add_sub_add_left_eq_sub _ _ _) (add_sub_add_left_eq_sub _ _ _)

end Leaf
end

abbrev net (c : ℝ) := p.B 20 + c

section
variable [Coupon]

private structure Signal (l : Line) (r : RepresentativeSequence (ℝ → HighJet)) (c : ℝ) : Prop where
  sm : SMRep r l
  smooth : Ev i, ContDiff ℝ ∞ (r i)
  value : ∃ w, LineExtensionBound dial.clock w (exp c) ∧ EqOn l w Guard.dSpan

variable {l : Line} {r : RepresentativeSequence (ℝ → HighJet)} {c : ℝ}

private lemma Signal.ticket (h : Signal l r c)
    {d} (hd : net c < d) :
    Ev i, ∀ t ∈ PhysicalCascade.wakes i, PhysicalCascade.big 20 i * ‖r i t‖ ≤ scalePower d i := by
  refine holds_all.mpr fun T => holds_imp.mpr fun ht => ?_
  obtain ⟨t, x, s⟩ := wakes_col ht
  obtain ⟨w, g, e⟩ := h.value
  have b := h.sm.repOn trivial s
  have u := b.norm_le_exp_iff.mp (e x ▸ g.bound (span_hours x))
  have a := ((Growth.refl (PhysicalCascade.big 20)).mul_scalePower u.mag).lt_scalePower hd
  exact a.mono fun _ v => (le_abs_self _).trans v.le

private lemma Signal.fares [Pillar] [FarApart] (h : Signal l r c)
    (F : 𝓡 → FieldsAt →ₗ[𝓡] AsymptoticVector3 → AsymptoticVector3)
    (hf : ∀ k, ‖k‖ ≤ 1 → ∀ x, LineExtensionBound dial.clock (fun t => F t k x) (tier 20)) :
    Fares (fun t => F t (l t)) (exp (net c)) := by
  obtain ⟨w, g, e⟩ := h.value
  rw [net, Real.exp_add]
  refine fares_of_lineExtensionBound fun x => ?_
  let L (t) : FieldsAt →L[𝓡] AsymptoticVector3 :=
    ((LinearMap.proj x).comp (F t)).toContinuousLinearMap
  exact ⟨_, g.moving L (fun k hk => hf k hk x), fun t ht => by dsimp; rw [e ht]; rfl⟩

section
omit [Coupon]
variable [Louver] [FarApart]

variable {i : ℕ} {f : ℝ → HighJet} {A : ℝ}
variable (hf : ContDiff ℝ ∞ f)
  (ticket : ∀ t ∈ PhysicalCascade.wakes i, PhysicalCascade.big 20 i * ‖f t‖ ≤ A)
include hf ticket

private lemma negative_reg (hi : (spout i).Good) (a) :
    Negative i (fun t => (spout i).flatReg a (f t)) (fun t => perKey a high i (f t)) A where
  smooth := (Rack.smooth _ (fun j => (hi.flat_reg a j).jet.smooth)).comp
    ((hf.comp contDiff_fst).prodMk contDiff_snd)
  casts _ := hi.roll_reg a high _
  fee ht := (hi.flat_reg a _).jet.mono
    (inv_anti₀ (scalePower_pos ..) (scalePower_mono (by separate) i))
    ((mul_le_mul_of_nonneg_right
      (scalePower_mono (by separate) i) (norm_nonneg _)).trans (ticket _ ht))

private lemma negative_pole (hi : (spout i).Good) :
    Negative i (fun t => (spout i).flatPole (hook i t) (f t))
      (fun t => (spout i).pole (hook i t) (f t)) A where
  smooth :=
    have s : ContDiff ℝ ∞ (hook i) := by unfold hook FrameRegistration.Raw.center; fun_prop
    (Rack.smooth (tube i) (fun j => (hi.flat_pole j).jet.smooth)).comp
      ((hf.comp contDiff_fst).prodMk ((s.comp contDiff_fst).prodMk contDiff_snd))
  casts _ := hi.roll_pole _ _
  fee ht := ((hi.flat_pole _).jet.slice (inv_pos.mpr (scalePower_pos ..)).le _).mono
    (inv_anti₀ (scalePower_pos ..) (scalePower_mono (by separate) i))
    ((mul_le_mul_of_nonneg_right
      (scalePower_mono (by separate) i) (norm_nonneg _)).trans (ticket _ ht))

end

variable [Pillar] [FarApart] [Louver] [Oiled] [Vent] [Tracks]

private lemma key_credit (h : Signal l r c) (a) : (regular a l r).Credit (net c) := by
  have hm := (h.sm.comp (SMRepOn.id (X := 𝓡 × Ear)).fst
    (mapsTo_univ _ univ)).prodMk SMRepOn.id.snd
  have k := Tracks.flat_reg a
  refine ⟨⟨fun i t => (spout i).flatReg a (r i t),
    k.record.comp hm (mapsTo_univ _ _), fun d hd => ?_⟩,
    h.fares (fun _ => Vent.flatReg a) (fun j hj x => ?_)⟩
  · filter_upwards [h.smooth, h.ticket hd, Oiled.good] with i hi hi' hi''
    exact negative_reg hi hi' hi'' a
  · exact (LineExtensionBound.const _ _).mono ((k.jet j x).norm.trans
      ((mul_le_of_le_one_right (by tfast) hj).trans (by tfast)))

private lemma pole_credit (h : Signal l r c) : (piercing l r).Credit (net c) := by
  have hm := ((h.sm.prodMk hook_sm).comp
    (SMRepOn.id (X := 𝓡 × Ear)).fst (mapsTo_univ _ univ))
  have s := hm.fst.prodMk (hm.snd.prodMk SMRepOn.id.snd)
  have k := Tracks.flat_pole
  refine ⟨⟨fun i t => (spout i).flatPole (hook i t) (r i t),
    k.record.comp s (mapsTo_univ _ _), fun d hd => ?_⟩,
    h.fares (fun t => Vent.flatPole (anchor t)) (fun j hj x => ?_)⟩
  · filter_upwards [h.smooth, h.ticket hd, Oiled.good] with i hi hi' hi''
    exact negative_pole hi hi' hi''
  · have hr : Regular _ := k.press.reg.after ((RegularOn.const j).prod RegularOn.id)
    let b : Position × AsymptoticVector3 := ((0, -Slot.boost), 0)
    have hl : sharpMargin * ‖b‖ ≤ (tier 20)⁻¹ := by
      simp [b, Slot.norm_boost]
      tfast
    exact ((lineExtensionBound_line hr (fun z => k.jet j z.1 z.2) ((1, Slot.boost), x) b hl).mono
      (mul_le_of_le_one_right (by tfast) hj)).congr fun t _ => by
        simp [anchor, Slot.center, add_smul, b, sub_eq_add_neg]

lemma Leaf.Writes.credit {a : Leaf} {w} (h : a.Writes w) (g : paid w (exp c)) :
    a.plain.Credit (net c) := by
  have n := key_credit
    ⟨h.sm.fst, h.smooth.mono fun _ hi => hi.fst,
      _, g.fst, fun _ ht => congrArg Prod.fst (h.eqn ht)⟩ narrow
  have v := key_credit
    ⟨h.sm.snd.fst, h.smooth.mono fun _ hi => hi.snd.fst,
      _, g.snd.fst, fun _ ht => congrArg (·.2.1) (h.eqn ht)⟩ wide
  have o := pole_credit
    ⟨h.sm.snd.snd, h.smooth.mono fun _ hi => hi.snd.snd,
      _, g.snd.snd, fun _ ht => congrArg (·.2.2) (h.eqn ht)⟩
  exact (n.add v).add o

lemma Leaf.Writes.seal [Downbeat] [Downbeat.Ready] {a : Leaf} {w}
    (h : a.Writes w) (g : paid w (tier 299)) : a.full.Seal dial :=
  ((Down.credit.mono (by separate)).add (h.credit g)).bill (by separate)

end

/-! ### The trial book -/

section
open Leaf
variable [Louver] [Vent]

omit [Vent] in
lemma blank_voice (i t) : voice i t 0 = 0 := by simp [voice]

lemma Leaf.Opens.quiet {a : Leaf} (h : a.Opens 0) :
    Ev i, ∀ t ≤ untilTime i, a.plain.per i t = 0 := by
  filter_upwards [h] with i hi t ht
  change ⇑(voice _ _ _) = _
  have q : a.reel i t = 0 := (hi _ ht).eq_of_nhds
  rw [q, blank_voice]
  rfl

variable [Downbeat]

lemma Leaf.Opens.theme [Theme] {a : Leaf} (h : a.Opens opening) :
    Ev i, ∀ t ≤ untilTime i, a.full.per i =ᶠ[𝓝 t] Theme.phrase i := by
  filter_upwards [h] with i hi t ht
  filter_upwards [hi _ ht] with z hz
  change Down.per i z + ⇑(voice _ _ _) = _
  rw [hz]
  simp [opening, voice]
  rfl

open Text

/-- Recovering scores of the trial book prints. -/
class Edition [Coupon] [Mist] [Repinning.Base] [Cloud] [TrajectoryColumnBounds] : Prop where
  base : ∃ a : Leaf, home = a.full ∧ a.Writes nominal
  arm {x} : Stamp x → ∃ a : Leaf, TrajectoryColumnBounds.trial x = a.full ∧ a.Writes (trial x) ∧ a.Clear
  turn (c) : ∃ a : Leaf, TrajectoryColumnBounds.turn c = a.plain ∧ a.Writes (turn c)
  panel (c) : ∃ a : Leaf, TrajectoryColumnBounds.panel c = a.plain ∧ a.Writes (panel c)

end

open Text Leaf

omit [Scale] p in
theorem publish [HarmColShift] :
    WStep (FarApart Pillar Downbeat.Ready Theme.Schedule Mist.Prices Oiled Tracks)
      (Cloud TrajectoryColumnBounds Edition Theme.Prologue : TrajectoryColumnBounds.Prices) := by
  filter_upwards with p
  intros

  -- Collect scores.
  obtain ⟨n, hn, o⟩ := collect Credits.nom opening_smooth Credits.dawn_nom
  choose s hs os using fun c => collect (Credits.shift c) smooth_zero (Credits.quiet c)
  choose u hu using fun c => arbitrary ((Credits.sleeve c).reg Pillar.dial_ok.clock.sheet)
  have arm {x} (h : Stamp x) : ∃ a : Leaf, a.Writes (trial x) ∧ a.Opens opening ∧ a.Clear := by
    obtain ⟨b, hb, op⟩ := collect (Credits.arm h) opening_smooth (Credits.early h)
    exact clear (Mist.stamp_fee h).mute hb op
  let : Nonempty Leaf := ⟨0⟩
  choose! a ha oa ca using fun x h => arm (x := x) h

  -- Publish.
  let sky : Cloud := ⟨n.full.wind, n.full.per⟩
  let book : TrajectoryColumnBounds := ⟨fun x => (a x).full, fun c => (s c).plain, fun c => (u c).plain⟩
  refine ⟨sky, book, ⟨⟨n, rfl, hn⟩, fun h => ⟨_, rfl, ha _ h, ca _ h⟩,
    fun c => ⟨s c, rfl, hs c⟩, fun c => ⟨u c, rfl, hu c⟩⟩, ⟨o.theme⟩, ?_⟩

  -- Pay for the prints, including prices of differences.
  have tiny {a : Leaf} {w} (h : a.Writes w) (g : paid w Repinning.bias) : a.plain.Tiny dial := by
    rw [show Repinning.bias = exp (-p.B 1007) by rw [Real.exp_neg]] at g
    exact (h.credit g).bill (by separate)
  exact {
    basis := hn.seal Credits.nom
    arm h := (ha _ h).seal (Credits.arm h)
    drop {x} h := (full_sub (a x) n).symm ▸
      (((ha _ h).sub hn).credit (Credits.drop h)).bill (by separate)
    sharp := (full_sub (a ideal) n).symm ▸ tiny ((ha _ Pillar.stamp).sub hn) Credits.tiny
    tangent c := ((hs c).credit (Credits.shift c)).bill (by separate)
    sleeve c := ((hu c).credit (Credits.sleeve c)).bill (by separate)
    saving c := (plain_sub ..).symm ▸ tiny ((hs c).sub (hu c)) (Credits.saving c)
    match_arm h := by
      filter_upwards [o.theme, (oa _ h).theme] with i hi he t ht
      exact ((he _ ht).trans (hi _ ht).symm).eq_of_nhds
    dawn c := (os c).quiet
  }

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
