module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident.SignalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentEdge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFlashInputs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistPrint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPatchSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Wider
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterPrintedLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusCodeSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePhoto
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamResponseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Board
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEventAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFitOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendGlyph
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

/-!
# The response to a single glyph

The final printing gate is linear (modulo negligible) at ideal flash level; this is
how one controls all monomial/Fourier inputs with a single table.
We need more than linearity: it localizes to the ray label to
high precision, and has the cost and polarization estimates
ensuring a nonvanishing leading coefficient.

Here we include the propagation to and through the printing
region. The 'signal' includes pulling tensor components to
centered coordinates.

Send.8. Main results in
`Lamp.OK` (given a printing row):
* `sym`, `sharp` (cap and cost, helicities) for signals;
* linearity (`add`, `smul`), locality (`silent`) and sync for readings;
* charging principle and coefficient bounds (`table`, `read`);
* Taylor expansion (`truncate`).
The latter for both the value and derivative parts of the reading.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident

set_option autoImplicit false

noncomputable section

open scoped Dominance Price VDom

open Fifth Fifth.Canon
open Filter Topology
open scoped ContDiff Accelerate FastAdditive

/-- Setup for the last response of a single beam in a printing patch. -/
class Optics [Epoch] : Prop where
  edge : EdgeKit
  flash : FlashKit
  inputs : FlashInputs
  layout : Printers
  twist : PrintTwist
  beam : BeamOK
  patch : PatchKit
  print : PrintedLaw
  bus : BusCode
  photo : ProbeGeometry

attribute [scoped instance] Optics.edge Optics.flash Optics.inputs Optics.layout
  Optics.twist Optics.beam Optics.patch Optics.print Optics.bus Optics.photo

-- Uniform setup in proofs, including explicit Ladder assumption for price.
-- Purely auxiliary lemmas are usually factored out.

set_option linter.unusedSectionVars false
variable [Epoch] [Ladder]

/-! ## Input bundles and wide patch -/

/-- Wider than the final print patch; can renew estimates even at cap z here. -/
abbrev Wide (x : ℋ (X 4)) := K.Bd (-z) x

lemma wide {x : ℋ (X 4)} (hx : World x) : Wide x :=
  Scale.Bd.mono hx (by price)

omit [Ladder] in
lemma Wide.step {x y : ℋ (X 4)} (hx : Wide x) {d : ℝ} (hd : z ≤ d)
    (hy : K.Bd (-d) (y - x)) : Wide y :=
  Ret.nearby hx hy (by price)

lemma Wide.label_step [Optics] {x y : ℋ (X 4)} (hx : Wide x)
    {f : ℋ Fibre} (hf : Ev (f ∈ fibres)) {w : ℝ} (hw : z ≤ w)
    (hy : K.Bd (-w) (y - x)) :
    K.Bd (-w) (printY f y - printY f x) :=
  (hy.wander_lip fun _ h => (EdgeKit.wide hf (hx.step hw h)).sym.drift).mono (by price)

abbrev ValidLeaf (u : ℋ Lamp) := Ev (u.f ∈ fibres)

namespace Lamp

def Tip (u : ℋ Lamp) : Prop :=
  Ev (flashUses u.f u.fast = true) → Bus.Tip (driveSock u.f.spout) u.drive

/-- Budgets for the lamp. For glyphs of cap d; drive cost parameter r;
overhead B in growth exponent. Last alternative: the sharp regime. -/
structure OK (u : ℋ Lamp) (d r B : ℝ) : Prop where
  leaf : ValidLeaf u
  lo : z ≤ d
  hi : d ≤ flashTop
  lf : LFGood z 1.008 u.v.lf
  drive : K.Rapid (d - a) r u.drive
  cost : 5.001 - min r 0 ≤ B ∨ (Tip u ∧ 0.003 ≤ B)

end Lamp

variable {u : ℋ Lamp} {d d' c r B : ℝ} {x : ℋ (X 4)} {J : ℋ Glyph}

lemma top : z ≤ flashTop := by unfold flashTop; price
lemma top051 : flashTop ≤ 0.051 := by unfold flashTop; price

omit [Ladder] in
lemma Lamp.out_eq [Cur] (u : Lamp) (J : Glyph) (x : X 4) :
    u.out J x = centerMap u.f.sender u.k x (u.emit J (u.φ x)) :=
  centerCT_eq _ _ _ _

variable [Optics]

lemma ValidLeaf.patch (hf : ValidLeaf u) : PatchLaw u.f u.k u.last :=
  PatchKit.law hf _

lemma ValidLeaf.offset (hf : ValidLeaf u) (hx : Wide x) :
    K.Bd (-z) (u.φ x - u.last.loc) := by
  apply ((EdgeKit.wide hf hx).offset u.k).congr
  evt [Photo.data] with hp
  congr 1
  change _ = event (.print u.f.sender) u.k
  rw [event_print, ← hp.from_shift, zero_add]

lemma ValidLeaf.view (hf : ValidLeaf u) (hx : Wide x) :
    (Cell.view u.last).has (u.φ x) :=
  (Cell.contact_near (.all rfl) hf.patch.has (by price) (hf.offset hx)).view hf.patch.has

lemma ValidLeaf.birth (hf : ValidLeaf u) :
    Ev (u.last.birthEp u.f.port = u.k) := by
  evt [fibre_prints hf] with hp
  rw [Cell.birthEp, Board.shift_of_print hp.2, sub_zero, ite_self]
  rfl

lemma ValidLeaf.cut (hf : ValidLeaf u) (hx : Wide x) :
    Ev ((u.last.inCut (u.last.port u.f.gate)).label (u.φ x) = H.val • printY u.f x) := by
  evt [hf.birth, hf.patch.port, (EdgeKit.wide hf hx).labels u.k] with h hp he
  rw [hp, RayCut.label, RayCut.tube]
  change toLocal u.f.port (.print _) ((duct u.f.port (u.last.birthEp u.f.port)).labels _) = _
  rw [toLocal, h, he]
  split <;> rfl

namespace Lamp.OK

lemma widen (h : OK u d r B) (lo : d ≤ d') (hi : d' ≤ flashTop) : OK u d' r B :=
  { h with lo := h.lo.trans lo, hi := hi, drive := h.drive.mono (by price) le_rfl }

lemma soft (h : OK u d r B) (lo : z ≤ d') : LFGood d' 1.008 u.v.lf :=
  h.lf.mono le_rfl lo le_rfl

lemma softer (h : OK u d r B) (lo : z ≤ d') : LFGood d' 1.001 u.v.lf :=
  h.lf.mono le_rfl lo (by price)

lemma beam (h : OK u d r B) : BeamLF 0.051 u.v.lf :=
  ⟨⟨by price, le_rfl⟩, h.softer (by price)⟩

lemma flash (h : OK u d r B) : FlashLaw u.f u.fast u.k :=
  FlashKit.law h.leaf _ _

lemma response (h : OK u d r B) :
    Cell.ResponseLaw u.last u.f.gate 1 0.051 :=
  Cell.responseLaw h.leaf.patch.ok h.leaf.patch.input .one _

lemma data (h : OK u d r B) (hj : Glyph.Good d c J) :
    FlashData d r c u.v.lf u.drive J :=
  ⟨h.lo, h.hi, h.soft h.lo, h.drive, hj⟩

lemma rapid (h : OK u d r B) (hj : Glyph.Good d c J) :
    K.Rapid (d-a) (c + min r 0 - 0.0002) (u.trace J) :=
  h.flash.rapid (h.data hj)

lemma coarse (h : OK u d r B) (hj : Glyph.Good d c J) :
    K.Rapid (0.051-a) (c + min r 0 - 0.0002) (u.trace J) :=
  (h.rapid hj).mono (by price only [h.hi.trans top051]) le_rfl

lemma twist (h : OK u d r B) (hj : Glyph.Good d c J) :
    PrintRespLaw u.last d u.v.lf u.f.gate (u.trace J) :=
  PrintTwist.resp h.leaf.patch.input ⟨h.lo, h.hi.trans top051⟩ (h.softer h.lo) (h.rapid hj)

/-- Moderate symbol bounds (prior to sharpening the order). -/
lemma initial (h : OK u d r B) (hj : Glyph.Good d c J) :
    ∃ s, ∀ x : ℋ (X 4), Wide x → K.Sym d s (u.out J) x := by
  obtain ⟨s, hs⟩ := (h.twist hj).cap
  refine ⟨s, fun x hx => Wider.pull_sym _ _ h.lo ?_⟩
  exact View.Band.bare_sym (d := Cell.view u.last) hs (by price only [h.lo]) _ (h.leaf.view hx)

lemma row (h : OK u d r B) (ht : Tip u) (hj : Glyph.Good d c J) :
    ∃ g k τ v, FlashRow u.f u.fast u.k c u.v.lf u.drive J g k τ v :=
  FlashInputs.row h.leaf _ _ (h.soft top)
    (fun hu => (ht hu).tight.mono (by unfold flashTop; price) le_rfl)
    (hj.mono h.hi le_rfl)

end Lamp.OK

structure Helicity (u : ℋ Lamp) (x : ℋ (X 4)) (J : ℋ Glyph)
    (A : ℋ (Fin 2 → X 4)) (y : ℋ (ER.Ten ℂ)) (c : ℝ) : Prop where
  pos : K.Bd (-c) (plus A y)
  neg : K.Bd (-0.91-c) (minus A y)
  lower : c = 0 → Ev (u.v.lf = 0) → K.Lo 0 (J (printY u.f x)) → K.Lo 0 (plus A y)

abbrev axes [Cur] (u : Lamp) (x : X 4) :=
  (printFrameAt u.f.port u.k).e (u.φ x)

namespace Lamp.OK

/-- Sharp bounds, prior to pulling the tensor.
Use printed TT on the row experiment; positivity uses a lower bound at
the virtual label supplied by the flash inputs theorem. -/
lemma tt (h : OK u d r B) (ht : Tip u) (hj : Glyph.Good d c J) (hx : Wide x) :
    K.Bd (0.003-c) (u.emit J (u.φ x)) ∧
    Helicity u x J (axes u x) (u.emit J (u.φ x)) c := by
  obtain ⟨g, k, τ, v, hv⟩ := h.row ht hj
  have hχ : flashTop - a ≤ χ / 4 := by unfold flashTop; price
  let y : ℋ (ER.Ten ℂ) :=
    u.last.response u.v.lf (u.last.slot u.f.port) 1 (u.trace J) (u.φ x)
  have r : PrintedTT u.f.port u.k (u.φ x) g k τ v c y := by
    refine PrintedLaw.tt hv.aboard hv.key hv.prints hv.port hv.cubic hv.screen
      (h.softer (by price)) ?_ _ hv.formula (h.leaf.offset hx)
    obtain ⟨b, hb, hp⟩ := hv.row
    refine ⟨b, hb, fun i hi => ?_⟩
    obtain ⟨p, e, hi⟩ := hp i hi
    exact ⟨p, e, hi.mono hχ le_rfl⟩
  have eq : Ev (y = u.emit J (u.φ x)) := by
    evt [h.leaf.patch.slot] with hs
    unfold y
    rw [hs]
    rfl
  refine ⟨r.rough.congr eq, (r.plus.congr ?_), (r.minus.congr ?_), ?_⟩
  · exact eq.mono fun he => congrArg (plus _) he
  · exact eq.mono fun he => congrArg (minus _) he
  intro hc he hj
  refine Scale.Lo.congr (r.plus_lower hc (fun i hi => (hv.inputs hc i hi).mono hχ le_rfl) ?_)
    (eq.mono fun he => congrArg (plus _) he)
  let z' : ℋ (X 3) := (duct u.f.port u.k).labels (u.φ x)
  refine hv.positive he (fun hu => ⟨(ht hu).tight, (ht hu).unit⟩) (H.val • z') ?_ ?_
  · have hz : K.Bd (-z) z' := (EdgeKit.wide h.leaf hx).size.congr
      (((EdgeKit.wide h.leaf hx).labels u.k).mono fun h => h.symm)
    have hm : K.Mag a H.val := by dominance only
    exact (hm.bd.smul hz).fine (by price)
  · apply hj.congr
    evt [(EdgeKit.wide h.leaf hx).labels u.k] with h
    rw [inv_smul_smul₀ H.pos.ne', ← h]

lemma rough (h : OK u d r B) (hj : Glyph.Good d c J) (hx : Wide x) :
    K.Sym 0.051 (5.001 - min r 0 - c) (u.emit J) (u.φ x) := by
  have he := h.response.band h.beam (h.coarse hj)
  rw [Cell.duration_none (.all rfl)] at he
  exact (View.Band.bare_sym (d := Cell.view u.last) he (by norm_num)
    _ (h.leaf.view hx)).kmono (by price)

lemma value (h : OK u d r B) (hj : Glyph.Good d c J) (hx : Wide x) :
    K.Bd (B-c) (u.emit J (u.φ x)) := by
  rcases h.cost with hb | ⟨ht, hb⟩
  · exact (h.rough hj hx).kval.mono (by price)
  · exact (h.tt ht hj hx).1.mono (by price)

/-- Signal bound in the budgeted cap and cost. -/
lemma sym (h : OK u d r B) (hj : Glyph.Good d c J) (hx : Wide x) :
    K.Sym d (B-c) (u.out J) x := by
  obtain ⟨_, hs⟩ := h.initial hj
  refine Ret.renew (fun _ hy => hs _ (hx.step h.lo hy)) fun y hy => ?_
  simp only [out_eq]
  have hw := h.value hj (hx.step h.lo hy)
  exact Wider.map_bd u.f.sender u.k y hw

/-! ## Linearity and locality -/

lemma zero_val (h : OK u d r B) (hj : Glyph.Good d c J) (hx : Wide x)
    (hz : ∀ Y : ℋ (X 3), K.Bd (-0.7*m) (Y - printY u.f x) → K.Negl (J Y)) :
    K.Negl (u.out J x) := by
  apply (Wider.negl u.f.sender u.k x (u.emit J)).mpr
  by_contra hi
  obtain ⟨y, hy, hv⟩ := ((h.twist hj).locality (h.leaf.view hx) hi).2 1
  apply hv
  refine h.flash.local_zero (h.data hj) y (fun Y hY => hz _ ?_)
  have hs : K.Mag a H.val := by dominance only
  refine ((hY.mono (by price)).add ((hs.inv.bd.smul hy).mono (by price))).congr ?_
  evt [h.leaf.cut hx] with hc
  rw [hc, smul_sub, inv_smul_smul₀ H.pos.ne', sub_add_sub_cancel]

lemma null_val (h : OK u d r B) (hx : Wide x) {y : ℋ CT}
    (hv : (Cell.view u.last).Null y) : K.Negl (y (u.φ x)) := by
  intro b
  have hw := (hv 0 b).bd _ (h.leaf.view hx)
  apply Scale.Bd.of_dom
  simpa only [Cell.view, one_mul] using hw

/-- Predict the signal using another trace v (and output y in Eulerian
coordinates). Sync removes the trace perturbation; the value bounds
propagate through centering. -/
lemma split (h : OK u d r B) (hj : Glyph.Good d c J) (hx : Wide x)
    {v : ℋ Profile} {s : ℝ} (hv : K.Rapid (0.051-a) s v)
    (he : K.Similar (u.trace J) v)
    {y : ℋ CT}
    (hy : (Cell.view u.last).Null (u.last.response u.v.lf u.f.gate 1 v - y)) :
    K.Negl (u.out J x - centerCT u.f.sender u.k y x) := by
  have sync : RefTime.here.Agrees (Cell.view u.last) u.v.lf u.v.lf := by
    exact RefTime.here_agrees.mpr fun _ _ => by simp only [sub_self]; exact .zero
  have step := h.response.sync h.beam h.beam (h.coarse hj) hv sync (fun _ => he)
    _ (h.leaf.view hx) (fun h => by cases h)
  simp only [RefTime.here_offset] at step
  simp only [RefTime.here, Cell.shift, add_zero] at step
  intro b
  simp only [out_eq, centerCT_eq, ← map_sub]
  refine Wider.map_bd _ _ _ (((step b).add (h.null_val hx hy b)).congr ?_)
  evt []
  exact sub_add_sub_cancel (u.emit J (u.φ x)) (u.last.response u.v.lf u.f.gate 1 v (u.φ x)) (y (u.φ x))

end Lamp.OK

/-! ## Face jets

These linearity and locality rules are used for finite Taylor
expansion. Keeping them modulo negligible (as opposed to exact
algebraic identities) allows use of the general Beam theorem.
-/

section
omit [Ladder] [Optics]

/-- Admissible alphabet, allowing larger cap (for fine localization). -/
abbrev Fine (J : ℋ Glyph) := ∃ c, Glyph.Good flashTop c J

lemma Fine.zero : Fine 0 := ⟨0, .zero⟩

lemma Fine.pair {I : ℋ Glyph} (hj : Fine J) (hi : Fine I) :
    ∃ c, Glyph.Good flashTop c J ∧ Glyph.Good flashTop c I := by
  obtain ⟨c, hj⟩ := hj
  obtain ⟨c', hi⟩ := hi
  exact ⟨min c c', hj.mono le_rfl (min_le_left ..), hi.mono le_rfl (min_le_right ..)⟩

lemma Fine.add {I : ℋ Glyph} (hj : Fine J) (hi : Fine I) : Fine (J+I) := by
  obtain ⟨c, hj, hi⟩ := hj.pair hi
  exact ⟨c, hj.add hi⟩

lemma Fine.smul {a : ℋ ℂ} (hj : Fine J) (ha : K.Modt a) : Fine (a • J) := by
  obtain ⟨c, hj⟩ := hj
  obtain ⟨b, hb⟩ := ha
  exact ⟨c-b, hj.smul hb⟩

end

section
omit [Epoch] [Optics] [Ladder]
variable {f g : ℋ CT} {C : ℝ}

lemma jet_sym (hd : 0 ≤ d) (hf : K.Sym d B f x) :
    K.Sym d (B+d) (faceJet f) x := by
  apply Gauge.Sym.pi
  rintro (_ | i)
  · exact hf.kmono (by price)
  · exact hf.kpd i

lemma jet_add (hf : K.Sym d B f x) (hg : K.Sym d C g x) :
    Ev (faceJet (f+g) x = faceJet f x + faceJet g x) := by
  evt [hf.uc.diff le_top, hg.uc.diff le_top] with hf hg
  funext i
  cases i
  · rfl
  · exact pd_add _ hf hg

lemma jet_clm (hf : K.Sym d B f x) (A : ℋ (ER.Ten ℂ →L[ℝ] ER.Ten ℂ)) :
    Ev (faceJet (fun y => A (f y)) x = fun i => A (faceJet f x i)) := by
  evt [hf.uc.diff le_top] with hf
  funext i
  cases i
  · rfl
  · exact pd_clm _ A hf

lemma jet_equal (hf : Ret.OnDisk d x (K.Sym d B f)) (hg : Ret.OnDisk d x (K.Sym d C g))
    (he : Ret.OnDisk d x (fun y => K.Negl (f y - g y))) :
    K.Negl (faceJet f x - faceJet g x) := by
  intro b
  refine .pi ?_
  rintro (_|i)
  · exact he.center b
  · exact Ret.same_pd (fun y hy => ⟨hf y hy, hg y hy, he y hy⟩) i b

end

namespace Lamp.OK

lemma observe (h : OK u d r B) (hj : Glyph.Good d c J) (hx : Wide x) :
    K.Sym d (B+d-c) (u.observe J) x :=
  (jet_sym (by price only [h.lo]) (h.sym hj hx)).kmono (by price)

lemma broad (h : OK u d r B) : OK u flashTop r B := h.widen h.hi le_rfl

lemma around (h : OK u d r B) (hx : Wide x) (hj : Glyph.Good d c J) :
    Ret.OnDisk d x (K.Sym d (B-c) (u.out J)) :=
  fun _ hy => h.sym hj (hx.step h.lo hy)

/-- Additivity in the test. Apply linearity at flash level, then linearity
of response and centering. Renewal (`jet_equal`) to pass to derivatives. -/
lemma add (h : OK u d r B) (hx : Wide x) {I : ℋ Glyph} (hj : Fine J) (hi : Fine I) :
    K.Negl (u.observe (J+I) x - (u.observe J x + u.observe I x)) := by
  replace h := h.broad
  obtain ⟨c, hj, hi⟩ := hj.pair hi
  have hs := hj.add hi
  have he : K.Negl (faceJet (u.out (J+I)) x - faceJet (u.out J + u.out I) x) := by
    refine jet_equal (h.around hx hs)
      (fun y hy => (h.around hx hj y hy).add (h.around hx hi y hy)) (fun y hy => ?_)
    refine (h.split hs (hx.step top hy) ((h.coarse hj).add (h.coarse hi))
      (h.flash.add (h.data hj) hi)
      (h.response.add h.beam (h.coarse hj) (h.coarse hi))).congr ?_
    evt []
    change _ = _ - (centerCT _ _ (u.emit J) y + centerCT _ _ (u.emit I) y)
    rw [centerCT_eq, centerCT_eq, centerCT_eq, Pi.add_apply, map_add]
    rfl
  exact he.congr ((jet_add (h.sym hj hx) (h.sym hi hx)).mono fun he => congrArg (_ - ·) he)

lemma smul (h : OK u d r B) (hx : Wide x) {a : ℋ ℂ} (hj : Fine J) (ha : K.Modt a) :
    K.Negl (u.observe (a • J) x - a • u.observe J x) := by
  replace h := h.broad
  obtain ⟨_, hs⟩ := hj.smul ha
  obtain ⟨_, hj⟩ := hj
  have he : K.Negl (faceJet (u.out (a • J)) x - faceJet (a • u.out J) x) := by
    have e := h.flash.smul (h.data hj) ha
    have e' := h.response.smul h.beam (h.coarse hj) ha
    obtain ⟨_, ha⟩ := ha
    refine jet_equal (h.around hx hs)
      (fun y hy => (Gauge.Sym.kconst ha).ksmul (h.around hx hj y hy)) (fun y hy => ?_)
    refine (h.split hs (hx.step top hy) ((h.coarse hj).smul ha) e e').congr ?_
    evt []
    change _ = _ - a • centerCT _ _ (u.emit J) y
    rw [centerCT_eq, centerCT_eq, Pi.smul_apply, centerMap, ER.pullSymℂ_smul]
    rfl
  have eq := jet_clm (h.sym hj hx) (a • ContinuousLinearMap.id ℝ _)
  exact he.congr (eq.mono fun he => congrArg (_ - ·) he)

/-- If the test vanishes around the ray, its entire response jet is negligible.
Use a smaller interpolation ball in spacetime for the output jet. -/
lemma silent (h : OK u d r B) (hx : Wide x) (hj : Fine J)
    (hz : ∀ Y : ℋ (X 3), K.Bd (-0.6*m) (Y - printY u.f x) → K.Negl (J Y)) :
    K.Negl (u.observe J x) := by
  replace h := h.broad
  obtain ⟨c, hj⟩ := hj
  intro cost
  suffices hs : K.Sym 1 (cost-1) (u.out J) x from
    (jet_sym (by price) hs).kval.mono (by price)
  have hw : z ≤ 1 := by price
  refine Ret.renew (fun _ hy => (h.sym hj (hx.step hw hy)).kcost
    (by unfold flashTop; price)) (fun y hy => h.zero_val hj (hx.step hw hy) ?_ _)
  intro Y hY
  refine hz _ (((hY.mono (by price)).add
    ((hx.label_step h.leaf hw hy).mono (by price))).congr (.all (sub_add_sub_cancel ..)))

lemma sync (h : OK u d r B) (hx : Wide x) (hj : Fine J)
    {τ : RefTime} (ht : τ.has (mark u.k)) (v : ℋ Low)
    (h' : OK ⟨u.f, u.fast, u.k + τ.epochs, v⟩ d r B)
    (hl : τ.Agrees lfView u.v.lf v.lf)
    (hd : K.Similar u.drive (flashDrive v u.f u.fast (u.k + τ.epochs))) :
    K.Negl (u.observe J x -
      (Lamp.mk u.f u.fast (u.k + τ.epochs) v).observe J x) := by
  replace h := h.broad
  replace h' := h'.broad
  obtain ⟨c, hj⟩ := hj
  refine jet_equal (h.around hx hj) (h'.around hx hj) ?_
  intro y hy
  have hw := hx.step top hy
  have hv := h.leaf.view hw
  have he := h.flash.sync (h.data hj) (h'.data hj) ht hl (fun _ => hd) .refl
  have hr := h.response.sync h.beam h'.beam (h.coarse hj) (h'.coarse hj)
    (fun x hx => hl x ((Cell.view_sub _) _ hx).1) (fun _ => he)
    _ hv (Cell.view_of_out_epoch τ hv ht)
  exact (Wider.sync u.f.sender u.k τ).mpr hr

end Lamp.OK

/-! ## Nominal and early states -/

variable {f : ℋ Fibre}

lemma spout [Cur] {f : Fibre} {b : Bool} (hf : f ∈ fibres) (hu : flashUses f b = true) :
    f.sender = true ∧ f.spout ∈ drives := by
  cases f with
  | early _ => simp [flashUses, Fibre.doubled] at hu
  | late j v =>
    refine ⟨rfl, ?_⟩
    simpa [fibres, fibresOf, Fibre.spout] using hf

lemma early [Cur] {f : Fibre} (hf : f.sender = false) :
    f ∈ fibres ∧ f.doubled = false := by
  cases f <;> simp [fibres, fibresOf, Fibre.sender, Fibre.doubled] at *

lemma early_mem (hf : Ev (f.sender = false)) : Ev (f ∈ fibres) :=
  hf.mono fun hf => (early hf).1

lemma drive_ok (u : ℋ Lamp) (h : Ev (flashUses u.f u.fast = true) → K.Rapid d r u.drive) :
    K.Rapid d r u.drive := by
  by_cases hu : Ev (flashUses u.f u.fast = true)
  · exact h hu
  exact Scale.Rapid.zero.congr ((Ev.not_iff.mpr hu).mono fun e => (ite_eq_right e).symm)

lemma off_ok (hf : ValidLeaf u) (he : LFGood z 1.008 u.v.lf)
    (hu : ¬ Ev (flashUses u.f u.fast = true)) :
    Lamp.OK u z (-1) 0.003 :=
  ⟨hf, le_rfl, top, he, drive_ok u fun h => (hu h).elim,
    .inr ⟨fun h => (hu h).elim, le_rfl⟩⟩

lemma Lamp.OK.tip (h : Lamp.OK u d (-1) 0.003) : Lamp.Tip u :=
  (h.cost.resolve_left (by norm_num)).1

lemma calDrive (k : ℋ ℤ) (hf : Ev (f ∈ fibres)) (fast : ℋ Bool)
    (hu : Ev (flashUses f fast = true)) :
    Ev (f.spout ∈ drives ∧ busTpl (.inr f.spout) = (cal k f fast).drive) := by
  evt [hf, hu]
  obtain ⟨e, s⟩ := spout hf hu
  refine ⟨s, ?_⟩
  simp [Lamp.drive, cal, calLow, flashDrive, Low.drive, hu, e, tplDrive]

lemma cal_tip (k : ℋ ℤ) (hf : Ev (f ∈ fibres)) (fast : ℋ Bool) :
    Lamp.Tip (cal k f fast) := by
  intro hu
  have e := calDrive k hf fast hu
  have h := BusCode.drive_tip _ (e.mono fun h => h.1)
  exact ⟨h.tight.congr (e.mono fun h => h.2), h.unit.congr (e.mono fun h => by rw [h.2]; rfl)⟩

lemma cal_ok (k : ℋ ℤ) (hf : Ev (f ∈ fibres)) (fast : ℋ Bool) :
    Lamp.OK (cal k f fast) z (-1) 0.003 := by
  refine ⟨hf, le_rfl, top, View.Band.zero, ?_, .inr ⟨cal_tip k hf fast, le_rfl⟩⟩
  apply drive_ok
  intro hu
  exact ((BusCode.tpl _).mono (by price) le_rfl).congr ((calDrive k hf fast hu).mono fun h => h.2)

lemma cal_sync (k : ℋ ℤ) (hf : Ev (f ∈ fibres)) (fast : ℋ Bool)
    (hx : Wide x) (hj : Fine J) :
    K.Negl ((cal 0 f fast).observe J x - (cal k f fast).observe J x) := by
  let τ : RefTime := ⟨false, k⟩
  have h := (cal_ok 0 hf fast).sync hx hj (τ := τ) (fun h => by cases h)
    (calLow f.sender) (cal_ok (0+k) hf fast)
  simp only [cal, τ, zero_add] at h
  refine h RefTime.Agrees.zero (Scale.Similar.of_eq ?_)
  evt []
  simp only [Lamp.drive, flashDrive, calLow]
  split_ifs <;> rfl

section
variable {e : ℋ LF}

lemma probe_ok (k : ℋ ℤ) (hf : Ev (f.sender = false)) (he : LFGood z 1.008 e) :
    Lamp.OK (probe k f e) z (-1) 0.003 :=
  off_ok (early_mem hf) he (Ev.not_iff.mp (.all (by intro; simp [probe, flashUses])))

lemma probe_sync (hf : Ev (f.sender = false)) (hj : Fine J)
    {τ : RefTime} {k : ℋ ℤ} (ht : τ.has (mark k))
    {v : ℋ LF} (he : LFGood z 1.008 e) (hv : LFGood z 1.008 v)
    (ha : τ.Agrees lfView e v) (hx : Wide x) :
    K.Negl ((probe k f e).observe J x - (probe (k+τ.epochs) f v).observe J x) := by
  refine (probe_ok k hf he).sync hx hj ht (v, 0)
    (probe_ok (k+τ.epochs) hf hv) ha (.of_eq ?_)
  evt []
  simp [Lamp.drive, probe, flashDrive, flashUses]

end

/-- Early reading on a plotted family in the whole good disk. -/
lemma probe_plot (k : ℋ ℤ) (hf : Ev (f.sender = false)) (hj : Fine J)
    {e : ℋ (ℝ → LF)}
    (he : ∀ t : ℋ ℝ, K.Bd 0 t → LFGood z 1.008 (e t))
    (hp : lfView.Plot .arc e) (hx : Wide x) :
    K.Plot .arc (fun t => (probe k f (e t)).observe J x) := by
  let u : ℋ (ℝ → Lamp) := fun t => probe k f (e t)
  have h (t : ℋ ℝ) (ht : K.Bd 0 t) : Lamp.OK (u t) flashTop (-1) 0.003 :=
    (probe_ok k hf (he t ht)).broad
  have b := h 0 .zero
  obtain ⟨c, hj⟩ := hj
  have hv : K.Plots .arc (fun t => (u t).trace J) := by
    have hd : K.Plots .arc (fun t => (u t).drive) := by
      simp only [u, Lamp.drive, probe, flashDrive, flashUses, Bool.not_true, Bool.and_false,
        Bool.false_eq_true, ite_false]
      exact fun _ => K.plot_const _ _
    exact b.flash.plots (e := e) (fun t ht => (h t ht).data hj) hp hd (hj.plots_const _)
  have hw := b.response.plot (m := .arc) (f := e) (fun t ht => (h t ht).beam)
    (fun t ht => (h t ht).coarse hj)
    (fun y hy => hp y ((Cell.view_sub _) _ hy).1) hv
  have hval (y : ℋ (X 4)) (hy : Wide y) :
      K.Plot .arc (fun t => (u t).out J y) :=
    Wider.pull_plot f.sender k (hw _ (b.leaf.view hy))
  apply Scale.Plot.pi
  rintro (_ | i)
  · exact hval x hx
  · exact Scale.plot_local_pds (m := .arc) (fs := fun t => (u t).out J)
      (fun t ht y hy => (h t ht).sym hj (hx.step le_rfl hy.bd))
      (fun y hy => hval y (hx.step le_rfl hy.bd)) [i]

/-! ## Pulling frame and helicities -/

open ER

abbrev ref [Cur] (f : Fibre) := fromPrint f.sender 0

abbrev baseFrame [Cur] (f : Fibre) := printFrameAt f.port 0

lemma base_frame (hf : Ev (f ∈ fibres)) (hx : Wide x) :
    PrintTetrad f.port 0 (ref f x) (baseFrame f) := by
  have l : ValidLeaf (cal 0 f true) := hf
  exact PrintedLaw.frame (fibre_prints hf) _ (l.offset hx)

lemma frame_reg (hf : Ev (f ∈ fibres)) (hx : Wide x) :
    K.Sym z 0 (frame f).n x ∧ K.Sym z 0 (frame f).e x := by
  have hi := Wider.inv f.sender 0 x
  have hg := Photo.from_reg f.sender 0 x
  exact ⟨Ret.mv_sym hi (hg.kthen (base_frame hf hx).n), Gauge.Sym.pi fun i =>
    Ret.mv_sym hi ((hg.kthen (base_frame hf hx).e).apply i)⟩

lemma dot (hf : Ev (f ∈ fibres)) (hx : World x) {v : ℋ (X 4)} :
    Ev ((sight f).cov x ⬝ᵥ (jac (ref f) x).inv.mv v =
      (duct f.port 0).cov (ref f x) ⬝ᵥ v) := by
  evt [(SightKit.point hf hx).cov_pull 0, Wider.nonsing f.sender 0 x] with h i
  rw [h, dotProduct_comm, Mat.dot_tp_mv, Mat.mv_inv_mv i]

lemma bil (f : ℋ Fibre) (x : ℋ (X 4)) :
    Ev (∀ v w, (tensor (nom f.sender).g x).bil
      ((jac (ref f) x).inv.mv v) ((jac (ref f) x).inv.mv w) =
      (tensor g0 (ref f x)).bil v w) := by
  evt [Photo.data, Wider.nonsing f.sender 0 x] with p i
  intro v w
  rw [nom_tensor, ← p.pull _ 0, pullMetric, Mat.pull_bil, Mat.mv_inv_mv i, Mat.mv_inv_mv i]

omit [Epoch] [Optics] [Ladder] in
lemma nzero {E : Type} [NormedAddCommGroup E] {x : ℋ E} (h : Ev (x = 0)) : K.Negl x :=
  fun _ => Scale.Bd.zero.congr (h.mono fun h => h.symm)

lemma frame_ok (hf : Ev (f ∈ fibres)) :
    PolFrame.Ok (frame f) (nom f.sender) (sight f) where
  n_reg _ hx := (frame_reg hf (wide hx)).1
  axes_reg _ hx := (frame_reg hf (wide hx)).2
  norm x hx := nzero (by
    evt [dot hf hx (v := (baseFrame f).n (ref f x)), (base_frame hf (wide hx)).norm] with h g
    exact sub_eq_zero.mpr (h.trans g))
  null x hx := nzero (by
    evt [bil f x, (base_frame hf (wide hx)).null] with h g
    exact (h _ _).trans g)
  frame x hx i j := nzero (by
    evt [bil f x, (base_frame hf (wide hx)).frame] with h g
    exact sub_eq_zero.mpr ((h _ _).trans (g i j)))
  ortho x hx i := nzero (by
    evt [dot hf hx (v := (baseFrame f).e (ref f x) i), (base_frame hf (wide hx)).ortho] with h g
    exact h.trans (g i))
  ortho' x hx i := nzero (by
    evt [bil f x, (base_frame hf (wide hx)).ortho'] with h g
    exact (h _ _).trans (g i))

section
omit [Epoch] [Optics] [Ladder]

def contract (y : Ten ℂ) (v w : X 4) : ℂ :=
  ∑ i, ∑ j, unpack y i j * v i * w j

lemma contract_pull (y : Ten ℂ) (v w : X 4) {A : Mat 4} (h : A.det ≠ 0) :
    contract (pullSymℂ A y) (A.inv.mv v) (A.inv.mv w) = contract y v w := by
  have hb (t : Ten ℝ) :
      Mat.bil (unpack (pullSym A t)) (A.inv.mv v) (A.inv.mv w) = Mat.bil (unpack t) v w := by
    rw [unpack_pullSym, Mat.pull_bil, Mat.mv_inv_mv h, Mat.mv_inv_mv h]
  apply Complex.ext <;>
    simp only [contract, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero, zero_add, unpack,
      pullSymℂ_re, pullSymℂ_im]
  · exact hb _
  · exact hb _

variable (s : ℂ) (E : Fin 2 → X 4)

/-- Helicity readout as a linear map. -/
def hel : Ten ℂ →ₗ[ℂ] ℂ where
  toFun y :=
    (∑ i, ∑ j, unpack y i j *
      (E 0 i + s * E 1 i) * (E 0 j + s * E 1 j)) / 2
  map_add' _ _ := by simp only [unpack, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]
  map_smul' _ _ := by simp only [unpack, Pi.smul_apply, smul_eq_mul,
    RingHom.id_apply, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

lemma plus_eq (y : Ten ℂ) : plus E y = hel Complex.I E y := rfl
lemma minus_eq (y : Ten ℂ) : minus E y = hel (-Complex.I) E y := by
  simp only [minus, hel, sub_eq_add_neg, neg_mul, LinearMap.coe_mk, AddHom.coe_mk]

lemma hel_formula (y : Ten ℂ) :
    hel s E y = (contract y (E 0) (E 0) + s * contract y (E 0) (E 1) +
      s * contract y (E 1) (E 0) + s^2 * contract y (E 1) (E 1)) / 2 := by
  simp only [contract, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [hel, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl fun _ _ => ?_)
  ring

lemma hel_pull (y : Ten ℂ) {A : Mat 4} (h : A.det ≠ 0) :
    hel s (fun i => A.inv.mv (E i)) (pullSymℂ A y) = hel s E y := by
  simp only [hel_formula, contract_pull _ _ _ h]

end

lemma axis_eq (u : ℋ Lamp) (x : ℋ (X 4)) :
    Ev ((frame u.f).e x = fun i => (jac u.φ x).inv.mv (axes u x i)) := by
  evt [Photo.data] with h
  funext i
  have e := h.from_shift u.f.sender 0 u.k x
  rw [zero_add] at e
  simp only [frame, Lamp.φ, axes, printFrameAt, h.jac_from, e, mark_zero, add_sub_cancel_right]
  rw [X.cons_zero_zero, sub_zero]

/-- Sharp helicity bounds using the centered frame (one fixed frame
per beam, though nominal) even on the good LF disk. -/
lemma Lamp.OK.sharp (h : Lamp.OK u d r B) (ht : Lamp.Tip u)
    (hj : Glyph.Good d c J) (hx : Wide x) :
    Helicity u x J ((frame u.f).e x) (u.out J x) c := by
  have he := (h.tt ht hj hx).2
  have step : Ev (∀ s, hel s (axes u x) (u.emit J (u.φ x)) =
      hel s ((frame u.f).e x) (u.out J x)) := by
    evt [axis_eq u x, Wider.nonsing u.f.sender u.k x] with eq h
    intro s
    rw [Lamp.out, pullTenℂ_eq, eq, hel_pull _ _ _ h]
  exact ⟨he.pos.congr (step.mono fun h => h _),
    he.neg.congr (by evt [step]; rw [minus_eq, minus_eq, step]),
    fun hc hl hj => (he.lower hc hl hj).congr (step.mono fun h => h _)⟩

omit [Epoch] [Optics] [Ladder] in
lemma hel_bd {E : ℋ (Fin 2 → X 4)} (he : K.Bd 0 E) {y : ℋ (Ten ℂ)} (hy : K.Bd B y)
    (s : ℂ) : K.Bd B (hel s E y) := by
  have hw (i j) : K.Bd 0 (Complex.ofReal (E i j)) :=
    ((he.coord i).coord j).mono_left (.all (le_of_eq (Complex.norm_real _)))
  have hv (j) : K.Bd 0 (E 0 j + s * E 1 j) :=
    (hw 0 j).add (((K.const_bd s).mul (hw 1 j)).mono (by price))
  simp only [hel, LinearMap.coe_mk, AddHom.coe_mk, div_eq_mul_inv]
  refine (Scale.Bd.mul (a := B) ?_ (K.const_bd _)).mono (by price)
  exact .sum _ fun i _ => .sum _ fun j _ =>
    (((hy.coord _).mul (hv i)).mul (hv j)).mono (by price)

lemma Helicity.replace {I : ℋ Glyph} {y z' : ℋ (Ten ℂ)}
    {E : ℋ (Fin 2 → X 4)} (he : K.Bd 0 E)
    (h : Helicity u x J E y c) (hw : K.Negl (z' - y))
    (hi : K.Lo 0 (I (printY u.f x)) → K.Lo 0 (J (printY u.f x))) :
    Helicity u x I E z' c := by
  have hg (s) : K.Negl (hel s E z' - hel s E y) := fun b =>
    (hel_bd he (hw b) s).congr (.all (map_sub ..))
  have hp : K.Negl (plus E z' - plus E y) := hg Complex.I
  have hn : K.Negl (minus E z' - minus E y) := by simpa only [minus_eq] using hg (-Complex.I)
  refine ⟨Ret.nearby h.pos (hp _) le_rfl,
    Ret.nearby h.neg (hn _) le_rfl,
    fun hc hl hj => ?_⟩
  vdom [h.lower hc hl (hi hj), hp]

/-! ## Finite expansions

The printed signal is linear on the admissible alphabet. Since
a basis function may be multiplied by a very large Taylor coefficient,
it is important that linearity applies at every polynomial size.

We write `Reco` for a formal finite expansion, i.e., an admissible
test function paired with an approximant to its response.
-/

structure Reco (u : ℋ Lamp) (x : ℋ (X 4)) (J : ℋ Glyph) (y : ℋ FaceJet) : Prop where
  fine : Fine J
  gap : K.Negl (u.observe J x - y)

lemma Fine.reco (hj : Fine J) (u : ℋ Lamp) (x : ℋ (X 4)) :
    Reco u x J (u.observe J x) :=
  ⟨hj, nzero (.all (sub_self _))⟩

namespace Lamp.OK

lemma zero (h : OK u d r B) (hx : Wide x) : Reco u x 0 0 :=
  ⟨Fine.zero, (h.silent hx Fine.zero (fun _ _ _ => .zero)).congr (.all (sub_zero _).symm)⟩

variable {y : ℋ FaceJet}

lemma combine (h : OK u d r B) (hx : Wide x) {I : ℋ Glyph} {v : ℋ FaceJet}
    (hj : Reco u x J y) (hi : Reco u x I v) : Reco u x (J+I) (y+v) :=
  ⟨hj.fine.add hi.fine, fun b => ((h.add hx hj.fine hi.fine b).add
    ((hj.gap b).add (hi.gap b))).congr (.all (by intro; abel))⟩

lemma times (h : OK u d r B) (hx : Wide x) {a : ℋ ℂ} (ha : K.Modt a)
    (hj : Reco u x J y) : Reco u x (a • J) (a • y) := by
  refine ⟨hj.fine.smul ha, fun b => ?_⟩
  have e := h.smul hx hj.fine ha
  obtain ⟨c, hb⟩ := ha
  refine ((e b).add ((hb.smul (hj.gap (b-c))).mono (by price))).congr ?_
  evt []
  rw [smul_sub, sub_add_sub_cancel]

lemma minusRec (h : OK u d r B) (hx : Wide x) {I : ℋ Glyph} {v : ℋ FaceJet}
    (hj : Reco u x J y) (hi : Reco u x I v) : Reco u x (J-I) (y-v) := by
  have q := h.combine hx hj (h.times hx (a := -1) ⟨0, by dominance only⟩ hi)
  simpa only [neg_one_smul, ← sub_eq_add_neg] using q

lemma sum (h : OK u d r B) (hx : Wide x) {ι : Type} (S : Finset ι)
    {I : ℋ (ι → Glyph)} {v : ℋ (ι → FaceJet)}
    (hi : ∀ i ∈ S, Reco u x (I i) (v i)) :
    Reco u x (∑ i ∈ S, I i) (∑ i ∈ S, v i) := by
  rw [← Finset.sum_fn, ← Finset.sum_fn]
  exact sum_induction₂ _ (fun ha hb => h.combine hx ha hb) (h.zero hx) hi

end Lamp.OK

/-! ## Local cost

Value bounds on the test in a small neighborhood suffice,
via a second cutoff on that scale and interpolation.
-/

variable {Y : ℋ (X 3)}

omit [Epoch] [Optics] [Ladder] in
lemma cutoff_good :
    ContDiff ℝ ∞ cutoff ∧ HasCompactSupport cutoff :=
  ⟨Complex.ofRealCLM.contDiff.comp cutoffBump.contDiff,
    cutoffBump.hasCompactSupport.comp_left Complex.ofReal_zero⟩

variable {n : ℕ}

omit [Epoch] [Optics] [Ladder] in
lemma test_good (hd : 0 ≤ d) (α : Word n) (w : Switch n) :
    Glyph.Good d 0 (test α w) := by
  intro Y
  rw [neg_zero]
  refine (K.sym_cutoff (f := test α w) cutoff_good.2.mul_right ?_ Y).kcost hd
  refine cutoff_good.1.mul ?_
  refine contDiff_prod (fun i _ => ?_)
  split
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ _)
  · exact contDiff_const

lemma cutoff_one (hY : K.Bd (-z) Y) : Ev (cutoff Y = 1) := by
  have hn : Ev (‖Y‖ ≤ 1) := by dominance only [hY, show 0 < z by price]
  evt [hn]
  unfold cutoff
  rw [cutoffBump.one_of_mem_closedBall, Complex.ofReal_one]
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hn)

abbrev CloseLabel (u : ℋ Lamp) (x : ℋ (X 4)) (Y : ℋ (X 3)) :=
  K.Bd (-0.12*m) (Y - printY u.f x)

lemma CloseLabel.cutoff (hy : CloseLabel u x Y) (hf : ValidLeaf u) (hx : Wide x) :
    Ev (cutoff Y = 1) :=
  cutoff_one (Ret.nearby (EdgeKit.wide hf hx).size hy (by price))

/-- Localize a test to globalize its cost (local value bound). -/
lemma copy (hj : Fine J)
    (hz : ∀ Y : ℋ (X 3), CloseLabel u x Y → K.Bd (-c) (J Y)) :
    ∃ I : ℋ Glyph, Glyph.Good flashTop c I ∧
      ∀ Y : ℋ (X 3), K.Bd (-0.6*m) (Y - printY u.f x) → Ev (I Y = J Y) := by
  let φ : ℋ Glyph := Send.pad flashTop (printY u.f x)
  have hs : Glyph.Good flashTop 0 φ := Send.pad_good
  obtain ⟨_, hj⟩ := hj
  refine ⟨φ * J, (hs.mul hj).renew (fun y => ?_), fun y hy => ?_⟩
  · by_cases he : K.Bd (-flashTop) (y - printY u.f x)
    · have h : CloseLabel u x y := he.mono (by unfold flashTop; price)
      exact ((hs.pays y).mul (hz y h)).mono (by price)
    exact (Send.Covers.pad y he).mul_modt (hj.pays y).modt _
  · have h : K.Fine flashTop (y - printY u.f x) := hy.fine (by unfold flashTop; price)
    evt [Send.pad_one h] with e
    change Send.pad _ _ y * _ = _
    rw [e, one_mul]

namespace Lamp.OK

/-- Local charging principle for readings, including helicity
conclusions in the sharp regime. Localize and use linearity and
locality. -/
lemma charge (h : OK u d r B) (hx : Wide x) {v : ℋ FaceJet} (hj : Reco u x J v)
    (hz : ∀ Y : ℋ (X 3), CloseLabel u x Y → K.Bd (-c) (J Y)) :
    K.Bd (B+flashTop-c) v ∧
      (Tip u → Helicity u x J ((frame u.f).e x) (v none) c) := by
  obtain ⟨I, hi, he⟩ := copy hj.fine hz
  have hw := h.minusRec hx hj (Fine.reco ⟨_, hi⟩ u x)
  have hs := h.silent hx hw.fine (fun _ hy => nzero ((he _ hy).mono fun e => sub_eq_zero.mpr e.symm))
  have hd : K.Negl (v - u.observe I x) :=
    fun b => ((hs b).sub (hw.gap b)).congr (.all (sub_sub_cancel ..))
  refine ⟨Ret.nearby (h.broad.observe hi hx).kval (hd _) le_rfl,
    fun ht => (h.broad.sharp ht hi hx).replace (frame_reg h.leaf hx).2.kval
      (fun b => (hd b).coord none) (fun ha => ha.congr ?_)⟩
  exact (he _ (by simp only [sub_self]; exact .zero)).mono fun e => e.symm

end Lamp.OK

/-! ## Monomial response coefficients -/

def monoTest (α : Word n) (C : X 3) : Glyph :=
  ∑ w, weight α w C • test α w

omit [Epoch] [Optics] [Ladder] in
lemma mono_eval (α : Word n) (C Y : X 3) (hY : cutoff Y = 1) :
    monoTest α C Y = fac n * ∏ i, ((Y - C) (α i) : ℂ) := by
  simp only [monoTest, weight, test, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    hY, one_mul, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.mul_sum]
  let g (i : Fin n) (b : Bool) :=
    (if b then 1 else -(C (α i) : ℂ)) * (if b then (Y (α i) : ℂ) else 1)
  congr 1
  refine (Fintype.prod_sum g).symm.trans (Finset.prod_congr rfl (fun i _ => ?_))
  simp [g, sub_eq_add_neg]

lemma weight_sym (hf : Ev (f ∈ fibres)) (hx : Wide x) (α : Word n) (w : Switch n) :
    K.Sym z 0 (fun y => weight α w (printY f y)) x := by
  let g : ℋ (Fin n → X 4 → ℂ) :=
    fun i y => if w i then 1 else -(printY f y (α i) : ℂ)
  have hs (i : Fin n) : K.Sym z 0 (g i) x := by
    unfold g
    split
    · exact .kfixed _
    · exact ((((EdgeKit.wide hf hx).sym.apply _).clm Complex.ofRealCLM).neg).kmono (by price)
  refine (Gauge.Sym.kfixed _).kmul₀ ?_
  have hh := Gauge.Sym.prod Finset.univ (f := g)
    (s := fun _ => K.val ^ (0 : ℝ)) (fun i _ => hs i)
  simp only [Real.rpow_zero, Finset.prod_const_one] at hh
  simpa only [Scale.Sym, Real.rpow_zero] using hh

abbrev sample [Cur] (u : Lamp) (x : X 4) (α : Word n) : Glyph :=
  monoTest α (printY u.f x)

namespace Lamp.OK

lemma word (h : OK u d r B) (hx : Wide x) (α : Word n) :
    Reco u x (sample u x α) (u.coef n α x) :=
  h.sum hx _ (fun w _ => h.times hx
    (weight_sym h.leaf hx α w).kval.modt
    (Fine.reco ⟨0, test_good (by unfold flashTop; price) α w⟩ u x))

/-- Coefficient cost, and helicity estimates on the value slot.
Exhibit it as a reading (on a centered monomial) modulo negligible.
Order gain from local charging. -/
lemma read (h : OK u d r B) (hx : Wide x) (α : Word n) :
    K.Bd (B+flashTop-0.12*m*n) (u.coef n α x) ∧
    (Tip u → Helicity u x (sample u x α) ((frame u.f).e x)
      (u.coef n α x none) (0.12*m*n)) := by
  refine h.charge hx (h.word hx α) (fun Y hy => ?_)
  have hp := (Scale.Bd.norm hy).pow n
  have he : K.Bd (-0.12*m*n) (∏ i, Complex.ofReal ((Y-printY u.f x) (α i))) := hp.mono_left
    (.all (by
      intro
      simp only [norm_prod, Complex.norm_real, norm_pow, norm_norm]
      simpa using Finset.prod_le_prod₀ (s := Finset.univ)
        (fun _ _ => norm_nonneg _) (fun i _ => norm_le_pi_norm (Y-printY u.f x) (α i))))
  exact (((K.const_bd (fac n)).mul he).mono (by price)).congr
    ((hy.cutoff h.leaf hx).mono fun e => (mono_eval _ _ _ e).symm)

/-- Coefficient symbol bounds. Here we benefit from using fixed tests,
so we don't need differentiability of response in the test input. -/
lemma table (h : OK u d r B) (hx : Wide x) (α : Word n) :
    K.Sym d (B+flashTop-0.12*m*n) (u.coef n α) x := by
  refine Ret.renew (b := B+d) (fun y hy => ?_)
    (fun _ hy => (h.read (hx.step h.lo hy) α).1)
  have wy := hx.step h.lo hy
  have pos : 0 ≤ d := by price only [h.lo]
  exact Gauge.Sym.sum _ fun w _ =>
    (((weight_sym h.leaf wy α w).kcost h.lo).ksmul
      (h.observe (test_good pos α w) wy)).kmono (by price)

lemma lower (h : OK u d r B) (hx : Wide x) (ht : Tip u) (he : Ev (u.v.lf = 0)) :
    K.Lo 0 (plus ((frame u.f).e x) (u.coef 0 Fin.elim0 x none)) := by
  refine ((h.read hx Fin.elim0).2 ht).lower (by simp) he ?_
  have hw : K.Lo 0 (1 : ℋ ℂ) := by dominance only
  refine hw.congr ?_
  evt [cutoff_one (EdgeKit.wide h.leaf hx).size] with hy
  rw [sample, mono_eval _ _ _ hy]
  simp [fac]

end Lamp.OK

omit [Optics] [Ladder] in
lemma symmetry [Cur] (u : Lamp) (α : Word n) (σ : Equiv.Perm (Fin n)) :
    u.coef n (α ∘ σ) = u.coef n α := by
  funext x
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) _ _ fun w => ?_
  change _ = weight (α ∘ σ) (w ∘ σ) (printY u.f x) •
    u.observe (test (α ∘ σ) (w ∘ σ)) x
  have et : test (α ∘ σ) (w ∘ σ) = test α w := by
    funext Y
    exact congrArg (cutoff Y * ·)
      (Equiv.prod_comp σ (fun i => if w i then (Y (α i) : ℂ) else 1))
  have ew : weight (α ∘ σ) (w ∘ σ) = weight α w := by
    funext Y
    exact congrArg (fac n * ·)
      (Equiv.prod_comp σ (fun i => if w i then 1 else -(Y (α i) : ℂ)))
  rw [et, ew]

/-! ## Taylor approximation of the response -/

def expansion (N : ℕ) (J : Glyph) (C : X 3) : Glyph :=
  ∑ n ∈ Finset.range (N+1), ∑ α : Word n, pds (List.ofFn α) J C • monoTest α C

def trunc (N : ℕ) (A : FaceCoef) (Y : X 4 → X 3) (J : Glyph) (x : X 4) : FaceJet :=
  ∑ n ∈ Finset.range (N+1), ∑ α : Word n, pds (List.ofFn α) J (Y x) • A n α x

omit [Epoch] [Optics] [Ladder] in
private lemma expansion_eq (J : Glyph) (C Y : X 3)
    (hj : CAt (n : ℕ) J C) (hy : cutoff Y = 1) :
    expansion n J C Y = radPoly (n+1) J C (Y-C) := by
  simp only [expansion, Finset.sum_apply, Pi.smul_apply, mono_eval _ _ _ hy]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [iter_expansion (hj.lower (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))),
    Finset.smul_sum]
  simp only [fac, smul_eq_mul, Complex.real_smul, Complex.ofReal_prod, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  exact Finset.sum_congr rfl (fun _ _ => by rw [mul_comm]; exact mul_assoc ..)

lemma deriv_bd (hj : Glyph.Good p 0 J) (Y : ℋ (X 3)) (α : Word n) :
    K.Bd (p*n) (pds (List.ofFn α) J Y) := by
  have h := (hj Y).kword (List.ofFn α)
  simpa using h

lemma expansion_error (N : ℕ) (hf : ValidLeaf u) (hx : Wide x) (hj : Glyph.Good p 0 J)
    (hy : CloseLabel u x Y) :
    K.Bd (-(0.1*m*(N+1))) (J Y - expansion N J (printY u.f x) Y) := by
  let C : ℋ (X 3) := printY u.f x
  have hw : K.Bd (-(0.1*m)-p) (Y-C) := Scale.Bd.mono hy (show -0.12*m ≤ -(0.1*m) - p by price)
  have hb : K.g.Box (fun _ => K.val ^ p) (Y-C) (K.val ^ (-(0.1*m))) :=
    (Gauge.Box.iso (.all (Real.rpow_pos_of_pos K.pos _).ne')).mpr (by dominance only [hw])
  have h := Gauge.TopBound.taylor (n := N+1) (x := C)
    (fun t _ => ((hj _).lower le_top).topBound) hb
  simp only [neg_zero, Real.rpow_zero, one_mul, add_sub_cancel] at h
  refine (Scale.Bd.of_dom (h.congr_right (.all ?_))).congr ?_
  · intro; rw [← Real.rpow_mul_natCast K.pos.le, Nat.cast_add, Nat.cast_one, neg_mul]
  evt [(hj C).uc N le_top, hy.cutoff hf hx] with hc hY
  rw [expansion_eq J C Y hc hY]

/-- Read the table through order N at the given patch point.
Again the key is charging (here: on a Taylor remainder).
The glyph's cap need not be the small one d we may use for the table. -/
lemma Lamp.OK.truncate (h : OK u d r B) (N : ℕ) (hx : Wide x) (hj : Glyph.Good p 0 J) :
    K.Bd (B+flashTop-0.1*m*(N+1))
      (u.observe J x - trunc N u.coef (printY u.f) J x) := by
  have e : Reco u x (expansion N J (printY u.f x))
      (trunc N u.coef (printY u.f) J x) :=
    h.sum hx _ fun _ _ => h.sum hx _ fun α _ =>
      h.times hx (deriv_bd hj _ α).modt (h.word hx α)
  have fine : Fine J := ⟨0, hj.mono (by unfold flashTop; price) le_rfl⟩
  exact (h.charge hx (h.minusRec hx (fine.reco u x) e)
    (fun _ => expansion_error N h.leaf hx hj)).1

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident
