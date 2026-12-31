module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SeedStep
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderCoordinates.Boost
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.CylinderCoordinates
open Analysis.AsymptoticField ThroughLayer Set Filter Topology Packet
open scoped FastPack CylinderEvolution.FastFlight FastHandoff

/-! ## Algebra of the corrections -/

-- The scalar area identity at an evaluation.
theorem area {K A : Type} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    {e : A →ₐ[K] K} {f g m : A} (o : A) {r : A} {h R : K}
    (hm : e m = 1) (hr : e r = (2 : K)⁻¹)
    (hf : e f = R - 1) (hg : e g = h) :
    let d := f + g
    e (o + m * (r * ((d * d + (d + d)) - (2 * o - 1)))) = (R + h) ^ 2 / 2 := by
  simp only [map_add, map_mul, map_sub, map_ofNat, map_one, hm, hr, hf, hg]
  ring

variable [Scale]

section
-- Evaluation helpers for the layer corrections. Specialize to improve elaboration.
variable {e : FocusingFixedPoint.Lanelet →ₐ[𝓒] 𝓒} {f g m : FocusingFixedPoint.Lanelet} {a b : 𝓒}

theorem correct (hm : e m = 1) (d : FocusingFixedPoint.Lanelet) (hf : e f = a) :
    e (d + m * (f - d)) = a := by
  simp only [map_add, map_mul, hm, one_mul, map_sub, add_sub_cancel, hf]

theorem from_zero (hm : e m = 1) (hf : e f = a) : e (0 + m * f) = a := by
  simp only [zero_add, map_mul, hm, one_mul, hf]

theorem sum (hf : e f = a) (hg : e g = b) : e (f + g) = a + b := by
  simp only [map_add, hf, hg]

theorem prod (hf : e f = a) (hg : e g = b) : e (f * g) = a * b := by
  simp only [map_mul, hf, hg]

theorem shift {r R : 𝓡} (hf : e f = r) (h : r = R - 1) : e (1 + f) = R := by
  simp only [map_add, hf, h, map_sub, map_one, add_sub_cancel]

end

/-! ## Periodic comparison -/

open Notch Segment
open scoped FastEnds

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [EmissionCurve]

theorem eval_bar [Frame E] {a : Tile E} {g : Packet a} (hp : g.ZPeriodic EmissionCurve.per)
    (φ : 𝓡 → E) (hr : Regular φ) (hm : ∀ z, φ z ∈ a.dom)
    (he : ∀ z, φ (z + EmissionCurve.per) = φ z + EmissionCurve.per • Frame.ez) (x θ) :
    eval (φ (bar x)) θ g = eval (φ x) θ g := by
  refine eval_congr fun i => periodic_bar ((g i).reg.comp hr (fun z _ => hm z)).ni ?_ x
  intro z
  dsimp only
  rw [he]
  exact hp i (hm _) (he z ▸ hm _)
end

variable [EmissionCurve]

structure On (x : Face) : Prop where
  time : x.1.1 ∈ FocusingFixedPoint.win.tile.dom
  keep : Keep x.1.1
  core : Core x.1.2

namespace On
variable {x : Face}

theorem dom (h : On x) : cyl x ∈ slab.dom :=
  ⟨h.time, trivial⟩

theorem skin (h : On x) : x ∈ pre.skin.dom :=
  (skin_mem _).mpr h.time

theorem lab (x : Face) : lab (cyl x) = EmissionCurve.z x.1.2 :=
  add_sub_cancel_right _ _

variable [Params] [EmissionCurve.Props]

theorem mer (h : On x) : mer (cyl x) = bar x.1.2 := by
  rw [CylinderCoordinates.mer, lab, h.core.unz]

theorem mask_eq (h : On x) :
    eval (cyl x) x.2 (base mask) = 1 := by
  have hm : ‖CylinderCoordinates.lab (cyl x)‖ < limit := by
    rw [lab]
    exact lt_of_le_of_lt h.core.z (by tfast)
  rw [smooth_mask.eval_base _ h.dom, mask_one (x := cyl x) h.keep hm, map_one]

open Neck

theorem dr (h : On x) : dr (cyl x) = EmissionCurve.r x.1.2 - 1 := by
  rw [CylinderCoordinates.dr, h.mer, periodic_bar regular_shift.ni periodic_shift, shift_eq h.core]

theorem jac (h : On x) : Neck.jac (CylinderCoordinates.mer (cyl x)) = EmissionCurve.g x.1.2 := by
  rw [h.mer, periodic_bar regular_jac.ni periodic_jac, jac_eq h.core]

theorem offset (h : On x) : -CylinderCoordinates.dr (cyl x) = 1 - EmissionCurve.r x.1.2 := by
  rw [h.dr, neg_sub]

theorem flat_mem [FarApart] (h : On x) :
    1 - EmissionCurve.r x.1.2 ∈ FiberEquations.Column.heightTile.dom :=
  h.offset ▸ (maps_atOne.mapsTo h.dom).2

theorem rim (h : On x) {g : FocusingFixedPoint.Sea} (hp : g.ZPeriodic EmissionCurve.per) :
    eval (cyl x) x.2 (takeOver g) = SeedPress.deck.play g x := by
  rw [SeedPress.deck.play_eval _ h.skin rfl, takeOver, eval_of_ev (ev_pull _ _ h.dom), over, h.mer]
  exact eval_bar hp (fun z => (x.1.1, z)) (by unfold Regular; fun_prop)
    (fun _ => ⟨h.time, trivial⟩) (by simp [Frame.ez_base]) _ _

open SeedPress

theorem trace [FarApart] (h : On x) {g : Sky} (hp : g.ZPeriodic EmissionCurve.per) :
    eval (cyl x) x.2 (base mask * takeTrace g) = plate.play g (x, 1 - EmissionCurve.r x.1.2) := by
  rw [map_mul, h.mask_eq, one_mul, plate.play_eval _ ⟨h.skin, h.flat_mem⟩ rfl, takeTrace,
    eval_of_ev (ev_pull _ _ h.dom), atOne, over, h.mer, h.offset]
  exact eval_bar hp (fun z => ((x.1.1, z), 1 - EmissionCurve.r x.1.2)) (by unfold Regular; fun_prop)
    (fun _ => ⟨⟨h.time, trivial⟩, h.flat_mem⟩) (by simp [Frame.ez_base, Frame.ez_prod]) _ _

theorem layer (h : On x) {y q} (hy : y ∈ yBand.dom) (hq : q ∈ qBand.dom)
    {g : FocusingFixedPoint.Lanelet} (hp : g.ZPeriodic EmissionCurve.per) :
    eval ((cyl x, y), q) x.2 (takeLane g) = rolls.play g ((x, y), q) := by
  have hd : ((cyl x, y), q) ∈ slab.qSlab.dom := ⟨⟨h.dom, hy⟩, hq⟩
  rw [rolls.play_eval (x := ((x, y), q)) _ ⟨⟨(flimsy_mem _).mpr h.time, hy⟩, hq⟩ rfl, takeLane,
    eval_of_ev (ev_pull _ _ hd), overQ, over, h.mer]
  exact eval_bar hp (fun z => (((x.1.1, z), y), q)) (by unfold Regular; fun_prop)
    (fun _ => ⟨⟨⟨h.time, trivial⟩, hy⟩, hq⟩) (by simp [Frame.ez_base, Frame.ez_prod]) _ _

end On

/-! ## Evaluating the corrections -/

attribute [local instance] SeedPress.chosen

variable [Capacity] [Params] [EmissionCurve.Props] [FarApart]
  [CylinderEvolution.Route] [FocusingFixedPoint.Nominal]
  [Layout] [LayoutBounds] [CylinderEvolution.Route.Law]
    [Memory.Differential] [FiberEquations.PagesTheory]
  {x : Face} {n : Note} (boost : Note → FocusingFixedPoint.Bulk)

theorem surface (h : On x) (hn : n ∈ noteSet) :
    letI := splice boost
    Surface n x := by
  let := splice boost
  have half : eval (cyl x) x.2 (base half) = (2 : 𝓒)⁻¹ :=
    ((Smooth.const (2 : 𝓡)⁻¹).eval_base _ h.dom).trans (by rw [map_inv₀, map_ofNat])
  have height := (smooth_dr.eval_base x.2 h.dom)
  rw [h.dr, map_sub, map_one] at height
  have y := area FocusingFixedPoint.nominal.oY h.mask_eq half height
    (h.rim ((cargo hn).rimH .outer).periodic)
  exact
    { y := y
      φ s := h.trace (cargoSky hn s).φ.periodic
      r s := h.trace (cargoSky hn s).r.periodic }

theorem flows (h : On x) (hn : n ∈ noteSet)
    (b i) {y q} (hy : y ∈ yBand.dom) (hq : q ∈ qBand.dom) :
    letI := splice boost
    Flows n x b i y q := by
  let := splice boost
  let e := eval (b := slab.qSlab) ((cyl x, y), q) x.2
  have hd : ((cyl x, y), q) ∈ slab.qSlab.dom := ⟨⟨h.dom, hy⟩, hq⟩
  have em : e (lane mask) = 1 :=
    (eval_of_ev (ev_lane _ hd) _).trans h.mask_eq
  have c := cargo hn
  have turn {f} (p : UpQ f) := h.layer hy hq (p b i).periodic
  have ej : e (1 + lane dzeta) = EmissionCurve.g x.1.2 :=
    shift (smooth_dzeta.eval_lane _ hd) (by rw [dzeta, h.jac])
  have ei : e (1 + lane dzi) = (EmissionCurve.g x.1.2 : 𝓒)⁻¹ := by
    rw [← map_inv₀]
    exact shift (smooth_dzi.eval_lane _ hd) (by rw [dzi, h.jac])
  have er : e (1 + lane dr) = EmissionCurve.r x.1.2 :=
    shift (smooth_dr.eval_lane _ hd) h.dr
  have height := sum er (turn c.h)
  have m := correct em (FocusingFixedPoint.nominal.m b i + boost n b i) (prod ei (turn c.m))
  have u := correct em (FocusingFixedPoint.nominal.u b i)
    (sum (prod ej (turn c.u)) ((Smooth.const U).eval_lane _ hd))
  have l := from_zero em (prod (prod height height) (turn c.v))
  have wx := from_zero em (prod ej (turn c.wx))
  have wa := correct em 1 (turn c.wa)
  exact ⟨m, u, by rw [sq]; exact l, wx, wa⟩

theorem splice_concord :
    letI := splice boost
    Concord := by
  let := splice boost
  constructor
  intro n hn x ht hk hc
  have h : On x := ⟨ht, hk, hc⟩
  exact ⟨surface boost h hn, flows boost h hn⟩

end HarmonicTransfer.CylinderCoordinates

end

/-!
# Matching the concentrated mass

The free launch packet is available on all of the long
flight. On the seam its shift to the nominal material coordinate gives
exactly the seed profile (i.e., what gives the boosted nominal mass
after applying the nominal Jacobian).
To match, interpolate its axial argument between there and the actual
rail position. We apply MVT to jets **after demodulation**.
-/

noncomputable section

namespace HarmonicTransfer.CylinderCoordinates
open Analysis.AsymptoticField ThroughLayer Set Filter Topology Packet
open scoped FastPack CylinderEvolution.FastFlight FastHandoff

variable [Scale]

open FocusingFixedPoint Memory

-- The blend-direction allowance. MVT between shifts will gain its reciprocal.
abbrev rod := ns 0.0004
-- Desired difference bound. Can afford a factor `‖rod‖` more for the individual profiles.
abbrev offer (b i) (x : TZYQ) := launchWeight b i x.1.1 x.2
abbrev fund (b i) (x) := ‖rod‖ * offer b i x

theorem offer_nonneg (b i x) : 0 ≤ offer b i x := by
  unfold offer launchWeight
  split <;> tfast

theorem fund_nonneg (b i x) : 0 ≤ fund b i x :=
  mul_nonneg (norm_nonneg _) (offer_nonneg ..)

variable [Layout] [LayoutBounds] [Params] [FarApart] [EmissionCurve] [EmissionCurve.Props]
variable {x : TZYQ}

namespace Quay
variable (h : Quay x)
include h

theorem arrival {b i d} (hd : ‖d‖ ≤ small)
    (hs : CylinderEvolution.Localized (site b i x d)) : Arrival b i x.1.1 x.2 := by
  have stripe : x.2 ∈ Itin.stripe b i := hs.1
  have hw : ‖CylinderEvolution.chart.bar ((Itin.lab b i).A (via x d))‖ ≤ ‖L0‖ ^ 2 := hs.2
  rw [h.residue b i hd, A] at hw
  have hA : ‖(Itin.cyl b i).A x‖ ≤ ‖L0‖ ^ 2 := by
    rw [← add_sub_cancel_right ((Itin.cyl b i).A x) d]
    exact um_sub hw (hd.trans (by tfast))
  rw [Atlas.A, Itin.cyl_v, Itin.design_eq _ _ stripe, Itin.slope] at hA
  split at hA
  · exact .inr ⟨by assumption, hA⟩
  · rw [one_mul] at hA
    exact .inl ⟨stripe.1.resolve_right (by assumption), hA⟩

theorem stray (b i) {d} (hd : ‖d‖ ≤ small) :
    CylinderEvolution.strayMass (site b i x d) ≤ offer b i x := by
  unfold CylinderEvolution.strayMass CylinderEvolution.patches offer launchWeight
  split
  · next hs =>
    rw [ite_eq_left (h.arrival hd hs), h.decay]
    tfast
  · split <;> tfast

theorem fund_ok (b i) {d} (hd : ‖d‖ ≤ small) :
    CylinderEvolution.patches (fun _ => Real.exp 1e50) (fun _ => 0) (site b i x d) ≤ fund b i x := by
  unfold CylinderEvolution.patches
  split
  · next hs =>
    rw [fund, offer, launchWeight, ite_eq_left (h.arrival hd hs)]
    tfast
  · exact fund_nonneg ..

end Quay

variable [Nominal]

def blend (b : Block) (i : Strip) (t : 𝓡) (y : TZYQ) :=
  gap b i y + t * (err y.1.1 - gap b i y)

namespace Quay

variable (h : Quay x)
include h

section Probe
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {R : Set E} {g : E → TZYQ} {u : E} {b : Block} {i : Strip} (p : Probe b i x R g u)
include p

def test (b i x) (g : E → TZYQ) (f : CylinderEvolution.win.slab.Qpkt) (j : Label) (v : 𝓡 × E) :=
  waveAt b i x j (g v.2) * f j (via (g v.2) (blend b i v.1 (g v.2)))

theorem test_reg (f j) :
    ∃ V : Set E, IsOpen V ∧ u ∈ V ∧ RegularOn (test b i x g f j) (univ ×ˢ V) := by
  obtain ⟨W, ho, hx, hw⟩ := (memBox b i x).reg_demFactor j
  obtain ⟨S, hs, hu, hg⟩ := p.reg
  obtain ⟨V, hv, hv', hu'⟩ := mem_nhds_iff.mp ((p.tendsto.eventually
    (h.eventually.and (ho.mem_nhds hx))).and (hs.mem_nhds hu))
  have hg' : RegularOn (fun v : 𝓡 × E => g v.2) (univ ×ˢ V) :=
    hg.comp RegularOn.id.snd fun _ hy => (hv hy.2).2
  have he := smooth_err.reg.after hg'.fst.fst
  have hb := (reg_gap b i).comp hg' fun _ hy => (hv hy.2).1.1.dom
  have hd := hb.add (RegularOn.id.fst.mul (he.sub hb))
  exact ⟨V, hv', hu', (hw.comp hg' fun _ hy => (hv hy.2).1.2).mul
    ((f j).reg.comp ((((hg'.fst.fst.fst).prod ((regular_lab.after hg'.fst.fst).add hd)).prod
      hg'.fst.snd).prod hg'.snd) fun _ hy => (hv hy.2).1.1.mem _)⟩

variable [NomExtra] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
variable (hR : 0 ∈ R) {l : CylinderEvolution.Launch} (hl : l.Good)
include hR hl

theorem test_jet (j) {t} (ht : t ∈ Icc (0 : 𝓡) 1) :
    JetBound (Neck.steps ‖rod‖ ×ˢ R) (test b i x g (l.free b i) j) (t, u)
      (fund b i x * (memBox b i x).weight.w j) := by
  have hm : 0 ∈ Neck.steps ‖rod‖ ×ˢ R := ⟨norm_zero.trans_le (norm_nonneg _), hR⟩
  have hid := PositiveOrderJetBound.id (x := (t, u)) hm subset_rfl
  have pt := p.comp (w := Prod.snd) hid.snd
  have tj := hid.fst.cjet ((norm_mono ht.1 ht.2).trans (by tfast))
  have gj := gap_jet pt (NomExtra.del_seam _ _ h.dom h.norm)
  have hd : JetBound (Neck.steps ‖rod‖ ×ˢ R) (fun v => blend b i v.1 (g v.2)) (t, u) small :=
    (gj.add (tj.mul ((h.probe_err pt).sub gj))).mono (by tfast)
  exact h.transfer pt hd hm ((hl.basis.budget.pays (h.valid b i _)).mono (h.fund_ok b i hd.norm)) j

-- Joint jets of `test` on the segment give jet bounds after differencing its endpoints.
theorem slice (j) :
    JetBound R (fun y => waveAt b i x j (g y) * (
      l.free b i j (overQ (g y)) - l.free b i j (via (g y) (gap b i (g y))))) u
      (offer b i x * (memBox b i x).weight.w j) := by
  obtain ⟨V, hv, hu, hr⟩ := h.test_reg p (l.free b i) j
  have hn : rod ≠ 0 := (cpowN_pos _).ne'
  have hg := hr.sub_slice_jetNorm hR (isOpen_univ.prod hv) (fun _ _ => ⟨trivial, hu⟩)
    (fun _ => h.test_jet p hR hl j) hn le_rfl
  rw [fund, mul_assoc, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hn)] at hg
  refine hg.congr ?_
  filter_upwards with y
  simp [test, blend, overQ_eq, mul_sub]

end Probe
end Quay

variable [Capacity] [CylinderEvolution.Route]

-- Free mass shifted according to rail geometry. Together with `ground_free`
-- (shift instead according to nominal material coordinate, then apply nominal Jacobian)
-- these give the endpoints (up to Jacobians).
def baseline (n : Note) (b : Block) (i : Strip) :=
  takeLane (takeQ (CylinderEvolution.launch n).free b i)

variable [Differential] [CylinderEvolution.Route.Law]

omit [Nominal] in
theorem baseline_ferries {n} (hn : n ∈ noteSet) (b i) :
    Ferries (baseline n b i) ((CylinderEvolution.launch n).free b i) :=
  (free_up (CylinderEvolution.launch_good _ hn)).ferries b i

namespace Quay

variable (h : Quay x) {n} (hn : n ∈ noteSet) (b : Block) (i : Strip)
include h hn

section
omit [Nominal]

theorem pays_baseline : Pays (memBox b i x) (baseline n b i) (fund b i x) :=
  (h.ferry_fee (baseline_ferries hn b i) (CylinderEvolution.launch_good _ hn).basis.budget).mono
    (h.fund_ok b i ((smooth_err.jet _).norm.trans (by tfast)))

theorem pays_stray [FiberEquations.PagesTheory] :
    Pays (memBox b i x)
      ((1 + lane dzi) * (takeLane ((rawStory n).film.m b i) - baseline n b i))
      (offer b i x) := by
  have left := (h.pays_one b i).add (smooth_dzi.pays_lane h.dom h.seam _ _)
  have turn := ((cargo hn).m.ferries b i).sub (baseline_ferries hn b i)
  have right := (h.ferry_fee turn (CylinderEvolution.orbit_good _ hn).film.m).mono
    (h.stray b i ((smooth_err.jet _).norm.trans (by tfast)))
  exact ((left.mono (by tfast : max 1 tiny ≤ 1)).mul right).mono (one_mul _).le

end

variable [NomExtra]

theorem pays_jac_change :
    Pays (memBox b i x) ((1 + lane dzi - jac b i) * baseline n b i) (offer b i x) := by
  rw [show 1 + lane dzi - jac b i = lane dzi - (jac b i - 1) by abel]
  refine (((smooth_dzi.pays_lane h.dom h.seam _ _).sub (h.jac_sub b i)).mul
    (h.pays_baseline hn b i)).mono ?_
  rw [fund, ← mul_assoc]
  exact mul_le_of_le_one_left (offer_nonneg ..) (by tfast)

variable [Challenge] [WideOnly] [KPop] [DPop] [PadPop] [Vacuum] [NominalLaw]
variable [GratingSpectrum] [LaunchLaw] [CylinderEvolution.Route.Formula]

omit [CylinderEvolution.Route.Law] in
theorem ground_free (j) :
    (nominal.m b i + boost n b i) j x =
      jac b i 0 x * (CylinderEvolution.launch n).free b i j (via x (gap b i x)) := by
  have hd : ‖gap b i x‖ ≤ small :=
    (gap_jet (u := (0 : 𝓡)) (R := univ) .const
      (NomExtra.del_seam b i h.dom h.norm)).norm.trans (by tfast)
  rw [ground_apply hn _ _ _ h.dom, CylinderEvolution.free_eq hn _ _ _ (h.mem _), h.residue b i hd, A]
  rfl

theorem pays_displacement :
    Pays (memBox b i x) (jac b i * baseline n b i - (nominal.m b i + boost n b i))
      (offer b i x) := by
  refine pays_probe h.dom ?_
  intro j _ _ _ _ _ _ _ R g u hR p
  have hj := (pays_jac b i h.dom).sees 0
  rw [Key.dem_zero_label, (memBox b i x).weight.zero, mul_one] at hj
  refine (((hj.probe hR p).mul (h.slice p hR (CylinderEvolution.launch_good _ hn) j)).mono
    (one_mul _).le).congr ?_
  filter_upwards [p.tendsto.eventually h.eventually,
    p.tendsto.eventually ((baseline_ferries hn b i).germ j h.dom h.seam)] with y hy hb
  rw [Pack.sub_apply, TrigonometricField.sub_apply, hy.ground_free hn,
    (single_jac NominalLaw.law.toGood _ _).sole.mul_apply, TrigonometricField.mul_apply,
    hb, ← mul_sub, mul_left_comm]

-- Difference of masses = rail-factor × stray +
--   change in Jacobian × baseline + change from axial displacement.
theorem pays_diffM [FiberEquations.PagesTheory] :
    Pays (memBox b i x) (diffM boost n b i) (launchWeight b i x.1.1 x.2) := by
  have z := ((h.pays_stray hn b i).add (h.pays_jac_change hn b i)).add
    (h.pays_displacement hn b i)
  rw [max_self, max_self, mul_sub, sub_mul, sub_add_sub_cancel, sub_add_sub_cancel] at z
  exact z

end Quay

end HarmonicTransfer.CylinderCoordinates

end

/-! # Assembling the handoff -/

noncomputable section

namespace HarmonicTransfer.CylinderCoordinates
open Analysis.AsymptoticField ThroughLayer

section
open scoped FastPack CylinderEvolution.FastFlight FastHandoff

wvariable CylinderEvolution.Route.Law CylinderEvolution.Route.Formula FocusingFixedPoint.NominalLaw
  FocusingFixedPoint.NominalSync FocusingFixedPoint.NomExtra WideOnly LaunchLaw BirthLaw
variable [Memory.Differential] [FiberEquations.PagesTheory]

theorem law :
    letI := splice boost
    Notch.Law := by
  let := splice boost
  have g := FocusingFixedPoint.NominalLaw.law.toGood
  have v := valid_layer g rig_boost (fun _ hn => real_boost hn)
  refine
    { rig_boost := rig_boost
      rig_β := .pi fun k => .pi fun b => .pi fun i => (v k b i).rig
      rig_yD := rig_splice_yD boost g
      rig_H := (rig_traces boost).1
      rig_W := (rig_traces boost).2
      fits := ?_ }
  intro n hn
  refine
    { real_boost := real_boost hn
      real_β := funext fun k => funext fun b => funext fun i => (v k b i).real hn
      boost_low := boost_low hn
      boost_pad := boost_pad n
      continuity := continuity hn
      boost_sync := boost_sync hn
      fee := ?_
      yD_plain := splice_yD boost hn g
      H_plain := splice_H boost hn
      W_plain := splice_W boost hn }
  intro _ _ b i x hx
  exact {
    boost := pays_boost hn _ _ hx
    m := mask_fee hx (offer_nonneg ..) fun hp => hp.pays_diffM hn b i
    u := mask_fee hx (by tfast) fun hp => hp.pays_diffU hn b i
    l := mask_fee hx (by tfast) fun hp => hp.pays_diffL hn b i
    wx := mask_fee hx (by tfast) fun hp => hp.pays_diffX hn b i
    wa := mask_fee hx (by tfast) fun hp => hp.pays_diffA hn b i
  }

end

public theorem buildHandoff [FiberEquations.PagesTheory] [Memory.Differential] :
    WStep (CylinderEvolution.Route.Law CylinderEvolution.Route.Formula
      CylinderEvolution.Route.Weight FocusingFixedPoint.NominalLaw
      FocusingFixedPoint.NominalSync FocusingFixedPoint.NomExtra WideOnly LaunchLaw BirthLaw)
      (Seed Seed.Seam Seed.Law Notch Notch.Law : Notch.Concord) := by
  filter_upwards with p
  intros
  exact ⟨SeedPress.chosen, SeedPress.seam, SeedPress.law, splice boost, law, splice_concord boost⟩

end HarmonicTransfer.CylinderCoordinates

end

end OAI.MathematicalPhysics.NavierStokes
