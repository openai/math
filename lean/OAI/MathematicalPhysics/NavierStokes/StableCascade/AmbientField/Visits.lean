module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Trend
public import OAI.Analysis.AsymptoticField.ValuationHistory.MCad.Control
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientVelocitySpaces
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.View

/-!
# The three visit receipts

In each case there is a slowly moving linear map from VJet to
velocity, into Gevrey even for singular winds since we fill the
pole. We replace the paid wind by the image of the smooth ticket
proxy under the *same* extension. The primitive error is therefore
controlled by primitive ticket matching times the Lipschitz budget,
by variation.

Wide wind crosses an aperture change: we forward its resized
image into the narrow extension and crossfade to the wide one.
Both sides still deliver exactly the wide polynomial throughout
the core.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade

open Filter Set Topology
open scoped FastVector ContDiff

/-!
## Paying the solver wind voucher

Raw fees of the high-wind proxy, given a primitive bound in
the velocity space. We justify the latter invoice line in the
modeled setting; this file pays off the actual raw interval
and spatial bounds. Uses Banach completeness for
Bochner integration.
-/

namespace AmbientField
open Analysis.AsymptoticField ReturnCalibration Tests
open Basin (high)
open Main (Downbeat)
open scoped FastCol

section
open Activation

variable [Scale] [p : Params]

private def debit (g : Grade) :=
  -(Expo.visc * p.S g.voucher * (1000 : ℕ))

private lemma as_raw (g : Grade) (i) : scalePower (debit g) i = (g.reserve i ^ 1000)⁻¹ := by
  rw [debit, scalePower_neg, scalePower_mul_natCast]
  rfl

private lemma strict [Separated p] (g : Grade) (v : high.Vel)
    (h : ‖v‖ ≤ error 968.1) : ‖high.thin 1 v‖ < Real.exp (debit g) := by
  refine ((high.thin 1).le_of_opNorm_le_of_le (high.norm_thin 1) h).trans_lt ?_
  unfold Basin.pot debit
  cases g <;> trop []

private lemma pass_bc {z : high.Vel} {Z : ∀ i, high.Raw i} (hz : Represents Z z)
    {a : ℝ} (h : ‖high.thin 1 z‖ < Real.exp a) :
    Ev i, bcNorm 1 (Z i) ≤ scalePower a i := by
  refine ((high.represents_thin 1 hz).eventually_lt h).mono fun i hi => ?_
  rw [SolX.norm_eq] at hi
  exact hi.le

private def readback {i} (q : Raw.High i) : R.Movie := fun t => q t

private lemma regular {i} (q : Raw.High i) (s : Set ℝ) :
    CxRPer ∞ (P i) (readback q) s :=
  (SmTime.ofGev (scalePower_pos ..) 0 q).cxr.mono (subset_univ _)

private lemma prim {i} (d q : Raw.High i) (a b : ℝ) :
    (fun x => ∫ t in a..b, d t x - readback q t x) =
      ⇑(∫ t in a..b, (d - q) t) := by
  have := SolX.complete (show 0 < radiusHigh i from scalePower_pos ..) (P i)
  funext x
  exact (SolX.eval x).intervalIntegral_comp_comm ((d - q).intervalIntegrable a b)

variable [Downbeat] [Cuts]

omit p in
private lemma rest (handoff : ti = Hyper.mk Downbeat.stop)
    {T} (ht : Ev i, T i ∈ R.rest i) : Hyper.mk T ∈ Icc ti Age.last := by
  rw [handoff, Age.last_eq, mem_Icc]
  transfer i [ht]
  exact ht

variable [Cuts.OK] [Separated p]

private lemma invoice (handoff : ti = Hyper.mk Downbeat.stop)
    {d q : high.Wind}
    {D Q : ∀ i, Raw.High i} (hd : Represents D d) (hq : Represents Q q)
    (size : ‖q‖ ≤ tier 700)
    (fine : MCad.IILe ti Age.last (d - q) (error 968.1)) (g : Grade) :
    Ev i, Draft g i (D i) (readback (Q i)) := by
  have cheap : Ev i, ‖Q i‖ < PhysicalCascade.big 955 i :=
    hq.eventually_lt (size.trans_lt (by trop []))
  have fine' : Ev i, ∀ t ∈ R.rest i,
      bcNorm 1 ⇑(∫ u in Downbeat.stop i..t, (D i - Q i) u) ≤ scalePower (debit g) i := by
    refine holds_all.mpr fun T => holds_imp.mpr fun ht => ?_
    have hs := rest handoff ht
    have a : Represents Downbeat.stop ti.col := Hyper.projectsTo_mk.mp
      (by rw [← handoff]; exact moderate_ti.represents)
    have b := Hyper.projectsTo_mk.mp
      ((Age.slow_last.of_le (ti_pos.le.trans hs.1) hs.2).moderate.represents)
    exact pass_bc (MCad.represents_ii a b (hd.sub hq)) (strict _ _ (fine _ (Icc_subset_uIcc hs)))
  filter_upwards [cheap, fine'] with i cheap bill
  refine ⟨regular _ _, fun t _ x =>
    ((Q i t).norm_apply_le x).trans (((Q i).norm_apply_le _).trans cheap.le), ?_⟩
  intro t ht
  rw [prim, ← as_raw]
  exact bill t ht

/-- Paying a visit with a proposed substitute wind in the velocity space. -/
public lemma visit_of_model {d : high.Wind} {w : 𝓡 × AsymptoticVector3 → AsymptoticVector3}
    (handoff : ti = Hyper.mk Downbeat.stop)
    (q : high.Wind) (size : ‖q‖ ≤ tier 700)
    (fine : MCad.IILe ti Age.last (d - q) (error 968.1))
    (match_w : ∀ t ∈ Icc ti Age.last, ∀ y, ‖y‖ ≤ 1 →
      (1 ≤ t.col → Vent.clear (1, HarmonicTransfer.Slot.center t.col) y) →
      high.hear (q t) y = w (t.col,y)) :
    ∃ h, Visit d w h := by
  obtain ⟨Q,hq⟩ := exists_represents q
  refine ⟨fun i => readback (Q i),
    fun {_} g hd => invoice handoff hd hq size fine g,
    ?_⟩
  intro T t Y y ht h hy unit clear
  obtain rfl := (Hyper.projectsTo_mk.mpr ht).col
  have gap (ht : 1 ≤ (Hyper.mk T).col) :
      Vent.clear (1, HarmonicTransfer.Slot.center (Hyper.mk T).col) y := by
    simpa only [Vent.clear, one_smul] using clear ht
  rw [← match_w _ (rest handoff h) _ unit gap]
  exact high.represents_hear (Rep.atCad hq rfl) hy

end

/-! ## Model ticket receipt -/

open FrameRegistration
open Vent (reg pole)

section
variable [Scale] [p : Params]

private abbrev Port := 𝓡 → FieldsAt →L[𝓡] high.Vel

private structure Priced (L : Port) : Prop where
  ni : NearlyInternal (fun z : 𝓡 × FieldsAt => L z.1 z.2)
  norm (t) : ‖L t‖ ≤ tier 510
  lip (s t) : ‖L s - L t‖ ≤ tier 510 * ‖s - t‖

private abbrev loc (t : 𝓡) : Position := (1, HarmonicTransfer.Slot.center t)

variable [Cuts] [Cuts.OK]

private lemma times : ti ≤ Age.last :=
  (ti_right.trans (right_one.trans Age.good.one_lt_last)).le

private lemma modTime {t} (ht : t ∈ Icc ti Age.last) : t.Moderate :=
  moderate_ti.between Age.slow_last.moderate ht.1 ht.2

private lemma duration {t} (ht : t ∈ Icc ti Age.last) : t.col ∈ AssayBounds.duration :=
  ⟨(modTime ht).col_nonneg (ti_pos.le.trans ht.1),
    (modTime ht).represents.le Age.projectsTo_last ht.2⟩

private lemma life : Icc ti Age.last ⊆ Hyper.colRange (uIcc 0 Age.C.last) :=
  fun _ ht => ⟨modTime ht, Icc_subset_uIcc (duration ht)⟩

variable {l r : Tm} {a : Fields} {b : AssayBounds.Proxy}

private lemma fine (tk : AssayBounds.Ticket l r a b) {c : Fields}
    (hc : MCad.Traces c b (Icc ti Age.last)) :
    MCad.IILe ti Age.last (a - c) AssayBounds.voucher := by
  intro t ht
  rw [uIcc_of_le times] at ht
  have hl := left_mem_Icc.mpr times
  rw [map_sub, (hc.mono (ordConnected_Icc.uIcc_subset hl ht)).ii_eq_intervalIntegral moderate_ti
    (modTime ht)]
  exact tk.match_intervalIntegral _ (duration hl) _ (duration ht)

variable [Separated p] {L : Port}

private lemma send (h : Priced L) {d : high.Wind}
    (small : MCad.IILe ti Age.last a AssayBounds.voucher)
    (read : ∀ t ∈ Ico ti Age.last, d t = L t.col (a t)) :
    MCad.IILe ti Age.last d (error 968.1) := by
  have : ∀ i, CompleteSpace (high.Raw i) := fun _ => SolX.complete (scalePower_pos ..) _
  have late := Age.slow_last
  have pos : 0 ≤ tier 510 := (Real.exp_pos _).le
  refine (small.variation (A := fun t => L t.col) moderate_ti late.moderate times
    pos pos le_rfl ?_ (fun _ _ => ILinear.clm _) (fun _ _ => h.norm _)
    (fun _ _ _ _ => h.lip ..) ?_).mono ?_
  · exact h.ni.after ((NearlyInternalOn.hcol NearlyInternalOn.id.fst
      (fun _ h => modTime (Ico_subset_Icc_self h.1))).prod NearlyInternalOn.id.snd)
  · intro t ht
    rw [read t ht, sub_self, norm_zero]
  · trop [late.norm_col, (late.of_le ti_pos.le times).norm_col]

variable [Downbeat]

private lemma visit (handoff : ti = Hyper.mk Downbeat.stop)
    (tk : AssayBounds.Ticket l r a b) (h : Priced L)
    {d : high.Wind} {w : 𝓡 × AsymptoticVector3 → AsymptoticVector3}
    (core : ∀ t y, ‖y‖ ≤ 1 → (1 ≤ t → Vent.clear (loc t) y) →
      high.hear (L t (b t)) y = w (t, y))
    (read : ∀ t ∈ Ico ti Age.last, d t = L t.col (a t)) :
    ∃ H, Visit d w H := by
  have nb := tk.fine.reg.ni.mono (subset_univ (uIcc 0 Age.C.last))
  have nq := h.ni.after (NearlyInternalOn.id.prod nb)
  have tq := (MCad.traces_ofCurve nq).mono life
  refine visit_of_model handoff (MCad.ofCurve 0 Age.C.last (fun t => L t (b t))) ?_ ?_ ?_
  · refine MCad.norm_le fun t => ?_
    rw [MCad.ofCurve_apply nq]
    let s := Hyper.clipCol 0 Age.C.last t
    change ‖L s (b s)‖ ≤ _
    refine ((L s).le_opNorm _).trans ?_
    trop [h.norm s, tk.bound s]
  · have tb := (MCad.traces_ofCurve nb).mono life
    refine send h (fine tk tb) fun t ht => ?_
    have ht' := Ico_subset_Icc_self ht
    rw [MCad.sub_apply, MCad.sub_apply, tq t ht', tb t ht', map_sub, read t ht]
  · intro t ht
    rw [tq t ht]
    exact core _

end

/-! ## Velocity maps: slow variation and core reading -/

section
variable [Scale] [Params] [HarmonicTransfer.FarApart] [Vent] [Vent.Law]

private lemma slim_price : Priced (fun _ => reg .narrow high) := by
  refine ⟨(Vent.Law.ni_reg ..).after NearlyInternalOn.id.snd, fun _ => (Vent.Law.reg_norm ..).trans
    (by trop []), fun s t => ?_⟩
  rw [sub_self, norm_zero]
  exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

private lemma slim_read (j) {y} (hy : ‖y‖ ≤ 1) :
    high.hear (reg .narrow high j) y = VJet.ceval j (rm⁻¹ • y) :=
  (Vent.Law.hear_reg ..).core j (hy.trans (show 1 ≤ ‖rm‖ by trop []))

omit [Vent] [Vent.Law] in
private lemma Rc_ge : 1 ≤ ‖HarmonicTransfer.Rc‖ := by trop []

private lemma sing_price : Priced (fun t => pole (loc t)) := by
  have nl : NearlyInternal loc :=
    (NearlyInternalOn.const _).prod
      (((NearlyInternalOn.const _).sub NearlyInternalOn.id).smul (.const _))
  refine ⟨Vent.Law.ni_pole.after (f := fun z : 𝓡 × FieldsAt => (loc z.1, z.2))
      ((nl.after NearlyInternalOn.id.fst).prod NearlyInternalOn.id.snd),
    fun _ => (Vent.Law.pole_norm _).trans (by trop []), fun s t => ?_⟩
  refine (Vent.Law.lip _ _).trans ?_
  rw [loc, loc, Prod.mk_sub_mk, sub_self, Prod.norm_def, HarmonicTransfer.Slot.center_sub_center,
    norm_zero, max_eq_right (norm_nonneg _), norm_smul,
      norm_sub_rev t, HarmonicTransfer.Slot.norm_boost]
  trop []

public lemma sing_read [HarmCol] (t j) {y} (hy : ‖y‖ ≤ 1)
    (h : Vent.clear (1, HarmonicTransfer.Slot.center t) y ∨ j = 0) :
    high.hear (pole (1, HarmonicTransfer.Slot.center t) j) y =
      HarmonicTransfer.Slot.singFieldR t j y := by
  rcases h with h | rfl
  · have base : ‖(loc t).1 - 1‖ < 1 := by rw [loc, sub_self, norm_zero]; exact zero_lt_one
    refine (Vent.Law.hear_pole.core j base (hy.trans Rc_ge) h).trans ?_
    rw [Vent.target, HarmonicTransfer.Slot.singFieldR,
      loc, one_smul, div_one, smul_smul, div_eq_inv_mul]
  · rw [map_zero, Basin.hear_zero, HarmonicTransfer.Slot.singFieldR, VJet.couter_zero, smul_zero]
    rfl

public lemma direct_read (j) {y} (hy : ‖y‖ ≤ 1) :
    high.hear (reg .wide high j) y = evalWide j y :=
  (Vent.Law.hear_reg ..).core j (hy.trans Rc_ge)

/-! Wide: crossfade. -/

private abbrev throughSlim := (reg .narrow high).comp resize

private def widePort : Port := fun t =>
  mix t • throughSlim + (1 - mix t) • reg .wide high

omit [Vent] [Vent.Law] [HarmonicTransfer.FarApart] in
private lemma mix_lip (s t) :
    ‖mix s - mix t‖ ≤ ‖s - t‖ * cap 210 := by
  have h := MixLaw.reg.lip_of_cjet (x := t) (y := s) isOpen_univ (fun _ _ => trivial)
    (inv_pos.mpr (Real.exp_pos _)) (fun z _ => (MixLaw.jet z).mono_set
      (fun _ hv => mem_closedBall_zero_iff.mp hv))
  rwa [one_div, inv_inv] at h

omit [Vent] [Vent.Law] in
private lemma crossfade {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    [IsUltrametricDist E] {x y : E} (hx : ‖x‖ ≤ cap 217) (hy : ‖y‖ ≤ cap 217) :
    let f t := mix t • x + (1 - mix t) • y
    (∀ t, ‖f t‖ ≤ tier 510) ∧ (∀ s t, ‖f s - f t‖ ≤ tier 510 * ‖s - t‖) := by
  refine ⟨fun t => ?_, fun s t => ?_⟩
  · trop [hx, hy, MixLaw.norm t]
  · rw [add_sub_add_comm, ← sub_smul, ← sub_smul, sub_sub_sub_cancel_left]
    trop [hx, hy, mix_lip s t, norm_sub_rev (mix t) (mix s)]

variable [HarmColShift]

private lemma wide_price : Priced widePort := by
  have n : ‖throughSlim‖ ≤ cap 217 :=
    (ContinuousLinearMap.opNorm_comp_le ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) FrameRegistration.norm_resize_le_one).trans
        (Vent.Law.reg_norm ..))
  have fade := crossfade n (Vent.Law.reg_norm .wide high)
  have m : NearlyInternal (fun z : 𝓡 × FieldsAt => mix z.1) :=
    MixLaw.reg.ni.after NearlyInternalOn.id.fst
  exact ⟨(m.smul (NearlyInternalOn.id.snd.clm throughSlim)).add
    (((NearlyInternalOn.const _).sub m).smul (NearlyInternalOn.id.snd.clm _)), fade.1, fade.2⟩

private lemma wide_read (t j) {y} (hy : ‖y‖ ≤ 1) :
    high.hear (widePort t j) y = evalWide j y := by
  change high.hear
    (mix t • reg .narrow high (resize j) + (1 - mix t) • reg .wide high j) y = _
  rw [Basin.hear_add, Basin.hear_smul, Basin.hear_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, slim_read _ hy, FrameRegistration.eval_resize, direct_read _ hy,
    ← add_smul, add_sub_cancel, one_smul]

end

/-! ## The drive identities

The slowly moving port pushes even the rough inputs to the exact
weather on the visit. In particular the clipping of the wide channel
causes no discrepancy during the crossfade.
-/

section
wvariable WindLine

private abbrev ticketFeed (x y z : Fields) : Feed.X :=
  ((x, y), 0, 0, z, 0)

private abbrev wind (f : Feed.X) (t : Tm) : high.Vel := (trend f).2.1.2 t

private lemma cavity (x y z) {t} (ht : t ∈ Ico 1 Age.last) :
    wind (ticketFeed x y z) t = reg .wide high (y t) + pole (loc t.col) (z t) := by
  unfold wind
  rw [WindLine.cavity _ ht]
  unfold cavityWind
  change _ + Vent.move _ _ (0, (0 : Trail) t) + ((0 : MCad 𝓡) t) • _ = _
  rw [MCad.zero_apply, MCad.zero_apply, Prod.mk_zero_zero, map_zero, zero_smul,
    add_zero, add_zero]

variable {t l r : Tm} {a : Fields} {b : AssayBounds.Proxy}

private lemma formula (x y z : Fields) (ht : t ∈ Ico ti Age.last)
    (off : t < 1 → z t = 0) :
    wind (ticketFeed x y z) t =
      mix t.col • reg .narrow high (x t) + (1 - mix t.col) • reg .wide high (y t)
        + pole (loc t.col) (z t) := by
  rcases lt_or_ge t 1 with h | h
  · rw [off h, map_zero, add_zero]
    exact WindLine.ramp _ ⟨ht.1, h⟩
  · have m := MixLaw.wide (MixLaw.times.2.2.le.trans (one_le_col ⟨h, ht.2⟩))
    rw [m, zero_smul, zero_add, sub_zero, one_smul]
    exact cavity x y z ⟨h, ht.2⟩

public lemma slim_drive (a : Fields) (off : right ≤ t → a t = 0)
    (ht : t ∈ Ico ti Age.last) :
    (trend (AssayBounds.narrow a)).2.1.2 t = reg .narrow high (a t) := by
  refine (formula a 0 0 ht (fun _ => MCad.zero_apply _)).trans ?_
  simp only [MCad.zero_apply, map_zero, smul_zero, add_zero]
  rcases le_total t right with e | e
  · rw [WindLine.pure ht.1 e, one_smul]
  · rw [off e, map_zero, smul_zero]

private lemma sing_drive (hl : 1 ≤ l) (tk : AssayBounds.Ticket l r a b)
    (ht : t ∈ Ico ti Age.last) :
    wind (AssayBounds.singular a) t = pole (loc t.col) (a t) := by
  have off (h : t < 1) : a t = 0 := tk.off (fun h' => h.not_ge (hl.trans h'.1))
  refine (formula 0 0 a ht off).trans ?_
  simp only [MCad.zero_apply, map_zero, smul_zero, zero_add]

private lemma wide_drive (ht : t ∈ Ico ti Age.last) :
    wind (AssayBounds.wide a) t = widePort t.col (a t) := by
  refine (formula (MCad.post resize a) (MCad.fromTime right a) 0 ht
    (fun _ => MCad.zero_apply _)).trans ?_
  rw [MCad.zero_apply, map_zero, add_zero, MCad.post_apply (ILinear.clm resize).ni]
  refine congrArg (mix t.col • reg .narrow high (resize (a t)) + ·) ?_
  change _ = (1 - mix t.col) • reg .wide high (a t)
  rcases le_total t right with e | e
  · rw [WindLine.pure ht.1 e, sub_self, zero_smul, zero_smul]
  · rw [MCad.fromTime_apply, ite_eq_left e]

end

public theorem visits [HarmCol] [HarmColShift] :
    WStep (WindLine Cuts.OK HarmonicTransfer.FarApart Vent.Law) (: Visits) := by
  filter_upwards
  intros
  constructor
  · intro _ _ _ _ _ _ hr tk
    exact visit WindLine.handoff tk slim_price (fun _ _ hy _ => slim_read _ hy)
      (fun _ => slim_drive _ (fun e => tk.off fun h => h.2.not_ge (hr.trans e)))
  · intro _ _ _ _ _ _ _ tk
    exact visit WindLine.handoff tk wide_price (fun _ _ hy _ => wide_read _ _ hy)
      (fun _ => wide_drive)
  · intro l _ _ _ hl hl' hr tk
    refine visit WindLine.handoff tk sing_price ?_ (fun _ => sing_drive hl tk)
    intro t y hy clear
    refine sing_read _ _ hy ?_
    rcases le_total 1 t with h | h
    · exact .inl (clear h)
    · have hm := Age.slow_last.of_le (zero_le_one.trans hl) (hl'.trans hr)
      have lb : 1 ≤ l.col := Age.projectsTo_one.le hm.moderate.represents hl
      exact .inr (tk.packed fun mem => mem.1.not_ge
        ((h.trans lb).trans (le_add_of_nonneg_right (cpowN_pos _).le)))

end AmbientField
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
