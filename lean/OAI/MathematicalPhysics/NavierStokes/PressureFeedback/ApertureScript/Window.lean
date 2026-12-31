module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stamp
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Account
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ActiveTimeNeighborhoods
public import OAI.Analysis.AsymptoticField.MovingDomain.MatrixBoundsOnArcs
import OAI.Analysis.AsymptoticField.MotionOperators
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RILedger
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Post
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Lift

/-!
# Actuator refunds through a window of the desk ledger

For column control we may price the residual on just a window
(active days and land for ordinary, a shorter time for beacon).
For debiting after a sale we combine this bound with support.
No boundary loss or cutoff needed (`Window`).

* P ordinary refund: deviator → body stress.
* K ordinary: deviator → rough stress. K beacon: raw → rough.
* EP beacon: also rough, thanks to late support.
* P beacon: raw *force*, not stress. Indeed this residual isn't
  in body and we'd need a far stronger gain at the rough-stress
  rate in P. Here we paid through a spatial derivative too.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField Set Orr LeadingFrame NonlinearStack MovingDomain StressInverse
open PortEnvironment Motor
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params] {d : ProbeBudget} {land : Set AsymptoticVector3}

-- Feed to `trop` when absorbing twos into scales.
omit [Scale] [Params] in
lemma smallTwo : (0 : ℝ) < 2 ∧ (2 : ℝ) ≤ Real.exp 1 :=
  ⟨zero_lt_two, by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1⟩

/-! ## Beacon transactions -/

def Slice.pulse (w : 𝓡 → 𝓡) (S : Stress) : Stress :=
  fun p => w p.1 • S p

abbrev RayPacket (d : ProbeBudget) (f : 𝓡 → 𝓡) :=
  Crest d.dial.beacon⁻¹ d.tier.tall low d.high f d.tier.diagnose

lemma pulse_reg (h : d.Climate)
    {f} (hf : RayPacket d f) {V : Stress} (hv : RegularOn V d.D) :
    RegularOn (Slice.pulse f V) d.D :=
  ((hf.fee.reg (band_ok (inv_pos.mpr h.timing.dial.pos))).comp
    RegularOn.id.fst (mapsTo_univ ..)).smul hv

section

variable [HarmonicTransfer.FarApart]

omit [Scale] in
private lemma latch_bounds (t : Tier) :
    0 < latch t ∧ latch t ≤ bustle t ∧
    (t.H)⁻¹ ≤ (latch t)⁻¹ ∧
    (t.payZ)⁻¹ ≤ (bustle t)⁻¹ := by
  cases t <;> simp only [bustle, Tier.which, latch] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> trop []

lemma fast_thick (d : ProbeBudget) (land) :
    (fastRun d land).sheet.Sub (thick d.tier) := by
  obtain ⟨a, b, c, k⟩ := latch_bounds d.tier
  refine ⟨subset_univ _, ?_⟩
  rintro _ _ v (⟨hz, ht⟩ | ⟨hz, hx⟩)
  · refine ⟨ht.trans ?_, ?_⟩
    · unfold PortEnvironment.visor
      ratify d.tier []
    · rw [hz, (cap_linear ..).map_zero, norm_zero]; exact zero_le_one
  · obtain ⟨wx, wz⟩ := (cap_lt d.tier.H_pos d.tier.H_payZ).mp hx
    refine ⟨?_, (cap_le a b).mpr ⟨wx.le.trans c, wz.le.trans k⟩⟩
    rw [hz, norm_zero]
    exact (inv_pos.mpr (Real.exp_pos _)).le

end

/-! ## Reading a refund through a window -/

/-- Window can carry patch prices through paid rates. -/
def Window (d : ProbeBudget) (S : MovingDomain.Sheet ST) :=
  ∀ p ∈ d.paid.dom, p ∈ S.dom → (d.paid.patch p).sheet.Sub S

variable (h : d.Climate)
include h

lemma plaza_sub (hl : Plaza d land) : land ⊆ d.omega :=
  hl.subset.trans (h.era_sub h.timing.act_days.1)

lemma slow_paid (hl : Plaza d land) :
    (slowRun d land).sheet.Sub d.paid :=
  ⟨fun _ hp => h.day_mem hp.1 (plaza_sub h hl hp.2), fun _ => subset_rfl⟩

lemma slow_world (hl : Plaza d land) :
    (slowRun d land).sheet.Sub (slowRun d d.omega).sheet :=
  ⟨prod_mono subset_rfl (plaza_sub h hl), fun _ => subset_rfl⟩

lemma fast_world (hl : Plaza d land) :
    (fastRun d land).sheet.Sub (fastRun d d.omega).sheet :=
  ⟨prod_mono subset_rfl (plaza_sub h hl), fun _ => subset_rfl⟩

lemma fast_inside (hw : Runway d) (hl : Plaza d land) :
    (fastRun d land).sheet.dom ⊆ d.D :=
  fun _ hp => h.era_sub (hw.days hp.1).1 (hl.subset hp.2)

lemma Window.slow (hl : Plaza d land) : Window d (slowRun d land).sheet :=
  fun _ _ hp =>
    ⟨fun _ hq => ⟨h.days hq.1, hl.stable _ hp.2 _ hq.2.2.le⟩,
      fun _ => subset_rfl⟩

abbrev slim (d : ProbeBudget) (land : Set AsymptoticVector3) :=
  (fastRun d land).slim d.dial.beacon⁻¹

variable [HarmonicTransfer.FarApart]

lemma Window.slim (hw : Runway d) (hl : Plaza d land) :
    Window d (slim d land).sheet := by
  intro p hp hp'
  have he : ∀ q ∈ (d.paid.patch p).dom, q.1 ∈ scan := fun _ hq =>
    Watch.scan_near hp'.1 (hq.2.1.trans_lt ((h.timing.margin_clock (h.time hp.1)).trans (by trop [])))
  constructor
  · exact fun _ hq => ⟨he _ hq, hl.stable _ hp'.2 _ hq.2.2.le⟩
  · exact fun hq _ hv => hv.imp_left fun ht => ⟨ht.1, hw.slim _ (he _ hq) _ ht.2⟩

omit h in
lemma scan_late (hw : Runway d) : scan ⊆ d.late := by
  intro t ht
  have hs : t - 2 * tick ∈ scan := Watch.scan_near ht (by
    rw [sub_sub_cancel_left, norm_neg]
    trop [])
  rcases (hw.days hs).2 with hc | hc
  · exact Or.inl (le_sub_iff_add_le.mp hc)
  · right
    rwa [ProbeBudget.taperStart, add_comm d.act, ← sub_sub]

omit h [HarmonicTransfer.FarApart] in
lemma fast_scan (hw : Runway d) : Icc low d.high ⊆ scan :=
  fun _ ht => Watch.watch_scan ⟨hw.margins.1.le.trans ht.1, ht.2.trans hw.margins.2.2.le⟩

/-! ## Extending from a window -/

variable {S : MovingDomain.Sheet ST} {E F : Stress} {C : ℝ}

section

omit [HarmonicTransfer.FarApart]

private lemma Window.patch (w : Window d S) (hi : MovingDomain.Inside d.D S.dom E)
    {p : ST} (hp : p ∈ d.paid.dom) :
    (d.paid.patch p).sheet.Sub S ∨ EqOn E 0 (d.paid.patch p).dom := by
  by_cases hm : p ∈ S.dom
  · left; exact w p hp hm
  right
  intro q hq
  refine hi.eq_zero hq.1.1 fun hs => ?_
  exact hm ((w q hq.1 hs).dom ⟨hp, h.layout.paidOK.symm hp hq.2⟩)

lemma Window.pay (w : Window d S)
    (he : RegularOn E d.D) (hi : MovingDomain.Inside d.D S.dom E)
    (hf : MovingDomain.LineExtensionBound S F C) (eq : EqOn E F S.dom) :
    MovingDomain.LineExtensionBound d.paid E C := by
  refine LineExtensionBound.of_patches h.layout.paidOK hf.nonneg
    (he.ni.mono inter_subset_left) fun _ hp => ?_
  rcases w.patch h hi hp with sub | z
  · exact (hf.congr eq).restrict sub
  · exact ((LineExtensionBound.zero _).mono hf.nonneg).congr z

private lemma Window.raw (w : Window d S) (hp : d.tier = .P)
    (he : RegularOn E d.D) (hi : MovingDomain.Inside d.D S.dom E)
    (hf : ∀ i : Fin 3, MovingDomain.LineExtensionBound S
      (dirDerivWithin univ (0, asymptoticUnitVec i) F) C)
    (eq : EqOn E F S.dom) :
    MovingDomain.LineExtensionBound d.paid (MovingDomain.sdivY d.Y E) (C * d.tier.G) := by
  have hc := (hf 0).nonneg
  have nn := mul_nonneg hc (show 0 ≤ d.tier.G from (Real.exp_pos _).le)
  refine LineExtensionBound.of_patches h.layout.paidOK nn
    ((h.move.toTravel.reg_sdivY he).ni.mono inter_subset_left) fun p hy => ?_
  have op := (h.layout.paidOK.patch hy).open_dom
  rcases w.patch h hi hy with sub | z
  · have hd := h.ribbon.tallP hp _ (h.days hy)
    refine LineExtensionBound.pi nn fun i => ?_
    have hf' : MovingDomain.LineExtensionBound (d.paid.patch p)
      (MovingDomain.frame (fun x => E x i)) C := by
      refine LineExtensionBound.of_entry hc fun j k =>
        ((hf k).entry i j |>.restrict sub).congr fun x hx => ?_
      have ha := he.regAt (h.op.isOpen.mem_nhds hx.1.1)
      rw [MovingDomain.frame_apply (ha.rowApply i), ha.cdr.dirDerivWithin_rowApply,
        dirDerivWithin_congr_open op hx (eq.mono sub.dom)]
    exact (hf'.matMul (hd.inv.restrict (d.paid.patch_day p))).trace
  · exact ((LineExtensionBound.zero _).mono nn).congr fun x hx =>
      (MovingDomain.sdivY_congr .rfl (z.eventuallyEq_of_mem (op.mem_nhds hx))).trans
        (MovingDomain.sdivY_const _)

end

lemma backfill {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
    [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] {f : ST → X}
    (hf : MovingDomain.LineExtensionBound d.paid f C) (hi : MovingDomain.Inside d.D d.roof f) :
    MovingDomain.LineExtensionBound d.L f C :=
  h.lineExtensionBound_of_active
    (hf.restrict h.daybook_paid) fun _ hp hn => hi.eq_zero hp (fun hm => hn hm.2.1)

variable [HarmonicTransfer.Return.Baseline] (ho : d.Office)
include ho

lemma rebateFor (hn : d.tier ≠ .P)
    (hl : MovingDomain.LineExtensionBound d.L E (1 / 2)) (hi : MovingDomain.Inside d.D d.roof E) :
    Covered d (d.stress E) (1 / 2) := by
  refine Covered.rough ho ⟨ho.alpha.zero' (by norm_num), hl,
    hi.weaken inter_subset_left, fun _ => hi, ?_, fun e => (hn e).elim⟩
  intro _ p hp ht
  rw [hi.eq_zero hp, zero_smul, add_zero, deviator_zero, norm_zero]
  · exact mul_nonneg (div_nonneg (Real.exp_pos _).le ((by decide : Even 4).pow_nonneg _))
      (by norm_num)
  · exact fun hm => ht.not_gt (h.timing.pier_active (ProbeBudget.late_active hm.2.1))

lemma rebate (hn : d.tier ≠ .P)
    (hl : MovingDomain.LineExtensionBound d.paid E (1 / 2)) (hi : MovingDomain.Inside d.D d.roof E) :
    Covered d (d.stress E) (1 / 2) :=
  rebateFor h ho hn (backfill h hl hi) hi

lemma rebateFloor
    (hl : MovingDomain.LineExtensionBound d.paid E (1 / 2)) (hi : MovingDomain.Inside d.D d.floor E) :
    Covered d (d.stress E) (1 / 2) := by
  by_cases hp : d.tier = .P
  · exact Covered.body ho ⟨backfill h hl (h.roof hi), hi,
      fun _ => hl, fun e => (e hp).elim⟩
  · exact rebate h ho hp hl (h.roof hi)

lemma rebateFast (hw : Runway d) (hl : Plaza d land)
    (he : RegularOn E d.D) (hi : MovingDomain.Inside d.D d.roof E)
    (hs : MovingDomain.Inside d.D (scan ×ˢ land) E)
    {ways} (hf : Watch (slim d land) ways F C)
    (eq : EqOn E F (scan ×ˢ land))
    (hc : C * d.tier.G ≤ 1 / 2)
    (hb : d.tier = .P → bars ⊆ ways) :
    Covered d (d.stress E) (1 / 2) := by
  have w := Window.slim h hw hl
  by_cases hp : d.tier = .P
  · have li := w.raw h hp he hs (fun i => hf.space _ (hb hp ⟨i, rfl⟩)) eq
    have ix := hi.sdivY (Y := d.Y) h.diff_roof
    exact Covered.raw ho (h.raw_late (backfill h (li.mono hc) ix).neg ix.neg)
  · have le : C ≤ 1 / 2 :=
      (le_mul_of_one_le_right hf.bill.nonneg (four.1.trans d.tier.G_large).le).trans hc
    exact rebate h ho hp ((w.pay h he hs hf.bill eq).mono le) hi

end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes
