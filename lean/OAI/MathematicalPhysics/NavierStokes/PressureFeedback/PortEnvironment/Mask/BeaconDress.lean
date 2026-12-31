module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Bearing.SymbolAlgebra
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Reader
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Filter
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.JetScale
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.PricesAndConservativeDerivatives


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open SmoothRepresentative
open SpatialIntegral OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.PortEnvironment.Mask

open Cadence Analysis.AsymptoticField Ports MovingDomain StressInverse PressureFeedback Moments Set
open Material Watch
open HarmonicTransfer (FarApart)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

@[expose] public section

/-! ## The patch for calibration -/

/-- Base price for patch invoicing. -/
abbrev base (t : Tier) := t.fee 305 335 538

-- Rates and workspace on the patch.
abbrev tick (t : Tier) := (t.fee 306 336 540)⁻¹
abbrev slot (t : Tier) := (t.fee 306 432.85 540)⁻¹
abbrev w (t : Tier) (_ : 𝓡) := tick t
abbrev ringSet (t : Tier) : Set AsymptoticVector3 := steps (slot t)

omit [Scale] in lemma tick_pos (t : Tier) : 0 < tick t := inv_pos.mpr (Real.exp_pos _)
omit [Scale] in lemma slot_pos (t : Tier) : 0 < slot t := inv_pos.mpr (Real.exp_pos _)

variable [Farm]

abbrev stage : Set ST := scan ×ˢ yard 8

/-- Placement as viewed in patch coordinates `x' = d.psi x`. -/
def patchY (d : ProbeBudget) := Bearing.roll d.psi d.Y

/-- Core inputs at the station. Spatial marker on the *original labels*
is sufficient; on-mask patch transfer preserves χ to .74. -/
structure Here [Return.Baseline] (d : ProbeBudget)
    (χ : AsymptoticVector3 → 𝓡) : Prop extends d.World where
  omega : d.omega = yard 8
  box : Bearing.Box d.psi
  reverse : Bearing.Box (Bearing.undo d.psi)
  site : ∃ r, Beacon.Station r χ
  support : Function.support χ ⊆ yard 7
  marker {q : ST} : q.1 ∈ scan → χ q.2 ≠ 0 → q ∈ d.K

/-- Polarization, required on E and P (where patch labels are original labels). -/
def Target (i : Tier) (Y : Vec) (χ : AsymptoticVector3 → 𝓡) (e : Vec) :=
  i ≠ .K → ∀ t ∈ scan, ∀ x, χ x ≠ 0 →
    ∃ c : 𝓡, MovingDomain.frame Y (t, x) *ᵥ O2.spin x = c • e (t, x)

end

/-! ## Helpers for physical transfer -/

/-- Temporal mask taper. -/
def silk := cgate openTime shutTime (cpowN (-p.B 300))

lemma regular_silk : Regular silk := cgate.reg _ _ _

lemma lit {t} (h : silk t ≠ 0) : t ∈ watch :=
  Ioo_subset_Icc_self (cgate.support (cpowN_pos _) h)

def threshold (d : ProbeBudget) : 𝓡 := if d.tier = .K then 0.74 else 3 / 4

omit p in
lemma threshold_pos (d : ProbeBudget) : 0 < threshold d := by unfold threshold; split <;> norm_num

variable {d : ProbeBudget} {χ : AsymptoticVector3 → 𝓡} {m U : Stress}

omit p in
/-- Negative divergence commutes with pushforward for supported stress. -/
lemma signal {Ω K Y} (p : IsChange Ω Y)
    {S : AsymptoticVector3 → AsymptoticMatrix3} (hr : RegularOn S Ω)
      (hk : MovingDomain.Inset Ω K) (hi : MovingDomain.Inside Ω K S) :
    MovingDomain.put Ω Y (-MovingDomain.sdivAt Y S) = negDiv (MovingDomain.put Ω Y S) := by
  ext x i
  rw [negDiv]
  let v := fun y => S y i
  have hv : MovingDomain.Inside Ω K v :=
    fun _ hy hn => hi hy (fun hz => hn (by dsimp only [v]; rw [hz]; rfl))
  rw [show (fun y => MovingDomain.put Ω Y S y i) = MovingDomain.put Ω Y v by
    funext y; exact (MovingDomain.put_map (fun A : AsymptoticMatrix3 => A i) rfl).symm,
    p.cdiv_put hk (hr.rowApply i) hv]
  exact (MovingDomain.put_map (fun u : AsymptoticVector3 => u i) rfl).symm.trans
    (MovingDomain.put_map Neg.neg (neg_zero))

lemma light [FarApart] (hd : d.dial.OK) {t} (ht : t ∈ Icc low d.high) : silk t = 1 := by
  obtain ⟨l, _, r, a, b⟩ := signal_gaps hd
  rw [norm_sub_rev] at b
  apply cgate.one (cpowN_pos _)
  · exact (le_sub_iff_add_le'.mp
      (col_lt (sub_nonneg.mpr l.le) (lt_of_lt_of_le (by tfast) a)).le).trans ht.1
  · exact ht.2.trans (le_sub_comm.mpr
      (col_lt (sub_nonneg.mpr r.le) (lt_of_lt_of_le (by tfast) b)).le)

/-! ## Costs: armor from jets; armor loans to solver ledger

`shell` thickens the mixed Armor rates to clear jet→loan; on K it
is compressed vertically to fit into `ringSet` through the
ill-conditioned patch transition.
-/

abbrev z (t : Tier) := t.which (slot t) (slot t) (Real.exp (-3 * p.B 800))

def band (t : Tier) := {v : AsymptoticVector3 | ‖v‖ ≤ slot t ∧ ‖v 2‖ ≤ z t}

abbrev shell (t : Tier) : Set ST := steps (tick t) ×ˢ band t

omit [Scale] in lemma latch_pos (t : Tier) : 0 < latch t := Real.exp_pos _

section
variable [FarApart]

lemma zero_band (t : Tier) : 0 ∈ band t :=
  ⟨by rw [norm_zero]; exact (slot_pos t).le, by rw [Pi.zero_apply]; cases t <;> tfast⟩

omit [Scale] in lemma latch_lt (t : Tier) : latch t ≤ bustle t := by
  unfold bustle latch
  cases t <;> tfast

lemma dilate {t : Tier} {q v} (hv : v ∈ (thick t).dir q ∨ v = 0) :
    cpowN (p.B 303) • v ∈ shell t := by
  rcases hv with ⟨h, k⟩ | rfl
  · obtain ⟨hx, hz⟩ := (cap_le (latch_pos t) (latch_lt t)).mp k
    simp only [bustle, latch, visor] at h hx hz
    simp only [shell, band, steps, mem_ofPred_eq, mem_prod, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, norm_smul]
    refine ⟨(mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_,
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans ?_,
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans ?_⟩
    all_goals cases t <;> tfast
  · rw [smul_zero]
    exact ⟨mem_ofPred.mpr ((norm_zero).trans_le (tick_pos t).le), zero_band t⟩

section
variable {t : Tier}

lemma shell_lineExtensionBound (hm : Regular m) (h : ∀ q, JetBound (shell t) m q t.G) :
    MovingDomain.LineExtensionBound (thick t) m t.G :=
  ⟨(Real.exp_pos _).le, hm.ni, fun _ _ hv =>
    (MovingDomain.fare_of_cjet hm isOpen_univ (fun _ _ => trivial) (fun _ _ => h _) (by tfast)
      (dilate hv.dir)).extends⟩

lemma shell_temper (hm : Regular m) (h : ∀ q, JetBound (shell t) m q (bill (base t))) :
    Temper t m where
  loan := shell_lineExtensionBound hm fun q => (h q).mono (by cases t <;> tfast)
  dated := shell_lineExtensionBound (hm.cd uniqueDiffOn_univ _) fun q =>
    ((h q).dirDerivWithin_left_one (tick_pos _) fun _ ht => ⟨ht, zero_band _⟩).mono
      (by cases t <;> tfast)
end

omit [Scale] in
lemma rates (t : Tier) :
    (t.smooth ^ 32)⁻¹ ≤ (visor t)⁻¹ ∧ latch t ≤ t.H ∧ bustle t ≤ t.payZ := by
  unfold visor bustle latch
  cases t <;> exact ⟨by tfast, by tfast, by tfast⟩

lemma armor_sheet (h : d.Climate) : d.L.sheet.Sub (thick d.tier) where
  dom := subset_univ _
  dir := by
    rintro q hq v (⟨e, hv⟩ | ⟨e, hv⟩)
    · exact ⟨(h.clock.norm_le (h.time hq) hv).trans
        ((h.span (h.time hq)).trans (rates _).1), by rw [e, (cap_linear ..).map_zero]; simp⟩
    · exact ⟨by rw [e, norm_zero]; exact inv_nonneg.mpr (Real.exp_pos _).le,
        (cap_mono_both (latch_pos _) (latch_lt _) (h.z_lb (h.time hq)) (rates _).2.1
          ((rates _).2.2.trans (h.layout.z_lb _ (h.time hq))) _).trans hv.le⟩

/-- An anchor-derivative loan on each component pays divergence:
for each row, its physical Jacobian times `frameLate`
reads the corresponding row of the anchored stress derivatives;
one inverse frame, already paid in journal, recovers the Jacobian.
Outside journal everything vanishes on the relevant complement. -/
lemma anchor_div (h : d.Climate) (hr : RegularOn m d.D) {A : ℝ}
    (ha : ∀ i, MovingDomain.LineExtensionBound d.L (d.anchored i m) A)
      (hi : MovingDomain.Inside d.D (d.late ×ˢ univ) m) :
    MovingDomain.LineExtensionBound d.L (MovingDomain.sdivY d.Y m) (A * d.tier.G) := by
  have pos := (ha 0).nonneg
  refine h.lineExtensionBound_of_journal ?_
    (hi.sdivY (h.op.isOpen.sdiff (d.closed_late.prod isClosed_univ)))
  refine LineExtensionBound.pi (mul_nonneg pos (Real.exp_pos _).le) fun i => ?_
  let J := MovingDomain.jacY d.Y (fun p => m p i)
  suffices w : MovingDomain.LineExtensionBound d.L (fun q => J q * d.frameLate q) A by
    have jac : MovingDomain.LineExtensionBound d.journal J (A * d.tier.G) :=
      ((w.restrict h.journal_sub).matMul h.frameInv_bill).congr fun q hq => by
        dsimp only
        rw [mul_assoc, Matrix.mul_nonsing_inv _
          (isUnit_iff_ne_zero.mpr (h.frameLate_det (h.journal_sub.dom hq))), mul_one]
    exact jac.trace
  refine LineExtensionBound.of_entry pos
    (fun j k => ((ha k).entry i j).congr fun q hq => ?_)
  have r := hr.regAt (h.op.isOpen.mem_nhds hq)
  suffices (J q * d.frameLate q) *ᵥ asymptoticUnitVec k = d.anchored k m q i by
    rw [asymptoticUnitVec, Matrix.mulVec_single_one] at this
    exact congrFun this j
  dsimp only [J, MovingDomain.jacY, ProbeBudget.frameLate]
  rw [mul_assoc, ← mul_assoc ((MovingDomain.frame d.Y q)⁻¹),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h.move.det _ hq)),
    one_mul, ← Matrix.mulVec_mulVec, MovingDomain.frame_mulVec
      (r.rowApply i), r.cdr.dirDerivWithin_rowApply]
  rfl
end

/-! ## Workspace and dressing -/

abbrev toll (d : ProbeBudget) := bill (base d.tier)
abbrev room := scan ×ˢ (univ : Set AsymptoticVector3)
abbrev feed (d : ProbeBudget) : Set ST := steps (tick d.tier) ×ˢ ringSet d.tier

lemma open_room : IsOpen room := scan_region.isOpen.prod isOpen_univ

variable [Farm]

def rim : Set ST := watch ×ˢ yard 7

omit p in public lemma seven : yard 7 ⊆ yard 8 := yard_mono (by norm_num)
lemma rim_in : rim ⊆ stage := prod_mono watch_scan seven

section
variable [YardLaws]

public lemma stage_open : OpenRep stage := scan_region.prod (YardLaws.region 8)

lemma rim_closed : IsClosed rim := isClosed_Icc.prod (YardLaws.isClopen 7).isClosed

lemma inset_seven : MovingDomain.Inset (yard 8) (yard 7) :=
  YardLaws.margin (by norm_num) (by norm_num)

lemma inset : MovingDomain.Inset stage rim :=
  (Inset.of_kSet kSet_Icc watch_scan).prod inset_seven

lemma rim_anchor (hg : MovingDomain.Inside univ rim m) (i) :
    MovingDomain.Inside univ rim (d.anchored i m) :=
  fun _ hq hn => hg.cd (isOpen_univ.sdiff rim_closed) _ hq hn

end

/-- Template in original labels, clipped to the calibration window. -/
def dress (d : ProbeBudget) (U : Stress) : Stress :=
  stage.indicator fun q => silk q.1 • U (d.anchorPoint q)

lemma dress_apply (U) {q} (hq : q ∈ stage) :
    dress d U q = silk q.1 • U (d.anchorPoint q) :=
  indicator_of_mem hq _

lemma unpack {q} (hn : dress d U q ≠ 0) :
    q ∈ stage ∧ q.1 ∈ watch ∧ U (d.anchorPoint q) ≠ 0 := by
  have hq : q ∈ stage := by_contra fun hnq => hn (indicator_of_notMem hnq _)
  rw [dress_apply U hq] at hn
  obtain ⟨a, g⟩ := smul_ne_zero_iff.mp hn
  exact ⟨hq, lit a, g⟩

/-! ## Workspace compared to solver regions; patch chart -/

namespace Here
variable [Return.Baseline] (h : Here d χ)
include h

public lemma yard_support : Function.support χ ⊆ yard 8 := h.support.trans seven

variable [FarApart]

lemma done (t) (ht : t ∈ scan) : d.done ≤ t :=
  h.timing.done_le.trans ((show (0.5 : 𝓡) ≤ 1 by norm_num).trans (scan_slot ht).1.le)

lemma tall : scan ⊆ d.late :=
  fun t ht => ProbeBudget.late_upper (h.done t ht) ProbeBudget.done_late

lemma day : scan ⊆ d.days := fun t ht =>
  ⟨h.timing.final _ h.timing.done_mem _ (scan_exposed ht).1 (h.done t ht),
    ProbeBudget.late_active (h.tall ht)⟩

lemma fibre_eq {t} (ht : t ∈ scan) : MovingDomain.fibre d.D t = yard 8 :=
  (h.layout.omega _ (h.day ht)).1.trans h.omega

lemma floor : stage ⊆ d.floorplan := by
  rw [h.floor_eq, h.omega]
  exact prod_mono h.day Subset.rfl

public lemma clear {q} (hq : q ∈ stage) :
    1 ≤ ‖Moments.position q.1 (d.Y q)‖ :=
  h.look.clear _ (scan_exposed hq.1) _ (h.omega.ge hq.2)

public lemma patch_reg : RegularOn (patchY d) stage :=
  h.move.reg.comp
    (RegularOn.id.fst.prod <| h.reverse.reg.comp RegularOn.id.snd (fun _ hq => hq.2))
    (fun _ hq => (h.floor.trans inter_subset_left) ⟨hq.1, h.reverse.onto.mapsTo hq.2⟩)

section
variable [YardLaws] {t : 𝓡} {x : AsymptoticVector3}

omit [YardLaws] in lemma place (ht : t ∈ scan) :
  MovingDomain.Place (yard 8) (MovingDomain.freeze d.Y t) := by
  rw [← h.fibre_eq ht]
  exact h.move.place t

lemma chart (ht : t ∈ scan) : IsChange (yard 8) (MovingDomain.freeze (patchY d) t) :=
  h.box.change_roll (h.place ht).toIsChange

open Bearing

public lemma density_eq (ht : t ∈ scan) (hx : x ∈ yard 8) :
    density (patchY d) (t, x) = (jacobianWithin univ (undo d.psi) x).det := by
  have p := h.place ht
  have hy := h.reverse.onto.mapsTo hx
  change (jacobianWithin univ (MovingDomain.freeze d.Y t ∘ undo d.psi) x).det = _
  rw [jacobianWithin_comp (p.regAt hy).diff (h.reverse.at_x hx).diff,
    Matrix.det_mul, p.vol _ hy, one_mul]

end

/-! ## Temper through patch-coordinate derivatives

Mixed directions through the shell price all orders; for the first
derivative in space we exploit that anchoring pulls exactly to the
ordinary patch-coordinate derivative, cheap on a slow patch mask.
-/

section
variable [YardLaws]
open Filter Topology

lemma psi_fit {x} (hx : x ∈ yard 8) :
    PositiveOrderJetBound (band d.tier) d.psi x (ringSet d.tier) := by
  by_cases k : d.tier = .K
  · rw [k]
    refine h.box.fit (fun v hv => ⟨hv.1.trans ?_, hv.2.trans ?_⟩)
      (fun v hv => ⟨hv.1, (mul_le_mul_of_nonneg_right hv.2 (by tfast)).trans ?_⟩) hx
    all_goals tfast
  · rw [h.columns.simple k]
    exact .id ((norm_zero).trans_le (slot_pos _).le) fun _ hv => hv.1

lemma fit {q} (hq : q ∈ stage) :
    PositiveOrderJetBound (shell d.tier) d.anchorPoint q (feed d) :=
  have z : (0 : 𝓡) ∈ steps (tick d.tier) := norm_zero.trans_le (tick_pos _).le
  ((PositiveOrderJetBound.id z Subset.rfl).comp_fst fun _ hv => hv.1).prod
    ((h.psi_fit hq.2).comp_snd fun _ hv => hv.2)

lemma dress_temper (hr : RegularOn U room)
    (hg : MovingDomain.Inside univ rim (dress d U))
    (hp : ∀ q ∈ room, JetBound (feed d) U q (toll d)) :
    Temper d.tier (dress d U) := by
  refine shell_temper ?_ fun q => ?_
  · refine inset.reg stage_open
      (((regular_silk.comp (show RegularOn _ stage from RegularOn.id.fst) (mapsTo_univ ..)).smul
        (hr.comp (h.anchorPoint_reg.mono h.floor) (fun _ hx => ⟨hx.1, trivial⟩))).congr
          (fun _ hx => dress_apply U hx)) hg
  · by_cases hq : q ∈ stage
    · have a : JetBound (steps (tick d.tier)) silk q.1 1 :=
        cgate.jetNorm (by cases d.tier <;> tfast)
      have b := ((a.comp_fst fun _ hv => hv.1).smul
        ((hp (d.anchorPoint q) ⟨hq.1, trivial⟩).comp (h.fit hq))).mono (one_mul (toll d)).le
      exact b.congr (Filter.eventually_of_mem (stage_open.isOpen.mem_nhds hq)
        (fun _ hx => dress_apply U hx))
    · refine (JetBound.zero (pow_nonneg (Real.exp_pos _).le _)).congr ?_
      exact hg.eventually_zero (isOpen_univ.sdiff rim_closed) trivial (fun hy => hq (rim_in hy))

lemma anchored_dress (hr : RegularOn U room) (hg : MovingDomain.Inside univ rim (dress d U)) (i) :
    d.anchored i (dress d U) = dress d (dirDerivWithin univ (0, asymptoticUnitVec i) U) := by
  funext q
  by_cases hq : q ∈ stage
  · let f (p : ST) := silk p.1 • U p
    have germ : dress d U =ᶠ[𝓝 q] fun z => f (d.anchorPoint z) :=
      eventually_of_mem (stage_open.isOpen.mem_nhds hq) fun _ hz => dress_apply U hz
    have ra := hr.regAt (open_room.mem_nhds (show d.anchorPoint q ∈ room from ⟨hq.1, trivial⟩))
    have rs := regular_silk.regAt (x := (d.anchorPoint q).1) univ_mem
    have rf := rs.comp RegularAt.id.fst
    refine (cds_congr_nhds (S := univ) germ [_]).trans
      ((h.anchored_comp (h.floor hq) (rf.smul ra) i).trans ?_)
    rw [rf.cdr.dirDerivWithin_smul ra.cdr, dress_apply _ hq,
      ProbeBudget.anchorPoint, ← rf.dirDerivWithin_right]
    simp [dirDerivWithin]
  · exact ((rim_anchor hg i).eq_zero trivial (fun hx => hq (rim_in hx))).trans
      (indicator_of_notMem hq _).symm

lemma tempered (hu : Slow scan (w d.tier) (ringSet d.tier) univ (toll d) U)
    (hg : MovingDomain.Inside univ rim (dress d U)) :
    Temper d.tier (dress d U) ∧ ∀ i, Temper d.tier (d.anchored i (dress d U)) := by
  refine ⟨h.dress_temper hu.reg hg (fun _ hq => (hu.paid _ hq.1 _ hq.2).jet), fun i => ?_⟩
  rw [h.anchored_dress hu.reg hg i]
  refine h.dress_temper ?_ ?_ (fun _ hq => (hu.space _ hq.1 _ hq.2 i).jet)
  · exact hu.reg.cds_univ open_room [_]
  · rw [← h.anchored_dress hu.reg hg i]
    exact rim_anchor hg i

end

/-! ## Armor and solver charging -/

/-- An armored and correctly issuing mask. -/
lemma paid (ha : Armor d χ m) {b}
    (ping : RegularOn m d.D → ∀ t ∈ Icc low d.high, d.ping (-MovingDomain.sdivY d.Y m) t = b) :
    d.Mask m b :=
  have s := armor_sheet h.toWorld.toClimate
  have g := ha.loan.restrict s
  have r := g.reg h.sheet
  { loan := g.mono (by ratify d.tier)
    inside := fun _ _ hn =>
      have e := ha.support hn
      have nz := ((threshold_pos d).trans_le e.2).ne'
      h.marker (watch_scan e.1) nz
    div := (anchor_div h.toClimate r (fun i => (ha.anchor i).loan.restrict s)
      (fun _ _ hn => ⟨h.tall (watch_scan (ha.support hn).1), trivial⟩)).mono
        (by ratify d.tier)
    ping := ping r }

lemma threshold_le {x} (hx : x ∈ yard 8)
    (hi : 3 / 4 ≤ χ (d.psi x)) : threshold d ≤ χ x := by
  unfold threshold
  split
  · obtain ⟨_, hχ⟩ := h.site
    have small : ‖χ (d.psi x) - χ x‖ < 1 :=
      (hχ.reg.lip_of_cjet isOpen_univ (fun _ _ => trivial)
        (inv_pos.mpr (Real.exp_pos _)) (fun y _ => hχ.jets y)).trans_lt (by trop [h.box.close _ hx])
    have edge : ‖(3 / 4 : 𝓡) - 0.74‖ = 1 := by norm_num
    exact (Fringe.lower ((Fringe.le hi).trans (.ball small)) (by norm_num) edge.ge).le
  · rename_i k
    rwa [h.columns.simple k] at hi

variable {e : Vec}

section
variable {b} (u : Moments.Mask (base d.tier) scan (w d.tier)
    (ringSet d.tier) χ (patchY d) e b U)
include u

lemma meets {q} (hn : dress d U q ≠ 0) : threshold d ≤ χ q.2 :=
  let ⟨hq, _, hu⟩ := unpack hn
  h.threshold_le hq.2 (u.support _ hq.1 _ hu)

lemma hit {q} (hn : dress d U q ≠ 0) : χ q.2 ≠ 0 :=
  ((threshold_pos d).trans_le (h.meets u hn)).ne'

lemma inside : MovingDomain.Inside univ rim (dress d U) :=
  fun _ _ hn => ⟨(unpack hn).2.1, h.support (h.hit u hn)⟩

variable (target : Target d.tier d.Y χ e)
include target

lemma armor [YardLaws] : Armor d χ (dress d U) := by
  obtain ⟨t, a⟩ := h.tempered u.slow (h.inside u)
  suffices P : ∀ q, (dress d U q).IsSymm ∧ (dress d U q).trace = 0 ∧
      (d.tier ≠ .K → dress d U q *ᵥ (MovingDomain.frame d.Y q *ᵥ O2.spin q.2) = 0) from
    ⟨t, a, fun hn => ⟨(unpack hn).2.1, h.meets u hn⟩,
      fun q => (P q).1, fun q => (P q).2.1, fun k q => (P q).2.2 k⟩
  rintro ⟨t', x⟩
  by_cases hn : dress d U (t', x) = 0
  · simp [hn]
  obtain ⟨hq, _, _⟩ := unpack hn
  rw [dress_apply _ hq, ProbeBudget.anchorPoint, Matrix.trace_smul, u.trace t' hq.1, smul_zero]
  refine ⟨(u.symm _ hq.1 _).smul _, rfl, fun k => ?_⟩
  obtain ⟨c, eq⟩ := target k t' hq.1 x (h.hit u hn)
  rw [eq, h.columns.simple k, id_eq, Matrix.smul_mulVec, Matrix.mulVec_smul, u.plane _ hq.1,
    smul_zero, smul_zero]

/-- Physical transfer of calibration. On signal days the taper is 1;
the pushed dress `g` then matches `U` along the patch chart. -/
lemma send [YardLaws] [HarmCol] [HarmMomentTheory] : d.Mask (dress d U) b := by
  refine h.paid (h.armor u target) (fun hr t ht => ?_)
  have on := light h.timing.dial ht
  have day := watch_scan (lit (on.symm ▸ one_ne_zero))
  have p := (h.place day).toIsChange
  let s := MovingDomain.freeze (dress d U) t
  let Y := MovingDomain.freeze d.Y t
  let g := MovingDomain.put (yard 8) Y s

  have rs : RegularOn s (yard 8) := h.fibre_eq day ▸ hr.freeze t
  have hs : MovingDomain.Inside (yard 8) (yard 7) s := fun _ _ hn => (h.inside u trivial hn).2
  have phys : Function.support g ⊆ Y '' yard 7 := (p.inside_put hs).support
  have lamp : Function.support (MovingDomain.freeze U t) ⊆ yard 7 :=
    fun _ hx => h.support ((show (0 : 𝓡) < 3 / 4 by norm_num).trans_le
      (u.support t day _ hx)).ne'

  have hit {x} (hx : x ∈ yard 8) :
      patchY d (t, d.psi x) = Y x ∧ g (Y x) = U (t, d.psi x) := by
    refine ⟨h.box.turn d.Y hx, (p.put_apply hx).trans ?_⟩
    exact (dress_apply _ ⟨day, hx⟩).trans (by rw [on, one_smul]; rfl)

  obtain ⟨K, hk, hseven, height⟩ := inset_seven
  unfold ProbeBudget.ping
  rw [h.fibre_eq day, show MovingDomain.freeze
    (-MovingDomain.sdivY d.Y (dress d U)) t = -MovingDomain.sdivAt Y s from rfl,
    signal p rs inset_seven hs]
  refine (u.calibrated _ day).ping (h.chart day)
    (fun _ hx => by rw [h.density_eq day hx]; exact h.reverse.pos hx) (lamp.trans seven)
    hk height (p.regular_put inset_seven rs hs) ?_ ?_ ?_
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := phys hz
    obtain ⟨a, g⟩ := hit (seven hx)
    exact ⟨_, hseven (lamp (fun hn => hz (g.trans hn))), a⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := phys hz
    exact clear_iff.mp (h.clear ⟨day, seven hx⟩)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := h.box.onto.surjOn hy
    rw [(hit hx).1]
    exact (hit hx).2

end

/-- Given a moment-calibration patch (with axis obeying the plane
specification), the solver is equipped with armored masks. -/
public lemma emit [YardLaws] [HarmCol] [HarmMomentTheory] [BeaconAPI] {Y₀}
    (hp : Patch (base d.tier) scan (w d.tier) (ringSet d.tier) χ (patchY d) Y₀ e)
    (target : Target d.tier d.Y χ e) :
    ∃ m, d.Masked m ∧ ∀ i, Armor d χ (m i) := by
  choose U hU using fun i => BeaconAPI.mask hp (note i) (norm_fixed_le _)
  exact ⟨fun i => dress d (U i), fun i => h.send (hU i) target, fun i => h.armor (hU i) target⟩

end Here
end PressureFeedback.PortEnvironment.Mask

end

end OAI.MathematicalPhysics.NavierStokes
