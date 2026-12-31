module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Dispatch
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.NSP
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketJets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools

/-!
# Harmonic form at endpoints and exact powered routing (Ci6)

To pass from pairing to full fields we'll need to know that runtime
spectral masks at endpoints drop no component of the kernel calculation.
We use the form of a message resulting from a passage, after frequency expansion.
The voltage-envelope results used decay and transverse bounds *without*
such an expansion. Here we only need coarse bounds.

We work in the socket frame, thus avoiding coordinate Jacobians on entry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false

-- Keep blocks of contract hypotheses together.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped FilterAll Ultra.Grow Ultra.LocalTools Ultra.UPar
section

open Ultra Pass Param MeasureTheory Micro _root_.Set
open EAlg hiding pack
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff FastInstances FastInstances.Normed

abbrev annulus (r : ℝ) := Icc r⁻¹ r
abbrev tray {n : ℕ} : Set (V n) := Metric.closedBall 0 1

theorem compact_tray {n : ℕ} : IsCompact (@tray n) := isCompact_closedBall ..

def sound (K : ℝ) (A : ℝ → CFld) (q : ℝ) (w : V 4) : Ten ℂ :=
  cis (K*q*label w) • A q w

/-- Annular superposition. -/
def synth (r K : ℝ) (A : ℝ → CFld) (w : V 4) : Ten ℂ :=
  ∫ q in annulus r, sound K A q w

/-- Data at the input of a passage; `D` and `K` also enter the amplitude. -/
structure Pickup (n : ℕ) where
  u : V n → ℝ
  X : V n → V 3
  G : V n → Ten ℂ
  B : Spool
  K : ℝ
  D : ℝ

namespace Pickup

variable {n : ℕ} (P : Pickup n)

abbrev z (p : V n) := (P.u p, P.X p, P.G p)
abbrev coord (q : ℝ) (w : V 4) (x : V 3) :=
  pack q (label w) x (transverse w)

abbrev scalar := P.D * (P.K / (2 * Real.pi))

def gather (w : V 4) : Ten ℂ :=
  P.D • intV fun p =>
    beam P.K 0 P.B (label w) (transverse w) (P.u p) (P.X p) *ᵥ P.G p

def atom (q : ℝ) (w : V 4) (p : ℝ × V 3 × Ten ℂ) : Ten ℂ :=
  cis (-(P.K*q*p.1)) • P.scalar • (P.B (coord q w p.2.1) *ᵥ p.2.2)

def amp (q : ℝ) (w : V 4) : Ten ℂ :=
  ∫ p in tray, P.atom q w (P.z p)

structure Set (r : ℝ) : Prop where
  regular : Round r P.B
  contU : Continuous P.u
  contX : Continuous P.X
  cont : Continuous P.G
  range (p : V n) : P.G p ≠ 0 → p ∈ tray

variable {P} {r : ℝ} (s : P.Set r)
include s

theorem Set.cz : Continuous P.z :=
  s.contU.prodMk (s.contX.prodMk s.cont)

theorem Set.atom_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → V 4} {q : E → ℝ} (hw : ContDiff ℝ ∞ w) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (Function.uncurry fun x => P.atom (q x) (w x)) := by
  have g := joinIso.symm.contDiff.comp (hw.comp
    (contDiff_fst (F := ℝ × V 3 × Ten ℂ)))
  exact contDiff_cis.comp
    (((contDiff_const.mul (hq.comp contDiff_fst)).mul contDiff_snd.fst).neg) |>.smul
    ((bil_mulVec.contDiff_comp
      (s.regular.smooth.comp (pack_smooth (hq.comp contDiff_fst)
        g.fst contDiff_snd.snd.fst g.snd))
      contDiff_snd.snd.snd).const_smul _)

theorem Set.smooth : ContDiff ℝ ∞ (Function.uncurry P.amp) :=
  smooth_setIntegral_cont compact_tray s.cz (s.atom_smooth contDiff_snd contDiff_fst)

theorem Set.amp_eq (q : ℝ) (w : V 4) :
    P.amp q w = ∫ p, P.atom q w (P.z p) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
    simp [atom, show P.G p = 0 by exact not_ne_iff.mp (mt (s.range p) hp)]

private theorem Set.slice (w : V 4) (p : V n) :
    P.D • (beam P.K 0 P.B (label w) (transverse w) (P.u p) (P.X p) *ᵥ P.G p) =
      ∫ q in annulus r, cis (P.K*q*label w) • P.atom q w (P.z p) := by
  let f := strand P.K 0 P.B (label w) (transverse w) (P.u p) (P.X p)
  have c : Continuous f := (strand_smooth s.regular.smooth contDiff_const contDiff_const
    contDiff_const contDiff_const contDiff_id).continuous
  let m := mv.flip (P.G p)
  rw [← mv_apply]
  change P.D • m _ = _
  rw [s.regular.beam_cut,m.map_smul,← m.integral_comp_comm (c.integrableOn_Icc),
    ← integral_smul, ← integral_smul]
  congr 1
  funext q
  change P.D • (_:ℝ) • (mv (f q) (P.G p)) = _
  rw [mv_apply]
  simp only [f,strand,add_zero,sub_eq_add_neg,mul_add,mul_neg,cis_add,atom,coord,
    Matrix.smul_mulVec]
  rw [smul_smul P.D,smul_comm P.scalar,mul_smul (cis _)]

theorem Set.gather : P.gather = synth r P.K P.amp := by
  funext w
  let H := fun p => beam P.K 0 P.B (label w) (transverse w) (P.u p) (P.X p) *ᵥ P.G p
  have c : Continuous H :=
    (s.regular.beam_cont continuous_const continuous_const s.contU s.contX).matrix_mulVec s.cont
  have ran : Function.support H ⊆ tray := fun p h => s.range p (fun e => h (by simp [H,e]))
  have cp := compact_tray.of_isClosed_subset (isClosed_tsupport H)
    (closure_minimal ran compact_tray.isClosed)
  rw [Pickup.gather,intV_eq (c.integrable_of_hasCompactSupport cp),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := H) (s := tray) (fun _ hp => not_ne_iff.mp (fun n => hp (ran n))), ← integral_smul]
  dsimp only [H]
  simp_rw [s.slice,synth,sound,amp,← integral_smul]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  apply ContinuousOn.integrableOn_compact (hK := compact_tray.prod isCompact_Icc)
  exact ((continuous_cis.comp ((continuous_const.mul continuous_snd).mul continuous_const))
    |>.smul ((s.atom_smooth contDiff_const contDiff_id).continuous.comp
      (continuous_snd.prodMk (s.cz.comp continuous_fst)))).continuousOn

end Pickup

/-! ## Full and typed sound -/

variable [Scale] [Fact Scale.Ok]

open _root_.Filter

theorem typed_mix
    {P : Type} [TopologicalSpace P] [MeasureSpace P] [BorelSpace P]
    [IsFiniteMeasureOnCompacts (volume : Measure P)]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [SecondCountableTopology Z]
    {S : Hy (Set P)} (ss : Std YY S) (cs : Ev (IsCompact S))
    {z : Hy (P → Z)} (cz : Ev (Continuous z))
    {H : Hy (V 4 → Z → Ten ℂ)} (ch : Ev (ContDiff ℝ ∞ (Function.uncurry H)))
    {v a : Hy ℝ} {w : Hy (V 4)}
    (cost : ∀ p : Hy P, Ev (p ∈ S) → Typed v a (fun x => H x (z p)) w) :
    Typed v a (fun x => ∫ p in S, H x (z p)) w := by
  refine fun k sk => Jet.of_pds sk (filter_all _ =>
    (smooth_setIntegral_cont ¡cs ¡cz ¡ch).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    fun l hl => ?_
  refine Budget.Bound.trans (.of_ev_eq (filter_all _ =>
    congrArg _ (pds_setIntegral_cont ¡cs ¡cz ¡ch l w))) ?_
  exact Budget.Bound.norm_setIntegral (cs.mono fun c => c.measure_lt_top) fun p hp =>
    Budget.Bound.mul_left ((ss.map volume.real).level_bound.mono level_le_sub)
      ((cost p hp k sk).val_pds hl)

theorem typed_apply {A : Hy (V 4 → Proc)} {x : Hy CFld} {w : Hy (V 4)}
    {v a d : Hy ℝ} (b : Typed v a A w) (t : Typed v d x w) :
    Typed v (a+d) (fun z => A z *ᵥ x z) w := by
  simp only [← mv_apply]
  exact b.bilinear mv t

def Center {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (p : Hy ℝ) (w : Hy (V 4)) (f : Hy (V 4 → Z)) :=
  Typed p p (fun z => f z - f w) w

variable {w : Hy (V 4)} {p : Hy ℝ}

theorem center_const {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (x : Hy Z) :
    Center p w (fun _ => x) := by simpa [Center] using (@Typed.zero)

theorem center_coords : Center p w label ∧ Center p w transverse := by
  have e : Center p w joinIso.symm := by
    simp only [Center,← map_sub]
    exact Typed.id_sub.map joinIso.symm.toLinearIsometry.toContinuousLinearMap
  exact ⟨Typed.fst e, Typed.snd e⟩

theorem center_pack (q : Hy ℝ) {v : Hy (V 4 → ℝ)} {x y : Hy (V 4 → V 3)}
    (u : Center p w v) (a : Center p w x) (b : Center p w y) :
    Center p w (fun z => pack q (v z) (x z) (y z)) := by
  refine Typed.pi ?_
  rintro (_|_|i|i)
  · exact center_const (p := p) (w := w) q
  · exact u
  · exact Typed.apply a _
  · exact Typed.apply b _

@[upar_def] def timber : Hy ℝ := 0.04

structure Tuning (K : Hy ℝ) : Prop where
  pos : Ev (0 < K)
  rate : K ≐[sub] hh ^ (-1 : ℝ)

theorem Tuning.tone {K r q : Hy ℝ} (t : Tuning K) (s : Radius r)
    (b : Ev (q ∈ annulus r)) : Tuning (K*q) := by
  have h := s.pos.mono inv_pos.mpr
  exact ⟨filter_all _ => mul_pos ¡t.pos ((¡h).trans_le (¡b).1),
    by ugrow [t.rate,s.same_sub,h,b.left,b.right]⟩

/-- Synthesis gives the full output kernel, typed at the calculation frequency.
Slower cost in the amplitude enables nonstationarity. -/
structure Harmonic (K r : Hy ℝ) (A : Hy (ℝ → CFld)) (d : Hy ℝ) : Prop where
  tuning : Tuning K
  radius : Radius r
  smooth : Ev (ContDiff ℝ ∞ (Function.uncurry A))
  amp (q : Hy ℝ) (w : Hy (V 4)) : Typed timber d (A q) w

namespace Harmonic

variable {K r : Hy ℝ} {A : Hy (ℝ → CFld)} {d : Hy ℝ} (h : Harmonic K r A d)
include h

theorem sound_smooth : Ev (ContDiff ℝ ∞ (Function.uncurry fun w q => sound K A q w)) :=
  h.smooth.mono fun s => (contDiff_cis.comp ((contDiff_const.mul contDiff_snd).mul
    (joinIso.symm.contDiff.fst.comp contDiff_fst))).smul
      (s.comp (contDiff_snd.prodMk contDiff_fst))

theorem typed (w : Hy (V 4)) : Typed 1 d (synth r K A) w := by
  refine typed_mix (h.radius.std.map annulus) (.of_forall (by intro; exact isCompact_Icc))
    (.of_forall continuous_id) h.sound_smooth fun q b => ?_
  have e : Typed 1 0 (fun z => cis (K*q*label z)) w := by
    apply Typed.cis
    simpa only [smul_eq_mul,mul_sub,neg_add_cancel] using
      Typed.const_smul_cost (center_coords (p := 1) (w := w)).1
        (h.tuning.tone h.radius b).rate.1
  simpa [sound] using e.csmul ((h.amp q w).mono_p (by upar))

end Harmonic

theorem Pickup.atom_cost {n : ℕ} {P : Hy (Pickup n)} {d v : Hy ℝ} (b : SpoolOK P.B)
    (sc : P.scalar ≲[sub] hh ^ v) {p : Hy (V n)} (g : ‖P.G p‖ ≲[sub] hh ^ d)
    (q : Hy ℝ) (w : Hy (V 4)) :
    Typed timber (v+d) (fun w => P.atom q w (P.z p)) w := by
  have amp : Typed timber 0 (fun w => P.B (coord q w (P.X p))) w :=
    ((b.typed _).mono_p (by upar)).comp_centered
      (center_pack _ center_coords.1 (center_const _) center_coords.2)
  have c : Typed timber 0 (fun _ => cis (-(P.K*q*P.u p))) w :=
    (Typed.cis (by simp; exact Typed.zero))
  simpa only [zero_add] using!
    c.csmul ((typed_apply amp (Typed.const g)).const_smul_cost sc)

structure OnAir {n : ℕ} (P : Hy (Pickup n)) (r v d : Hy ℝ) : Prop where
  tuning : Tuning P.K
  scalar : P.scalar ≲[sub] hh ^ v
  spool : SpoolOK P.B
  radius : Radius r
  setup : Ev (P.Set r)
  load : Loaded P.G (hh ^ d)

namespace OnAir

variable {n : ℕ} {P : Hy (Pickup n)} {r v d : Hy ℝ} (h : OnAir P r v d)
include h

theorem harmonic : Harmonic P.K r P.amp (v+d) where
  tuning := h.tuning
  radius := h.radius
  smooth := h.setup.mono fun h => h.smooth
  amp q w :=
    typed_mix (.const tray) (.of_forall (by intro; exact compact_tray))
      (h.setup.mono fun s => s.cz) (h.setup.mono fun s => s.atom_smooth contDiff_id contDiff_const)
      fun _ _ => Pickup.atom_cost h.spool h.scalar (h.load.cost _) _ _

theorem gathered : Ev (P.gather = synth r P.K P.amp) :=
  h.setup.mono fun s => s.gather

omit h in
theorem make (tune : Tuning P.K) (sc : P.scalar ≲[sub] hh ^ v) (sp : SpoolOK P.B)
    (u : Ev (Continuous P.u)) (x : Ev (Continuous P.X)) (l : Loaded P.G (hh ^ d)) :
    ∃ r : Hy ℝ, OnAir P r v d := by
  obtain ⟨r,s,b⟩ := (Spin.of_spool sp).round
  exact ⟨r,tune,sc,sp,⟨s,b.mono fun b => b.pos⟩,
    filter_all _ => ⟨¡b,¡u,¡x,¡l.cont,fun p n =>
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (¡l.supp) p n)⟩,l⟩

end OnAir

end

section
open scoped Ultra.LocalTactic

open Ultra Pass Param MeasureTheory Micro _root_.Set Code
open EAlg hiding pack
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff FastInstances FastInstances.Normed

/-! ## Harmonics at any step -/

abbrev axial (p : V 3) := tx 0 (sp p)

namespace Crossing

def first [Scale] [UIdx] (c : Crossing) (F : CFld) : Pickup 4 :=
  ⟨label,transverse, readAt (load c.src gateCut F),c.image.B,c.K,c.D⟩

def more (c : Crossing) (G : V 3 → Ten ℂ) : Pickup 3 :=
  ⟨fun p => p 0, axial, G,c.image.B,c.K,c.D⟩

theorem gather_first [Scale] [UIdx] (c : Crossing) (e : c.δ = 0) (F : CFld) :
    readAt (c.burst F) = (c.first F).gather := by
  funext w
  rw [readAt,burst,launch,e,Pi.smul_apply,Pi.smul_apply,send_apply]
  rfl

theorem gather_more (c : Crossing) (e : c.δ = 0) (G : V 3 → Ten ℂ) :
    readAt (c.transmit G) = (c.more G).gather := by
  funext w
  rw [readAt,transmit,e,Pi.smul_apply,Pi.smul_apply,relay_apply]
  rfl

end Crossing

variable [Scale] [Fact Scale.Ok]

/-- External synthesis assertion; `q` is matched to the frequency ratio in
the passage. -/
def Music (g : Hy Msg) (d : Hy ℝ) : Prop :=
  ∃ (K r : Hy ℝ) (A : Hy (ℝ → CFld)), Harmonic K r A d ∧ Ev (readAt g = synth r K A)

theorem OnAir.music {n : ℕ} {P : Hy (Pickup n)} {v d w r : Hy ℝ} {g : Hy Msg}
    (h : OnAir P r v d) (eqn : Ev (readAt g = P.gather)) (cheap : Ev (w ≤ v + d)) :
    Music g w :=
  ⟨_,_,_,{ h.harmonic with amp := fun q z => (h.harmonic.amp q z).mono_cost cheap },
    filter_all _ => (¡eqn).trans ¡h.gathered⟩

theorem Music.congr {g j : Hy Msg} {d v : Hy ℝ}
    (m : Music g d) (e : Ev (j = g)) (cheap : Ev (v ≤ d)) : Music j v :=
  let ⟨_,_,_,h,eqn⟩ := m
  ⟨_,_,_,{ h with amp := fun q z => (h.amp q z).mono_cost cheap },
    filter_all _ => (congrArg readAt ¡e).trans ¡eqn⟩

theorem Music.typed {g : Hy Msg} {d : Hy ℝ} (m : Music g d) (w : Hy (V 4)) :
    Typed 1 d (readAt g) w :=
  let ⟨_,_,_,h,e⟩ := m
  (h.typed w).congr (e.mono fun e => by rw [e])

structure Sender (F : Hy CFld) (d : Hy ℝ) : Prop where
  std : Std YY d
  cont : Ev (Continuous F)
  bound (z : Hy (V 4)) : ‖F z‖ ≲[sub] hh ^ d

variable [Built] [BuiltOK]

namespace Powered

local notation "ly" => Budget.level YY

variable {R : Hy Rail} (h : Powered R) {i : Hy ℕ}
include h

theorem tune (hi : Ev (i ≤ tip R.p)) : Tuning (R.via i).K :=
  ⟨(h.pitch hi).pos,by ugrow [h.band hi,h.wave.same,level_le_sub,scaleOk.pos]⟩

abbrev toll [UIdx] (R : Rail) (i : ℕ) := -(tax R.p (i+1)) - 2

theorem toll_std (hi : Ev (i < tip R.p)) : Std YY (toll R i) := by
  refine ((h.road.output_std hi).map₂ (h.road.output_std (hi.mono le_of_lt))
    (fun y x => -(x-y)-2)).congr (.of_forall ?_)
  intro
  rw [toll,← output_next,sub_sub_cancel]

theorem next_rate (hi : Ev (i < tip R.p)) :
    (R.via (i+1)).D * (R.via (i+1)).K ≲[sub] hh ^ toll R i := by
  refine Budget.Bound.trans ?_ (h.wave.rpow (h.toll_std hi) scaleOk).1
  have le : Ev (R.h ≤ 1) := by ugrow [h.wave.same,level_le_sub, scaleOk.strict]
  refine .of_abs_le ?_
  filter_upwards [(h.price hi).right,h.band hi,h.wave.pos,le,
    show Ev (toll R i ≤ -(tax R.p (i+1) + 2*ι) - 1) by unfold toll; upar] with _ e k p q u
  rw [e,k,Pass.price,inv_mul_cancel₀ p.ne',one_mul,ite_eq_right (by simp),mul_one,
    ← div_eq_mul_inv, ← Real.rpow_sub_one p.ne',abs_of_pos (Real.rpow_pos_of_pos p _),
    abs_of_pos (Real.rpow_pos_of_pos p _)]
  exact Real.rpow_le_rpow_of_exponent_ge p q u

omit h in
theorem ratio_cost {n : ℕ} {P : Hy (Pickup n)} {a : Hy ℝ}
    (e : P.D * P.K ≲[sub] hh ^ a) : P.scalar ≲[sub] hh ^ a := by
  unfold Pickup.scalar
  ugrow [e]

variable {F : Hy CFld} {d : Hy ℝ} (u : Sender F d)
include u

theorem first_on :
    Ev (readAt (R.message 0 F) = ((R.via 0).first F).gather) ∧
    ∃ r : Hy ℝ, OnAir ((R.via 0).first F) r (level R.p 0) d :=
  have z : Ev (0 ≤ tip R.p) := .of_forall (Nat.zero_le _)
  have p := h.port z
  ⟨(h.price z).left.mono fun e => Crossing.gather_first _ e F,
    OnAir.make (h.tune z) (ratio_cost h.entry) (h.spool z)
      (.of_forall label_cont) (.of_forall transverse_cont)
      (p.load (gateCut.fits p.toRadius) u.cont u.bound)⟩

private theorem music_next (hi : Ev (i < tip R.p)) :
    Music (R.message (i+1) F) (d + level R.p (i+1)-2) := by
  have e := h.clear u.std u.cont u.bound (hi.mono le_of_lt)
  let P : Hy (Pickup 3) :=
    (R.via (i+1)).more (shiftLabel (R.panels i).χ (R.panels i).Ψ (R.message i F))
  obtain ⟨_,on⟩ := OnAir.make (P := P) (h.tune hi) (ratio_cost (h.next_rate hi))
    (h.spool hi) (.of_forall (continuous_apply _))
    (.of_forall (continuous_const.tx continuous_id.sp)) (e.shift (h.stripe hi).sf)
  refine on.music ((h.price hi).left.mono fun e => Crossing.gather_more _ e _) (.of_forall ?_)
  intro
  unfold toll level
  rw [← output_next]
  exact le_of_eq (by ring)

theorem music (hi : Ev (i ≤ tip R.p)) : Music (R.message i F) (d + level R.p i-2) := by
  by_cases z : Ev (i = 0)
  · obtain ⟨e,_,on⟩ := h.first_on u
    exact on.music (filter_all _ => by rw [¡z]; exact ¡e) (z.mono fun z => by
      rw [z,add_comm]; exact sub_le_self _ (by norm_num))
  have p : Ev (i-1+1 = i) := (ev_not.mpr z).mono fun n => by omega
  exact (h.music_next u (i := i-1) (filter_all _ => (¡p).trans_le ¡hi)).congr
    (p.mono fun p => by rw [p]) (p.mono fun p => by rw [p])

end Powered

/-- Negligible in value (sufficient here). -/
def Silent (m : Hy Msg) :=
  ∀ (v : Hy ℝ) (y : Hy (V 3)), ‖m v y‖ ≺[powb] 1

theorem Silent.send {g : Hy Msg} {b : Hy ℝ} {P : Hy Screen} {c : Hy Crossing}
    (h : Silent g) (e : Clear g b) {Y d : Hy ℝ}
    (sf : Surface c.K Y P.χ P.Ψ) (symb : SpoolOK c.image.B)
    (s : Std YY d) (rate : c.D * c.K ≲[sub] hh ^ d) :
    Silent (P.sendOn c g) := by
  intro v y
  refine scaleOk.negl_iff.mpr fun f t => ?_
  have l : Loaded (shiftLabel P.χ P.Ψ g) (hh ^ (f-d)) :=
    { e.shift sf with
      cost := by
        intro p
        have low := scaleOk.negl_iff.mp (h (p 0 + P.Ψ p) (tx 0 (sp p)))
          _ (t.map₂ s (·-·))
        have val : P.χ p ≲[sub] 1 := by
          by_cases e : Ev (P.χ p = 0)
          · ugrow [e]
          exact sf.val ((ev_not.mpr e).mono fun a => subset_tsupport _ a)
        change ‖P.χ p • g _ _‖ ≲[sub] _
        simp only [norm_smul,Real.norm_eq_abs]
        ugrow [val,low] }
  exact ((l.transmit c symb).val v y).trans (by ugrow [rate,scaleOk.pos])

theorem Powered.quiet {R : Hy Rail} (h : Powered R)
    {F : Hy CFld} {d : Hy ℝ} (u : Sender F d)
    (first : Silent (R.message 0 F)) :
    Silent (R.full F) :=
  through (p := fun i => Silent (R.message i F)) (by show_local) h.road.end_std first
    (fun _ hi ih => ih.send (h.clear u.std u.cont u.bound (hi.mono le_of_lt))
      (h.stripe hi).sf (h.spool hi) (h.toll_std hi) (h.next_rate hi))
    (.of_forall le_rfl)

end

section

open Ultra Pass Param MeasureTheory _root_.Set Code Geo _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff FastInstances FastInstances.Normed

/-! ## Ears

The endpoints may use different year wave parameters h; both
are comparable to the calculation scale. Sender spot exponent
0.70 σ0, listener σ0. Apertures use q = 0.70 and 1 accordingly;
q is unrelated to the longitudinal frequency parameter.

We show that if the endpoint phase has small derivative within the
packet, the frequency mask passes (`Ear.catches`). The phase
is a difference of the endpoint socket label times some frequency,
and the packet box phase. The socket label has gradient bounded
away from zero, matched to the gate face covector on the spot.
-/

local notation "ly" => Budget.level YY
variable [Scale] [Fact Scale.Ok]

open Micro
local notation "ear" => (0.70 : ℝ)

/-- Test aperture data; q is 1 or .70. -/
structure Ear (h : Hy ℝ) (f : Hy Face) (b : Hy Beam) (u : Hy ℝ) (q : Hy ℝ) : Prop where
  wave : Wave h
  soft : SoftFace f
  freq : Freq b.k u
  low : Ev (u ≤ 1)
  spot : Mic (q*σ0) f.center b.x
  std : Std YY q
  lower : Ev (ear ≤ q)
  upper : Ev (q ≤ 1)

/-- Test for mask acceptance at a gate stamp. -/
def Catches (h : Hy ℝ) (f : Hy Face) (b : Hy Beam) (q : Hy ℝ) :=
  Ev (catchFace h σ0 f q b)

variable {h : Hy ℝ} {f : Hy Face} {b : Hy Beam} {q u : Hy ℝ}

namespace Ear

variable (E : Ear h f b u q)
include E

theorem sharp : SharpFace f := E.soft.sharp

theorem slim_std : Std YY (q*σ0) := E.std.map₂ (by upar) (·*·)

theorem slim_tiny : hh ^ (q*σ0) ≺[sub] 1 :=
  valid_scale.strict_rpow E.slim_std (by upar [E.lower])

theorem dim_std (r : ℝ) : Std YY (r*q*σ0) := E.std.map₂ (by upar) (r * · * ·)

theorem freq_std : Std YY (-(0.994+0.002*q)) := E.std.map (-(0.994+0.002*·))

theorem penumbra {x : Hy (V 4)} (p : Mic (1/3) b.x x) : Mic (q*σ0) f.center x :=
  E.spot.trans (p.mono (by upar [E.upper]))

theorem faces (j : Catches h f b q) : Faces b.k f.stamp.k :=
  have g : dirErr b.k f.stamp.k ≲[sub] hh ^ (0.20*q*σ0) := by
    refine Budget.Bound.trans ?_ (E.wave.rpow (E.dim_std _) valid_scale).1
    exact .of_le (.of_forall (dirErr_nonneg ..)) (j.mono fun c => c.2.1)
  have tiny := valid_scale.strict_rpow (E.dim_std 0.20) (by upar [E.lower])
  show _ ≺[ly] 1 by ugrow [g,tiny,level_le_sub]

theorem high (j : Catches h f b q) : Ev (0.995 ≤ u) := by
  have le : Ev (h ^ (-(0.994+0.002*q)) ≤ ‖b.k‖) := j.mono fun c => c.2.2
  have ord := (valid_scale.rpow_le_rpow E.freq_std (E.freq.1.map (-·))).mp
    (by ugrow [E.wave.rpow E.freq_std valid_scale,E.freq.2,le,E.wave.pos])
  upar [ord,E.lower]

omit E in
private theorem strict_le {x y v w : Hy ℝ} (sv : Std YY v) (sw : Std YY w)
    (lt : Ev (w < v)) (b : x ≲[sub] hh ^ v) (g : hh ^ w ≲[sub] y)
    (n : Ev (0 ≤ y)) : Ev (x ≤ y) := by
  ugrow [b,g,(valid_scale.rpow_lt_rpow sv sw).mpr lt,n]

variable {m : Hy ℝ}

theorem catches_like (t : Tuning m)
    (l : Like (.fare E.slim_tiny) b.k (m • f.stamp.k)) : Catches h f b q := by
  have mag := l.mag
  simp only [norm_smul,Real.norm_eq_abs] at mag
  have angle : dirErr b.k f.stamp.k ≲[sub] hh ^ (q*σ0) :=
    (l.dirErr.congr (t.pos.mono fun p => dirErr_smul_right _ _ p))
  have bound {r : ℝ} {x : Hy ℝ} (le : Ev (r*q*σ0 < q*σ0))
      (b : x ≲[sub] hh ^ (q*σ0)) : Ev (x ≤ h ^ (r*q*σ0)) :=
    strict_le E.slim_std (E.dim_std r) le b (E.wave.rpow (E.dim_std r) valid_scale).2
      (E.wave.pos.mono fun p => Real.rpow_nonneg p.le _)
  exact (bound (by upar [E.lower]) E.spot.bound).and ((bound (by upar [E.lower]) angle).and
    (strict_le E.freq_std (.const (-1)) (by upar [E.upper])
      (E.wave.rpow E.freq_std valid_scale).1
      (by ugrow [mag,t.rate,stamp_freq E.sharp, level_le_sub]) (.of_forall (norm_nonneg _))))

variable [TestAPI] {g : Hy Bend}

def beat (f : Face) (b : Beam) (g : Bend) (m : ℝ) : V 4 → ℝ :=
  m • f.phase - boxPhase g b

variable (t : Tuning m) (bg : Lim ‖g‖) {x : Hy (V 4)}
include t bg

theorem beat_typed (p : Mic 0 f.center x) :
    Typed timber (-1) (beat f b g m) x :=
  let o := E.soft.phase.halo p.tiny
  ((o.2.const_smul_cost t.rate.1).mono (by upar) (by upar)).sub
    ((boxPhase_typed bg E.freq (E.spot.zero.symm.trans p)).mono (by upar) (by upar [E.low]))

theorem catches (p : Mic (1/3) b.x x)
    (d : ‖fderiv ℝ (beat f b g m) x‖ ≲[sub] hh ^ (-ear)) :
    Catches h f b q := by
  have n := E.penumbra p
  have low : ‖m • f.slope x - grad (boxPhase g b) x‖ ≲[sub] hh ^ (-ear) := by
    refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) d
    filter_upwards [(E.soft.phase.halo n.tiny).1,
      ((boxPhase_typed bg E.freq p.zero).jet (.const 1)).cd] with _ a bv
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    change ‖m • pd i f.phase x - pd i (boxPhase g b) x‖ ≤ _
    rw [← pd_const_smul, ← pd_sub ((a.differentiableAt (by simp)).const_smul _)
      (bv.differentiableAt (by simp))]
    exact norm_pd_le ..
  have err : ‖m • f.slope x - b.k‖ ≲[sub] hh ^ (-ear) :=
    FacePatch.lim_trans low ((grad_boxPhase bg E.freq p).trans
      (valid_scale.rpow_le (by upar [E.low])))
  have s := like_slope E.sharp (d := .fare E.slim_tiny) n.bound n.tiny
  refine E.catches_like t ((Like.symm ?_).trans (s.smul_same (t.pos.mono ne_of_gt)))
  refine ⟨filter_all _ => smul_ne_zero (¡t.pos).ne' ¡s.1,?_⟩
  show _ ≲[sub] hh ^ (q*σ0)
  simp only [norm_smul,Real.norm_eq_abs]
  refine Budget.Bound.trans ?_ (valid_scale.rpow_le (a := -ear - -1) (by upar [E.upper]))
  ugrow [err,t.rate, ((Slope.freq E.sharp).halo n.tiny).2, valid_scale.pos, level_le_sub]

end Ear

section

variable {x : Hy (V 4)} {p s : Hy ℝ} {g : Hy (V 4 → V 4)}

theorem Center.mono (c : Center p x g) (e : Ev (p ≤ s)) : Center s x g :=
  Typed.finer c e (.of_forall (by intro; linarith)) (by simp; exact .zero)

theorem Center.deriv (c : Center p x g) : ‖fderiv ℝ g x‖ ≲[sub] 1 := by
  simpa [fderiv_sub_const] using (Typed.fderiv c).val

theorem center_chart (a : SoftFace f) (n : ‖x - f.center‖ ≺[ly] 1) (v : Ev (timber ≤ p)) :
    Center p x f.chart :=
  Center.mono (a.chart_centered.halo n) (by upar [v])

theorem center_loc (a : SoftFace f) (n : Close .fine x 0) (v : Ev (timber ≤ p)) :
    Center p x f.loc :=
  Center.mono (a.loc_centered.halo n) (by upar [v])

theorem Music.delivery (a : SoftFace f) (n : ‖x - f.center‖ ≺[ly] 1)
    {j : Hy Msg} (m : Music j p) :
    Typed 1 p (deliver f j) x := by
  have eqn (f : Face) (j : Msg) :
      deliver f j = fun y => readAt j (f.chart y) :=
    funext fun y => deliver_apply f j y
  simp only [eqn]
  exact (m.typed _).comp_centered (center_chart a n (by upar))

end

theorem mute_annulus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : Hy ℝ} (s : Radius r) {g : Hy (ℝ → E)}
    (mute : ∀ t : Hy ℝ, Ev (t ∈ annulus r) → ‖g t‖ ≺[powb] 1) :
    ‖∫ t in annulus r, g t‖ ≺[powb] 1 :=
  valid_scale.negl_iff.mpr fun _ hd => Budget.Bound.norm_setIntegral
    (.of_forall (by intro; exact isCompact_Icc.measure_lt_top))
    fun t j => Budget.Bound.mul_left
      (((s.std.map annulus).map volume.real).level_bound.mono level_le_sub)
      (valid_scale.negl_iff.mp (mute t j) _ hd)

open EAlg (Ten)

/-! ## Rejection at output -/

def dot : Ten ℂ →L[ℝ] Ten ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ))

structure Listen where
  K : ℝ
  f : Face
  A : ℝ → CFld
  X : CFld

namespace Listen

variable (L : Listen)

def slice (t : ℝ) (x : V 4) :=
  star (L.X x) ⬝ᵥ sound L.K L.A t (L.f.chart x)

theorem sum (r : ℝ) (j : Msg) (cx : Continuous L.X) (sx : HasCompactSupport L.X)
    (cf : ContinuousOn L.f.chart (tsupport L.X))
    (c : Continuous (Function.uncurry fun w t => sound L.K L.A t w))
    (eqn : readAt j = synth r L.K L.A) :
    pair L.X (deliver L.f j) = ∫ t in annulus r, ∫ x, L.slice t x := by
  have nul : ∀ x ∉ tsupport L.X, L.X x = 0 :=
    fun _ n => not_ne_iff.mp (fun h => n (subset_tsupport _ h))
  let g := fun x => star (L.X x) ⬝ᵥ deliver L.f j x
  have val : g = fun x => ∫ t in annulus r, L.slice t x := by
    funext x
    simp only [g,deliver_apply]
    change dot _ (readAt j (L.f.chart x)) = _
    rw [eqn,synth,← ContinuousLinearMap.integral_comp_comm]
    · rfl
    · exact (c.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
  have joint : Integrable (Function.uncurry fun x t => L.slice t x)
      ((volume.restrict (tsupport L.X)).prod (volume.restrict (annulus r))) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.integrableOn_compact (hK := IsCompact.prod sx isCompact_Icc) ?_
    exact dot.continuous₂.comp_continuousOn <| (cx.star.comp continuous_fst).continuousOn.prodMk
      (c.comp_continuousOn ((cf.comp continuousOn_fst
        (fun _ (h : _ ∈ tsupport L.X ×ˢ annulus r) => h.1)).prodMk continuousOn_snd))
  have cut : ∀ x ∉ tsupport L.X, g x = 0 := fun x n => by simp [g,nul x n]
  have i : IntegrableOn g (tsupport L.X) := by
    rw [val]
    exact joint.integral_prod_left
  rw [pair_eq (i.integrable_of_forall_notMem_eq_zero cut),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero cut,val,
    integral_integral_swap joint]
  congr 1
  funext t
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x n => by simp [slice,nul x n]

def amp (B : CFld) (t : ℝ) (x : V 4) :=
  star (B x) ⬝ᵥ L.A t (L.f.chart x)

theorem slice_eq (B : CFld) (g : Bend) (b : Beam)
    (eqn : ∀ x, L.X x = cis (boxPhase g b x) • B x) (t : ℝ) :
    L.slice t = fun x => cis (Ear.beat L.f b g (L.K*t) x) • L.amp B t x := by
  funext x
  have e : label (L.f.chart x) = L.f.phase x := L.f.chart_label x
  rw [slice,eqn,sound,e,dotProduct_smul,star_smul,smul_dotProduct,smul_smul,
    Complex.star_def,conj_cis,← cis_add]
  rfl

theorem amp_supp (B : CFld) (g : Bend) (b : Beam)
    (eqn : ∀ x, L.X x = cis (boxPhase g b x) • B x) (t : ℝ) :
    tsupport (L.amp B t) ⊆ tsupport L.X := by
  refine closure_mono (fun x h e => h ?_)
  rw [eqn,smul_eq_zero] at e
  rcases e with n | n
  · exact (Complex.exp_ne_zero _ n).elim
  simp [amp,n]

end Listen

variable [TestAPI]

private theorem deaf {L : Hy Listen} {r v : Hy ℝ}
    (E : Ear h L.f b u q) (reject : ¬ Catches h L.f b q) (X : BoxTest (1/3) b L.X)
    (hm : Harmonic L.K r L.A v) (s : Std YY v) (t : Hy ℝ) (m : Ev (t ∈ annulus r)) :
    ‖∫ x, L.slice t x‖ ≺[powb] 1 := by
  obtain ⟨g,bg,B,amp,eqn⟩ := X
  have tune := hm.tuning.tone hm.radius m
  have ran (x : Hy (V 4)) (n : Ev (x ∈ tsupport (L.amp B t))) : Mic (1/3) b.x x :=
    TestAPI.tsupp ⟨g,bg,B,amp,eqn⟩ (filter_all _ => L.amp_supp _ _ _ ¡eqn _ ¡n)
  intro nn
  have j := nn.trans (Budget.Bound.of_ev_eq <| eqn.mono fun e =>
    congrArg (fun a => ‖∫ x, a x‖) (L.slice_eq _ _ _ e t))
  have cost (x : Hy (V 4)) (p : Mic (q*σ0) L.f.center x) :
      Typed 0.70 v (L.amp B t) x := by
    have a := ((amp.small x).star.mono_p (q := 0.70) (by upar)).bilinear dot
      (((hm.amp t _).comp_centered (center_chart E.soft p.tiny (by upar))).mono_p (by upar))
    simp only [zero_add] at a
    exact a
  obtain ⟨x,n,d⟩ := exists_stationary valid_scale s b.x
    (fun _ n => ((ran _ (n.mono fun h => subset_tsupport _ h)).tiny.bound.mono level_le_powb))
    (fun _ n =>
      let p := E.penumbra (ran _ n)
      ⟨.of_typed valid_scale (E.beat_typed tune bg p.zero) (by upar) (by upar),cost _ p⟩) j
  exact reject (E.catches tune bg (ran _ (n.mono fun n => subset_tsupport _ n)) d)

/-- The unmasked model output (any harmonically obtained message,
delivered to the listener) is negligible on rejected test packets.

Use `deaf`: nonstationary phase on each harmonic, physically in
the receiving patch. -/
theorem Music.reject {j : Hy Msg} {X : Hy CFld} {v : Hy ℝ} (M : Music j v) (s : Std YY v)
    (box : BoxTest (1/3) b X) (E : Ear h f b u q) (n : ¬ Catches h f b q) :
    ‖pair X (deliver f j)‖ ≺[powb] 1 := by
  obtain ⟨K,r,A,hm,eqn⟩ := M
  let L : Hy Listen := ⟨K,f,A,X⟩
  uswap mute_annulus (g := fun t => ∫ x, L.slice t x) hm.radius
    (deaf (L := L) E n box hm s)
  have c : Ev (ContinuousOn f.chart (tsupport X)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun i =>
      (E.sharp.chart_diff.halo (E.penumbra (box.tsupp i)).tiny).mono
        fun a => a.continuousAt.continuousWithinAt
  exact filter_all _ => congrArg norm (L.sum _ _ (¡box.smooth).continuous
    ¡box.hasCompactSupport ¡c (¡hm.sound_smooth).continuous ¡eqn).symm

/-! ## Rejection at input -/

namespace Ear

def attack (f : Face) (b : Beam) (g : Bend) (m : ℝ) :=
  (-beat f b g m) ∘ f.loc

variable {z : Hy (V 4)} {m : Hy ℝ} {g : Hy Bend}
variable (E : Ear h f b u q) (t : Tuning m) (bg : Lim ‖g‖) (n : Close .fine z 0)
include E t bg n

theorem attack_typed : Typed timber (-1) (attack f b g m) z :=
  have p := E.sharp.loc_small n.zero
  have m0 : Mic 0 f.center (f.loc z) :=
    ⟨p,by simpa using p.bound.mono level_le_sub⟩
  (E.beat_typed t bg m0).neg.comp_centered (center_loc E.soft n (.of_forall le_rfl))

theorem catches_attack (p : Mic (1/3) b.x (f.loc z))
    (j : ‖fderiv ℝ (attack f b g m) z‖ ≲[sub] hh ^ (-ear)) :
    Catches h f b q := by
  have v := (E.penumbra p).tiny
  refine E.catches t bg p (Budget.Bound.trans ?_ (j.mul_right
    (center_chart E.soft v (.of_forall le_rfl)).deriv))
  refine .of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [E.sharp.right.halo n,E.sharp.left_germ.halo v,
    ((E.attack_typed t bg n).jet (.const 1)).cd,E.sharp.chart_diff.halo v]
    with _ r l d cd
  have eqn : -beat f b g m =ᶠ[nhds (f.loc z)] (attack f b g m) ∘ f.chart :=
    l.mono fun _ e => congrArg _ e.symm
  rw [← norm_neg, ← fderiv_neg, eqn.fderiv_eq, fderiv_comp _ _ cd, r]
  · exact ContinuousLinearMap.opNorm_comp_le ..
  rw [r]
  exact d.differentiableAt (by simp)

end Ear

namespace Strike

def slot [UIdx] (f : Face) (P : Pickup 4) (B : CFld) (t : ℝ) (w z : V 4) :=
  P.scalar •
    (P.B (Pickup.coord t w (transverse z)) *ᵥ gateCut z • B (f.loc z))

variable {P : Hy (Pickup 4)} {B : Hy CFld} {t : Hy ℝ} {w z : Hy (V 4)}

theorem ran (p : Ev (z ∈ tsupport (slot f P B t w))) : Close .fine z 0 := by
  have bd : Ev (‖z‖ ≤ 2 * gateRadius) := by
    filter_upwards [p,gateCut.pos] with _ p r
    refine iris_supp r (closure_mono (t := Function.support gateCut) ?_ p)
    exact fun _ s e => s (by simp [slot,e])
  exact Close.of_zero (show _ ≺[ly] 1 by ugrow [bd,gateCut.tiny_ly])

theorem typed (a : SoftFace f) (amp : BoxAmp (1/3) b.x B) (n : Close .fine z 0)
    {r v d : Hy ℝ} (o : OnAir P r v d) :
    Typed 0.70 v (slot f P B t w) z := by
  have g := ((typed_iris gateCut.width z).mono_p (q := 0.70) (by upar)).smul
    (((amp.small _).mono_p (by upar)).comp_centered (center_loc a n (by upar)))
  have c := typed_apply (((o.spool.typed _).mono_p (by upar)).comp_centered
    (center_pack t (center_const (label w)) center_coords.2 (center_const (transverse w)))) g
  simpa only [zero_add,add_zero] using! c.const_smul_cost o.scalar

structure Input (f : Hy Face) (P : Hy (Pickup 4)) (Y : Hy CFld) : Prop where
  u : Ev (P.u = label)
  x : Ev (P.X = transverse)
  load : Ev (P.G = fun z => gateCut z • Y (f.loc z))

theorem first (c : Hy Crossing) (Y : Hy CFld) : Input c.src (c.first Y) Y :=
  ⟨.of_forall rfl,.of_forall rfl,.of_forall (by intro; exact readAt_load ..)⟩

variable {Y : Hy CFld} (i : Input f P Y)
include i

theorem slot_eq {g : Hy Bend} (eqn : Ev (∀ x, Y x = cis (boxPhase g b x) • B x))
    (a : SharpFace f) :
    Ev ((fun z => P.atom t w (P.z z)) =
      (fun z => cis (Ear.attack f b g (P.K*t) z) • slot f P B t w z)) := by
  simp only [funext_iff (α := V 4),ev_forall]
  intro z
  have right : Ev (gateCut z ≠ 0 → f.phase (f.loc z) = label z) :=
    ev_imp.mpr fun hz => (a.right.halo (gateCut.support hz).tiny).mono fun e =>
      (f.chart_label _).symm.trans (congrArg label e)
  filter_upwards [eqn,right,i.u,i.x,i.load] with _ y r u x l
  simp only [Pickup.atom,u,x,l,slot]
  by_cases cut : gateCut z = 0
  · simp [cut]
  simp only [Ear.attack,Function.comp_apply,Ear.beat,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,r cut,neg_sub]
  rw [y,smul_comm (gateCut z),Matrix.mulVec_smul,smul_comm P.scalar,smul_smul,← cis_add]
  rw [sub_eq_add_neg,add_comm]

variable {r v d : Hy ℝ} (o : OnAir P r v d) (box : BoxTest (1/3) b Y)
variable (E : Ear h f b u q) (n : ¬ Catches h f b q) (s : Std YY v)
include o box E n s

theorem amplitude (m : Ev (t ∈ annulus r)) : ‖P.amp t w‖ ≺[powb] 1 := by
  obtain ⟨g,bg,B,amp,eqn⟩ := box
  intro nn
  have tune := o.tuning.tone o.radius m
  have osc : 1 ≲[powb] ‖∫ z, cis (Ear.attack f b g (P.K*t) z) • slot f P B t w z‖ :=
    nn.trans (.of_ev_eq <| filter_all _ => by
      rw [(¡o.setup).amp_eq, ¡(slot_eq i eqn E.sharp (t := t) (w := w))])
  obtain ⟨z,p,j⟩ := exists_stationary valid_scale s 0
    (fun _ p => ((ran (p.mono fun p => subset_tsupport _ p)).tiny.bound.mono level_le_powb))
    (fun _ p => let v := ran p
                ⟨.of_typed valid_scale (E.attack_typed tune bg v) (by upar) (by upar),
                  typed E.soft amp v o⟩) osc
  exact n (E.catches_attack tune bg (ran (p.mono fun p => subset_tsupport _ p))
    (amp.supp _ (p.mono fun p e => p (by simp [slot,e]))) j)

theorem mute (w : Hy (V 4)) : ‖P.gather w‖ ≺[powb] 1 := by
  suffices z : ‖synth r P.K P.amp w‖ ≺[powb] 1 by
    uswap z
    exact o.gathered.mono fun e => by rw [e]
  apply mute_annulus o.radius
  intro t m
  simp only [sound,norm_smul,norm_cis,one_mul]
  exact amplitude i o box E n s m

end Strike

variable {Y : Hy CFld}

theorem sender (box : BoxTest (1/3) b Y) : Sender Y 0 :=
  ⟨.const 0,box.smooth.mono fun c => c.continuous,
    fun _ => by simpa using box.value _⟩

/-- If the source packet is rejected, already the first passage
makes its message negligible. Here nonstationary phase uses
the socket frame. -/
theorem Powered.reject [Built] [BuiltOK] {R : Hy Rail} (p : Powered R)
    (box : BoxTest (1/3) b Y) (eqn : Ev ((R.via 0).src = f))
    (E : Ear h f b u q) (n : ¬ Catches h f b q) :
    Silent (R.full Y) := by
  obtain ⟨eqg,r,o⟩ := p.first_on (sender box)
  have i := Strike.first (R.via 0) Y
  have i' : Strike.Input f _ _ :=
    ⟨i.u,i.x,filter_all _ => by rw [← ¡eqn]; exact ¡i.load⟩
  have s := p.road.level_std (i := 0) (.of_forall (Nat.zero_le _))
  apply p.quiet (sender box)
  intro v y
  uswap Strike.mute i' o box E n s (join v y)
  exact eqg.mono fun e => by rw [← e,readAt,label_join,transverse_join]

end

/-! ## Routing

For exact transmission in enabled case we work with booked
journeys with ink data. We model unnormalized output as the sum
of messages delivered physically. In the definition of the
`candidate` operator we access the normalized messages of the
journeys; this provides linearity.

This operator is stable, and we can lift an identity per transmitting
packet pair. For the accepted pairs, use wiring and the actual
representation. Rejected pairs require just the model operator
(and harmonic form above).
-/

open Ultra Param Pass Geo Code Stab Cal Ch _root_.Set
open scoped FastInstances FastInstances.Normed

local notation "ly" => Budget.level YY
variable [Device] [Built] [Annual] [Ribbons] [Drum] [Gait] [Green]
  [DeviceOK] [BuiltOK] [Program] [AnnualOK] [Bench] [Stock] [Colors] [RibbonsOK]
  [Badges] [Geo.WireAPI] [BoxChartAPI] [Master] [Tempo] [Graphite]
  [SketchAPI] [EngineTheory] [TestAPI] [Latency] [Act3] [TravelAPI]
  [Schedule] [WriterMap] [ScheduleOK] [Rain] [Ruler] [Scope] [Ink] [BowAPI]
  [RulerOK] [RulerColors] [CartoonAPI] [CartoonCloseAPI] [PassTheory] [Soundstage]
  [SparkAPI] [Filters] [GreenOps] [RouteLiftAPI]

section
variable [Scale]

namespace Cable
variable [UIdx] (c : Cable)
abbrev sender := Ribbons.mark c.g c.i
abbrev listener := Ribbons.mark c.t.gate c.j
abbrev band := gateH c.g c.i
abbrev endBand := gateH c.t.gate c.j
abbrev source := emitMask c.g c.i
abbrev destination := receiveMask c.t c.j
abbrev voltage := volts.target c.t
abbrev shift := c.voltage - 4*a - 4
end Cable

namespace Manifest
variable [UIdx] (m : Manifest) (c : Cable) (S : SetUp)

abbrev journeys (p : Route) := (m.rail c S p).journey

def candidate : CFld →ₗ[ℂ] CFld :=
  c.h ^ c.voltage •
    (∑ p ∈ c.paths, deliver c.right ∘ₗ (m.journeys c S p).last p)

abbrev output (F : CFld) (p : Route) := deliver c.right ((m.rail c S p).full F)

end Manifest

def Room (S : Hy SetUp) (x : Hy (V 4)) := Ev (x 0 ∈ Icc (S.l + 3) (S.r - 3))

variable [Fact Scale.Ok]

theorem Room.sits {S : Hy SetUp} {x z : Hy (V 4)} {p : Hy ℝ}
    (h : Room S x) (g : Mic p x z) : Ev (z 0 ∈ Icc (S.l + 2) (S.r - 2)) := by
  have c : Close .fine z x := g.tiny
  filter_upwards [h,close_half c.time,close_half c.symm.time] with _ m t t'
  exact ⟨by linarith only [m.1,t'],by linarith only [m.2,t]⟩

structure Enabled (c : Hy Cable) (S : Hy SetUp) (m : Hy Manifest) (y : Hy ℕ) : Prop
    extends Booked c S m where
  on : Ev (S.inkMode c)
  emit : Ev (CPU.emit c.g c.i = some y)
  leftRoom : Room S c.left.center
  rightRoom : Room S c.right.center

variable {c : Hy Cable} {y : Hy ℕ}

theorem Strung.enable {n : Hy Fld} (h : Strung c) (v : ValidN n)
    (e : Ev (emit c.g c.i = some y)) :
    ∃ (l r : Hy ℝ) (F : Hy Sym) (G : Hy Ch.Grid) (m : Hy Manifest),
      Enabled c ⟨n,l,r,1,c.h⁻¹,F,G⟩ m y := by
  let l : Hy ℝ := c.left.center 0 - 3
  let r : Hy ℝ := c.right.center 0 + 3
  have dl : NearTime (c.left.center 0) l :=
    .of_lim valid_scale (by simp only [l, sub_sub_cancel_left]; unfold Lim; ugrow [])
  have dr : NearTime (c.right.center 0) r :=
    .of_lim valid_scale (by simp only [r,add_sub_cancel_left]; unfold Lim; ugrow [])
  have o := h.order_centers
  have sh : Showing n l r :=
    ⟨v,dl.alive h.left.alive, dl.symm.trans (h.centers_near.trans dr),
      o.mono fun o => by dsimp only [l,r]; linarith only [o]⟩
  have pitch : Pitch 1 c.h⁻¹ :=
    ⟨.const 1,by upar,.of_forall le_rfl,h.wave.pos.mono inv_pos.mpr,
      by ugrow [h.wave.same,level_le_sub,valid_scale.pos]⟩
  obtain ⟨_,_,stage⟩ := h.stage sh (.of_forall (by
    intro; dsimp only [l,r]; constructor <;> linarith)) pitch (by upar)
  obtain ⟨m,b⟩ := stage.book
  refine ⟨_,_,_,_,_,b,(h.Q e).and (.of_forall rfl),e,?_,?_⟩
  all_goals
    refine o.mono fun o => ?_
    rw [mem_Icc]
    dsimp only [l,r]
    rw [sub_add_cancel,add_sub_cancel_right]
    exact ⟨by order,by order⟩

variable {S : Hy SetUp} {m : Hy Manifest} {F : Hy CFld}

namespace Enabled
variable (h : Enabled c S m y)
include h

theorem power {p : Hy Route} (a : Along c p) : Powered (m.rail c S p) :=
  h.powered a h.on

theorem candidate_eq (F : Hy CFld) :
    Ev (m.candidate c S F = ∑ p ∈ c.paths, m.output c S F p) := by
  simp only [Manifest.candidate, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, Finset.smul_sum]
  suffices g : Ev (∀ p ∈ c.paths, c.h ^ c.voltage •
      deliver c.right ((m.journeys c S p).last p F) = m.output c S F p) from
    g.mono fun g => Finset.sum_congr rfl g
  refine ev_forall.mpr fun p => ev_imp.mpr fun a => ?_
  filter_upwards [(h.power a).last F, Along.dst a,h.wave.pos] with _ e dst hp
  change (m.journeys c S p).last p F = c.h ^ (-volts.target p.wire.dst) • _ at e
  rw [e,dst,(deliver c.right).map_smul_of_tower,smul_smul,← Real.rpow_add hp, Cable.voltage,
    add_neg_cancel,Real.rpow_zero, one_smul]

theorem shift_std : Std YY c.shift :=
  ((target_spec _).1.map₂ (show Std YY (4*a) by upar) (·-·)).map (·-4)

theorem music {p : Hy Route} (a : Along c p) {d : Hy ℝ} (s : Sender F d) :
    Music ((m.rail c S p).full F) (d + c.shift) := by
  refine ((h.power a).music s (.of_forall le_rfl)).congr (.of_forall rfl) ?_
  filter_upwards [a.dst,a.road.output_target] with _ e t
  change d + (volts.target c.t - 4*Param.a - 4) ≤ d + level p (tip p) - 2
  rw [level,t,e]
  exact le_of_eq (by ring)

-- Uniform cost because the route has the given destination.

theorem typed {d : Hy ℝ} (s : Sender F d)
    {x : Hy (V 4)} (n : Close .fine x c.right.center) :
    Typed 1 (d + c.shift) (m.candidate c S F) x := by
  have g : Typed 1 (d + c.shift + 0) (fun z => ∑ p ∈ c.paths, m.output c S F p z) x :=
    Typed.sum (fun _ a => (h.music a s).delivery h.right.soft n)
      (by simpa using (h.std.map (fun s => (s.card:ℝ))).level_bound.mono level_le_sub)
  simp only [add_zero] at g
  exact g.congr ((h.candidate_eq F).mono fun e => by rw [e]; simp_rw [← Finset.sum_apply]; rfl)

theorem wired_eq {P : Hy Pairing} (w : Wired c S m P) :
    ‖pair P.X (Ch.w S.n S.l P.Y - m.candidate c S P.Y)‖ ≺[powb] 1 := by
  simp only [map_sub]
  refine negligible_steps w.routes ?_
  have g : ‖∑ p ∈ c.paths, ((S.shot P).read (1 * (m.rail c S p).mask) -
      pair P.X (m.output c S P.Y p))‖ ≺[powb] 1 :=
    sum_negl valid_scale (h.std.map _) fun _ a => (w.receives a).model
  uswap g
  exact (h.candidate_eq P.Y).mono fun e => by rw [Finset.sum_sub_distrib,e,map_sum]

theorem sendMic : Mic sendSpot c.left.center c.sender :=
  .of_eq h.left.mark_eq

theorem readMic : Mic σ0 c.right.center c.listener :=
  .of_eq h.right.mark_eq

end Enabled

/-- One endpoint of a sample pair in `RouteMatch`. -/
structure End (S : Hy SetUp) (h : Hy ℝ) (f : Hy Face) (q : Hy ℝ)
    (b : Hy Beam) (u : Hy ℝ) (X : Hy CFld) : Prop extends Ear h f b u q where
  center : InCh b.x
  room : Ev (b.time ∈ Icc (S.l + 2) (S.r - 2))
  test : NarrowTest b X

namespace End
variable {h : Hy ℝ} {f : Hy Face} {q : Hy ℝ} {b : Hy Beam} {u : Hy ℝ}
    {X : Hy CFld} (E : End S h f q b u X)
include E

theorem box : BoxTest (1/3) b X := E.test.boxTest E.center

theorem halo {x : Hy (V 4)} (n : Mic (1/3) b.x x) :
    Close .fine x f.center := (E.penumbra n).tiny

theorem wtest (hi : Ev (0.99 ≤ u)) : WTest S.l S.r b u X where
  center := E.center
  time := E.room.mono fun n => ⟨by linarith only [n.1],by linarith only [n.2]⟩
  freq := E.freq
  range := (show Ev (0 ≤ u) by upar [hi]).and E.low
  packet := .inr ⟨by upar [hi], E.test⟩

-- A pairing can only hear if its acceptance light is on.
-- Silence can also be passed forward.

theorem quiet {j : Hy Msg} {d : Hy ℝ} (m : Music j d) (s : Std YY d)
    (r : Catches h f b q → Silent j) :
    ‖pair X (deliver f j)‖ ≺[powb] 1 := by
  by_cases c : Catches h f b q
  swap
  · exact m.reject s E.box E.toEar c
  refine valid_scale.negl_iff.mpr fun _ hv => E.box.pair_bound (fun _ n =>
    ((m.delivery E.soft (E.halo n)).jet (.const 0)).cd.mono fun c => c.continuousAt)
    fun _ _ => ?_
  simp only [deliver_apply]
  exact valid_scale.negl_iff.mp (r c _ _) _ hv

end End

structure Audience (c : Hy Cable) (S : Hy SetUp) (P : Hy Pairing) : Prop where
  src : End S c.band c.left 0.70 P.b P.u P.Y
  dst : End S c.endBand c.right 1 P.b' P.u' P.X

namespace Enabled

variable (h : Enabled c S m y) {P : Hy Pairing} (g : Audience c S P)
include h

theorem bandWave : Wave c.band :=
  ⟨h.live.wave_pos _,h.live.wave _⟩

theorem endWave : Wave c.endBand :=
  ⟨h.receives.alive.live.wave_pos _,h.receives.alive.live.wave _⟩

theorem sample (src : Mic sendSpot c.sender P.b.x) (dst : Mic σ0 c.right.center P.b'.x)
    (u : Freq P.b.k P.u) (l : Ev (P.u ≤ 1)) (v : Freq P.b'.k P.u') (l' : Ev (P.u' ≤ 1))
    (a : NarrowTest P.b P.Y) (b : NarrowTest P.b' P.X) : Audience c S P :=
  have i := h.sendMic.trans src
  ⟨⟨⟨h.bandWave,h.left.soft,u,l,i,.const _,by upar,by upar⟩, h.left.location.mic i,
     h.leftRoom.sits i,a⟩,
   ⟨⟨h.endWave,h.right.soft,v,l',by simpa using dst,.const _,by upar,by upar⟩,
     h.right.location.mic dst,h.rightRoom.sits dst,b⟩⟩

theorem ratio_of_band {b : Hy Beam} (g : OnBand (cal.h (c.year y)) c.left b) :
    Like .fine (ratio c.left b) S.K := by
  have o : OnBand c.h c.left b := by
    uswap g
    exact (h.h_eq h.emit).mono fun e => by rw [e]
  have s := h.left.soft.sharp
  have k := like_congr
    (ratio_like s (h.wave.pos.mono inv_pos.mpr) ((onBand_iff s h.wave.pos).mp o))
    (h.on.mono fun a => a.2.symm)
  exact ⟨k.1,k.2.tiny⟩

include g

theorem reject (n : Ev (¬(c.source P.b ∧ c.destination P.b'))) :
    ‖pair P.X (m.candidate c S P.Y)‖ ≺[powb] 1 := by
  suffices t : ‖∑ p ∈ c.paths, pair P.X (m.output c S P.Y p)‖ ≺[powb] 1 by
    uswap t
    exact (h.candidate_eq _).mono fun e => by rw [e,map_sum]
  refine sum_negl valid_scale (h.std.map _) fun _ a => ?_
  exact g.dst.quiet (h.music a (Paths.sender g.src.box)) (h.shift_std.map (0 + ·))
    fun dst => (h.power a).reject g.src.box (h.src a) g.src.toEar
      fun src => ev_not.mp n (src.and dst)

theorem accept (f : Primed c.g c.i y F) {d : Hy ℝ} (s : Std YY d) (k : Narrow F P.b d)
    (both : Ev (c.source P.b ∧ c.destination P.b')) :
    Ev (0.40 ≤ P.u') ∧ ‖pair P.X (Ch.w S.n S.l P.Y - m.candidate c S P.Y)‖ ≺[powb] 1 := by
  have u : Ev (0.99 ≤ P.u) := by upar [g.src.high both.left]
  have v : Ev (0.99 ≤ P.u') := by upar [g.dst.high both.right]
  have gates : AtGates c P.b P.b' :=
    atGates h.emits h.receives (g.src.spot.mono (by upar)) (g.dst.spot.mono (by upar))
      (v := true) (g.src.faces both.left) (g.dst.faces both.right)
  have r := h.ratio_of_band (f.2 P.b (h.sendMic.symm.trans g.src.spot) both.left d s k)
  exact ⟨by upar [v],
    h.wired_eq <| h.wired gates ⟨h.sketch.showing,g.src.wtest u,g.dst.wtest v,by upar [v]⟩ u v r⟩

omit g

variable (f : Primed c.g c.i y F)
include f

theorem criterion {x : Hy (V 4)} (n : Mic σ0 c.right.center x) :
    RouteMatch S.n S.l sendSpot c.sender x c.source c.destination F (m.candidate c S) := by
  constructor
  · intro G src small z p
    have near := (n.trans (p.mono (by upar))).tiny
    have t (d : Hy ℝ) (s : Std YY d) :=
      h.typed (F := G) ⟨s,src.smooth.mono fun c => c.continuous,
        fun w => valid_scale.negl_iff.mp (small w) _ s⟩ near
    exact ⟨((t 0 (.const 0)).jet (.const 0)).cd.mono fun c => c.continuousAt,
      valid_scale.negl_iff.mpr fun _ s => by
        simpa only [sub_add_cancel] using (t _ (s.map₂ h.shift_std (·-·))).val⟩
  · obtain ⟨_,s,t⟩ := f.1.moderate
    exact ⟨_,s.map₂ h.shift_std (·+·), fun _ p =>
      h.typed ⟨s,f.1.smooth.mono fun c => c.continuous,fun z => (t z).val⟩
        (n.trans (p.mono (by upar))).tiny⟩
  · intro b b' u v _ Y X src dst freq low freq' low' a bX s k
    let P : Hy Pairing := ⟨b,b',u,v,Y,X⟩
    have sample := h.sample (P := P) src (n.trans (dst.mono (by upar)))
      freq low freq' low' a bX
    exact ⟨h.accept (P := P) sample f s k,h.reject (P := P) sample⟩

theorem matched :
    Matched S.n c.g c.i c.t c.j y F (m.journeys c S) where
  journey a := h.journey (filter_all _ => by rw [¡(h.paths_eq h.emit)]; exact ¡a) h.on h.emit
  agrees {x} n := by
    have r := h.readMic.trans n
    have lift := (h.criterion f r).lift h.sketch.showing (by upar) (by upar)
      (h.left.location.mic h.sendMic) (h.leftRoom.sits h.sendMic)
      (h.right.location.mic r) (h.rightRoom.sits r) f.1
    have s := (target_spec c.t).1.map (-·)
    have v : c.h ^ (-c.voltage) ≲[powb] 1 :=
      ((h.wave.rpow s valid_scale).1.mono sub_le_powb).trans (valid_scale.powb_rpow s).1
    have negl : ‖c.h ^ (-c.voltage) • (scopeMask c.destination (green S.n
        (scopeMask c.source F)) x - m.candidate c S F x)‖ ≺[powb] 1 := by
      simp only [norm_smul,Real.norm_eq_abs]
      ugrow [lift,v]
    uswap negl
    filter_upwards [h.paths_eq h.emit,h.gate_wave h.emit,h.wave.pos] with _ path wav pos
    rw [wav, Manifest.candidate,path,smul_sub,LinearMap.smul_apply,Pi.smul_apply,smul_smul,
      ← Real.rpow_add pos, neg_add_cancel, Real.rpow_zero, one_smul,
      LinearMap.sum_apply, Finset.sum_apply]
    rfl

end Enabled
end

theorem makePairAPI : PairAPI where
  match_gate := by
    intro _ n g i t j y F v tx ne f
    let : Fact Scale.Ok := ⟨tx.ok⟩
    obtain ⟨_, _, _, _, _, h⟩ := (strung_of_routes tx ne).enable v (route_emit ne)
    exact ⟨_,h.matched f⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Paths.makePairAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths
