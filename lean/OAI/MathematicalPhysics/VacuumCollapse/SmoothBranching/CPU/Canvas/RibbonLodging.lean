module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas.RibbonDye
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonHingeFactory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationLane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CorePlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli

/-!
# Clean ribbons: from marks to stations
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions

open Code Hb Stab Ultra Param _root_.Matrix _root_.Filter
open Stab.Display (cmd)
open Colors (sample labels)
open Stab.Scope (rates)
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise Topology _root_.ContDiff

set_option genSizeOf false
set_option genInjectivity false

/-!
## Exact jet matches on clean sections

* Calibrated red slot expansion.
* Signed match at write.
* Lens identity at link.

The match equations are formulated in coordinates of the implementation;
these are changes of coordinates on the zero readings, as in Hb6.
-/
section Exact
open scoped Ultra.Grow

open SmoothBranching.Frame (Rates Slot inAligned)

lemma jzero {n d : ℕ} {f : V d → ℝ} {x}
    (h : EqJet n f 0 x) : jnorm n f x = 0 := by
  simpa only [sub_zero] using HingeJet.jzero h

lemma of_coeff_zero {n d : ℕ} {f : V d → ℝ}
    (hf : ContDiffAt ℝ n f 0) (h : ∀ m : Multiset (Fin d), m.card ≤ n → Taylor.coeff f m = 0) :
    EqJet n f 0 0 :=
  EqJet.of_coeff_eq hf contDiffAt_const fun m hm => (h m hm).trans Taylor.coeff_zero.symm

lemma Dye.pure [Frame.ReadingAPI] [Frame.ZoomAPI] {a : ℕ} {j : Job} {s : Sample} {tilt}
    {r : Rates} {q : ℝ → Slot a} (h : Dye j s tilt r q) (τ t) :
    jnorm a (fun y => comb s.g r q τ t (tx 0 y) 0) 0 = 0 := by
  have cd : ContDiffAt ℝ a (fun z => inAligned s.g r q t z 0) (tx 0 0) := by
    rw [tx_zero_zero]
    exact (contDiffAt_pi.mp (h.cd_inAligned t) 0).of_le (Nat.cast_le.mpr (by omega))
  have jet : EqJet a (fun y => inAligned s.g r q t (tx 0 y) 0) 0 0 :=
    EqJet.of_cut_eq (cd.comp 0 (contDiffAt_const.tx contDiffAt_id)) contDiffAt_const (by
      refine Eq.trans ?_ Taylor.IsPoly.zero.cut_eq.symm
      exact h.ready.facts.pure (h.reg.mono (Nat.cast_le.mpr (by rw [h.a_eq]; omega))) t)
  apply jzero
  exact ((EqJet.const (r.dil τ 0)).mul jet).congr_right
    (Eventually.of_forall fun _ => (mul_zero _).symm)

namespace Dipped
variable [ReadingAPI] {j : Job} {s : Sample} {tilt} {g : Gate} {v y}
    (h : Dipped j s tilt g v y)
local notation "p" => s.gate g
local notation "w" => fuse j.d s g v y

include h

omit [ReadingAPI] in
lemma coord (x) : s.chart j.d g (affine s g x) = x := by
  rw [Sample.chart, ite_eq_left (j.c.mem_writes.mp h.write).2,
    affine, mulVec_mulVec, mul_nonsing_inv _ (h.toRegistered.frame_ne h.gate_mem).isUnit,
    one_mulVec, add_sub_cancel]

lemma cd_error : ContDiffAt ℝ j.d.J (s.writeError j.d g) 0 := by
  rw [← h.toRegistered.depth]
  have ph (i) := ReadingAPI.cd_phase h.regular (in_arm h.gate_mem i)
  have cv : ContDiffAt ℝ j.depth (s.v g ∘ s.chart j.d g) 0 := by
    refine ContDiffAt.comp _ ?_
      ((ReadingAPI.cd_chart ..).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [ReadingAPI.chart_zero]
    exact (h.regular.red h.top g h.write).1
  exact ((ContDiffAt.sum (fun i _ => contDiffAt_const.mul (ph i))).sub (cv.mul (ph 0))).sub
    ((cv.pow 2).mul ((ReadingAPI.cd_quotient ..).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)

lemma signed (o) : jnorm j.d.J (fun x =>
    (hinge o j.d s g).signed x - (w).a * v x * (w).T x) p = 0 := by
  have ej := of_coeff_zero h.cd_error fun _ =>
    ReadingAPI.writeError_coeff h.good h.top h.regular h.rows h.write
  have cd : ContDiffAt ℝ j.d.J (affine s g) p :=
    contDiffAt_const.matrix_mulVec (contDiffAt_id.sub contDiffAt_const)
  refine jzero ((ej.comp_of_eq (.refl cd) (by simp [affine])).congr_left ?_)
  filter_upwards [h.phase_pair.1] with x hx
  simp only [Function.comp_apply, Sample.writeError, Sample.phase]
  change _ = (∑ i, sign i * inputs s g (s.chart j.d g (affine s g x)) i) -
    _ * inputs s g (s.chart j.d g (affine s g x)) 0 - _
  rw [h.coord, hx]
  change (∑ i, sign i * inputs s g x i) - _ * (inputs s g x 0 +
    v x * ((w).a * quotient j.d s.z g (affine s g x))) = _
  ring

end Dipped

namespace Registered

variable [ReadingAPI] {j : Job} {s : Sample} {tilt} (h : Registered j s tilt)
    {e : Link}

include h

def Aim (j : Job) (tilt : TiltKey → ℝ) (e : Link) (f : V 3 → ℝ) : Prop :=
  ContDiffAt ℝ j.d.J f 0 ∧
  ∀ m : DKey 3, m.card ≤ j.d.J →
    Taylor.coeff f m = Taylor.coeff (j.d.target e) m + tilt (.jet e m)

lemma link_jet (he : e ∈ j.c.links) {f} (hf : Aim j tilt e f) :
    EqJet j.d.J (s.linkError j.d e f) 0 0 := by
  unfold Aim at hf
  refine of_coeff_zero ((h.cd_cutPhase he .unstable |>.sub (h.cd_cutPhase he .stable)).sub
    (ContDiffAt.comp (f := s.linkCoords j.d e) (g := f) 0 ?_ ?_)) ?_
  · rw [ReadingAPI.linkCoords_zero]
    exact hf.1
  · exact ((h.cd_cutPhase he .stable).sub contDiffAt_const).tx
      (((ReadingAPI.cd_linkLat ..).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
  · rw [← h.depth] at hf ⊢
    exact fun _ => ReadingAPI.linkError_coeff h.good h.regular h.rows he hf.1 hf.2

variable (o : Axes)
local notation "L" => leaf o j.d s (Socket.link e End.stable)
local notation "M" => leaf o j.d s (Socket.link e End.unstable)

lemma chart_cut (he : e ∈ j.c.links) (x) :
    (L).chart (linkCut s.z e x) = tx 0 (s.linkCoords j.d e x) := by
  simp only [Face.chart, Face.uv, center, phase, side, sides_link, Sample.linkCoords,
    Sample.cutPhase, Function.comp_apply, cut_zero, ReadingAPI.root h.rows he]
  rw [sub_zero, linkCut, Pi.add_apply, tx_zero, add_zero, Socket.cord, Sample.event, sub_self,
    sp_add, sp_tx, add_sub_cancel_left]

lemma lens (he : e ∈ j.c.links) {f} (hf : Aim j tilt e f)
    (cd : ContDiffAt ℝ j.d.J (L).loc 0) (lc : (L).loc 0 = (L).center)
    (rt : ∀ᶠ z in 𝓝 0, (L).chart ((L).loc z) = z) :
    jnorm j.d.J ((L).diff M - f) 0 = 0 := by
  let k := fun z => sp ((L).loc (tx 0 z) - (L).center)
  have dt : ContDiffAt ℝ j.d.J (tx 0) (0 : V 3) := contDiffAt_const.tx contDiffAt_id
  rw [← tx_zero_zero] at cd rt
  have dk : ContDiffAt ℝ j.d.J k 0 := ((cd.comp _ dt).sub contDiffAt_const).sp
  have kz : k 0 = 0 := by simp only [k, tx_zero_zero, lc, sub_self]; rfl
  refine jzero (((h.link_jet he hf).comp_of_eq (.refl dk) kz).congr_left ?_)
  filter_upwards [dt.continuousAt.eventually rt] with z hz
  set y := (L).loc (tx 0 z)
  have y0 : (y - (L).center) 0 = 0 := congrFun hz 0
  have cy : linkCut s.z e (k z) = y := by
    change (L).center + tx 0 (sp (y - (L).center)) = y
    rw [← y0, tx_sp, add_sub_cancel]
  have ck : s.linkCoords j.d e (k z) = z := by
    apply_fun sp at hz
    rwa [← cy, h.chart_cut o he, sp_tx, sp_tx] at hz
  have cy0 : s.U (.link e .stable) y = z 0 := by
    simpa only [Face.chart, Face.uv, phase, sp_tx, tx_zero] using congrFun (congrArg sp hz) 0
  simp only [Sample.linkError, ck, Sample.cutPhase, Function.comp_apply, cy, cy0]
  rfl

end Registered

/-! ## Lens patch and actual transfer -/

open FacePatch
local notation "yy" => Budget.level YY
variable {f g f' g' : Hy Face} {l : Hy Focus}

lemma stableLoc (hf : SharpFace f) (hz : Ev (f.phase f.center = 0)) :
    Ev (f.loc 0 = f.center) := by
  filter_upwards [hf.left.center, hz, hf.side_center] with i e z c
  simpa only [Face.chart, Face.uv, z, c, sub_self, tx_zero_zero] using e

lemma like (hf : SharpFace f) (hg : SharpFace g) (hc : Ev (f.center = g.center))
    (h : Ev (jnorm J (f.diff g - l.poly) 0 = 0)) :
    LensLike l (f.diff g) := by
  refine ⟨(OnPatch.of_jet (fun z hz => ?_)).radius_zero.out, h⟩
  simp only [sub_zero] at hz
  have hi : JetAt yy J 1 (fun y => y) z := .id hz.bound
  have ht : ‖tx 0 z‖ ≺[yy] 1 := small_tx (by ugrow []) hz
  have hp := ((patch_congr hg.phase (hc.mono Eq.symm)).halo
    (hf.loc_small ht)).comp_centered (f := f.loc) (hf.loc_centered.halo_zero ht) J_closed
  have hv : JetAt yy J 1 (tx 0) z := jet_tx (.const (by ugrow [])) hi
  exact (hv.comp_left hp J_closed).sub (hi.map (ContinuousLinearMap.proj 0))

lemma focus_cd (k : Focus) {n : ℕ∞ω} : ContDiff ℝ n k.poly := by
  unfold Focus.poly focusBase rad2
  fun_prop

lemma like_touch (h : LensLike l (f'.diff g'))
    (hf : Face.Touch f f') (hg : Face.Touch g g')
    (hc : Ev (f.center = g.center)) (hz : Ev (f.phase f.center = 0)) :
    LensLike l (f.diff g) := by
  refine like hf.left hg.left hc ?_
  filter_upwards [hf.loc_zero hz, stableLoc hf.left hz, hg.phase, hc, h.at_zero]
    with i hl hc hp e j
  have t : EqJet J (f.diff g) (f'.diff g') 0 :=
    ((hp.comp_of_eq hl (hc.trans e)).comp_of_eq
      (.refl (contDiffAt_const.tx contDiffAt_id)) tx_zero_zero).sub
      (.refl (contDiffAt_pi.mp contDiffAt_id 0))
  exact HingeJet.jzero (t.trans (HingeJet.of_jzero t.right (focus_cd _).contDiffAt j))

end Exact

/-!
## Moving canvas, on the ordinary station lane

Along the station procession apply the mark and zoom plot lemmas
(with dummy parameter). The lane extends well beyond the regularity
and region we need in order to control the clean ribbons. See Hb6.
-/
section Caravan

open Stab.Venue (site)
open Colors (slot)
section
variable [Bench] [Display] [Scope] [Venue] [Cal.SiteCore] [Cal.SiteData]

variable {e : Cal.Env} {P : ℝ} {s : Station} {a : Req}

namespace Lock
variable (h : Locker e P s a)
include h

lemma jobP : (cmd s).job.P = P := by rw [h.job]; rfl

lemma J_eq : (cmd s).job.d.J = e.θ.J := by
  rw [h.job]
  exact h.story.legit.depth

lemma source : (cmd s).kit.source (cmd s).job (site s).i = Frame.seam (slot e.θ s) :=
  h.source.trans h.story.seam.symm

lemma aligned : Frame.Aligned P (site s).i (rates s) (slot e.θ s) := by
  rw [← h.period]; exact h.story.aligned

lemma point {t} (ht : t ∈ Set.Icc 0 P) :
    Frame.point (site s).i (Frame.seam (slot e.θ s)) t ∈ keyhole := by
  rw [← source h]
  apply interior_subset (h.accepts.safe.through.mem t ?_)
  rw [jobP h]
  exact Set.Icc_subset_uIcc ht

lemma pt_mem [Frame.ReadingAPI] (t : ℝ) : (slot e.θ s t).pt t ∈ keyhole := by
  have hp : 0 < P := h.period ▸ h.surface.P_pos
  obtain ⟨n,ht,_⟩ := existsUnique_sub_zsmul_mem_Ico hp t 0
  rw [zero_add] at ht
  have k := point h (Set.Ico_subset_Icc_self ht)
  rw [← (aligned h).facts.pt, ((aligned h).periodic.zsmul n).sub_eq] at k
  simpa only [keyhole, Set.mem_ofPred_eq, Frame.Slot.pt, sp_tx] using k

lemma event [MarkAPI] {w} (hw : w ∈ (cmd s).job.c.cords) : (sample s).event w ∈ keyhole :=
  interior_subset (MarkAPI.event_in h.works h.accepts hw)

lemma dye_of (hr : (sample s).Regular (cmd s).job)
    (hm : ∀ z : V 4, z 0 ∈ Set.Icc 0 P → z ∈ keyhole →
      ContDiffAt ℝ (cmd s).job.loss (site s).i z) :
    Dye (cmd s).job (sample s) a.tilt (rates s) (slot e.θ s) := by
  have top : (cmd s).job.tier = .top := by rw [h.job]; rfl
  refine ⟨⟨h.works.job, top, hr, h.accepts.valid.margins, h.rows⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.job]; rfl
  · rw [jobP h]
    exact aligned h
  · rw [jobP h]
    intro t ht
    exact (hm _ ht (point h ht)).of_le (Nat.cast_le.mpr (by
      rw [Job.loss, ite_eq_left top]; omega))
  · rw [← source h]; rfl
  · rw [← source h]; rfl

end Lock

namespace Tour
variable {ι : Type} {l : Filter ι} {u : ι → Station} {q : ι → Req}
    (h : Procession e P s a l u q)
include h

lemma tilt_zero : a.tilt = 0 := h.base.tilt.symm.trans h.keyed.tilt

lemma sample_eq : sample s =
    (cmd s).kit.sample (cmd s).job (site s).i (cmd s).knobs 0 := by
  unfold Colors.sample
  rw [h.keyed.slip]

lemma samples : ∀ᶠ i in l, sample (u i) =
    (cmd s).kit.sample (cmd s).job (site (u i)).i (cmd (u i)).knobs (cmd (u i)).slip := by
  filter_upwards [h.same] with i hi
  rw [Colors.sample, hi.kit, hi.job]

variable [MarkAPI]

lemma dye : Dye (cmd s).job (sample s) 0 (rates s) (slot e.θ s) := by
  rw [← tilt_zero h]
  refine Lock.dye_of h.base ?_ fun z _ hz =>
    ((h.metric.tends z (keyhole_subset_socketRegion hz)).contDiffAt).of_le
      (Nat.cast_le.mpr (Nat.le_add_left ..))
  rw [sample_eq h]
  exact h.execute.regular.self_of_nhds

lemma dyes : ∀ᶠ i in l,
    Dye (cmd (u i)).job (sample (u i)) (q i).tilt (rates (u i)) (slot e.θ (u i)) := by
  let K := txCLE 3 '' (Set.Icc 0 P ×ˢ {x | rad x ≤ 0.130})
  have ck : IsCompact K :=
    (isCompact_Icc.prod (isCompact_rad_le _)).image (txCLE 3).continuous
  have cd : ∀ᶠ i in l, ∀ z ∈ K, ContDiffAt ℝ (cmd s).job.loss (site (u i)).i z := by
    refine ck.eventually_all fun z hz =>
      (h.metric.tends z ?_).eventually_contDiffAt
        (Nat.cast_le.mpr (Nat.le_add_left ..)) (by simp)
    obtain ⟨⟨t,x⟩,⟨_,hx⟩,rfl⟩ := hz
    change rad (sp (tx t x)) < _
    rw [sp_tx]
    exact lt_of_le_of_lt hx (by norm_num)
  filter_upwards [h.eventually, h.same, samples h,
    (tendsto_id.prodMk tendsto_const_nhds).eventually h.execute.eventually_regular, cd]
    with i hi hk he reg cd
  refine Lock.dye_of hi ?_ fun z ht hz => ?_
  · rw [he, hk.job]; exact reg
  · rw [hk.job]
    exact cd z ⟨(z 0, sp z), ⟨ht, (show rad (sp z) < 0.130 from hz).le⟩, tx_sp z⟩

omit [MarkAPI] in
lemma slots (t) :
    TendsCAt (e.θ.S * 9 / 10 : ℕ) l (fun i => slot e.θ (u i)) (slot e.θ s) t :=
  (h.slots t (Set.mem_univ t)).andThen contDiffAt_id.fst.tendsCAt

variable [Frame.ReadingAPI]

lemma zoomPlot (high : 8 * e.θ.J + 1 ≤ e.θ.S * 9 / 10) :
    Frame.ZoomPlot (8 * e.θ.J) l (fun _ _ => P) (fun i _ => (site (u i)).i)
      (fun i _ => rates (u i)) (fun i _ => slot e.θ (u i))
      (fun _ => P) (fun _ => (site s).i) (fun _ => rates s) (fun _ => slot e.θ s)
      (0 : ℝ) where
  ready := .of_forall fun _ => by
    rw [← Lock.jobP h.base]
    exact (dye h).ready
  eventually_ready := by
    filter_upwards [tendsto_fst.eventually (dyes h), tendsto_fst.eventually h.eventually]
      with i hd hi
    rw [← Lock.jobP hi]
    exact hd.ready
  tends_P := contDiffAt_const.tendsCAt
  tends_r := tendsCAt_const h.rates
  tends_s t := contDiffAt_id.snd.tendsCAt.andThen
    ((slots h t).of_le (Nat.cast_le.mpr high))
  plot t := by
    have pt := keyhole_subset_socketRegion (Lock.pt_mem h.base t)
    have loss : 4 * e.θ.a + 150 ≤ (cmd s).job.loss := by
      rw [h.base.job, Job.loss, ite_eq_left (show (e.job P).tier = .top from rfl)]
      change _ ≤ _ + 4 * e.θ.a + _
      omega
    exact ((h.metric.dummy (by omega) 0).plot _ pt).of_le
      (Nat.cast_le.mpr (by omega))

end Tour
end

/-! ## Polynomial pieces -/

variable {ι : Type} {l : Filter ι}
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {n : ℕ∞ω}

lemma tends_side (o : Axes) {j : Job} {s : ι → E → Sample} {t : E → Sample} {w}
    (hz : ∀ k ∈ j.keys, TendsCAt n l (fun i y => (s i y).z k) (fun y => (t y).z k) x)
    (hw : w ∈ j.c.sockets)
    (hc : TendsCAt n l (fun i y => (s i y).event w.cord) (fun y => (t y).event w.cord) x)
    {v : ι → E → V 3} {v' : E → V 3} (hv : TendsCAt n l v v' x) :
    TendsCAt n l (fun i y => (leaf o j.d (s i y) w).side (v i y))
      (fun y => (leaf o j.d (t y) w).side (v' y)) x := by
  have hd := hv.sub (hc.clm (spCLM 3))
  cases w with
  | arm a => exact hd.clm (off (o a))
  | link e _ =>
    simp only [side, sides_link, linkLat, Taylor.poly]
    refine TendsCAt.sum fun m hm => (hd.post (Taylor.contDiff_mon m).contDiffAt).smul
      (TendsCAt.pi (fun b => hz (.x e b m) ?_))
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hm
    exact j.mem_keys.mpr (.inr ⟨j.c.link_mem_sockets.mp hw, hp, Taylor.mem_through.mp hm⟩)

lemma tends_quotient {j : Job} {z : ι → E → Knob → ℝ} {z' : E → Knob → ℝ}
    (hz : ∀ k ∈ j.keys, TendsCAt n l (fun i y => z i y k) (fun y => z' y k) x)
    {g} (hg : g ∈ j.c.writes) {v : ι → E → V 4} {v' : E → V 4}
    (hv : TendsCAt n l v v' x) :
    TendsCAt n l (fun i y => quotient j.d (z i y) g (v i y))
      (fun y => quotient j.d (z' y) g (v' y)) x := by
  simp only [quotient, Taylor.poly]
  exact TendsCAt.sum fun m hm => (hv.post (Taylor.contDiff_mon m).contDiffAt).smul
    (hz _ (j.mem_keys.mpr (.inr ⟨hg, Taylor.mem_through.mp hm⟩)))

lemma waltz {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ι → E → F} {f' g' : E → F} (h : TendsCAt n l f f' x)
    (hg : ∀ᶠ i in l, g i = f i) (he : g' = f') :
    TendsCAt n l g g' x := by
  subst g'
  exact h.congr ((tendsto_fst.eventually hg).mono fun z hi => congrFun hi.symm z.2) (.refl ..)

end

variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData]
variable {e : Cal.Env} {P : ℝ} {s : Station} {a : Req} {u : ι → Station} {q : ι → Req}

section
omit [Cal.SiteCore] [Cal.SiteData]

def flower (o : Axes) (s : Station) := leaf o (cmd s).job.d (sample s)

end

namespace Tour

variable (h : Procession e P s a l u q)
local notation "j" => Cmd.job (cmd s)
local notation "N" => (8 * e.θ.J : ℕ)
include h

lemma highJ : 2 ≤ e.θ.J := Lock.J_eq h.base ▸ h.base.works.job.J

lemma highN : 1 ≤ N := by have := highJ h; omega

lemma knobs {k} (hk : k ∈ (j).keys) :
    Tendsto (fun i => (sample (u i)).z k) l (𝓝 ((sample s).z k)) :=
  h.knobs k hk

variable [MarkAPI] {g : Gate}

lemma gate (hg : g ∈ (j).c.gates) :
    Tendsto (fun i => (sample (u i)).gate g) l (𝓝 ((sample s).gate g)) := by
  rw [sample_eq h]
  exact ((h.execute.sample.gate g hg).tendsto_apply tendsto_const_nhds).congr'
    ((samples h).mono fun _ hi => by rw [← hi])

lemma frame (hg : g ∈ (j).c.gates) :
    Tendsto (fun i => (sample (u i)).frame g) l (𝓝 ((sample s).frame g)) := by
  rw [sample_eq h]
  exact ((h.execute.sample.frame g hg).tendsto_apply tendsto_const_nhds).congr'
    ((samples h).mono fun _ hi => by rw [← hi])

lemma scale (hg : g ∈ (j).c.gates) :
    Tendsto (fun i => (sample (u i)).scale g) l (𝓝 ((sample s).scale g)) := by
  rw [sample_eq h]
  exact ((h.execute.sample.scale g hg).tendsto_apply tendsto_const_nhds).congr'
    ((samples h).mono fun _ hi => by rw [← hi])

variable {w : Socket}

lemma center (hw : w ∈ (j).c.sockets) :
    Tendsto (fun i => (sample (u i)).event w.cord) l (𝓝 ((sample s).event w.cord)) := by
  cases w with
  | arm x => exact gate h ((j).c.mem_arms.mp ((j).c.arm_mem_sockets.mp hw)).1
  | link x _ =>
    have hm := (j).c.link_mem_sockets.mp hw
    have t := knobs h (k := .linkTime x) ((j).mem_keys.mpr (.inl hm))
    have r z := knobs h (k := .linkPos x z) ((j).mem_keys.mpr (.inr hm))
    exact ((txCLE 3).continuous.tendsto _).comp (t.prodMk_nhds (tendsto_pi_nhds.mpr r))

lemma U (hw : w ∈ (j).c.sockets) :
    TendsCAt N l (fun i => (sample (u i)).U w) ((sample s).U w) ((sample s).event w.cord) := by
  rw [sample_eq h]
  exact waltz ((tendsCAt_fixed.prodMk tendsCAt_id).andThen (h.execute.sample.U _ hw))
    ((samples h).mono fun _ hi => by rw [hi]) rfl

lemma optical (hw : w ∈ (j).c.sockets) :
    ∀ᶠ ix in l ×ˢ 𝓝 ((sample s).event w.cord),
      Bichar.Optical (site (u ix.1)).i ((sample (u ix.1)).U w) ix.2 := by
  rw [sample_eq h]
  filter_upwards [tendsto_fst.eventually (samples h),
    (tendsto_id.prodMap (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually
      (h.execute.eventually_active w hw)] with i he ha
  rw [he]
  exact ha.optical

lemma side (hw : w ∈ (j).c.sockets) (o) (x) {n : ℕ∞ω} :
    TendsCAt n l (fun i => (flower o (u i) w).side) (flower o s w).side x := by
  refine waltz (tends_side o (s := fun i _ => sample (u i)) (t := fun _ => sample s)
    (fun _ hk => tendsCAt_const (knobs h hk)) hw
    (tendsCAt_const (center h hw)) tendsCAt_id) ?_ rfl
  filter_upwards [h.same] with i hi
  rw [flower, hi.job]

lemma chart (hw : w ∈ (j).c.sockets) (o) :
    TendsCAt N l (fun i => (flower o (u i) w).chart) (flower o s w).chart
      ((sample s).event w.cord) := by
  have a := (tendsCAt_id.sub (tendsCAt_const (center h hw))).apply (0 : Fin 4) (n := N)
    (x := (sample s).event w.cord)
  have b := (((U h hw).prodMk ((tendsCAt_id.clm (spCLM 3)).andThen (side h hw o _))).clm
    (txCLE 2).toContinuousLinearMap)
  exact (a.prodMk b).clm (txCLE 3).toContinuousLinearMap

lemma inputs (hg : g ∈ (j).c.gates) :
    TendsCAt N l (fun i => Canvas.inputs (sample (u i)) g) (Canvas.inputs (sample s) g)
      ((sample s).gate g) :=
  TendsCAt.pi fun i => U h (in_mem hg i)

/-! ### Write -/

lemma affine (hg : g ∈ (j).c.gates) (x) :
    TendsCAt N l (fun i => Canvas.affine (sample (u i)) g)
      (Canvas.affine (sample s) g) x :=
  ((tendsCAt_const ((frame h hg).matrix_inv
    ((dye h).toRegistered.frame_ne hg))).prodMk (tendsCAt_id.sub (tendsCAt_const
      (gate h hg)))).post (contDiffAt_id.fst.matrix_mulVec contDiffAt_id.snd)

lemma dil (hg : g ∈ (j).c.gates) :
    Tendsto (fun i => (rates (u i)).dil ((sample (u i)).gate g 0)) l
      (𝓝 ((rates s).dil ((sample s).gate g 0))) := by
  have hs := ((Frame.Rates.contDiff_speed (k := 0)).continuous.tendsto _).comp h.rates
  exact tendsto_pi_nhds.mpr fun x =>
    ((tendsto_pi_nhds.mp (gate h hg) 0).mul (tendsto_pi_nhds.mp hs x)).rexp

variable [Frame.ReadingAPI] [Frame.ZoomAPI]
variable (high : 8 * e.θ.J + 1 ≤ e.θ.S * 9 / 10) (hg : g ∈ (cmd s).job.c.writes)
include high hg
local notation "p" => Sample.gate (sample s) g

lemma wash : TendsCAt N l (fun i => Canvas.wash e.θ (u i) g)
    (Canvas.wash e.θ s g) p := by
  have c := ((zoomPlot h high).facts (highN h)).tends_coords (p 0)
  rw [(dye h).center hg] at c
  have y := (tendsCAt_fixed.prodMk tendsCAt_id).andThen c
  refine TendsCAt.pi fun x => ?_
  exact (tendsCAt_const (tendsto_pi_nhds.mp (dil h ((j).c.mem_writes.mp hg).1) x)).mul
    (y.apply x)

lemma redV : TendsCAt N l (fun i => (ink e.θ (u i) g).V) (ink e.θ s g).V p :=
  (wash h high hg).apply 0

lemma redY : TendsCAt N l (fun i => (ink e.θ (u i) g).Y) (ink e.θ s g).Y p :=
  (wash h high hg).clm (spCLM 2)

lemma sheen : ∀ᶠ z in l ×ˢ 𝓝 p,
    Sheen ((site (u z.1)).i z.2) (ink e.θ (u z.1) g).V (ink e.θ (u z.1) g).Y z.2 := by
  have c := ((zoomPlot h high).facts (highN h)).eventually_coordinatesAt (p 0)
  have d := keyhole_subset_socketRegion (Lock.pt_mem h.base (p 0))
  rw [(dye h).center hg] at c d
  filter_upwards [(tendsto_id.prodMap (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually c,
    h.metric.sliced p d] with z hz hs
  exact wash_sheen hs hz _

lemma redA : Tendsto (fun i => (ink e.θ (u i) g).a) l (𝓝 (ink e.θ s g).a) := by
  have hd := (dye h).dipped hg
  have td := ((redV h high hg).tendsto_fderiv (by exact_mod_cast highN h)).comp
    (tendsto_id.prodMk (gate h hd.gate_mem))
  have tg : Tendsto (fun i => grad (ink e.θ (u i) g).V ((sample (u i)).gate g)) l
      (𝓝 (grad (ink e.θ s g).V p)) :=
    tendsto_pi_nhds.mpr fun k =>
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1 : SmoothBranching.V 4)).continuous.tendsto _).comp td
  exact (tendsto_pi_nhds.mp ((frame h hd.gate_mem).matrix_transpose.matrix_mulVec tg) 0).inv₀
    hd.swatch_pos.ne'

lemma redB : TendsCAt N l (fun i => (ink e.θ (u i) g).B) (ink e.θ s g).B p := by
  refine (tendsCAt_const (redA h high hg)).mul
    (b := fun i x => quotient (cmd (u i)).job.d (sample (u i)).z g
      (Canvas.affine (sample (u i)) g x)) ?_
  refine waltz (tends_quotient (z := fun i _ => (sample (u i)).z)
    (z' := fun _ => (sample s).z)
    (fun _ hk => tendsCAt_const (knobs h hk)) hg (affine h ((j).c.mem_writes.mp hg).1 p))
    ?_ rfl
  filter_upwards [h.same] with i hi
  rw [hi.job]

lemma redT : TendsCAt N l (fun i => (ink e.θ (u i) g).T) (ink e.θ s g).T p :=
  ((inputs h ((j).c.mem_writes.mp hg).1).apply 0).add
    ((redV h high hg).mul (redB h high hg))

end Tour

end Caravan

/-!
## Lodge the clean ribbon at a station

Gather the procession setup together with boot and transfer at scale YY.
`Lodged` is just the criterion that lets us specialize the procession;
it holds both at generic and on tiny requests. In particular the zero
readings now give the mark geometry. We also get the literal ribbon
identifications (`ColorsTrace`).
-/
section Lodging
open scoped FilterAll

open Stab.Venue (site)
open Colors (slot)

/-- Criterion for transfer from the ordinary station lane. -/
structure Lodged [Bench] [Channel] (s : Hy Station) (q : Hy Req) : Prop where
  here : InHalo YY current (s,q)

section
variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

/-- The common setting for estimates on the clean ribbons. -/
class Resort : Prop where
  tour : Ev (Procession labEnv cal.P generic baseReq current Prod.fst Prod.snd)
  center : Lodged generic baseReq
  ticket {q : Hy Req} : IsTiny q → Lodged (factory q) q
  lab : Std YY labEnv
  calendar : Std YY cal.thaw
  station : Std YY generic
  c : Ev ((labEnv.job cal.P).c = circuit)
  d : Ev ((labEnv.job cal.P).d = Cal.BootPlan.plan.design)
  logic : Ev (∀ g ∈ circuit.emitters, LogicDesign (labEnv.job cal.P).d g (hingeRatio g))

theorem makeResort [KitLane] [ChannelOK] [Cal.Fork] [Cal.CoreSeedOK]
    [Cal.DeviceOK] [StockOK] [Cal.CorePlan] [WriterMap] [Cal.BootSpecs] [Cal.BootPlanOK] :
    Resort := by
  have cp : Ev (labEnv.plan = Cal.BootPlan.plan) := Cal.CorePlan.plan
  have d : Ev ((labEnv.job cal.P).d = Cal.BootPlan.plan.design) :=
    cp.mono (congrArg Cal.Plan.design)
  refine {
    tour := KitLane.now
    center := ⟨ChannelOK.current_std, fun _ _ hh =>
      filter_all _ => mem_pure.mp ((¡ChannelOK.current_center) ¡hh)⟩
    ticket := fun h => ⟨ChannelOK.current_std, ChannelOK.current_near h⟩
    lab := std_labEnv
    calendar := std_cal
    station := StockOK.std_generic
    c := filter_all _ => Eq.trans (congrArg Cal.Plan.circuit ¡cp) ¡Cal.BootSpecs.circuit
    d := d
    logic := ?_
  }
  filter_upwards [d, Cal.BootSpecs.phase] with i hd hp g hg
  rw [hd]
  have he := decide_eq_false (circuit.mem_emitters.mp hg).2
  constructor
  · simp only [hp, Cal.phaseRatio, reduceCtorEq, ↓reduceIte, one_smul,
      (Cal.gatePattern_good g).balance he]
    rfl
  · simp only [hp, Cal.phaseRatio, reduceCtorEq, ↓reduceIte, one_smul]
    exact (Cal.gatePattern_good g).indep he

structure Plaid [UIdx] (s : Station) (q : Req) : Prop extends Locker labEnv cal.P s q where
  dye : Dye (cmd s).job (sample s) q.tilt (rates s) (slot turf s)
  c : (cmd s).job.c = circuit
  d : (cmd s).job.d = Cal.BootPlan.plan.design
  logic : ∀ g ∈ circuit.emitters, LogicDesign (cmd s).job.d g (hingeRatio g)

section
variable [Resort]

namespace Resort

lemma std_turf : Std YY turf := lab.map (·.θ)

lemma std_circuit : Std YY circuit := (lab.map₂ calendar
  (fun z k => (z.job k.P).c)).congr c

lemma std_basis : Std YY basis := station.map (axes ∘ sample)

lemma std_gate {g : Hy Gate} (hg : Ev (g ∈ circuit.gates)) :
    Std YY g :=
  (std_circuit.map (fun w => (w.gates : Set Gate))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) hg

lemma std_socket {w : Hy Socket} (hw : Ev (w ∈ circuit.sockets)) :
    Std YY w :=
  (std_circuit.map (fun c => (c.sockets : Set Socket))).of_mem_finite
    (.of_forall (Finset.finite_toSet _)) hw

end Resort

namespace Lodged
variable {s : Hy Station} {q : Hy Req} (h : Lodged s q)
include h

lemma locker : Ev (Locker labEnv cal.P s q) :=
  h.here.ev (Resort.lab.map₂ Resort.calendar
    (fun e c (x : Station × Req) => Locker e c.P x.1 x.2))
    (Resort.tour.mono Procession.eventually)

lemma same : Ev (SameKit generic s) :=
  h.here.ev (Resort.station.map (fun g (x : Station × Req) => SameKit g x.1))
    (Resort.tour.mono Procession.same)

lemma plaid [MarkAPI] : Ev (Plaid s q) := by
  have d := h.here.ev (Resort.std_turf.map (fun θ (x : Station × Req) =>
    Dye (cmd x.1).job (sample x.1) x.2.tilt (rates x.1) (slot θ x.1)))
      (Resort.tour.mono fun p => Tour.dyes p)
  filter_upwards [h.locker, d, Resort.c, Resort.d, Resort.logic] with _ l hd c k b
  exact ⟨l, hd, by rw [l.job,c], by rw [l.job,k], by rw [l.job]; exact b⟩

end Lodged
end

namespace Plaid

omit [Channel] [Cal.Program]
variable [UIdx] {s : Station} {q} (h : Plaid s q)
include h
local notation "j" => Cmd.job (cmd s)
section
omit [Stock]

lemma J_eq : (j).d.J = J := Lock.J_eq h.toLocker

lemma jobP : (j).P = cal.P := Lock.jobP h.toLocker

lemma registered : Registered (j) (sample s) q.tilt := h.dye.toRegistered

lemma gate {w} (hw : w ∈ circuit.gates) : w ∈ (j).c.gates :=
  h.c.symm ▸ hw

lemma write {w} (hw : w ∈ circuit.writes) : w ∈ (j).c.writes :=
  h.c.symm ▸ hw

lemma link {w} (hw : w ∈ circuit.links) : w ∈ (j).c.links :=
  h.c.symm ▸ hw

lemma arm {w} (hw : w ∈ circuit.arms) : w ∈ (j).c.arms :=
  h.c.symm ▸ hw

lemma socket {w} (hw : w ∈ circuit.sockets) : w ∈ (j).c.sockets :=
  h.c.symm ▸ hw

lemma emitter {w} (hw : w ∈ circuit.emitters) : w ∈ (j).c.emitters :=
  h.c.symm ▸ hw

lemma dipped [Frame.ReadingAPI] [Frame.ZoomAPI] {g} (hg : g ∈ circuit.writes) :
    Dipped (j) (sample s) q.tilt g (ink turf s g).V (ink turf s g).Y :=
  h.dye.dipped (h.write hg)
end

variable [Colors] [Brush]

lemma aligned [Frame.ReadingAPI] [Frame.ZoomAPI] {g} (hg : g ∈ circuit.writes) (i) :
    (Colors.red s g i).Aligned turf.a (rates s) (Colors.chart turf s) (Colors.mark s g i) := by
  have a := h.dye.align (h.write hg) (ink turf s g) rfl rfl h.dye.pure i
  rw [h.jobP, zsmul_eq_mul] at a
  rw [Brush.red, Brush.mark]
  exact a

end Plaid

theorem makeTrace [Colors] [Brush] [Resort] [MarkAPI] [Frame.ReadingAPI] [Frame.ZoomAPI] :
    ColorsTrace where
  center := .of_forall fun s x => by rw [Brush.face₀]; rfl
  phase := .of_forall fun s x => by rw [Brush.face₀]; rfl
  link := .of_forall fun s e d x => by rw [Brush.face₀]; rfl
  mark_eq := .of_forall Brush.mark₀
  frame_eq := .of_forall Brush.frame
  scale_eq := .of_forall Brush.scale
  coords := .of_forall Brush.coords
  aligned_generic := Resort.center.plaid.mono fun p _ => p.aligned
  aligned h := (Resort.ticket h).plaid.mono fun p _ => p.aligned
end

/-! ## Analysis of moving ribbons at echo zero -/

abbrev depth : Hy ℕ := 8 * J
local notation "yy" => Budget.level YY
open FacePatch

lemma deep : Ev (2 * J ≤ depth) := .of_forall (Nat.mul_le_mul_right _ (by decide))

lemma deepJ : Ev (J ≤ depth) := .of_forall (Nat.le_mul_of_pos_left _ (by decide))

lemma deep₁ : Ev (1 ≤ depth) := filter_all _ => le_trans ¡one_le_J ¡deepJ

lemma deep_std : Std YY depth := J_std.map (8 * ·)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Summarize smooth convergence to generic at the lodged station,
at an argument `x` near a generic one `x₀`. -/
structure Drift (f₀ : Hy (E → F)) (x₀ : Hy E) (f : Hy (E → F)) (x : Hy E) :
    Prop extends NearStdJet YY depth f₀ x₀ f x where
  derivative : NearStd YY (fderiv ℝ f₀ x₀) (fderiv ℝ f x)
  gap : jnorm J (f - f₀) x ≺[yy] 1

variable {m n : ℕ}

lemma Drift.jac {f₀ f : Hy (V n → V m)} {x₀ x : Hy (V n)} (h : Drift f₀ x₀ f x) :
    NearStd YY (jacmat f₀ x₀) (jacmat f x) :=
  h.derivative.map_const (matCL _ _).symm.continuous

lemma Drift.det {f₀ f : Hy (V n → V n)} {x₀ x : Hy (V n)} (h : Drift f₀ x₀ f x)
    (hne : Ev ((jacmat f₀ x₀).det ≠ 0)) :
    (jacmat f x).det ≐[yy] 1 := (h.jac.map_const continuous_id.matrix_det).order_one hne

lemma Drift.grad {f₀ f : Hy (V n → ℝ)} {x₀ x : Hy (V n)} (h : Drift f₀ x₀ f x) :
    NearStd YY (grad f₀ x₀) (grad f x) :=
  h.derivative.map_const (f := fun L i => L (Pi.single i 1)) (by fun_prop)

lemma high : Ev (8 * turf.J + 1 ≤ turf.S * 9 / 10) :=
  ((std_giant (show 0 < 1800 from by decide)).map (fun n => 10 * n + 5) |>.lt_giant
    (show _ < 2000 from by decide)).mono fun h => by
      change 8 * giant 1800 + 1 ≤ (giant 2000 + 1) * 9 / 10
      omega

lemma bank_gate [Built] {g : Hy Gate} (hg : Ev (g ∈ circuit.writes)) :
    Ev (g ∈ circuit.gates) := hg.mono fun h => (circuit.mem_writes.mp h).1

lemma logic_gate [Built] {g : Hy Gate} (hg : Ev (g ∈ circuit.emitters)) :
    Ev (g ∈ circuit.gates) := hg.mono fun h => (circuit.mem_emitters.mp h).1

/-! We pass the argument `x` explicitly in conclusions, as both
the cluster center and the exact mark turn up. -/

namespace Lodged
variable [Bench] [Display] [Scope] [Venue]
variable [Cal.SiteCore] [Cal.SiteData] [Stock] [Channel]
variable [Cal.CoreSeed] [Cal.Device] [Cal.Program] [Built] [Cal.BootPlan]

variable [Resort] {s : Hy Station} {q : Hy Req} (h : Lodged s q)
include h

lemma drift {x₀ x : Hy E} (f : Hy (Station → E → F))
    (hf : Std YY f) (hx : NearStd YY x₀ x)
    (ht : Ev (TendsCAt depth current (fun z => f z.1) (f generic) x₀)) :
    Drift (f generic) x₀ (f s) x := by
  have p := h.here.prod hx.halo
  refine ⟨h.here.nearJet deep_std (hf.map (· ∘ Prod.fst)) (hf.app Resort.station) hx ht, ?_, ?_⟩
  · exact p.lim (f := fun z => fderiv ℝ (f z.1.1) z.2)
      (by ustd [hf]) (by ustd [hf, hx.std, Resort.station])
      (filter_all _ => (¡ht).tendsto_fderiv (by exact_mod_cast ¡deep₁))

  · have near := p.lim (f := fun z => jnorm J (f z.1.1 - f generic) z.2)
      (by ustd [hf, Resort.station, J_std]) (.const 0)
      (filter_all _ => (¡ht).tendsto_jnorm_sub (by exact_mod_cast ¡deepJ))
    simpa only [sub_zero] using (nearAt_real_iff near.std).mp near.near

lemma through {G : Type} [TopologicalSpace G] (f : Hy (Station → G)) (hf : Std YY f)
    (ht : Ev (Tendsto (fun z => f z.1) current (𝓝 (f generic)))) :
    NearStd YY (f generic) (f s) :=
  h.here.lim (hf.map (· ∘ Prod.fst)) (hf.app Resort.station) ht

lemma jet {x : Hy E} {k : Hy ℕ} [ProperSpace E]
    (f : Hy (Station → E → F)) (hf : Std YY f) (hx : ‖x‖ ≲[yy] 1) (hk : Std YY k)
    (ht : Ev (∀ x₀, TendsCAt k current (fun z => f z.1) (f generic) x₀)) :
    JetAt yy k 1 (f s) x := by
  obtain ⟨x₀, hx⟩ := NearStd.of_bounded hx
  exact (h.here.nearJet hk (hf.map (· ∘ Prod.fst)) (hf.app Resort.station) hx
    (ht.mono fun h => h _)).jet

variable [MarkAPI]
open Resort

section
variable {w : Hy Socket} (hw : Ev (w ∈ circuit.sockets))
include hw
local notation "coord" => Sample.event (sample generic) (Socket.cord w)

lemma center :
    NearStd YY coord ((sample s).event w.cord) :=
  h.through (fun v => (sample v).event w.cord) (by ustd [std_socket hw])
    (filter_all _ => Tour.center ¡tour ((¡(Resort.center.plaid)).socket ¡hw))

lemma phase {x : Hy (V 4)} (hx : NearStd YY coord x) :
    Drift ((sample generic).U w) coord ((sample s).U w) x :=
  h.drift (fun v => (sample v).U w) (by ustd [std_socket hw]) hx
    (filter_all _ => Tour.U ¡tour ((¡(Resort.center.plaid)).socket ¡hw))

lemma chart :
    Drift (flower basis generic w).chart coord (flower basis s w).chart
      ((sample s).event w.cord) :=
  h.drift (fun v => (flower basis v w).chart)
    (by ustd [Resort.std_basis, std_socket hw]) (h.center hw)
    (filter_all _ => Tour.chart ¡tour ((¡(Resort.center.plaid)).socket ¡hw) _)

lemma side {x₀ x : Hy (V 3)} (hx : NearStd YY x₀ x) :
    Drift (flower basis generic w).side x₀ (flower basis s w).side x :=
  h.drift (fun v => (flower basis v w).side)
    (by ustd [Resort.std_basis, std_socket hw]) hx
    (filter_all _ => Tour.side ¡tour ((¡(Resort.center.plaid)).socket ¡hw) _ _)

lemma side_all {x : Hy (V 3)} (hx : ‖x‖ ≲[yy] 1) {k : Hy ℕ} (hk : Std YY k) :
    JetAt yy k 1 (flower basis s w).side x :=
  h.jet (fun v => (flower basis v w).side) (by ustd [Resort.std_basis, std_socket hw]) hx hk
    (filter_all _ => fun _ => Tour.side ¡tour ((¡(Resort.center.plaid)).socket ¡hw) _ _)

lemma optical {x : Hy (V 4)} (hx : NearStd YY coord x) :
    Ev (Bichar.Optical (site s).i ((sample s).U w) x) :=
  (h.here.prod hx.halo).ev
    (p := fun z => Bichar.Optical (site z.1.1).i ((sample z.1.1).U w) z.2)
    (by ustd [std_socket hw])
    (filter_all _ => Tour.optical ¡tour ((¡(Resort.center.plaid)).socket ¡hw))

end

variable {g : Hy Gate}
local notation "mark₀" => Sample.gate (sample generic) g

section
variable (hg : Ev (g ∈ circuit.gates))
include hg

lemma gate : NearStd YY ((sample generic).gate g) ((sample s).gate g) :=
  h.through (fun v => (sample v).gate g) (by ustd [std_gate hg])
    (filter_all _ => Tour.gate ¡tour ((¡(Resort.center.plaid)).gate ¡hg))

lemma frame : NearStd YY ((sample generic).frame g) ((sample s).frame g) :=
  h.through (fun v => (sample v).frame g) (by ustd [std_gate hg])
    (filter_all _ => Tour.frame ¡tour ((¡(Resort.center.plaid)).gate ¡hg))

lemma scale : NearStd YY ((sample generic).scale g) ((sample s).scale g) :=
  h.through (fun v => (sample v).scale g) (by ustd [std_gate hg])
    (filter_all _ => Tour.scale ¡tour ((¡(Resort.center.plaid)).gate ¡hg))

lemma ins : Drift (inputs (sample generic) g) mark₀ (inputs (sample s) g)
    ((sample s).gate g) :=
  h.drift (fun v => inputs (sample v) g) (by ustd [std_gate hg]) (h.gate hg)
    (filter_all _ => Tour.inputs ¡tour ((¡(Resort.center.plaid)).gate ¡hg))

end

variable [Frame.ReadingAPI] [Frame.ZoomAPI] (hg : Ev (g ∈ circuit.writes))
include hg

lemma redA : NearStd YY (ink turf generic g).a (ink turf s g).a :=
  h.through (fun v => (ink turf v g).a) (by ustd [std_turf, std_gate (bank_gate hg)])
    (filter_all _ => Tour.redA ¡tour ¡high ((¡(Resort.center.plaid)).write ¡hg))

variable {x : Hy (V 4)} (hx : NearStd YY (Sample.gate (sample generic) g) x)
include hx

lemma redT : Drift (ink turf generic g).T mark₀ (ink turf s g).T x :=
  h.drift (fun v => (ink turf v g).T) (by ustd [std_turf, std_gate (bank_gate hg)]) hx
    (filter_all _ => Tour.redT ¡tour ¡high ((¡(Resort.center.plaid)).write ¡hg))

lemma redV : Drift (ink turf generic g).V mark₀ (ink turf s g).V x :=
  h.drift (fun v => (ink turf v g).V) (by ustd [std_turf, std_gate (bank_gate hg)]) hx
    (filter_all _ => Tour.redV ¡tour ¡high ((¡(Resort.center.plaid)).write ¡hg))

lemma redB : Drift (ink turf generic g).B mark₀ (ink turf s g).B x :=
  h.drift (fun v => (ink turf v g).B) (by ustd [std_turf, std_gate (bank_gate hg)]) hx
    (filter_all _ => Tour.redB ¡tour ¡high ((¡(Resort.center.plaid)).write ¡hg))

lemma redY : Drift (ink turf generic g).Y mark₀ (ink turf s g).Y x :=
  h.drift (fun v => (ink turf v g).Y) (by ustd [std_turf, std_gate (bank_gate hg)]) hx
    (filter_all _ => Tour.redY ¡tour ¡high ((¡(Resort.center.plaid)).write ¡hg))

lemma sheen : Ev (Sheen ((site s).i x) (ink turf s g).V (ink turf s g).Y x) :=
  (h.here.prod hx.halo).ev
    (p := fun z =>
      Sheen ((site z.1.1).i z.2) (ink turf z.1.1 g).V (ink turf z.1.1 g).Y z.2)
    (by ustd [std_turf, std_gate (bank_gate hg)])
    (filter_all _ => Tour.sheen ¡tour ¡high ((¡(Resort.center.plaid)).write ¡hg))

lemma tvy : Drift (ink turf generic g).chart mark₀ (ink turf s g).chart x := by
  refine h.drift (fun v => (ink turf v g).chart)
    (by ustd [std_turf, std_gate (bank_gate hg)]) hx ?_
  filter_upwards [tour, high, Resort.center.plaid, hg] with _ ht high pc hg
  have hm := pc.write hg
  exact ((Tour.redT ht high hm).prodMk
      (((Tour.redV ht high hm).prodMk (Tour.redY ht high hm)).clm
        (txCLE 2).toContinuousLinearMap)).clm
    (txCLE 3).toContinuousLinearMap

lemma replaced (i : Hy (Fin 4)) :
    Drift (fun y => Function.update (inputs (sample generic) g y) i ((ink turf generic g).V y))
      mark₀ (fun y => Function.update (inputs (sample s) g y) i ((ink turf s g).V y)) x := by
  have si : Std YY i := (Std.const Set.univ).of_mem_finite
    (.of_forall (Set.finite_univ)) (.of_forall (Set.mem_univ _))
  refine h.drift (fun v y => Function.update (inputs (sample v) g y) i ((ink turf v g).V y))
    (by ustd [std_turf, std_gate (bank_gate hg), si]) hx ?_
  filter_upwards [tour, high, Resort.center.plaid, hg, bank_gate hg] with _ ht high pc hg hm
  refine TendsCAt.pi fun k => ?_
  by_cases hk : k = i
  · simp only [hk, Function.update_self]
    exact Tour.redV ht high (pc.write hg)
  · simp only [Function.update_of_ne hk]
    exact (Tour.inputs ht (pc.gate hm)).apply k

end Lodged

end Lodging

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Canvas.makeResort SmoothBranching.CPU.Canvas.makeTrace

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Canvas
