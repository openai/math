module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.FastAndSlowFourierWindows
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.West
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Horizontal
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget.Bureau.Continuity


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.StressInverse
open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Repinning.Fast StressInverse.Fast FastMatrix Matrix Matrix.Norms.Elementwise

namespace ProbeBudget

variable [Scale] [Params] {d : ProbeBudget}

/-!
## Compact tricks
-/

section

lemma Climate.compact [NearlyInternal.ColKernelTheory] (c : d.Climate)
    {v : Vec} (hv : RegularOn v d.D) (hi : MovingDomain.Inside d.D d.K v)
    (hs : ∀ p ∈ d.D, MovingDomain.divY d.Y v p = 0) :
    MovingDomain.Current d.D d.K d.Y v (fun _ => 0) ∧
      MovingDomain.glow d.D d.Y v = MovingDomain.put2 d.D d.Y v := by
  have key (t) := (c.move.place t).compact
    (c.layout.inlage.slice t) (c.layout.inlage.slice t)
    (hv.freeze t) (hi.slice t)
    (by rw [← MovingDomain.freeze_curlY]; exact (hi.curlY c.layout.complement).slice t)
    (fun x hx => hs (t, x) hx)
  refine ⟨Current.of_velocity c.op c.move.reg hv (fun t => (key t).1), ?_⟩
  funext ⟨t, x⟩
  exact congrFun ((MovingDomain.freeze_glow _).trans (key t).2) x

variable [Return.Baseline] [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory]
  [VJet.ColFunctions] [HarmFrame]

namespace World

/-- A compact velocity correction needs no pushback through the bills,
if it obeys the homogeneous constraints. -/
private lemma enclosed (h : d.World) (o : d.Office) {v : Vec} {A : ℝ} (ha : 0 ≤ A)
    (hv : d.Speed v A) (hi : MovingDomain.Inside d.D d.K v)
    (hs : ∀ p ∈ d.D, MovingDomain.divY d.Y v p = 0)
    (hz : EqOn (MovingDomain.freeze v d.launch) 0 d.era) :
    d.Money (localPose v) A ∧
      d.ρ (localPose v) = d.raw (MovingDomain.recoil d.Y v) := by
  have hn : d.Money 0 A := o.pose.mono o.pose.zero ha
  obtain ⟨hc, hg⟩ := h.toClimate.compact (hv.loan.reg h.sheet) hi hs
  constructor
  · refine ⟨⟨?_, hn.valid.start.congr (fun _ _ => rfl) hz (fun _ _ => rfl), hn.valid.pin⟩,
      hv, hn.height, hn.alpha, hn.fee⟩
    change MovingDomain.Current _ _ _ v (d.incident 0)
    unfold incident
    rw [Repinning.Pack.incident_zero]
    exact hc
  have he : Repinning.Same (d.selfField (localPose v)) 0 := by
    intro t _ x hx
    have no : x ∉ MovingDomain.freeze d.Y t '' MovingDomain.fibre d.D t := by
      rintro ⟨y, hy, rfl⟩
      exact (h.look.safe (t, y) hy).not_watch hx
    change d.fade t • MovingDomain.glow _ _ (v - (0 : 𝓡) • d.circleV) (t, x) = 0
    have hx0 : MovingDomain.put2 d.D d.Y v (t, x) = 0 := MovingDomain.put_off no
    rw [zero_smul, sub_zero, hg, hx0, smul_zero]
  change d.read _ _ (0, Repinning.request 0 - Repinning.emit (d.selfField (localPose v))) = _
  rw [Repinning.emit_congr he, Repinning.emit_zero, Repinning.request_zero, sub_zero]
  rfl

/-- Compact skew velocity trick (use stress divergence for velocity);
the kickback case enjoys late support by hypothesis. -/
lemma bonus_core [EpochAPI] (h : d.World) (o : d.Office) : d.Bonus := by
  have c := h.toClimate
  have skew : d.SkewPose := by
    intro K A ha hk hl hi hs hz
    have hr := hk.reg c.sheet
    have hx : d.Ship K := ⟨hk.filed, hl, hi⟩
    have hu := hx.sdivY c
    have hv : d.Speed (MovingDomain.sdivY d.Y K) A :=
      ⟨(c.sdiv hk).mono (by ratify d.tier [ha]), hu.lit⟩
    have hvz : EqOn (MovingDomain.freeze (MovingDomain.sdivY d.Y K) d.launch) 0 d.era := fun _ hp =>
      (MovingDomain.sdivAt_congr .rfl (hz.eventuallyEq_of_mem
        ((c.move.place d.launch).nhds hp))).trans (MovingDomain.sdivAt_const 0)
    obtain ⟨hm, he⟩ := h.enclosed o ha hv hu.inside
      (fun _ hp => c.move.div_sdivY hp hr hs) hvz
    have hg := c.move.reg_recoilStress hr
    refine ⟨hm, hg, ?_⟩
    have hf := c.move.reg_sdivY hg
    rw [he, stress, o.raw_neg hf, neg_neg]
    exact o.raw_congr fun p hp => c.move.recoil_sdivY hp hr (hs p hp)
  refine ⟨skew, ?_⟩
  intro K hk hi hs
  let A := d.yard.indicator K
  have he (p) (hp : p ∈ d.D) (ha : p.1 ∉ d.active) : A p = 0 :=
    hi.eq_zero hp fun h => ha (late_active h.2.1)
  have ss (p) (_ : p ∈ d.D) : (A p)ᵀ = -A p := by
    unfold A
    by_cases hp : p ∈ d.yard
    · rw [indicator_of_mem hp, hs p hp]
    · rw [indicator_of_notMem hp, Matrix.transpose_zero, neg_zero]
  obtain ⟨hy, hr, hy'⟩ := skew zero_le_one
    (by rw [mul_one]; exact hk) (c.starry_late he)
    (hi.weaken inter_subset_left) ss (fun _ hx => he _ hx c.launch_early)
  refine ⟨_, _, hy, hr, hy', MovingDomain.inside_iff.mpr ?_, ?_⟩
  · intro p hp hz
    have d0 : MovingDomain.dot A p = 0 := (hi.cd c.diff_roof _).eq_zero hp hz
    have a0 : A p = 0 := hi.eq_zero hp hz
    rw [MovingDomain.recoilStress, d0, a0, mul_zero, zero_mul, add_zero, sub_zero]
  · intro p hp
    have eq : EqOn A K d.yard := fun _ h => indicator_of_mem h _
    rw [MovingDomain.recoilStress, MovingDomain.recoilStress, MovingDomain.dot_congr
      (eq.eventuallyEq_of_mem (c.open_yard.isOpen.mem_nhds hp)), eq hp]

end World

end

/-!
## Wave packet allocation

The port solver's strip signal `u` repairs a pin in the inward
channel. At child time it has critical width. Allocate fast command
waves approximating the derivative of this child signal; they will
supply that part of the invoice for delivery that has no derivative
to spare. The residual has weaker but usable derivative estimates.
-/

section

open Ports PressureFeedback Slot Orr Function

variable [FarApart]

/-- Time allowance for fast waves. Contains φ(strip) with room. -/
abbrev flash (d : ProbeBudget) := Icc low d.high

omit [FarApart] in
lemma flash_window : d.flash ⊆ Slot.phi '' d.dial.window :=
  fun _ ht => ⟨_, ⟨.inl ((Slot.phi_le.mp ht.1).trans' (by norm_num)),
    .inl ((Slot.psi_le.mpr ht.2).trans (sub_le_self _ (half_pos spacer_pos).le))⟩, Slot.phi_psi _⟩

private def pad := spacer / 2 / Nscl ^ 2

private lemma strip_pad : Slot.phi '' d.dial.strip ⊆ Icc (low + pad) (d.high - pad) := by
  rintro _ ⟨t, ⟨lo, hi⟩, rfl⟩
  have room : spacer / 2 < 1 / 10000 :=
    col_lt (by norm_num) (by trop [])
  have nn := sq_nonneg Nscl
  rw [mem_Icc, le_sub_comm, ← le_sub_iff_add_le', low, high, Slot.phi_sub_phi, Slot.phi_sub_phi]
  refine ⟨div_le_div_of_nonneg_right ?_ nn, div_le_div_of_nonneg_right ?_ nn⟩
  · exact room.le.trans ((sub_le_sub_right lo _).trans' (by norm_num))
  · rwa [le_sub_comm, sub_sub, add_halves]

variable (k : d.Timing)

include k in
lemma flash_hours : d.flash ⊆ hours :=
  flash_window.trans (image_subset_iff.mpr (fun _ ht => phi_hours (k.dial.window_hours ht)))

omit [FarApart] in
lemma flash_one {t} (ht : t ∈ d.flash) : 1 ≤ t :=
  Slot.phi_zero.symm.trans_le ((Slot.phi_mono (by norm_num)).trans ht.1)

include k in
/-- Use split_wave between padded times (fit both waves and derivative support). -/
lemma split {f : 𝓡 → 𝓡} {A} (h : MovingDomain.LineExtensionBound (band d.dial.beacon⁻¹) f A)
    (hs : support f ⊆ closure (Slot.phi '' d.dial.strip)) :
    ∃ g, Crest d.dial.beacon⁻¹ d.tier.tall low d.high g A ∧
      Post d.dial.clock 1 d.tier.flick (f - g) A := by
  have pos : 0 < pad :=
    div_pos (half_pos spacer_pos) (sq_pos_of_pos Slot.Nscl_pos)
  have cmp : low ≤ d.high := by
    apply Slot.phi_mono
    refine (k.pier.trans ?_).trans' ((k.lateStart _ k.start).trans' (by norm_num))
    apply sub_le_sub_left
    rw [two_mul]
    exact (half_le_self spacer_pos.le).trans (le_add_of_nonneg_right spacer_pos.le)
  have lp := norm_hours (flash_hours k (left_mem_Icc.mpr cmp))
  have hp := norm_hours (flash_hours k (right_mem_Icc.mpr cmp))
  have rp : ‖pad‖ ≤ 1 := by unfold pad; trop []
  have inp := hs.trans (closure_minimal strip_pad isClosed_Icc)
  obtain ⟨g, c, l⟩ := split_wave (h := d.tier.tall) (by trop [lp, hp, rp]) pos rp
    (inv_pos.mpr k.dial.pos) (cpowN_pos _) (by ratify d.tier [k.gap])
    (by unfold pad; ratify d.tier []) h (support_subset_iff'.mp inp)

  rw [add_sub_cancel_right, sub_add_cancel] at c
  have sup : support (f - g) ⊆ d.flash :=
    (support_sub ..).trans (union_subset
      (inp.trans (Icc_subset_Icc (le_add_of_nonneg_right pos.le) (sub_le_self _ pos.le)))
      (support_subset_iff'.mpr c.support))
  refine ⟨g, c, Post.of_deriv k.dial.clock
    (k.dial.of_band ((h.sub c.fee).mono (max_le le_rfl le_rfl)) (sup.trans flash_window))
    (k.dial.of_band ?_ (support_deriv_subset.trans
      ((closure_minimal sup isClosed_Icc).trans flash_window)))⟩
  rw [MovingDomain.dirDerivWithin_deriv] at l
  exact l.mono (by ratify d.tier [h.nonneg])

/-- Jet signal assembled from note coordinates. -/
def chime (w : Waves) (t : 𝓡) := ∑ i, w i t • note i

/-- A set of fast waves, under the final budget. -/
structure Roll (d : ProbeBudget) (w : Waves) : Prop where
  crest : ∀ i, Crest d.dial.beacon⁻¹ d.tier.tall low d.high (w i) (d.tier.rate 90)


include k in
/-- Split the needed derivative signal into fast waves and payable residual. -/
lemma allocate {u : Line} (h : MovingDomain.PathExtensionBound d.dial.clock u (d.tier.rate 85))
    (hs : EqOn u 0 (hours \ d.dial.strip)) :
    ∃ w, d.Roll w ∧
      Post d.dial.clock 1 d.tier.flick (deriv (child u) - chime w) (d.tier.rate 90) := by
  have su := hs.mono (sdiff_subset_sdiff_right (Dial.strip_window d.dial))
  have banded : MovingDomain.LineExtensionBound (band d.dial.beacon⁻¹)
    (deriv (child u)) (d.tier.rate 90) := by
    rw [k.dial.child_deriv h.val su]
    exact ((LineExtensionBound.const _ _).smul
      (k.dial.child_band h.dot (k.dial.deriv_support su))).mono
      (by ratify d.tier [])
  let l : Note → Ports.Jet →L[𝓡] 𝓡 := ColCoords.coord
  choose w c p using fun i => split k
    ((banded.clm (l i)).mono (mul_le_of_le_one_left banded.nonneg (ColCoords.norm_coord _)))
    ((support_comp_subset (map_zero (l i)) _).trans
      (support_deriv_subset.trans (closure_mono (k.dial.child_support d.dial.strip_window hs))))
  refine ⟨w, ⟨c⟩, (Post.sum banded.nonneg (s := Finset.univ) fun i _ =>
    ((p i).smul (Post.const (note i))).mono (mul_le_of_le_one_right banded.nonneg
      (norm_fixed_le _))).congr k.dial.clock.openRep.isOpen fun t _ => ?_⟩
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  exact congrArg (· - _) (ColCoords.sum_coord _).symm

namespace Roll
variable {w : Waves}

omit [FarApart] in
lemma supports (h : d.Roll w) (i) : support (w i) ⊆ d.flash :=
  support_subset_iff'.mpr (h.crest i).support

include k in
lemma loan (h : d.Roll w) (i) : MovingDomain.LineExtensionBound d.dial.clock (w i) (d.tier.rate 90) :=
  k.dial.of_band (h.crest i).fee ((h.supports i).trans flash_window)

lemma fast (h : d.Roll w) : d.Fast w := by
  have cmp : d.tier.rate 90 ≤ d.tier.diagnose := by ratify d.tier []
  intro i
  have c := h.crest i
  refine ⟨c.fee.mono cmp, c.support, fun x y => (c.pulse x y).trans
    (mul_le_mul_of_nonneg_right cmp (norm_nonneg _)), fun u a b => ?_⟩
  obtain ⟨F, r, s, t⟩ := c.continuation u a b
  exact ⟨F, r, s, fun _ hz =>
    let ⟨n, m, z⟩ := t _ hz
    ⟨n.trans (div_le_div_of_nonneg_right cmp (sq_nonneg _)), fun g => (m g).trans cmp, z⟩⟩

end Roll

end

/-!
## Mask broadcast

A roll of notes from wave allocation becomes a streaming force by
playing each mask. Its cavity ping is the perfectly timed chime;
the only error is the one from allocation, already estimated at
the weaker rate.
-/

section

open Repinning Ports

variable {f g : Vec}

namespace Climate

variable (c : d.Climate)
include c

lemma ping_agree {t} (h : ∀ x ∈ MovingDomain.fibre d.D t, f (t, x) = g (t, x)) :
    d.ping f t = d.ping g t :=
  congrArg (Repinning.ping t) ((c.move.place t).put_congr (fun _ _ => rfl) h)

variable [NearlyInternal.ColKernelTheory]

private lemma recv_ni (hf : Source d.D d.K f) (t) :
    NearlyInternalOn (Repinning.beam .leray d.D d.Y f t ∘ receiveAt t) VJet.cball := by
  rw [c.beam]
  exact (NearlyInternal.cLeray_op.reg (hf.regular_put c.move c.layout.inlage t)
    (hf.supp_put c.move c.layout.inlage t)).ni.comp
      (NearlyInternalOn.add (.const _) (NearlyInternalOn.smul (.const _) .id)) (mapsTo_univ _ _)

variable [HarmFrame]

lemma ping_add (hf : Source d.D d.K f) (hg : Source d.D d.K g) :
    d.ping (f + g) = d.ping f + d.ping g := by
  rw [← c.knock, ← c.knock, ← c.knock]
  funext t
  rw [Repinning.knock, hf.leray_add hg c.move c.layout.inlage]
  exact receive_add (c.recv_ni hf t) (c.recv_ni hg t)

lemma ping_time (hf : Source d.D d.K f) (r : 𝓡 → 𝓡) (t) :
    d.ping (fun p => r p.1 • f p) t = r t • d.ping f t := by
  change d.ping (r t • f) t = _
  rw [← c.knock, ← c.knock, Repinning.knock, c.beam_smul hf]
  exact receive_smul (c.recv_ni hf t) _

lemma ping_sum {ι : Type} {f : ι → Vec} (hf : ∀ i, Source d.D d.K (f i)) (t) (s : Finset ι) :
    Source d.D d.K (fun p => ∑ i ∈ s, f i p) ∧
    d.ping (fun p => ∑ i ∈ s, f i p) t = ∑ i ∈ s, d.ping (f i) t := by
  rw [← Finset.sum_fn]
  apply Finset.sum_hom_rel (r := fun p y => Source d.D d.K p ∧ d.ping p t = y)
  · exact ⟨Source.zero, by simpa using! congrFun (c.ping_add Source.zero Source.zero) t⟩
  · rintro i _ _ ⟨h, rfl⟩
    exact ⟨(hf i).add h, congrFun (c.ping_add (hf i) h) t⟩

end Climate

/-- Termwise mask forcing. -/
def blast (d : ProbeBudget) (m : Masks) (w : Waves) :=
  fun p => ∑ i, w i p.1 • -MovingDomain.sdivY d.Y (m i) p

namespace Masked
variable {m : Masks} {w : Waves} (h : d.Masked m) (k : d.Roll w)
  [HarmonicTransfer.FarApart] (c : d.Climate)

variable [HarmFrame] [NearlyInternal.ColKernelTheory]

include h k c

/-- Play the masks: the associated forcing is raw and plays exactly the right notes. -/
lemma play :
    d.Raw (d.blast m w) (d.tier.mist 25) ∧
    d.ping (d.blast m w) = chime w ∧
    EqOn (-MovingDomain.sdivY d.Y (broadcast m w)) (d.blast m w) d.D := by
  let f (i) (p : ST) := w i p.1 • -MovingDomain.sdivY d.Y (m i) p
  have wave i := ((k.loan c.timing i).restrict
    (show d.L.clock.sheet.Sub _ from ⟨c.timing.hours, fun _ => Subset.rfl⟩)).from_clock c.ok
  have term i : MovingDomain.LineExtensionBound d.L (f i) (d.tier.mist 25) :=
    ((wave i).smul (h i).div.neg).mono (by ratify d.tier [])
  have tag i : Source d.D d.K (-MovingDomain.sdivY d.Y (m i)) :=
    ⟨((h i).div.reg c.sheet).neg, ((h i).inside.sdivY c.layout.complement).neg⟩
  have tagged i : Source d.D d.K (f i) :=
    ⟨(term i).reg c.sheet, (tag i).inside.smul _⟩
  refine ⟨c.raw_late (.sum (by ratify d.tier []) fun i _ => term i) ?_, ?_, ?_⟩
  · intro p hp hn
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    refine ⟨(tagged i).inside hp hi, ?_, trivial⟩
    have ht := k.supports i (smul_ne_zero_iff.mp hi).1
    exact late_upper (flash_one ht) (c.timing.exposed_late ExposureLaw.one)
  · funext t
    refine (c.ping_sum tagged t Finset.univ).2.trans (Finset.sum_congr rfl fun i _ =>
      (c.ping_time (tag i) (w i) t).trans ?_)
    by_cases hz : w i t = 0
    · rw [hz, zero_smul, zero_smul]
    · rw [(h i).ping t (k.supports i hz)]
  · intro p hp
    have n := c.move.nhds hp
    have r i := ((h i).loan.reg c.sheet).regAt n
    unfold broadcast
    rw [Pi.neg_apply, sdiv_sum (fun i _ => (((wave i).reg c.sheet).regAt n).smul (r i)),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_neg]
    exact congrArg Neg.neg (MovingDomain.sdivAt_const_smul
      (Y := MovingDomain.freeze d.Y p.1) (MovingDomain.freeze (m i) p.1) (w i p.1))

end Masked

lemma Broker.top_up [Return.Baseline] [HarmonicTransfer.FarApart]
    {G : Type} [AddCommGroup G] (b : d.Broker G)
    {X A B} (h : d.Stream X f A) (raw : d.Raw g B) (le : A ≤ B) :
    d.Stream X (f + g) B ∧ b.raw (f + g) = b.raw f + b.raw g := by
  have c := b.world.toClimate
  have o := b.office
  refine ⟨?_, b.raw_add (h.reg c) (raw.loan.reg c.sheet)⟩
  have k := c.stream_raw raw
  refine ⟨h.toShip.add k.toShip, ?_, fun e p hp he => ?_⟩
  · obtain ⟨r, hr, q⟩ := h.spill
    refine ⟨r, fun i => { hr i with
      day := fun _ ht => ((hr i).day _ ht).mono
        (mul_le_mul_of_nonneg_left le (c.stretch_pos ht).le) }, ?_⟩
    rw [add_sub_right_comm]
    exact o.raw.add (o.raw.mono q le) raw
  rw [Pi.add_apply, add_sub_right_comm]
  have u := k.weighted e p hp he
  rw [zero_smul, sub_zero] at u
  have dep := (stretch_E e p.1) ▸ c.stretch_pos (c.time hp)
  ratify d.tier [dep, u, h.weighted e p hp he, le]

end

/-!
## The inward pin program
-/

section

open Ports Repinning PressureFeedback Slot

variable [FarApart]

lemma rewind {A} {f : Line} (k : d.Timing) (h : MovingDomain.PathExtensionBound d.dial.clock f A)
    (hs : EqOn f 0 (hours \ d.dial.strip)) :
    Post d.dial.clock 1 1 (child f) (‖Nscl‖ ^ 2 * A) :=
  .of_pathExtensionBound k.dial.clock (k.dial.child_pathExtensionBound h fun _ ht early =>
    hs ⟨ht, fun he => early.not_gt (he.1.trans_lt' (by norm_num [startup]))⟩)

lemma rewind2 {A} {f : Line} (k : d.Timing) (h : MovingDomain.Hist2 d.dial.clock f A)
    (hs : EqOn f 0 (hours \ d.dial.strip)) :
    Courier d.dial.clock 1 1 (child f) (‖Nscl‖ ^ 4 * A) := by
  have s : EqOn (deriv f) 0 (hours \ d.dial.strip) := by
    intro t ht
    have o := (k.dial.clock.openRep.isOpen.sdiff isClosed_Icc).mem_nhds ht
    rw [(hs.eventuallyEq_of_mem o).deriv_eq, deriv_zero]
  have a := rewind k h.toPathExtensionBound hs
  have b := rewind k ⟨h.dot, h.ddot⟩ s
  refine ⟨a.mono (by trop [h.val.nonneg]), ?_⟩
  rw [MovingDomain.dirDerivWithin_deriv, k.dial.child_deriv h.val
    (hs.mono (sdiff_subset_sdiff_right d.dial.strip_window))]
  exact ((Post.const _).smul b).mono (by trop [h.val.nonneg])

omit [FarApart] in
lemma lens_in : d.lens.sheet.Sub d.dial.clock :=
  ⟨fun _ ht => ht.1, fun _ => Subset.rfl⟩

variable [Return.Baseline] [HarmColShift] [Exposures]

namespace Broker
variable [NearlyInternal.ColKernelTheory] [AwakeAPI]
  [HarmFrame] [HarmCol] [HarmMomentTheory] [Moments.MomentAPI]
  [Moments.CompactAPI]
  {e : d.Dock} {G : Type} [AddCommGroup G] (b : d.Broker G) (v : e.Vessel)
include v

/-- A pin fee moved into the inward channel meets east via a child signal. -/
lemma buy_pin {r} (fee : PinFee d.dial r d.tier.repin) :
    b.repin r = 0 := by
  have k := e.world.timing
  have s : EqOn r 0 (hours \ d.dial.strip) := by
    intro t ht
    by_contra hn
    have p := repin_support fee.repin hn
    exact ht.2 (d.dial.pin_strip
      ⟨(p.1.trans' (by norm_num [TwoRegionControl.tEnter])).le, p.2.le.trans e.world.look.back⟩)
  have echo : hours.indicator (fun t => child r (Slot.phi t)) = r :=
    Eq.trans (indicator_congr (fun _ => k.dial.child_phi_of_support d.dial.strip_window s))
      fee.repin.trim
  have a := b.east v (((rewind2 k fee.hist s).restrict lens_in).rate (by ratify d.tier []))
    (by ratify d.tier []) (.inr (fun _ _ h => child_before h))
  rw [echo] at a
  simpa only [a, add_zero] using b.repin_sale fee

end Broker

/-- Contract bridging the drive and allocation sides of RI.
An inward bill `q` and a stream forcing `F` (after paying with waves)
are bridged by a jet history `h` and a desired self-cavity reading
`y`. It will suffice for reading error to be an extra-regular history:
the east channel pays those on sight. -/
structure Header (d : ProbeBudget) (q : Line) (F : Vec) (h y : Line) : Prop where
  reg : MovingDomain.PathExtensionBound d.dial.clock h (d.tier.rate 85)
  trim : hours.indicator h = h
  pin : EqOn h 0 d.dial.pin
  bill : h - hours.indicator (inward h) = q + hours.indicator (fun t => y (Slot.phi t))
  val : Post d.lens 1 1 y (d.tier.rate 90)
  slow : Post d.lens 1 d.tier.flick (dirDerivWithin univ 1 y - d.ping F) (d.tier.rate 90)

/-- Forge a header. Base reading: primitive of ping of the given stream.
Dose the stream with waves from the steering correction. -/
lemma Broker.prepare [NearlyInternal.ColKernelTheory] [HarmFrame]
    {G : Type} [AddCommGroup G] (b : d.Broker G)
    {X f masks q} (h : d.Stream X f (d.tier.rate 60)) (m : d.Masked masks)
    (fq : MovingDomain.PathExtensionBound d.dial.clock q (d.tier.rate 75))
      (cut : hours.indicator q = q) :
    ∃ a F j y, d.Fast a ∧ d.Stream X F (d.tier.mist 25) ∧ d.Header q F j y ∧
      b.raw F = b.raw f + b.get (d.stress (broadcast masks a)) := by
  have w := b.world
  have g := (h.debit.ping w).mono (B := d.tier.rate 75) (by ratify d.tier [])
  obtain ⟨px, dx⟩ := Linker.post_primitive w.lens_ok ExposureLaw.ord (fun _ ht => norm_hours ht.1)
    ExposureLaw.one g
  -- Choose pinned history j and steering correction u without driving.
  have k := w.timing.dial
  have budget := fq.add_same
    (k.phi_pathExtensionBound_of w.lens_ok (fun _ ht => ExposureLaw.phi ⟨_, ht, rfl⟩) px.hist) k.clock
  obtain ⟨j, u, hj, cost, trim, pin, s, eqn⟩ := regular_solve k budget
  have hu := cost.mono (B := d.tier.rate 85) (by ratify d.tier [])
  have pu := (rewind w.timing hu s).restrict lens_in
  obtain ⟨a, r, l⟩ := allocate w.timing hu s
  obtain ⟨raw, msg, e⟩ := m.play r w.toClimate
  have tag : Source d.D d.K f := ⟨h.reg w.toClimate, h.inside⟩
  have tag' : Source d.D d.K (d.blast masks a) := ⟨raw.loan.reg w.sheet, raw.inside⟩
  obtain ⟨F, paid⟩ := b.top_up h raw (by ratify d.tier [])

  refine ⟨a, _, _, _, r.fast, F, ⟨hj.mono (by ratify d.tier []), trim, pin,
    feedback_bill trim cut ?_, (px.add pu).mono (by ratify d.tier []), ?_⟩, ?_⟩
  · intro t ht
    rw [eqn t ht, k.child_phi_of_support d.dial.strip_window s ht, ← add_assoc]
  · rw [w.ping_add tag tag', msg]
    refine (l.restrict lens_in).congr w.lens_ok.sheet.open_dom fun t ht => ?_
    rw [Pi.sub_apply, Pi.sub_apply, Pi.add_apply,
      ((px.cdAt ht).add (pu.cdAt ht)).eqn, dx ht,
        add_sub_add_left_eq_sub, MovingDomain.dirDerivWithin_deriv]
  · rw [stress, b.office.raw_congr e]
    exact paid

end

/-!
## Settling the main drive
-/

section

variable {m F v : Vec} {χ : 𝓡 → 𝓡}

lemma Rider.accounts (r : d.Rider χ m (d.hitch χ v F)) :
    EqOn (d.gives m)
      (F - (-d.turn v) - (d.ash χ .feedback m + d.turn (crop χ v))) d.D := by
  intro p hp
  rw [gives, Pi.sub_apply, r.eqn p hp]
  change F p + χ p.1 • _ + χ p.1 • _ - d.B p *ᵥ d.light m p =
    F p - -(d.B p *ᵥ v p) -
      ((1 - χ p.1) • (d.B p *ᵥ d.light m p) + d.B p *ᵥ ((1 - χ p.1) • v p))
  rw [Matrix.mulVec_smul, sub_smul, sub_smul, one_smul, one_smul]
  abel

open Ports Repinning
variable [Return.Baseline] [HarmonicTransfer.FarApart]
  [Exposures] [NearlyInternal.ColKernelTheory] [HarmFrame]
  {q j y : Line}

/-- Driven response matches header up to extra-regular discrepancy.
On exposure, cutoffs simplify the drive. Reading off the equation:
`ping F = ping (dot m) + ping ash`.
Hence `∂(y - ping m) = ((∂y - ping F) + ping ash) - commutator`. -/
lemma Header.discrepancy (h : d.Header q F j y) (w : d.World)
    (n : d.Negative True univ (d.tier.mist 35) m)
    (r : d.Rider χ m (d.hitch χ v F)) (k : d.Tone χ) :
    Courier d.lens 1 d.tier.flick (y - d.ping m) (d.tier.mist 60) := by
  have c := w.toClimate
  have ash := k.ash_negative c (a := .advect)
    ⟨isClosed_univ, fun _ _ _ _ => trivial⟩ n
  have gap : EqOn (d.ping F)
      (d.ping (MovingDomain.dot m) + d.ping (d.ash χ .advect m)) exposure := by
    have src := (n.reserve c).1
    have tag : Source d.D d.K (MovingDomain.dot m) :=
      ⟨src.reg.timeDot c.move.isOpen, src.inside.cd c.layout.complement _⟩
    rw [← c.ping_add tag (ash.reserve c).1]
    intro t ht
    have off : χ t = 0 := k.zero _ (c.timing.exposed ht).1 (c.timing.exposed_done ht)
    refine c.ping_agree fun x hx => ?_
    have eqn := r.eqn (t, x) hx
    simp only [hitch, tint, off, zero_smul, add_zero] at eqn
    rw [← eqn, Pi.add_apply, ProbeBudget.ash, crop, dusk, off, sub_zero, one_smul]; rfl
  have pm := Post.of_pathExtensionBound c.lens_ok (n.ping_pathExtensionBound w)
  have pa := Post.of_pathExtensionBound c.lens_ok (ash.ping_pathExtensionBound w)
  have pe := Post.of_pathExtensionBound c.lens_ok (n.ping_comm w)
  have rate : 1 ≤ d.tier.flick := by ratify d.tier []
  refine ⟨(h.val.sub pm).mono (by ratify d.tier []),
    ((((h.slow.add (pa.rate rate)).sub (pe.rate rate)).mono (by ratify d.tier [])).congr
      c.lens_ok.sheet.open_dom fun t ht => ?_)⟩
  dsimp only
  rw [Pi.sub_def, ((h.val.cdAt ht).sub (pm.cdAt ht)).eqn, Pi.sub_apply, gap ht, Pi.add_apply,
    Pi.sub_apply, ← MovingDomain.dirDerivWithin_deriv, ← sub_sub,
      sub_add_cancel, sub_sub_sub_cancel_right]

namespace Broker
variable [AwakeAPI]
  [Moments.CompactAPI]
  [HarmCol] [HarmMomentTheory] [HarmColShift]
  {e : d.Dock} {G : Type} [AddCommGroup G] (b : d.Broker G) (s : e.Vessel)
include s

/-- Now read the equation on all times, not only exposure.
The tail terms in `Rider.accounts` are drafts. -/
lemma tail (reg : RegularOn F d.D) (vel : Post d.L (1, 0) 1 v (d.tier.mist 25))
    (n : d.Negative True univ (d.tier.mist 35) m)
    (r : d.Rider χ m (d.hitch χ v F)) (k : d.Tone χ) :
    b.raw (d.gives m) = b.raw F - b.raw (-d.turn v) := by
  have c := e.climate
  have a := Dock.draft_negative (k.ash_negative c e.behind n)
  have t := e.turn (v := crop χ v) ((k.dusk_post c).smul vel)
    (fun _ hp he => by_contra fun h => he (k.dusk_late c hp (smul_ne_zero_iff.mp h).1))
  have turn : RegularOn (-d.turn v) d.D := ((c.skew_post.mulVec vel).loan.reg c.sheet).neg
  rw [b.raw_congr r.accounts, b.raw_sub,
    b.raw_sub reg turn, b.raw_add a.reg t.reg,
    b.draft_sale s a (by ratify d.tier []) (.inl (by ratify d.tier [])),
    b.draft_sale s t (by ratify d.tier []) (.inl (by ratify d.tier [])),
    add_zero, sub_zero]
  · exact reg.sub turn
  · exact a.reg.add t.reg

variable [Driver] [Moments.MomentAPI] [Repinning.Base] [Repinning.Profile]

/-- Match the moored impulse to the stream. Outward, discrepancy and drafts all
paid; inward amount q plus the reading is exactly the header bill,
as needed to close by incident sale. -/
lemma settle {X} (alpha : d.Alpha X 1) (f : d.Stream X F (d.tier.mist 25))
    (h : d.Header q F j y) :
    b.raw F + b.circle X + b.inward q = 0 := by
  have w := e.world
  have vel := (w.breeze h.reg h.pin).mono (B := d.tier.mist 25) (by ratify d.tier [])
  obtain ⟨_, k⟩ := w.tone
  obtain ⟨m, n, r, g⟩ := w.moor k (b.office.height.mono b.office.height.zero zero_le_one)
    ⟨vel.loan, w.breeze_before h.pin⟩ alpha f

  have e₁ : b.inward (hours.indicator (fun t => y (Slot.phi t))) =
    b.inward (d.charge m).1 := by
    have sold := b.east s (h.discrepancy w n r k) (by ratify d.tier []) (.inl (by ratify d.tier []))
    rw [w.charge_in, ← sub_eq_zero, ← map_sub, ← indicator_sub']
    exact sold
  have e₂ := b.impulse alpha g n (by ratify d.tier []) (.inl (by ratify d.tier []))
  rw [b.tail s (f.reg e.climate) vel n r k, b.export_sale s n (by ratify d.tier []), add_zero,
    sub_add_eq_add_sub, sub_eq_iff_eq_add] at e₂
  rw [e₂, add_assoc, add_comm, add_assoc, ← e₁, ← map_add, ← h.bill]
  exact b.breeze_sale (h.reg.mono (by ratify d.tier [])) h.trim h.pin

end Broker

end

/-!
## Finishing the right inverse
-/

open Repinning Ports
namespace Broker

variable [Return.Baseline] [HarmonicTransfer.FarApart]
  [EpochAPI] [Moments.CompactAPI]
  [NearlyInternal.ColKernelTheory]
  {G : Type} [AddCommGroup G] (b : d.Broker G)

/-- From defect to stream, plus circle and port accounts. -/
lemma conversion {i : Defect} (h : d.Cost i 1) :
    ∃ f, d.Stream i.X f (d.tier.rate 60) ∧
      b.get (d.σ i) = b.raw f + b.circle i.X + (b.repin i.b.r + b.bill i.b.2) := by
  obtain ⟨_, _, f, y, s⟩ := b.world.feed b.office b.bonus h.rough
  obtain ⟨_, _, _, k, z, n, t⟩ := Linker.reduction b.world b.office b.bonus h.body
  have u := congrArg b.get t
  rw [map_add, map_add, b.pose z, b.order n, add_zero, add_zero] at u
  have cir : RegularOn (i.X • d.circleS) d.D := (RegularOn.const _).smul b.office.circle
  obtain ⟨a, ea⟩ := b.top_up f k le_rfl
  obtain ⟨stream, total⟩ := b.top_up (B := d.tier.rate 60) a
    (b.office.raw.mono h.raw (by ratify d.tier [])) (by ratify d.tier [])
  refine ⟨_, stream, ?_⟩
  rw [total, ea, circle, σ, combined, b.office.stress_add (b.office.spec h).S cir, s]
  simp only [map_add, b.read, b.pose y, add_zero, u, Broker.raw]
  ac_rfl

wvariable Exposures HarmFrame AwakeAPI
  HarmCol HarmMomentTheory HarmColShift Driver Moments.MomentAPI Repinning.Profile

/-- Sell a defect and some fast waves. Combined with the additive universal test,
this is enough to solve the desk problem. -/
lemma transaction {m} (k : d.Masked m) {i : Defect} (h : d.Cost i 1) :
    ∃ a, d.Fast a ∧ b.get (d.σ i) + b.get (d.stress (broadcast m a)) = 0 := by
  obtain ⟨_, _, _, _, _, _, _, st⟩ := b.world.station
  let e : d.Dock := ⟨b.world, _, _, _, _, _, _, _, st⟩
  obtain ⟨v⟩ := e.vessel
  have n := h.fee.bill
  have repin : b.repin i.b.r = 0 := b.buy_pin v (by simpa using h.fee.r)
  have west : b.outward i.b.j = 0 := b.west v (n.j.mono (by ratify d.tier [])) n.mute
    (congrArg (fun x => x.2.1) n.trim)
  have clip : b.clip i.b.clip = 0 := b.clip_sale (n.small.mono (by ratify d.tier []))
    (congrArg (fun x => x.2.2) n.trim)

  obtain ⟨_, f, conv⟩ := b.conversion h
  obtain ⟨a, _, _, _, fast, F, H, bill⟩ := b.prepare (q := i.b.h) f k
    (n.h.mono (by ratify d.tier [])) (congrArg Prod.fst n.trim)
  refine ⟨a, fast, Eq.trans ?_ (b.settle v h.rough.alpha F H)⟩
  have due : b.bill i.b.2 = b.inward i.b.h := by
    rw [b.split]
    change _ + (b.outward i.b.j + b.clip i.b.clip) = _
    rw [west, clip, add_zero, add_zero]
  rw [conv, repin, due, zero_add, bill]
  ac_rfl

end Broker

end ProbeBudget

open Repinning Ports

theorem stepLaw
    [NearlyInternal.ColKernelTheory] [HarmFrame] [AwakeAPI]
    [HarmCol] [HarmMomentTheory] [HarmColShift] [Moments.MomentAPI]
    [EpochAPI] [Moments.CompactAPI] :
    WStep (HarmonicTransfer.FarApart Repinning.Purses Repinning.Sales
      Exposures Driver Repinning.Profile) (: Law) := by
  filter_upwards
  intros
  refine ⟨ProbeBudget.Bureau.open_office, fun w => ?_,
    fun w => w.bonus_core (ProbeBudget.Bureau.open_office w)⟩
  have o := ProbeBudget.Bureau.open_office w
  exact w.sale_of_broker o (w.bonus_core o) fun b => b.transaction

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
