module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Ribbon
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Matting
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Reading
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Slate
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Report
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Mesh.Fare
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PortObservation.PortObservationStage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Round
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TripLaw
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.ActivationMemory


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ExchangeMoments

open Analysis.AsymptoticField Set Filter Topology

/-!
## Warp from posing

Think of an extension formula with posed fields passed as input.
One of the fields enters linearly, with estimates available for
unit data; here we normalize the entire time signal by a scalar
to fit the budget. The other input (gesture) can include positional
data; we have to control positive-order jets.
-/

section

variable [Scale]

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

open scoped FastCol

structure Gesture (a b : Hyper ℝ) (R S : ℝ) (f : Hyper ℝ → AsymptoticVector3 → Y) (D : ℝ) : Prop where
  pay {t} : t ∈ Ico a b → ∀ x, sheet a b f (t.col, x) = f t x
  ni : NearlyInternalOn (sheet a b f) (Icc a.col b.col ×ˢ univ)
  reg : RegularOn (sheet a b f) (Ioo a.col b.col ×ˢ univ)
  jet {t} : t ∈ Ioo a.col b.col → ∀ x,
    PositiveOrderJetBound (taps2 a b R S t) (sheet a b f) (t, x) {y | ‖y‖ ≤ D}

variable {a b : Hyper ℝ} {R S D : ℝ}

namespace Gesture

theorem space (hs : S ∈ Icc 0 D) :
    Gesture a b R S (fun _ x => x) D :=
  ⟨fun _ _ => rfl, NearlyInternalOn.id.snd, RegularOn.id.snd,
    fun _ _ => positiveOrderJetBound_snd
      (show ‖(0 : AsymptoticVector3)‖ ≤ D by simpa using hs.1.trans hs.2)
      (fun _ hv => le_trans hv.2 hs.2)⟩

theorem const (c : Y) (hd : 0 ≤ D) : Gesture a b R S (fun _ _ => c) D :=
  ⟨fun _ _ => rfl, NearlyInternalOn.const c, RegularOn.const c,
    fun _ _ => PositiveOrderJetBound.const c (show ‖(0 : Y)‖ ≤ D by simpa)⟩

theorem time [ModelVectorSpace Y Y₀] {f : Hyper ℝ → Y} (h : Silk a b R f)
    (hj : ∀ t ∈ Ioo a.col b.col,
      PositiveOrderJetBound (taps a b R t) (reel a b f) t {y | ‖y‖ ≤ D}) :
    Gesture a b R S (fun t _ => f t) D := by
  refine ⟨fun ht _ => h.pay ht,
    h.ni.comp NearlyInternalOn.id.fst (fun _ ht => ht.1),
    h.reg.comp RegularOn.id.fst (fun _ ht => ht.1), ?_⟩
  intro t ht x
  exact (hj t ht).comp_fst (p := (t, x)) (R := taps2 a b R S t)
    (fun _ hv => hv.1)

theorem prod {f : Hyper ℝ → AsymptoticVector3 → Y} {g : Hyper ℝ → AsymptoticVector3 → Z}
    (h : Gesture a b R S f D) (k : Gesture a b R S g D) :
    Gesture a b R S (fun t x => (f t x, g t x)) D :=
  ⟨fun ht x => Prod.ext (h.pay ht x) (k.pay ht x), h.ni.prod k.ni, h.reg.prod k.reg,
    fun ht x => ((h.jet ht x).prod (k.jet ht x)).mono (fun v hv =>
      show max ‖v.1‖ ‖v.2‖ ≤ D from max_le hv.1 hv.2)⟩

end Gesture

variable [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀]
variable {f : Hyper ℝ → Y} {g : Hyper ℝ → AsymptoticVector3 → Z}

theorem Silk.wavelet (h : Silk a b R f) :
    ∃ c : 𝓡, c ≠ 0 ∧ SilkFee a b R (fun t => c⁻¹ • f t) 1 := by
  obtain ⟨M, hM⟩ := h
  let c := cpowN M
  refine ⟨c, (cpowN_pos _).ne', ((SilkFee.const c⁻¹).smul hM).mono ?_⟩
  rw [norm_inv, norm_cpowN]
  exact (inv_mul_le_iff₀ (Real.exp_pos M)).mpr (by linarith [Real.add_one_le_exp M])

theorem evince {F : Y × Z → AsymptoticVector3} {P : ℝ}
    (reg : Regular F) (smul : ∀ (c : 𝓡) y z, F (c • y, z) = c • F (y, z))
    (jet : ∀ y, ‖y‖ ≤ 1 → ∀ z, JetBound {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ D} F (y, z) P)
    (h : Silk a b R f) (k : Gesture a b R S g D) :
    Warp a b R S (fun t x => F (f t, g t x)) := by
  obtain ⟨c, hc, m⟩ := h.wavelet
  have scaled : WarpFee a b R S (fun t x => F (c⁻¹ • f t, g t x)) P := by
    have j := Gesture.time (S := S) m.silk (fun _ ht => (m.jet ht).map)
    refine ⟨?_, reg.ni.comp (j.ni.prod k.ni) (mapsTo_univ ..),
      reg.comp (j.reg.prod k.reg) (mapsTo_univ ..), ?_⟩
    · exact fun ht x => congrArg F (Prod.ext (j.pay ht x) (k.pay ht x))
    · intro t ht x
      have inMap := (j.jet ht x).prod (k.jet ht x)
      have z := JetBound.comp (g := F) (A := P) (hf := inMap)
      exact z (jet _ (m.jet ht).norm _)
  simpa only [smul, smul_smul, mul_inv_cancel₀ hc, one_smul] using scaled.warp.const_smul c

end

/-!
## Through-room charges

The rates propagated through the wakes for veil qualification.
The Minus shelf persists. In Replay on the Main, assume a shot
after the wall part vanishes, with validity of activation.
-/

section

variable [Scale]

open FrameRegistration AmbientField Activation CapsuleExposure ReturnCalibration
open scoped FastCol

variable [Params]

def Shine (n : ℕ) (f : Fax.X) : Prop :=
  Warp (lo n) (hi n) rateGT widthGT (screen f)

def roof (b : Blue.X) : Prop :=
  ∀ t ∈ Ico 1 Age.last, b.2.2 t = 0

/-- Thus in the rooms we get Warp even on every extra age needed,
charging the relevant input credentials. -/
structure Replay [AmbientField.StageMaps] [Width] [Gates] [Screens] [Engine] : Prop where
  minus {x a b c} : Aura.Triple (StageMaps.minus.out x) a b c → Band 0 x.1 →
    (∀ n, Shine n (a + b + c)) ∧ ((StageMaps.minus.out x, a, b, c) : PVM.X) ∈ Shelf.minus
  burn {w x} : Engine.run.Ok (w, (StageMaps.main.out x).2) → ShowFeed x.1 → roof x →
    ∀ n ≤ Budget.width,
      Shine (n + 1) (Engine.run.out (w, (StageMaps.main.out x).2))

end

/-!
## GT at positive ages of the Main and age zero of the Minus

Posed weather has Warp by the regular and pole formulas.
Then apply the echo estimates.
-/

section

open FrameRegistration AmbientField Activation CapsuleExposure ReturnCalibration
open scoped FastCol

variable [Scale] [p : Params]

section
variable {n : ℕ}

lemma unlit {a : Fax.X} (h : ∀ t ∈ Ico (lo n) (hi n), SmTime.trace a t = 0) : Shine n a := by
  refine (Warp.const 0).congr (span _) ?_
  intro _ ht
  rw [screen, h _ ht]
  exact funext (eval_zero (by decide))

variable [Vent] [Vent.Law]

theorem via_reg (a : Aperture) (b : Basin) {S : ℝ}
    (hs : S ∈ Icc 0 (cap 217)⁻¹)
    {k : Tm → FieldsAt} (h : Band n k) :
    Warp (lo n) (hi n) rateGT S (fun t => b.hear (Vent.reg a b (k t))) := by
  have j := (Vent.Law.hear_reg a b).joint
  refine evince j.reg ?_ j.jet h.silk (Gesture.space hs)
  intro c y z
  rw [map_smul, Basin.hear_smul]; rfl

variable [HarmonicTransfer.FarApart]

open Basin Read

theorem via_pole {k : Tm → FieldsAt} {f : Tm → AsymptoticVector3} (d : 𝓡)
    (hn : n ≤ Budget.width + 1) (hk : Band n k) (hf : Band n f) (quiet : Still f) :
    Warp (lo n) (hi n) rateGT widthGT
      (fun t => high.hear (Vent.pole (d, f t) (k t))) := by
  have hs : widthGT ∈ Icc 0 (stepFee 20)⁻¹ := ⟨by tfast, by tfast⟩
  have gt : Gesture (lo n) (hi n) rateGT widthGT (fun t _ => (d, f t)) (stepFee 20)⁻¹ :=
    (Gesture.const d (hs.1.trans hs.2)).prod
      (Gesture.time hf.silk (fun t ht => (quiet _ hn t ht).mono
        (fun _ hv => le_trans hv (show liftGT ≤ (stepFee 20)⁻¹ by tfast))))
  have j := Vent.Law.hear_pole.joint
  have alg (c : 𝓡) (y : FieldsAt) (z : Position × AsymptoticVector3) :
      high.hear (Vent.pole z.1 (c • y)) z.2 = c • high.hear (Vent.pole z.1 y) z.2 := by
    rw [map_smul, Basin.hear_smul]; rfl
  have warp := evince j.reg alg j.jet hk.silk
    (gt.prod (Gesture.space hs))
  exact warp

theorem via_late {f} (h : ShowFeed f) (hn : n ≤ Budget.width + 1) :
    Warp (lo n) (hi n) rateGT widthGT (fun t => high.hear (late (lookFeed f t))) := by
  simp only [Read.late, Basin.hear_add]
  exact (via_reg .wide high ⟨by tfast, by tfast⟩ (h.regular _ hn)).add
    (via_pole f.2.2.2.2 hn (h.j _ hn) (h.pos _ hn) h.quiet)

variable [AmbientField.Rig] [AmbientField.StageMaps] [Report] [Rig.Ready]

theorem post_lit {x : Blue.X} (h : ShowFeed x.1) (r : roof x) (hn : n + 1 ≤ Budget.width + 1) :
    let w := (StageMaps.main.out x).2
    shush w (lo (n + 1)) (hi (n + 1)) ∧
      Warp (lo (n + 1)) (hi (n + 1)) rateGT widthGT (fun t => high.hear (w.1.2 t)) := by
  obtain ⟨c, hc⟩ := h.rate _ hn
  have sub : Ico (lo (n + 1)) (hi (n + 1)) ⊆ Ico 1 Age.last :=
    Ico_subset_Ico (one_le_lo _) (hi_life _).2.le
  refine ⟨⟨c, ?_⟩, ((via_late h hn).const_smul (1 + c)).congr (span _) ?_⟩
  · intro t ht
    rw [(Report.post x).rate, Mask.cut, ite_eq_left (mem_Ico.mp (sub ht))]
    exact hc _ ht
  · intro t ht
    obtain ⟨hs, hu⟩ := sub ht
    have hl : Rig.stop ≤ t := Rig.Ready.span.2.trans (le_trans (by norm_num) hs)
    dsimp only
    rw [(Report.post x).high, Mask.cut, ite_eq_left ⟨hl, hu⟩, r _ ⟨hs, hu⟩,
      add_zero, line, ite_eq_right (not_lt.mpr hs), Basin.hear_smul, ← hc _ ht]
    rfl

variable [Screens] [Engine]
variable [Main.Downbeat] [PhysicalCascade.Almanac] [Tests.Cuts] [PressureFeedback.Cage.Cloud]
variable [Chronicle] [Main.Downbeat.Ready] [Moment] [KernelTheory]

/-- A cavity on a positive-age window: required hush and
atmosphere from `post_lit`. -/
theorem fired {w x} (ok : Engine.run.Ok (w, (StageMaps.main.out x).2)) (h : ShowFeed x.1)
    (s : roof x) (n) (hn : n ≤ Budget.width) :
    Shine (n + 1) (Engine.run.out (w, (StageMaps.main.out x).2)) := by
  obtain ⟨hc, hk⟩ := post_lit h s (Nat.add_le_add_right hn 1)
  exact cavity ok (one_le_lo n) (short _) (hi_life _).2.le hc hk

end

open Basin

theorem laid {b : Basin} {s : Tm → b.Vel} {w : Bell.X} (h : Sound b s w) : Spare w := by
  obtain ⟨z, -, rfl⟩ := h.wind
  obtain ⟨_, hz⟩ := exists_represents z
  exact ⟨_, b.represents_sound _ hz, (b.represents_sound (1000000 + 1) hz).poly⟩

theorem heard {b : Basin} {s : Tm → b.Vel} {w : Bell.X} (h : Sound b s w) (t) :
    bell w t = b.hear (s t) := by
  rw [bell, h.trace]
  funext x
  exact b.eval_thin _ (by decide) _ _

variable [HarmonicTransfer.FarApart] [Vent] [Vent.Law]
variable [Score] [Scores] [AmbientField.Rig] [Blackboard] [AmbientField.StageMaps] [Report]

/-- Minus adjustment texture via blackout: even at the room's
larger spatial width. -/
theorem foggy {x : Black.X} (h : Band 0 x.1) :
    let w := (StageMaps.minus.out x).1
    w ∈ locker _ 0.02 0.055 ∧ Warp 0.02 0.055 rateGT mat (bell w) := by
  have snd := Report.fog_out x
  suffices wp : Warp 0.02 0.055 rateGT mat (bell (StageMaps.minus.out x).1) by
    refine ⟨Tucked.mem ⟨span 0, laid snd, ?_,
      wp.shrink le_rfl (by tfast)⟩, wp⟩
    intro t ht
    rw [mem_Ico] at ht
    rw [snd.trace, Mask.cut, ite_eq_right ht, map_zero]
  have k : Band 0 (fun t => resizeMinus (x.1 t - Score.H t)) :=
    (h.silk.sub (Scores.H 0 (Nat.zero_le _)).silk).clm resizeMinus
  refine (via_reg .minus fog ⟨by tfast, by tfast⟩ k).congr (span 0) ?_
  intro t ht
  dsimp only
  change 0.02 ≤ t ∧ t < 0.055 at ht
  rw [heard snd, Mask.cut, ite_eq_left ht]
  refine congrArg fog.hear ?_
  rw [← sub_zero (Read.black x t), ← Blackboard.black t ht,
    Read.black, Read.black, ← map_sub, sub_sub_sub_cancel_right, ← map_sub]

variable [Rig.Ready] [Screens] [Engine]
variable [Main.Downbeat] [PhysicalCascade.Almanac] [Tests.Cuts] [PressureFeedback.Cage.Cloud]
variable [Chronicle] [Main.Downbeat.Ready] [Moment] [KernelTheory]
variable [Width] [Gates] [Room]

theorem replay : Replay where
  burn := fired
  minus ht h := by
    have wp := foggy h
    rw [show (0.02 : Hyper ℝ) = 0.020 by norm_num] at wp
    obtain ⟨weave, fade, shelf⟩ := Room.matting ht ⟨le_rfl, by tfast⟩ wp.1 wp.2
    rw [show (0.020 : Hyper ℝ) = 0.02 by norm_num] at weave
    refine ⟨?_, shelf⟩
    rintro (_ | n)
    · exact weave.warp.shrink le_rfl (by tfast)
    · exact unlit (fun _ ht => fade _ (le_trans (by norm_num) ((one_le_lo n).trans ht.1)))

end

/-!
## Single replay through a slot

The calculation putting these charges through to the supplies in a
single play on any silken input. After that the linear invariant is
nearly immediate. Vertex can then handle full stations and probes.
-/

section

open ReturnCalibration FrameRegistration Activation CascadeTransport CapsuleExposure RegularStages
open SmTime (trace)
open scoped FastCol DelayedFeedback.FastGL

section
variable [Scale]

theorem no_trip (l : Leg) (n : ℕ) (t) (ht : t ∈ Ico (lo n) (hi n)) :
    t ∉ l.active := by
  cases n with
  | succ n =>
    have w : Hyper.std l.stop ≤ 1 := by transfer i; exact l.stop_le_one
    exact fun h => h.2.not_ge (w.trans ((one_le_lo n).trans ht.1))
  | zero =>
    rw [lo_zero, hi_zero] at ht
    cases l
    · rw [Leg.arrive_active]; exact fun h => h.2.not_ge ht.1
    · rw [Leg.toMain_active]; exact fun h => ht.2.not_ge h.1
    · rw [Leg.sail_active]; exact fun h => ht.2.not_ge h.1
    · rw [Leg.issue_active]; exact fun h => ht.2.not_ge (le_trans (by norm_num) h.1)

variable [Params] {n : ℕ}

lemma Shine.congr {a b} (h : Shine n a)
    (e : EqOn (trace b) (trace a) (Ico (lo n) (hi n))) : Shine n b :=
  Warp.congr h (span _) (by intro _ ht; rw [screen, e ht]; rfl)

variable [Width] [Screens]
  [Tests.Instrument] [Ops] [AmbientField.StageMaps] [Express] [Fleet]
  [Gates] [WakeConstruction.Palette] [Engine] [PortObservation.Op]
  {m : Mode} {f : RegularStages.Film} (h : Valid m f)
include h

lemma wane [Mesh.StationTides] : roof (f.feed.val, f.envWall.val) := by
  obtain ⟨_, hx, ht⟩ := Mesh.StationTides.first h
  intro t hlate
  have hyear : Ev i, 1 ≤ t.seq i := by
    change 1 ≤ Hyper.mk t.seq; rw [t.mk_seq]; exact hlate.1
  refine (Rep.atSeq hx.snd.snd.snd.snd t).eq (Represents.zero.congr ?_)
  filter_upwards [ht, hyear] with i hi hj
  exact congrArg Prod.snd (hi.2.2.2.2 _ (fun k => k.2.not_ge hj)).symm

lemma side [FleetLaw] (u : Shine n f.minus.val) : Shine n f.other.val :=
  u.congr fun _ ht => h.toCalls.side_minus (fun l => no_trip l _ _ ht)

lemma minus_add : f.minus.val = f.enter.val + f.flash.val + f.exit.l.val := h.minus.val.symm

lemma firstLight (scene : Replay) (i : Imprint f.pose.val) :
    (∀ n, Shine n f.minus.val) ∧ (ControllerOperation.minusView f).val ∈ Shelf.minus := by
  have ht : Aura.Triple f.fog.val f.enter.val f.flash.val f.exit.l.val :=
    ⟨⟨⟨_, h.enter.ok, h.enter.val⟩, ⟨_, _, h.flash.ok, h.flash.val⟩⟩,
      _, h.exit.ok, congrArg Prod.fst h.exit.val⟩
  change _ ∧ (f.fog.val, f.enter.val, f.flash.val, f.exit.l.val) ∈ _
  rw [minus_add h]
  rw [← h.fog.val] at ht ⊢
  exact scene.minus ht i.minus

variable [Mesh.StationTides] [Aura.Clipped] [Aura.Coda] [Pace]

lemma blaze (scene : Replay) (i : Imprint f.pose.val) (hn : n ≤ Budget.width + 1) :
    Shine n f.main.val := by
  cases n with
  | zero =>
    refine unlit fun _ ht => (h.mainStitch.idle ?_).1
    exact fun k => ht.2.not_ge (le_trans (by rw [hi_zero]; norm_num) k.1)
  | succ n =>
    have s : Shine (n + 1) f.burn.val := by
      have ok : Engine.run.Ok (f.brush.val.2, f.air.val.2) := h.burn.ok
      have e : Engine.run.out (f.brush.val.2, f.air.val.2) = f.burn.val := h.burn.val
      rw [← e]
      rw [← h.air.val] at ok ⊢
      exact scene.burn ok i.main (wane h) n (by omega)
    exact s.congr fun _ ht => (h.mainStitch.burn
      ⟨le_trans (by norm_num) ((one_le_lo _).trans ht.1),
       ht.2.trans (hi_life _).2⟩).1

end

/-! ### Closed charges, truncation at last age -/

section
variable [Scale] [p : Params]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [∀ i, NormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y Y₀]

def pool [ModelVectorSpace Y Y₀] : Submodule 𝓡 (MCad Y) where
  carrier := {f | Ranges f}
  zero_mem' _ _ := (Band.const 0).congr fun _ _ => MCad.zero_apply _
  add_mem' hf hg n hn := Band.congr ((hf n hn).silk.add (hg n hn).silk) fun _ _ =>
    MCad.add_apply _ _ _
  smul_mem' c _ hf n hn := Band.congr ((hf n hn).silk.const_smul c) fun _ _ =>
    MCad.smul_apply _ _ _

lemma pool_closed [ModelVectorSpace Y Y₀] : IsClosed (pool (Y := Y) : Set (MCad Y)) := by
  have hrate : rateGT ∈ Ioc 0 1 :=
    ⟨rateGT_pos, rateGT_le⟩
  refine IsSeqClosed.isClosed fun _ g hf ht n hn =>
    Silk.limit (span _) hrate (fun i => hf i n hn) ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with i hi x _
  rw [dist_comm, dist_eq_norm, ← MCad.sub_apply]
  exact (MCad.norm_apply_le ..).trans_lt (by rwa [← dist_eq_norm])

def stills : Submodule 𝓡 (MCad 𝓡) where
  carrier := {f | Steady f}
  zero_mem' _ _ := ⟨0, fun _ _ => MCad.zero_apply _⟩
  add_mem' hf hg n hn := by
    obtain ⟨c, hc⟩ := hf n hn
    obtain ⟨d, hd⟩ := hg n hn
    exact ⟨c + d, fun _ ht => by rw [MCad.add_apply, hc _ ht, hd _ ht]⟩
  smul_mem' a _ hf n hn := by
    obtain ⟨c, hc⟩ := hf n hn
    exact ⟨a • c, fun _ ht => by rw [MCad.smul_apply, hc _ ht]⟩

lemma stills_closed : IsClosed (stills : Set (MCad 𝓡)) :=
  IsSeqClosed.isClosed fun _ g hf ht n hn =>
    ⟨g (lo n), fun t h =>
      (isClosed_eq (MCad.eval t).continuous (MCad.eval (lo n)).continuous).mem_of_tendsto ht
        (Eventually.of_forall fun i =>
          let ⟨_, hc⟩ := hf i n hn
          (hc _ h).trans (hc _ ⟨le_rfl, (span n).lt⟩).symm)⟩

def returnWire (f : MCad Y) := Age.join (X := Y) fun a : Budget.edge => Age.split a f

lemma returnWire_apply (f : MCad Y) {n t} (ht : t ∈ Ico (lo n) (hi n)) :
    returnWire f t = if n ≤ Budget.width then f t else 0 := by
  have w := band_window _ (Ico_subset_Icc_self ht)
  rw [returnWire, Age.join_split, MCad.segment_apply]
  by_cases h : n ≤ Budget.width
  · rw [ite_eq_left h, ite_eq_left (Age.good.window_prefix (by omega) w)]
  · rw [ite_eq_right h, ite_eq_right]
    exact fun h' => h'.2.not_ge ((Age.good.start_strict.monotone (by omega)).trans w.1)

lemma by_edge (f : MCad Y) (h : ∀ n ≤ Budget.width, Band n f) : Ranges (returnWire f) := by
  intro n _
  by_cases hx : n ≤ Budget.width
  · exact (h n hx).congr fun _ ht => (returnWire_apply f ht).trans (ite_eq_left hx)
  · exact (Band.const 0).congr fun _ ht => (returnWire_apply f ht).trans (ite_eq_right hx)

lemma all_edge (f : MCad Y) (h : Ranges f) : Ranges (returnWire f) :=
  by_edge f fun n hn => h n (by omega)

lemma still_edge (f : MCad 𝓡) (h : Steady f) : Steady (returnWire f) := by
  intro n hn
  obtain ⟨c, hc⟩ := h n hn
  exact ⟨if n ≤ Budget.width then c else 0, fun _ ht => by rw [returnWire_apply _ ht, hc _ ht]⟩

end

section
wvariable Width

/-- Wire charges. Outputs give one fewer band on `k`. -/
structure Net (last : ℕ) (x : Port.X) : Prop where
  k : ∀ n ≤ last, Band n x.1
  j : Ranges x.2.1.1
  d : Steady x.2.1.2.1
  w : Ranges x.2.1.2.2

local notation "Tall" => Net (Budget.width + 1)
local notation "Low" => Net Budget.width

def trap : Submodule 𝓡 Port.X :=
  pool.prod ((pool.prod (stills.prod pool)).prod ⊤)

/-- Pullback through rejoining split port data. -/
def rigging : Submodule 𝓡 Rack.X :=
  trap.comap gatherPorts.toLinearMap

lemma trap_closed : IsClosed (trap : Set Port.X) :=
  pool_closed.prod ((pool_closed.prod (stills_closed.prod pool_closed)).prod isClosed_univ)

lemma rerack (x) (r : Low x) : splitPorts x ∈ rigging := by
  have k := by_edge x.1 r.k
  have j := all_edge x.2.1.1 r.j
  have d := still_edge x.2.1.2.1 r.d
  have w := all_edge x.2.1.2.2 r.w
  exact ⟨k, ⟨j, d, w⟩, trivial⟩

wvariable Scores Overprint Mesh.StationTides FleetLaw Aura.Clipped Aura.Coda Pace
wvariable PortObservation.Op.Law PortObservation.VeilLaw

/-- Transfer to the supplied port. Beam reads through
Main Warp (`shot`). To report k in child time we use this estimate
one age higher; for j, we also need to combine it with side Warp. -/
lemma single (scene : Replay) {m f} (h : Valid m f) (r : Tall f.port.val) :
    Low f.give.val ∧ (ControllerOperation.minusView f).val ∈ Shelf.minus := by
  have i : Imprint f.pose.val := by
    rw [← h.pose.val]
    exact Overprint.show_pose _ h.pose.ok r.k r.d r.j
  obtain ⟨m, s⟩ := firstLight h scene i
  have beam := PortObservation.Op.Law.read h.beam
  have live (n) : Ico (lo n) (hi n) ⊆ Age.life :=
    Ico_subset_Icc_self.trans (band_life _)
  have shot : Ranges (fun t => PortObservation.shot (PortObservation.focus f.beamIn.val t)) :=
    fun n hn => PortObservation.VeilLaw.shot (span _)
      (live _) beam.ready (i.pose n hn) (blaze h scene i hn)
  refine ⟨⟨?_, ?_, i.rate, i.warp⟩, s⟩
  · intro n hn
    have up := Nat.add_le_add_right hn 1
    have h' : n ≤ Budget.width + 1 := by omega
    have p := (shot (n + 1) up).down.silk.fst.add (Silk.const PortObservation.bonus)
    refine ((p.sub (Scores.H n h').silk).sub
      ((r.w n h').silk.smul (Scores.dH n h').silk)).congr (span _) ?_
    exact fun _ ht => beam.k (live _ ht)
  · intro n hn
    have st := side h (m n)
    exact (((shot n hn).silk.snd.add (PortObservation.VeilLaw.exterior (span _) st)).sub
      (Scores.J n hn).silk).congr (span _) (fun _ ht => beam.j (live _ ht))

wvariable Running

lemma backdrop (scene : Replay) : ClampProbe.Backdrop := by
  refine ⟨rigging, trap_closed.preimage gatherPorts.continuous, ?_, ?_, ?_⟩
  · intro b
    have z := rigging.zero_mem
    exact ⟨z.1, z.2.1, trivial⟩
  · exact fun hx hy => ⟨hx.1, hy.2.1, trivial⟩
  · intro p h m
    rw [h.tape_out 0]
    have x : Tall (p.tape 0).port.val := by
      change Tall (p.tape 0).head.val.2.2
      rw [h.head]
      exact ⟨m.1, m.2.1.1, m.2.1.2.1, m.2.1.2.2⟩
    obtain ⟨r, s⟩ := single scene (h.valid 0) x
    exact ⟨rerack _ r, s⟩

end

open AmbientField (Vent Report)

public theorem lightStep [Moment] [KernelTheory] : WStep
    (Running Scores Overprint Mesh.StationTides FleetLaw
      Aura.Clipped Aura.Coda Pace PortObservation.Op.Law PortObservation.VeilLaw
      HarmonicTransfer.FarApart Vent.Law Blackboard Report AmbientField.Rig.Ready
      Chronicle Main.Downbeat.Ready Room)
    (: ClampProbe.Backdrop) := by
  filter_upwards
  intros
  exact backdrop replay

end

end StableCascade.ExchangeMoments

end

end OAI.MathematicalPhysics.NavierStokes
