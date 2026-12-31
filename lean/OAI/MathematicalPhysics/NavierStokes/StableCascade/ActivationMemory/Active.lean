module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Trend
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ActivationMemory.Scoreboard
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Binding
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Front
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Slate
import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Visits
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Invoice
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens.Purse
import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback

namespace OAI.MathematicalPhysics.NavierStokes

namespace StableCascade.ActivationMemory

noncomputable section

open Set Filter Analysis.AsymptoticField Chamber RegularStages PhysicalCascade Activation Main
open scoped FastCol FastNormed FastVector ContDiff

section
variable [Scale] [p : Params]

section
variable [Tests.Cuts] [Downbeat] [Overture]

private abbrev Env := AmbientField.Raw.WEnv

/-- Pre-activation blank sky and post-activation weather. Crucially,
the two *literally* follow a single mild velocity throughout the era. -/
private structure MildPair (i) (sky : Lilt.Sky i) (e : Env i) (H : Movie) : Prop where
  blank : blank sky
  speed : e.2 = (1, 0)
  before (t) : t ∈ era i → t < Lilt.stop → Lilt.drift sky t = H t
  after (t) : t ∈ era i → Lilt.stop ≤ t → R.read e t = H t
  mild : Mild i H

private def Clear (s : CapsuleExposure.Sky.X) (p : AmbientField.WEnv.X) : Prop :=
  ∃ sky e, Represents sky s ∧ Represents e p ∧ (Ev i, ∃ H, MildPair i (sky i) (e i) H)

/-- Tangent weather playing a single-mode probe to the end. -/
private structure Tune (w : Sequence) (i) (d : Lilt.Bell i) (e : Env i) (F : VF) : Prop where
  pipe : Pipe i F
  speed : e.2 = 0
  before (t) : t ∈ Lilt.side → Lilt.breeze d t = play i w F t
  after (t) : t ∈ R.window i → R.read e t = play i w F t

private def Music (a b : Hyper ℝ) (g : Hyper ℝ → ℝ)
    (s : CapsuleExposure.Sky.X) (p : AmbientField.WEnv.X) : Prop :=
  ∃ w, ∃ d : ∀ i, Lilt.Bell i, ∃ e, Cue a b g w ∧
    Represents (fun i => ring (d i)) s ∧ Represents e p ∧
    (Ev i, ∃ F, Tune w i (d i) (e i) F)

end

private def join (u v : Movie) : Movie :=
  fun t => if t < Lilt.stop then u t else v t

omit [Scale] p in
private lemma join_pre {u v} (e : u Lilt.stop = v Lilt.stop) :
    EqOn (join u v) u Lilt.times := by
  intro t ht
  unfold join
  split
  · rfl
  · obtain rfl : t = _ := le_antisymm ht.2 (not_lt.mp (by assumption))
    exact e.symm

omit p in
private lemma join_post (i) (u v) :
    EqOn (join u v) v (R.life i) :=
  fun _ ht => ite_eq_right ht.1.not_gt

section
variable {i : ℕ} {H H' u u' h h' z z' : Movie} {t : ℝ}

private lemma vel_eq (e : H t = H' t) (f : u t = u' t) :
    vel (L i) (base i H) u t = vel (L i) (base i H') u' t := by
  simp only [vel, base, inducedSpeed, Load.H_mk, Load.σ_mk, e, f]

private lemma force_eq (e : h t = h' t) (f : u t = u' t) (g : z t = z' t) :
    force₁ (L i) (base i H) u (change h) z t = force₁ (L i) (base i H') u' (change h') z' t := by
  simp only [force₁, vel₁, vel, base, change, inducedSpeed, Load.H_mk, Load.σ_mk,
    Load.ν_mk, e, f, g]

/-- Glue two linearized solutions with matching base and variation.
Also permits targeting a chosen global input variation `g` which need
only agree on the (half-open) first segment and the last segment. -/
private lemma glue {g : Movie}
    (pre : Linearized (L i) (base i H) u (change h) z Lilt.times)
    (post : Linearized (L i) (base i H') u' (change h') z' (R.life i))
    (eu : u Lilt.stop = u' Lilt.stop)
    (ez : z Lilt.stop = z' Lilt.stop)
    (pg : EqOn g h Lilt.side) (qg : EqOn g h' (R.life i)) :
    Linearized (L i) (base i (join H H')) (join u u') (change g) (join z z') (all i) := by
  have a := join_pre eu
  have b := join_post i u u'
  have pH : EqOn (join H H') H Lilt.side := fun _ ht => ite_eq_left ht.2
  have qH := join_post i H H'
  have vp : EqOn (vel (L i) (base i (join H H')) (join u u')) _ Lilt.side :=
    fun _ ht => vel_eq (pH ht) (a (Ico_subset_Icc_self ht))
  have vq : EqOn (vel (L i) (base i (join H H')) (join u u')) _ (R.life i) :=
    fun _ ht => vel_eq (qH ht) (b ht)
  refine ⟨⟨pre.pos, ⟨.const _, .const _, ?_⟩, ?_, ?_, ?_⟩, ⟨.const _, .const _, ?_⟩, ?_, ?_⟩
  · exact ((pre.reg.ambient.mono Ico_subset_Icc_self).congr pH).union_Ico
      (post.reg.ambient.congr qH)
  · exact visc_real (scalePower_pos ..)
  · exact (pre.cx.congr a).join (post.cx.congr b)
  · exact HasDtR.join (pre.eqn.congr_Ico (fun _ _ => rfl) vp (eqOn_refl ..) a)
      (post.eqn.congr (fun _ _ => rfl) vq (eqOn_refl ..) b)
  · exact ((pre.reg₁.ambient.mono Ico_subset_Icc_self).congr pg).union_Ico
      (post.reg₁.ambient.congr qg)
  · exact (pre.cx₁.congr (join_pre ez)).join (post.cx₁.congr (join_post ..))
  · refine HasDtR.join
      (pre.eqn₁.congr_Ico (fun _ _ => rfl) vp ?_ (join_pre ez))
      (post.eqn₁.congr (fun _ _ => rfl) vq ?_ (join_post ..))
    · intro t ht
      have hm := Ico_subset_Icc_self ht
      exact force_eq (pg ht) (a hm) (join_pre ez hm)
    · exact fun _ ht => force_eq (qg ht) (b ht) (join_post _ _ _ ht)

end

/-! ## Through prices -/

section
variable [Separated p] {i : ℕ} [Funded i]

private lemma slice [Tests.Cuts] {H} (mild : Mild i H) {t} (ht : t ∈ era i) :
    JetBoundOn 1 1 1 (H t) univ (fair i ^ 4) := by
  intro x _
  have low : JetBoundAt 1 2 (fair i)⁻¹ (H t) x (fair i) :=
    (mild 1 (t, x) ⟨ht, trivial⟩).slice_right
  refine ⟨low.1, ?_⟩
  rw [jetNorm_one, max_eq_right zero_le_one, one_mul]
  bank [low.norm_le, low.fderiv_le (by bank []) le_rfl]

-- High derivative price enters only through a log, as in III Validation.
private lemma charge [KernelTheory] [Tests.Cuts] [Lens.Purse i]
    {H u t} (mild : Mild i H) (ht : t ∈ era i) (per : SpatiallyPeriodic ∞ (L i) (u t))
    (bill : (∀ x, ‖u t x‖ ≤ (big 990 i)⁻¹) ∧ bcNorm Lilt.order (u t) ≤ high 947 i) :
    (∀ x, ‖u t x‖ ≤ basic i) ∧ bcNorm 1 (vel (L i) (base i H) u t) ≤ basic i := by
  refine ⟨fun x => (bill.1 x).trans (by bank []), ?_⟩
  have full := ((per.of_le (by per_order)).jetOn (scalePower_pos ..)).weaken bill.2
  have weak : JetBoundOn 1 1 1 (u t) univ (high 950 i) :=
    (full.order (by decide)).weaken (by bank [])
  simp only [vel, base, inducedSpeed, Load.H_mk, Load.σ_mk, Pi.one_apply, one_smul]
  refine JetBoundOn.sup_le (fun x hx => ?_) univ_nonempty
  have spin := Lens.small_bs_at (x := x) (L := L i) (.inl ⟨scalePower_pos .., by bank []⟩)
    weak (by bank []) bill.1
  exact ((slice mild ht x hx).add spin).weaken (by bank [])

end

/-! ## Join through activation -/

section
variable [Tests.Cuts] [Downbeat] [Overture] [Screens] [Almanac] [Cage.Cloud]
  {i : ℕ}

omit [Tests.Cuts] [Overture] [Screens] [Almanac] in
private lemma post_slow {e : Env i} (hs : e.2 = (1, 0)) :
    R.load e = base i (R.load e).H := by
  have speed : R.speed e = 1 := by funext t; simp [R.speed, R.rate, hs]
  ext
  · simp [base, R.load, speed, hs]
  · exact congrFun speed _
  · rfl

omit [Tests.Cuts] [Overture] [Screens] [Almanac] [Cage.Cloud] in
private lemma post_stationary (e : Env i) {d : Env i} (hs : d.2 = 0) :
    R.dload e d = change (R.dload e d).H := by
  ext <;> simp [change, R.dload, R.rate, hs]

private lemma through [KernelTheory] [Separated p] [Funded i]
    {sky d e de H F w} (clear : MildPair i sky e H) (song : Tune w i d de F)
    [Lens.Purse i] (tim : Timing i)
    (end_note : profile i w (done i) = 0)
    {u z f m n} (pre : Prelude i sky d u z f m n)
    {u' z' y h}
    (post : R.Plays (m, e) (n, de)
      (u Lilt.stop - curl m) (z Lilt.stop - curl n) u' z' y h) :
    Live i w (join z z') f h (join (Lilt.drift sky) (R.load e).H) (join u u') F := by
  have eu : u Lilt.stop = u' Lilt.stop := (post.start.trans (add_sub_cancel ..)).symm
  have ez : z Lilt.stop = z' Lilt.stop := (post.begin.trans (add_sub_cancel ..)).symm
  have slow := post_slow clear.speed
  have q : Linearized (L i) (R.load e) u' (R.dload e de) z' (R.life i) := post.sol
  rw [slow, post_stationary _ song.speed] at q
  have qg : EqOn (play i w F) (R.dload e de).H (R.life i) := by
    intro t ht
    rw [R.dload, Load.H_mk]
    split
    · exact (song.after t ⟨ht.1, by assumption⟩).symm
    · obtain rfl : t = done i := le_antisymm ht.2 (not_lt.mp (by assumption))
      rw [play, end_note, zero_smul]
  have sol := glue pre.sol q eu ez (fun _ ht => (song.before _ ht).symm) qg
  have mild : Mild i (join (Lilt.drift sky) (R.load e).H) := by
    intro k x hx
    apply (clear.mild k x hx).congr
    have early : {y : ℝ × R3 | y.1 ∈ era i} ∈ nhds x :=
      continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx.1)
    filter_upwards [early]
    rintro ⟨t, y⟩ (ht : t ∈ era i)
    simp only [Function.uncurry, join]
    split
    · rw [clear.before t ht (by assumption)]
    · rw [R.load, Load.H_mk, ite_eq_left (ht.2.trans tim.before),
        clear.after t ht (not_lt.mp (by assumption))]
  refine ⟨sol, ?_, ?_, ?_, mild, song.pipe, ⟨?_, pre.first.off⟩, ⟨?_, post.dmarks.off⟩⟩
  · rw [join, ite_eq_left (by norm_num [Lilt.start, Lilt.stop])]
    exact pre.start
  · intro t ht
    unfold join
    split
    · exact pre.div _ ⟨ht.1.le, by assumption⟩
    · have day : t ∈ R.life i := ⟨not_lt.mp (by assumption), (tim.sub ht).2⟩
      exact ⟨post.marks.div t day, post.fee.ambient_div t day⟩
  · intro t ht
    rcases lt_or_ge t Lilt.stop with lt | ge
    · refine charge mild ht (sol.cx.slice t (tim.sub ht)) ?_
      rw [join, ite_eq_left lt]
      exact pre.cheap _ ⟨ht.1.le, lt⟩
    · have eu' : join u u' t = u' t := ite_eq_right ge.not_gt
      have eh : join (Lilt.drift sky) (R.load e).H t = (R.load e).H t := ite_eq_right ge.not_gt
      rw [vel_eq eh eu', eu', ← slow]
      have leaf : t ∈ R.leaf i := ⟨ge, ht.2.le⟩
      have cost : cash 209 i ≤ basic i := by bank []
      exact ⟨fun x => (post.fee.leaf.swirl t leaf x).trans cost,
        (post.fee.leaf.velocity t leaf).trans cost⟩
  · intro t ht
    rw [join, ite_eq_left ht.2]
    exact pre.first.shows t ht
  · intro t ht
    rw [join, ite_eq_right ht.1.not_gt]
    exact post.dmarks.box t ht

end

open Tests

section
wvariable Downbeat Cuts.OK

omit [Cuts.OK] in
private lemma quiet_end {i w d e F} (song : Tune w i d e F)
    (tim : Timing i) (off : ∀ t ≥ release.seq i, profile i w t = 0)
    (base : Env i) (t) (ht : t ∈ Icc (release.seq i) (done i)) :
    let l := R.dload base e
    l.H t = 0 ∧ l.ν t = 0 ∧ l.σ t = 0 := by
  rw [post_stationary _ song.speed]
  refine ⟨?_, rfl, rfl⟩
  rw [change, Load.H_mk, R.dload, Load.H_mk]
  split
  · rw [song.after t ⟨tim.long.le.trans ht.1, by assumption⟩, play, off t ht.1, zero_smul]
  · rfl

private lemma resting (date : ti = Hyper.mk Downbeat.stop) :
    Ev i, release.seq i ∈ R.rest i := by
  have h : Hyper.mk Downbeat.stop < Hyper.mk release.seq := by
    rw [Hyper.mk_seq, ← date]
    exact ti_lt_tb.trans (tb_lt_foam.trans foam_lt_release)
  have g : Ev i, Downbeat.stop i < release.seq i := by transfer i [h]; exact h
  filter_upwards [g, timing] with i gi tim
  exact ⟨gi.le, (tim.more.trans tim.before).le⟩

end

end

open Tests

variable [Scale] [p : Params]
wvariable Cuts.OK Chronicle Echo Resonance

/-- Stitch the literal trajectories, assess the bill for single-mode probes. -/
private lemma passage [KernelTheory] [Separated p] {s packet a b g x y postAir bill}
    (date : ti = Hyper.mk Downbeat.stop)
    (writes : (ControllerOperation.Main.dry s packet).At x y)
    (engine : Engine.run.At ⦗y.r, postAir⦘ bill)
    (clear : Clear x.val postAir.val) (music : Music a b g x.vel postAir.vel) :
    Bill a b g y.vel.1 bill.vel := by
  obtain ⟨sky, e, rs, re, clears⟩ := clear
  obtain ⟨w, d, de, cue, rd, rde, songs⟩ := music
  obtain ⟨f, m, n, rf, rm, rn, plays⟩ :=
    Echo.writes writes rs rd (clears.mono fun _ ⟨_, c⟩ => c.blank)
  obtain ⟨u, h⟩ := Eventually.choice plays
  obtain ⟨z, pre⟩ := Eventually.choice h
  obtain ⟨u', z', f', h', ledger⟩ := Chronicle.record engine (rm.prod re) (rn.prod rde)
    (pre.mono fun _ r => r.baseSlip) (pre.mono fun _ r => r.tangentSlip)
  have end_note : Ev i, ∀ t ≥ release.seq i, profile i w t = 0 := by
    obtain ⟨_, witness⟩ := cue.witness
    filter_upwards [seq_dates cue.dates, witness.support] with i dt support t ht
    exact support 0 (Nat.zero_le _) _ (fun h => (dt.2.trans_le ht).not_ge h.2)
  refine Resonance.bill (z := fun i => join (z i) (z' i)) cue rf ledger.vel ?_ ?_
  · filter_upwards [clears, songs, pre, ledger.plays, timing, Lens.purse, eventually_funded,
      end_note]
      with i ⟨_, c⟩ ⟨_, tune⟩ run post tim fund' rich off
    exact ⟨_, _, _, through c tune tim (off _ (tim.more.trans tim.before).le) run post⟩
  · intro faint t ht v
    refine (ledger.returning release.seq (resting date) ?_ ?_ t ht v).congr ?_
    · filter_upwards [timing, songs, end_note] with i tim ⟨_, tune⟩ off
      exact quiet_end tune tim off (e i)
    · intro u
      refine (faint u).congr ?_
      filter_upwards [timing] with i tim
      rw [join, ite_eq_right tim.long.asymm]
    · filter_upwards [timing, ht] with i tim day
      rw [join, ite_eq_right (tim.long.trans_le day.1).asymm]

end
end StableCascade.ActivationMemory

/-! ## The ambient probe direction

Sending a single-mode narrow velocity probe with witness in the early era. The
weather response can be represented by an **actual raw** sequence of single-mode probes,
not just something close to it. This uses coherence of the different
width views of a narrow velocity.
-/

namespace StableCascade.ActivationMemory

open Analysis.AsymptoticField Set Filter
open Activation Main AmbientField
open Tests hiding cut
open FrameRegistration (Fields FieldsAt)
open FrameRegistration.Mask (cut)
open scoped FastNormed FastVector FastCol

section
variable [Scale] [p : Params]

private lemma clip (r : Basin) (a b : RepresentativeSequence ℝ) {γ : CCad ℝ} {w : Sequence}
    (hw : Represents (fun i => w i 0) γ) {v : r.Vel} {F} (hv : Represents F v) {z : r.Wind}
    (e : ∀ t, z t = cut (Hyper.mk a) (Hyper.mk b) t (γ t • v)) :
    ∃ u, Represents u z ∧ ∀ i t, t ∈ Ico (a i) (b i) → ⇑(u i t) = play i w (F i) t := by
  let u i :=
    Cad.map (fun c : ℝ => c • F i) (continuous_id.smul continuous_const) (w i 0)
  let M := (ContinuousLinearMap.id 𝓡 𝓡).smulRight v
  obtain rfl : z = MCad.segment (Hyper.mk a) (Hyper.mk b) (MCad.post M γ) := by
    refine MCad.ext fun t => ?_
    rw [e, MCad.segment_apply, MCad.post_apply (ILinear.clm _).ni]
    rfl
  have rep : Represents u (MCad.post M γ) := by
    refine MCad.represents_iff.mpr fun t => ?_
    rw [MCad.post_apply (ILinear.clm _).ni]
    exact (Rep.atMk hw t).smul hv
  refine ⟨_, Rep.segment rep (a₀ := a) (b₀ := b) rfl rfl, fun i t ht => ?_⟩
  rw [Cad.segment_apply, ite_eq_left ht]
  rfl

end

section
variable [Scale] [p : Params]
open Basin

private lemma pipe [Separated p] [Vent] [Vent.Law] {v : FieldsAt} (hv : ‖v‖ ≤ 1)
    {F} (r : Represents F (Vent.reg .narrow low v)) :
    Ev i, Pipe i (F i) := by
  have h : ‖Vent.reg .narrow low v‖ < Real.exp (p.S 208.5) := by
    apply ((Vent.reg .narrow low).le_opNorm v).trans_lt
    trop [Vent.Law.reg_norm .narrow low, hv]
  filter_upwards [r.eventually_lt h, eventually_funded] with i hi rich
  refine ⟨(F i).per, funext (F i).div, fun k => ?_⟩
  exact (((F i).bound k).shrink (by change _ ≤ scalePower (-p.S 211) i; bank [])).weaken hi.le

/-- Literal bell representative from clipped low history. -/
private lemma bell {γ : CCad ℝ} {w : Sequence} (hw : Represents (fun i => w i 0) γ)
    {v : low.Vel} {F} (hv : Represents F v) {s : CapsuleExposure.Bell.X}
    (h : Sound low (fun t => cut 0.13 0.18 t (γ t • v)) s) :
    ∃ d, Represents d s ∧ ∀ i t, t ∈ Lilt.side → Lilt.breeze (d i) t = play i w (F i) t := by
  obtain ⟨z, e, rfl⟩ := h.wind
  obtain ⟨u, r, plays⟩ := clip low (fun _ => 0.13) (fun _ => 0.18) hw hv (z := z) (by
    intro t
    change _ = cut (Hyper.std 0.13) (Hyper.std 0.18) _ _
    rw [Hyper.std_ofScientific, Hyper.std_ofScientific]
    exact e t)
  refine ⟨_, low.represents_sound _ r, fun i t ht => ?_⟩
  rw [Lilt.breeze, ite_eq_left ht.2]
  exact plays i t ht
end

open Basin ReturnCalibration Vent Read

variable [Scale] [p : Params] [Separated p]
wvariable Cuts.OK AmbientField.Dock AmbientField.Report AmbientField.WindLine
wvariable Vent.Law

/-- One-mode through-probe gives a weather direction suitable for
passage across activation. Coherence gives the same raw probe field
`F` in both the low and high clips. -/
private theorem solo {a b g} {q : Fields} {γ : CCad ℝ} {v : FieldsAt}
    (disc : Discount a b g) (witness : Witness a b g γ) (unit : ‖v‖ ≤ 1)
    (sends : ∀ t, q t = γ t • v) :
    Music a b g (trend (AssayBounds.narrow q)).1 (trend (AssayBounds.narrow q)).2 := by
  let y := trend (AssayBounds.narrow q)
  have post := Report.push (toSky Home.address.1) (input q)
  have blue : dBlue (input q) = fun t => γ t • reg .narrow low v := by
    funext t
    change reg .narrow low (q t) + (0 : low.Wind) t = _
    rw [MCad.zero_apply, add_zero, sends, map_smul]
  rw [blue] at post
  have l := post.low
  have visc : y.1.2 = 0 := post.viscosities
  have rate : y.2.2 = 0 := by
    refine Prod.ext post.viscosity (MCad.ext (X := 𝓡) fun t => (post.rate t).trans ?_)
    unfold cut
    split
    · rfl
    · exact (MCad.zero_apply t).symm

  have h (t) : y.2.1.2 t = cut Rig.stop Age.last t (γ t • reg .narrow high v) := by
    unfold cut
    split
    · rename_i hit
      rw [Dock.stop.trans WindLine.handoff.symm] at hit
      refine (slim_drive q ?_ hit).trans (by rw [sends, map_smul])
      intro ht
      have after : t ∉ Icc a b :=
        fun h => ((h.2.trans disc.dates.2).trans_lt foam_lt_right).not_ge ht
      rw [sends, witness.support after, zero_smul]
    · exact (post.high t).trans (ite_eq_right ‹_›)

  obtain ⟨w, hw⟩ := witness
  obtain ⟨F, G, rf, rg, same⟩ := Law.coherent .narrow low high v
  obtain ⟨d, rd, before⟩ := bell hw.rep rf post.sky
  have start : (0.18 : Hyper ℝ) = Hyper.mk (fun _ => 0.18) :=
    (Hyper.std_ofScientific ..).symm
  rw [Dock.stop, start] at l
  rw [Dock.stop, Age.last_eq] at h
  obtain ⟨l', rl, el⟩ := clip low _ _ hw.rep rf l
  obtain ⟨h', rh, eh⟩ := clip high _ _ hw.rep rg h
  refine ⟨w, d, (fun i => ((l' i, h' i), (0 : ℝ × Cad ℝ))),
    ⟨disc, _, hw⟩, ?_, ?_, ?_⟩
  · have r : Represents (fun _ => (0 : ℝ × ℝ)) y.1.2 := by
      rw [visc]; exact Represents.zero (X := 𝓡 × 𝓡)
    exact rd.prod r
  · have r : Represents (fun _ => (0 : ℝ × Cad ℝ)) y.2.2 := by
      rw [rate]; exact Represents.zero (X := 𝓡 × MCad 𝓡)
    exact (rl.prod rh).prod r
  filter_upwards [same, pipe unit rf] with i match' billed
  refine ⟨_, billed, rfl, before i, fun t ht => ?_⟩
  rw [R.read]
  split
  · exact el i t ⟨ht.1, by assumption⟩
  · rw [match']
    exact eh i t ⟨le_of_not_gt (by assumption), ht.2⟩

end StableCascade.ActivationMemory

namespace StableCascade.ActivationMemory
noncomputable section

open Analysis.AsymptoticField RegularStages Tests Activation Main PhysicalCascade
open Set Filter
open scoped FastNormed FastVector FastCol

/-! ## Decomposing and charging specific probes -/

section
variable [Scale] [p : Params]

open ColCoords in
/-- Pass from scalar probe to a finite-dimensional Col probe by coordinates.
The scalars still have witnesses with the **same** prices. -/
private lemma by_modes {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a b : Hyper ℝ} {g q}
    (hw : Witness a b g q)
    (P : CCad E → Prop) (add : ∀ x y, P x → P y → P (x + y))
    (single : ∀ (γ : CCad ℝ) (v : Col E), Witness a b g γ → ‖v‖ ≤ 1 →
      ∀ z, (∀ t, (z : CCad E) t = γ t • v) → P z) : P q := by
  have zero : P 0 := single _ 0 (hw.post 0 (by simp)) (by simp) _
    (fun t => by rw [smul_zero, MCad.zero_apply])
  let term (j : Idx E) := MCad.post ((coord j).smulRight (unit j)) q
  have app j t : term j t = coord j (q t) • unit j :=
    MCad.post_apply (ILinear.clm _).ni q t
  have one j : P (term j) := by
    refine single _ _ (hw.post _ (norm_coord j)) (norm_unit j) _ (fun t => ?_)
    rw [app, MCad.post_apply (ILinear.clm _).ni]
  have eq : (∑ j, term j) = q := by
    refine MCad.ext fun t => ?_
    rw [← MCad.eval_apply, map_sum]
    simp only [MCad.eval_apply, app]
    exact sum_coord _
  rw [← eq]
  exact Finset.sum_induction _ P add zero (fun j _ => one j)

private lemma Bill.add {a b g dp db f h} (u : Bill a b g dp db) (v : Bill a b g f h)
    (l : ∀ t, 1 ≤ g t) : Bill a b g (dp + f) (db + h) where
  cost t := by
    rw [add_add_add_comm, map_add, MCad.add_apply]
    have nn := zero_le_one.trans (l t)
    apply (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max ..) nn).trans
    rw [mul_max_of_nonneg _ _ nn]
    exact max_le (u.cost t) (v.cost t)
  off t ht := by rw [add_add_add_comm, map_add, MCad.add_apply, u.off t ht, v.off t ht, add_zero]
  notch j := by rw [map_add, u.notch, v.notch, add_zero]

private lemma input_add (u v) : input (u + v) = input u + input v := by
  refine Prod.ext (Prod.ext (Prod.ext rfl (add_zero _).symm) ?_) (add_zero _).symm
  exact (add_zero 0).symm

end

private lemma push_add [Scale] {A B : VS} {f : A ⇝ B} {x L}
    (h : f.Reg L) (hx : f.Ok x) {p q r} (e : p = q + r) :
    f.push x p = f.push x q + f.push x r := by rw [h.push hx, e, map_add]

/-! ## Quiet weather charges -/

section
variable [Scale] [p : Params]

open AmbientField ReturnCalibration Cage

wvariable Cuts.OK Front Sunroof TrajectoryColumnBounds.Prices TrajectoryColumnBounds.Binding

/-- The quiet weather also stitches, giving through smoothness in the era. -/
private lemma quiet_clear [Separated p] {x} (hx : Stamp x) : Clear sunrise (env x) := by
  obtain ⟨v, rv, -, pre⟩ := Front.eco
  obtain ⟨e, re, post⟩ := (TrajectoryColumnBounds.Binding.book hx).view
  refine ⟨_, _, rv.prod (Represents.one.prod Represents.one), re, ?_⟩
  have small := rv.eventually_lt (r := -(Expo.visc * p.B 951))
    (by rw [norm_zero]; exact Real.exp_pos _)
  rw [scalePower_neg] at small
  filter_upwards [timing, pre, post, TrajectoryColumnBounds.Prices.match_arm hx, Sunroof.mild, small,
      limit_seq_half, eventually_funded] with i h pre' post' match' mist budget half rich
  refine ⟨Cloud.sky i, ⟨rfl, budget.le⟩, post'.1, ?_, ?_, ?_⟩
  · intro t ht hb
    rw [Lilt.drift, Pi.add_apply, Lilt.breeze, ite_eq_left hb]
    exact pre' t ⟨ht.1.le, hb⟩
  · intro t ht hb
    rw [← match' t (ht.2.le.trans half), R.read]
    split
    · exact post'.2.1 t ⟨hb, by assumption⟩
    · exact post'.2.2 t ⟨le_of_not_gt (by assumption), ht.2.trans h.before⟩
  · intro k ⟨t, y⟩ ht
    exact ((mist t (ht.1.2.le.trans half) y k).shrink (by bank [])).weaken (by bank [])

end

open ReturnCalibration

public theorem clearing [KernelTheory] :
    WStep (Plateau Vacuum HomeReady ReturnCalibration.Script FrameRegistration.Stage
      AmbientField.Front AmbientField.Sunroof AmbientField.TrajectoryColumnBounds.Prices AmbientField.TrajectoryColumnBounds.Binding
      Cuts.OK AmbientField.Dock AmbientField.Report AmbientField.WindLine
      AmbientField.Vent.Law Chronicle Echo Resonance
      AmbientField.Stage ControllerOperation.Main.DryLaw Pace) (: Clearing) := by
  filter_upwards [eventually_isSeparated]
  intros
  constructor
  intro m f hv hg
  have hh := Plateau.header hv hg
  have q := hh.toQuiet
  -- Base weather is the one at the home address.
  have hp := (q.pose hv).trans Script.rest_eq
  have wall : f.envWall.val = 0 :=
    congrArg (fun v => v.2.2.2) (hv.dry_base q.vis)
  have home : ⦗f.feed, f.envWall⦘.val = toSky Home.address.1 :=
    Prod.ext (congrArg (fun v => v.1.1.2) hp) wall
  have air := (Arrow.At.val hv.air).symm.trans (congrArg AmbientField.StageMaps.main.out home)
  have paid := HomeReady.ready.pack
  have sky : f.sky.val = sunrise := (congrArg Prod.fst air).trans (Vacuum.clear paid)
  have env : f.air.r.val = ReturnCalibration.env Home.address.1 := congrArg Prod.snd air
  have clear : Clear f.sky.val f.air.r.val := by
    rw [sky, env]
    exact quiet_clear paid
  refine ⟨sky, wall, ?_⟩
  intro a b g r disc test
  -- Given a probe, let each module respond at these base conditions.
  let x := toSky Home.address.1
  change (f.feed.val, f.envWall.val) = x at home
  rw [home]
  have eligible : AmbientField.StageMaps.main.Ok x := home ▸ hv.air.1
  let dry := ControllerOperation.Main.dryFilm m f
  have baked := ControllerOperation.Main.DryLaw.base hv hh.literal (q.v hv)
  let s r := AmbientField.trend (AssayBounds.narrow r)
  let d r := dry.push f.sky.val (s r).1
  let b' r := Engine.run.push (f.brush.r.val, f.air.r.val) ((d r).2, (s r).2)
  have first r : AmbientField.StageMaps.main.At (x, input r) ((f.sky.val, f.air.r.val), s r) :=
    ⟨eligible, Prod.ext air.symm rfl⟩
  let y r : Dot ControllerOperation.Main.Out.X := (ControllerOperation.Main.FilmOut f, d r)
  have written r : dry.At (f.sky.val, (s r).1) (y r) :=
    ⟨baked.1, Prod.ext baked.2 rfl⟩
  have last r : Engine.run.At ⦗(y r).r, (f.air.r.val, (s r).2)⦘ (f.burn.val, b' r) :=
    ⟨hv.burn.1, Prod.ext (by have h := Arrow.At.val hv.burn; exact h) rfl⟩
  have spun : WakeConstruction.Spin m.main f.z.val (f.sky.val, (s r).1) (f.land2.val, 0) 0
      (y r).l (y r).r := by
    rw [← (written r).2]
    exact ControllerOperation.Main.DryLaw.spin hv hh.literal (q.v hv)
  refine ⟨(s r).1, (s r).2, (d r).1, (d r).2, b' r, first r, spun, last r, ?_⟩
  -- Reduce the bill to a single mode.
  refine by_modes test (fun r => Bill a b g (d r).1 (b' r)) ?_ ?_
  · intro u v p₁ p₂
    have e : s (u + v) = s u + s v := push_add AmbientField.Stage.mainReg (first u).1 (input_add u v)
    have h : d (u + v) = d u + d v := push_add
      (ControllerOperation.Main.DryLaw.reg ..) baked.1 (congrArg Prod.fst e)
    have h' : b' (u + v) = b' u + b' v :=
      push_add Pace.reg (last u).1 (by rw [h, e]; rfl)
    rw [h, h']
    exact p₁.add p₂ disc.lower
  · intro γ v w price r val
    exact passage AmbientField.WindLine.handoff (written r) (last r) clear (solo disc w price val)

end
end StableCascade.ActivationMemory

end OAI.MathematicalPhysics.NavierStokes
