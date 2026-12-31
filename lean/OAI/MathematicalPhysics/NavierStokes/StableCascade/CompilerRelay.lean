module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Feedback
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Crate
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.BoxTheory
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Lights
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Palette
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.PassingThemToVariations
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
import OAI.Analysis.Calculus.JetBounds.Taylor


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

namespace StableCascade

open Analysis.AsymptoticField Set
open scoped FastVector FastNormed

/-! ## Feedback contracts -/

namespace Feedback

open LocalizedVorticity LocalizedVorticity.SDK Filter
open scoped LocalizedVorticity.Finance ContDiff

section
variable {c : LocalizedVorticity.Caps}
  {S : LocalizedVorticity.MotionSchedule} {J : ℝ → LocalizedVorticity.VF}

/-! ### Packet invoice -/

variable [c.Funds]

variable {E : ℝ} {f : LocalizedVorticity.VF}

/-- Weak input price to full feedback order. Besides all-order
bounds at shrinking pitch, we need the regularized price at a
fixed spatial scale, for *this* order. -/
lemma jets (h : Shield.ProxyLaw c) {A : ℝ} (hf : SpatiallyPeriodic 0 c.L f)
    (ha : LocalizedVorticity.WeakSize c.L f A) (hn : 0 ≤ A) :
      LocalizedVorticity.Jets 1000200 (c.E0 * A) (c.project f) := by
  have hscale : 1 ≤ c.E0 ^ (1e-20 : ℝ) := by pay []
  exact ((((h.jet hf ha _).lower 1).scale hscale).shrink (by pay [])).weaken (by pay [hn])

lemma bill (h : Shield.ProxyLaw c) (he : c.Allows E) (hf : SpatiallyPeriodic ∞ c.L f)
    (hl : c.Light E f) : PaceBill c E (c.project f) where
  gev k := (h.jet (hf.of_le (by simp)) hl.weak k).weaken (by pay [he.1])
  jets := (jets h (hf.of_le (by simp)) hl.weak (by pay [he.1])).weaken (by pay [he.1])

/-! ### Realizing the cadence -/

open CavityDisplay.BoxTheory in
lemma rule [KernelTheory] (hc : Cadence c S J) :
    ∀ t x, send c S J t x = reVec ℂ (emit c S J t x) := by
  let w := S.J.indicator J
  have hw : CavityDisplay.Signal c.L w :=
    signal_right (by pay []) hc.reg fun _ ht => by
      obtain ⟨g, hg, lim⟩ := hc.limit _ ht
      exact ⟨_, hg, lim 0⟩
  have witness : ∃ F : Fax c, ∀ t x, F t x = reVec ℂ (emit c S J t x) := by
    have hp : 0 < c.proxyRad := by pay []
    refine ⟨CavityDisplay.shelf c.L c.proxyRad _ (fun t x => reVec ℂ (w t x)), fun t x => ?_⟩
    rw [shelf_eq hp (by pay []) (signal_re hw), box_re hp (by pay []) (hw.continuous t)]
    dsimp only [w]
    by_cases ht : t ∈ S.J
    · rw [indicator_of_mem ht, emit_mem ht]
      rfl
    rw [indicator_of_notMem ht, emit_notMem ht, box_zero]
  exact Classical.epsilon_spec witness

variable (proxy : Shield.ProxyLaw c) {e : LocalizedVorticity.Env}
include proxy

lemma signal (he : c.Allows E) (h : LocalizedVorticity.Radiant c E S e J) :
    Signal c E (emit c S J) where
  bill t := by
    by_cases ht : t ∈ S.J
    · rw [emit_mem ht]
      have hi := Ico_subset_Icc_self ht
      exact bill proxy he (h.reg.slice _ hi) (h.through _ hi)
    rw [emit_notMem ht]
    have pp : 0 ≤ price c E := by pay [he.1]
    exact ⟨fun _ _ _ => JetBoundAt.zero.weaken pp, fun _ _ => JetBoundAt.zero.weaken pp⟩
  valid := Caps.Proxy.indicator_Ico ((proxy.valid he.1 h).mono Ico_subset_Icc_self)

lemma compare [KernelTheory] {K : ℝ → LocalizedVorticity.VF}
    {t δ : ℝ} (hj : Cadence c S J) (hk : Cadence c S K)
    (hd : 0 ≤ δ) (hle : t ∈ S.J → LocalizedVorticity.SupLe (J t - K t) δ) :
    ‖send c S J t - send c S K t‖ ≤ c.V * δ := by
  let f := emit c S J t - emit c S K t
  have eq : ⇑(send c S J t - send c S K t) = fun x => reVec ℂ (f x) := by
    funext x
    rw [SolX.sub_apply, rule hj, rule hk, ← map_sub]
    rfl
  rw [SolX.norm_le_iff, eq]
  apply LocalizedVorticity.jet_reVF
  dsimp only [f]
  by_cases ht : t ∈ S.J
  · have hi := Ico_subset_Icc_self ht
    have pj := (hj.reg.slice _ hi).of_le (show 0 ≤ _ by simp)
    have pk := (hk.reg.slice _ hi).of_le (show 0 ≤ _ by simp)
    rw [emit_mem ht, emit_mem ht, ← proxy.sub pj pk]
    exact (jets proxy (pj.sub pk) (WeakSize.of_sup (by pay []) (hle ht))
      (by pay [hd])).weaken (by pay [hd])
  rw [emit_notMem ht, emit_notMem ht, sub_self]
  exact fun _ _ => JetBoundAt.zero.weaken (by pay [hd])

variable [KernelTheory]

lemma valid : Kit c where
  bill := bill proxy
  signal := signal proxy
  reveal {E S e J} he h hr := by
    have hc := cadence h.toTrajectory
    refine ⟨?_, SmTime.norm_le_iff.mpr (fun t => SolX.norm_le_iff.mpr ?_)⟩
    · intro t x
      rw [rule hc]
      symm
      apply ofRealVec_reVec
      by_cases ht : t ∈ S.J
      · rw [emit_mem ht, Caps.project, Pi.sub_apply, map_sub,
          (hr _ ht).bs _ x, (hr _ ht).bs _ x, sub_self]
      rw [emit_notMem ht, Pi.zero_apply, map_zero]
    rw [funext (rule hc t)]
    exact LocalizedVorticity.jet_reVF ((signal proxy he h).bill t).jets
  test {m E S e J} h hJ t _ := by
    by_cases ht : t ∈ S.J
    · simp_rw [emit_mem ht]
      have hi := Ico_subset_Icc_self ht
      exact proxy.test_slice h hi (hJ _ ht)
    simp_rw [emit_notMem ht]
    exact TestVF.zero
  rule := rule
  inside {S J t} hc ht := by
    let y := fun x => reVec ℂ (J t x)
    change _ = CavityDisplay.box c.L c.proxyRad y
    dsimp only [y]
    funext x
    rw [rule hc, emit_mem ht,
      CavityDisplay.BoxTheory.box_re (by pay []) (by pay [])
        (hc.reg.slice _ (Ico_subset_Icc_self ht)).continuous]
    rfl
  compare := compare proxy

end

open MemoryGeometry

public theorem granted [KernelTheory] : WStep (Rental.Sound Crate) (: Granted) := by
  filter_upwards
  intros
  constructor
  filter_upwards [Rental.Sound.funds, Crate.library] with i funds shield ph
  have := funds ph
  exact valid (shield ph).proxy

end Feedback

namespace Aura

open CapsuleExposure Concert MemoryGeometry LocalizedVorticity RegularStages
open ResponseSwitch (Phase)
open scoped LocalizedVorticity.Finance

section
variable [Scale] [s : Params]

/-! ## Higher-order price -/

section

variable {i : ℕ} {c : LocalizedVorticity.Caps} {m : Movement}
  {S : LocalizedVorticity.MotionSchedule} {b : Bell.raw i}
  {g : Prop} {J : ℝ → LocalizedVorticity.VF}

public lemma Paid.cadence (h : Paid c m S b g J) : Feedback.Cadence c S J :=
  let ⟨_, _, _, r, _⟩ := h.radiant
  Feedback.cadence r.toTrajectory

lemma Paid.order [c.Funds] (h : Paid c m S b g J) (kit : Feedback.Kit c)
    {r : ℝ} (hr : 0 < r) (hp : r ≤ Feedback.pitch c) (k : ℕ) :
    ‖(Feedback.send c S J).order k‖ ≤ SolX.fee k r := by
  obtain ⟨E, _, he, L, _⟩ := h.radiant
  refine SmTime.norm_le_iff.mpr fun t => SolX.norm_le_iff.mpr ?_
  change JetBoundOn _ _ _ (Feedback.send c S J t) _ _
  rw [funext (kit.rule h.cadence t)]
  have j := LocalizedVorticity.jet_reVF (((kit.signal he L).bill t).gev k)
  exact fun _ hx => (SolX.fee_jet hr ((j.shrink hp).weaken
    (by pay [he.1] : Feedback.price c E ≤ 1) _ hx)).weaken (mul_one _).le

end

variable [Rental] {p : Phase} {m : Movement}
  {S : RepresentativeSequence LocalizedVorticity.MotionSchedule} {w : (Weather p).X}
    {f : Fax.X} {v : ∀ i, Bell.raw i} {J : RepresentativeSequence (ℝ → LocalizedVorticity.VF)}

public theorem Note.orderly [Rental.Sound] [Feedback.Granted] [Root.TunedTable]
    (h : Note p m S w f v J) (k : ℕ) :
    (fun i => (Feedback.send (Rental.caps p i) (S i) (J i)).order k) ≼ scalePower (s.B 500 * k) := by
  apply (AmbientField.high_fee k).mono
  filter_upwards [h.paid, Feedback.Granted.grants, Rental.Sound.funds, Root.TunedTable.tuned]
    with i hi kit fund tune
  rw [Real.norm_of_nonneg (SolX.fee_pos _ _).le]
  have hp : AmbientField.radiusHigh i ≤ Feedback.pitch (Rental.caps p i) := by
    cases p <;> weave
  have := fund p
  exact hi.order (kit p) (scalePower_pos ..) hp k

open Movement

/-- A report produced by a note in the indicated movement (no
linkage to its surroundings required). -/
@[expose] public def Voice (p : Phase) (m : Movement) (f : Fax.X) : Prop :=
  ∃ S w v J, Note p m S w f v J ∧
    Ev i, (S i).a = start p m ∧ (S i).b = finish p m

theorem Voice.blend [Rental.Sound] [Feedback.Granted] [Root.TunedTable]
    (h : Voice p m f) : AmbientField.Blend f := by
  obtain ⟨_, _, _, _, h, _⟩ := h
  exact ⟨_, h.emits, 0, fun k => by rw [zero_add]; exact h.orderly k⟩

public theorem Voice.off [Feedback.Granted] (h : Voice p m f) {t : Hyper ℝ}
    (ht : t ∉ Ico (Hyper.std (start p m)) (Hyper.std (finish p m))) :
    SmTime.trace f t = 0 := by
  rw [← t.mk_seq] at ht
  have ht' : Ev i, t.seq i ∉ slot p m := holds_not.mpr (mt ExchangeMoments.raw_Ico.mpr ht)
  obtain ⟨S, _, _, _, h, len⟩ := h
  refine (SmTime.trace_at h.emits t.mk_seq).eq (Represents.zero.congr ?_)
  filter_upwards [h.paid, ht', Feedback.Granted.grants, len] with i hi hti kit len
  have he : (S i).J = slot p m := congrArg₂ Ico len.1 len.2
  exact ((kit p).off hi.cadence (he.symm ▸ hti)).symm

theorem CanPlay.voice (h : CanPlay p m S w f)
    (l : Ev i, (S i).a = start p m ∧ (S i).b = finish p m) :
    Voice p m f := by
  obtain ⟨_, hr⟩ := exists_represents (velocity p w)
  obtain ⟨_, hj⟩ := h _ hr
  exact ⟨_, _, _, _, hj, l⟩

section
wvariable Grimoire.Sound Ear

theorem enter {x} (h : (Gates.enter .early).Ok x) :
    Voice .early .entry ((Gates.enter .early).out x) :=
  (Ear.arch _ h).voice (Grimoire.Sound.sound.mono fun _ g =>
    ⟨g.arch.paid.1, g.arch.paid.2.1⟩)

theorem flash {s x} (h : (Gates.flash p s).Ok x) :
    Voice p .forge ((Gates.flash p s).out x) :=
  (Ear.forge p _ _ h).voice (Grimoire.Sound.sound.mono fun _ g =>
    let paid := (g.forge p).paid
    ⟨paid.1.trans (by cases p <;> rfl), paid.2.1.trans (by cases p <;> rfl)⟩)

end

open WakeConstruction

section
wvariable Album.Paid WriterNote

theorem writer {x} (h : Palette.run.Ok x) :
    Voice .early .exit (Palette.run.out x).1 := by
  obtain ⟨_, hr⟩ := exists_represents x.1.1
  obtain ⟨_, hj, _⟩ := WriterNote.writes _ h _ hr
  exact ⟨_, _, _, _, hj, Album.Paid.mounts.mono fun _ g =>
    ⟨g.solves.paid.1, g.solves.paid.2.1⟩⟩

end

/-! ### Timing lifted to tangents -/

open Filter Topology
open scoped FastCol

theorem voice_timing [Feedback.Granted] {A B : VS} {g : A ⇝ B} {L : ℝ}
    (hg : g.Reg L) (π : B.X →L[𝓡] Fax.X)
    (H : ∀ x, g.Ok x → Voice p m (π (g.out x))) {x y} (hx : g.At x y) :
    Timed (Hyper.std (start p m)) (Hyper.std (finish p m)) (π y.val, π y.vel) := by
  obtain ⟨hx, rfl⟩ := hx
  refine ⟨fun {t} => (H _ hx).off, fun {t} ht => ?_⟩
  exact isClosed_singleton.closure_subset (AmbientField.push_closure hg
    ((MCad.eval t).comp (SmTime.trace.comp π)) (· = 0)
    (by rintro a _ _ rfl rfl; simp) (fun _ ok => (H _ ok).off ht) hx x.vel)

end

open WakeConstruction Concert.Movement

public theorem clipped :
    WStep (Feedback.Granted Grimoire.Sound Ear CapsuleExposure.Regular) (: Clipped) := by
  filter_upwards
  intros
  constructor
  case main =>
    intro x y h
    simpa only [start, finish, Hyper.std_ofScientific] using!
      voice_timing (Regular.enter _).reg (.id ..) (fun _ => enter) h
  case minusFlash | mainFlash =>
    intro s x y h
    simpa only [start, finish, Hyper.std_ofScientific] using!
      voice_timing (Regular.flash ..).reg (.id ..) (fun _ => flash) h

public theorem coda : WStep (Feedback.Granted Album.Paid WriterNote Cheap) (: Coda) := by
  filter_upwards
  intros
  constructor
  intro x y h
  rw [show (0.18 : Hyper ℝ) = 0.180 by norm_num]
  simpa only [start, finish, Hyper.std_ofScientific] using!
    voice_timing Cheap.reg (.fst ..) (fun _ => writer) h

/-! ## Interior velocity

The vorticity in a raw note is eligible as source throughout
the writer region. The movement occupies a small part of the
whole Game; one needs control only on its own time slab.
-/

open PhysicalCascade

section
variable [Scale] [p : Params] [Rental] [Almanac]

section

variable {i : ℕ} [(Root.system i).Tuned]

omit [Rental] [Almanac] p [(Root.system i).Tuned] in
lemma alive {t} (ht : t ∈ Icc 0.13 0.18) : t ∈ wakes i := by
  have tend : 1 ≤ lastTime i := (Age.R.good i).one_lt_last.le
  exact ⟨ht.1, ht.2.trans ((by norm_num : (0.18 : ℝ) ≤ 1).trans tend)⟩

local notation "c" => Rental.caps Phase.early i

variable [Stamped i]

lemma far {t} (ht : t ∈ Icc 0.13 0.18) {x} (hd : D i t x ≤ 0.2) :
    (c).outer + 4 ≤ ‖x‖ := by
  have h : t ≤ 0.30 + (cash 210 i)⁻¹ :=
    ht.2.trans (le_add_of_le_of_nonneg (by norm_num) (by weave))
  rw [Stamped.rounds (alive ht) h, halo, max_le_iff, min_le_iff] at hd
  have d : 1 ≤ ‖x‖ / dRad i := by
    rcases hd.2 with h' | h'
    · norm_num at h'
    · linarith only [h']
  exact le_trans (by weave : (c).outer + 4 ≤ dRad i)
    ((one_le_div (show 0 < dRad i by weave)).mp d)

lemma Paid.donor {m S b g J}
    (h : Paid (i := i) (c) m S b g J) (kit : Feedback.Kit (c))
    {t} (ht : t ∈ Icc 0.13 0.18) (hJ : t ∈ S.J) :
    CavityDisplay.Donor i 1 (chilly 0.01 i) t (CavityDisplay.writerRad i)
      (LocalizedVorticity.reVF (J t)) (Feedback.send (c) S J t) := by
  obtain ⟨E, _, he, r, _⟩ := h.radiant
  have hi := Ico_subset_Icc_self hJ
  have reg := r.reg.slice _ hi
  refine
    { time := alive ht
      radius := Or.inl ⟨rfl, ht.2⟩
      reg := (reVec ℂ).contDiff.comp (reg.smooth.of_le (by norm_cast))
      sol := LocalizedVorticity.reVF_divg reg.smooth (r.div t hi)
      bound := fun x => (norm_reVec_le _).trans
        (((r.through _ hi).size x).trans (by weave [he.1]))
      tail := ?_
      proxy := kit.inside h.cadence hJ }
  · intro x hx hd
    have hm : x ∈ perBox (c).L :=
      ball_subset_perBox _ <| mem_ball_zero_iff.mpr
        (lt_of_le_of_lt hx (by weave))
    refine (norm_reVec_le _).trans ((r.tail _ hi _ hm (far ht hd)).trans ?_)
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (by weave)

end

variable [HarmonicTransfer.Guard.Rooms] [CavityDisplay.Lights]
  [Root.TunedTable] [Classic] [Feedback.Granted]

lemma Voice.glows {m f} (h : Voice .early m f) : CavityDisplay.Glows f := by
  obtain ⟨S, w, v, J, h, len⟩ := h
  refine CavityDisplay.Lights.issue h.emits (PolyGrowth.const (1 : ℝ))
    (rapid_chilly (by norm_num : (0 : ℝ) < 0.01)) ?_
  filter_upwards [len, h.paid, Root.TunedTable.tuned, Classic.good,
    Feedback.Granted.grants] with i hl hi tune stamp kit
  intro t
  by_cases ht : t ∈ (S i).J
  · refine Or.inr ⟨_, _, hi.donor (kit _) ?_ ht⟩
    exact ⟨le_trans (by rw [hl.1]; cases m <;> norm_num [Movement.start]) ht.1,
      ht.2.le.trans (by rw [hl.2]; cases m <;> norm_num [Movement.start, Movement.finish])⟩
  · exact Or.inl ((kit _).off hi.cadence ht)

end

public theorem mainLight [NearlyInternal.ColKernelTheory] :
    WStep (Ear Grimoire.Sound WriterNote Album.Paid Root.TunedTable Rental.Sound
      Feedback.Granted Classic CavityDisplay.Lights EngineLight) (: MainLight) := by
  filter_upwards
  intros
  constructor
  intro _ _ _ _ _ hx hy hz hw
  have a := enter hx
  have b := flash hy
  have c := writer hz
  have d := EngineLight.burn hw
  exact ⟨((a.blend.add b.blend).add c.blend).add d.1,
    ((a.glows.add b.glows).add c.glows).add d.2⟩

/-! ## Films and their variations -/

open AmbientField CavityDisplay

section
wvariable Running MainLight

omit [Running] in
theorem film {m f} (hf : Valid m f) : Blend f.main.val ∧ Glows f.main.val := by
  rw [← hf.main.val]
  let sum := f.enter2.val + f.flash2.val + f.brush.val.1 + f.burn.val
  change Blend sum ∧ Glows sum
  unfold sum
  rw [← hf.enter2.val, ← hf.flash2.val, ← hf.brush.val, ← hf.burn.val]
  exact MainLight.lit hf.enter2.ok hf.flash2.ok hf.brush.ok hf.burn.ok

theorem variation [NearlyInternal.ColKernelTheory]
    [HarmonicTransfer.FarApart] {m f} (hf : Valid m f) :
    Blend f.main.vel ∧ Glows f.main.vel := by
  have x := (Running.offers m).main
  rw [← (x.hit hf).vel]
  exact Glows.push x.reg (fun y h => film (x.playable.spec (.rest y) h).1) (x.hit hf).ok _

end

public theorem filmStep [NearlyInternal.ColKernelTheory] :
    WStep (HarmonicTransfer.FarApart Running MainLight) (BlendLaw : LightLaw) := by
  filter_upwards
  intros
  exact ⟨⟨fun hf => ⟨(film hf).1, (variation hf).1⟩⟩,
    ⟨fun hf => ⟨(film hf).2, (variation hf).2⟩⟩⟩

end Aura
end StableCascade

end OAI.MathematicalPhysics.NavierStokes
