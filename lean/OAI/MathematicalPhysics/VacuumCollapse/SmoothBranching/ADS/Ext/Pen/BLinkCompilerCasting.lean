module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerEquations
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerEchobox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerHelmet

/-!
# Compiling the pen

We assemble correctness from the glint of the pre-grammar, Armor
and Kiln supplies, and the focus apparatus.

* Static assertions for the pilots follow from being primed.
* Hard and mask in the pre-grammar pass the peeling tests
  (using glint). Hence this gives fine inputs (using Armor).
* In return the Armor recipes ring at each address, and give
  gilded seeds. Thus we can use the echo box argument (including
  crossing) to open the grammar to these axes.
* Thermalization does the same on the tile axis.
* Thus we have vacuum closure and optical tint, as well as the
  bonuses. The rig hence gives an engine for the score.

See ADS bchirp, breact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open DSL ZoomCalc
open Score (Cases Board)
open Axis

section

variable [Zoom] {s : Staff}

/-! ## Static assertions -/

section
variable {k : Key} {p : Snap s K}
namespace Hornet.Primed
variable {i : Type} [Finite i] {H : Hornet i} {kind ct} (h : H.Primed k p kind ct)
include h

theorem certified [Axis.Theory] [ClockTheory] [FocusTheory] {r : K4 → K4 → Prop}
    (hr : kind ≠ .tile → ∀ x y, p.Read ct x y → r x y) :
    Certified k p r (H.pilot k p kind) where
  ok hΛ := h.pilotOK hΛ (fun _ _ hs _ hf => Focus.admit_guard_mono hf hs) le_rfl (k.pos _) le_rfl
  contractsOn hΛ hw hs :=
    ⟨_, h.contractsOn hΛ hw fun ne _ _ rxy hx => hs _ hx _ (hr ne _ _ rxy)⟩
  local_op hf hx hs :=
    have v := h.reads hf hx (fun ne y rxy => hs y (hr ne _ _ rxy))
    ⟨fun t => (v t).1, fun t => (v t).2⟩
  sane hy := Plan.basic_of_sane hy
  supported hf hx := h.off_area hf hx
  gw :=
    ⟨fun ⟨b, w⟩ => ⟨w, b.symm, b.negative, b.regular⟩,
     fun ⟨w, b⟩ => ⟨h.weather _ b.regular b.symm b.negative w, w⟩⟩
  linear _ := Focus.linear_guard
  secures hg hw hi := FocusTheory.secures hi (Which.wide _ hw) hg.2 hg.1.symm hg.1.regular h.align

theorem recovers [Axis.Theory] {U : Set K4} {t seed}
    (hw : Avg.Wide (k.w 0) U) (hp : H.Pale U seed t) :
    Recovers k (H.pilot k p kind) U t seed := by
  intro _ _ _ hg hy _ hf he hs hb hd
  exact h.recover hw hg.1 hy hf hs hb he hp le_rfl hd

end Hornet.Primed

theorem Device.Well.pale {ct cm f d u seed U t}
    (he : (p.assembled k).Well ct cm f d u seed)
    (h : Armor.Jacket k p)
    (hf : p.Periodic f.trial) (hu : p.Periodic u)
    (hp : ∀ x ∈ U, p.Pale (t + k.w 900000) u d x) :
    (Armor.hard k p ct cm).Pale U seed t := by
  induction he with
  | zero => exact (h.h_primed ct cm).pale_zero fun _ _ hx => (hp _ hx).clean
  | add _ _ ha hb => exact ha.add hb
  | write ht =>
    exact fun κ hk w hw z hz hx => h.pale ct cm ht hf hu κ hk w hw z hz (hp _ hx)

theorem assembled_static [Axis.Theory] [ClockTheory] [FocusTheory]
    (h : Armor.Jacket k p) (u : (Kiln.hornet k p).Primed k p .tile 0) :
    Static k p (p.assembled k) where
  hard ct cm := (h.h_primed ct cm).certified fun _ _ _ => id
  mask ct := (h.m_primed ct).certified fun _ _ _ => id
  tile := u.certified fun he => (he rfl).elim
  hard_away {ct cm _ _} hf hx :=
    Plan.Basic.off (m := (Armor.hard k p ct cm).plan) hf
      (fun _ _ ⟨_, _, e, _, _, foot⟩ => hx ⟨e, foot.maskFoot⟩)
  mask_away {ct _ _} hf hx :=
    Plan.Basic.off (m := (Armor.mask k p ct).plan) hf (fun _ _ => hx)
  tile_away hf hx :=
    Plan.Basic.off (m := (Kiln.hornet k p).plan) hf (fun _ _ hx' => hx (Kiln.flag_face hx'))
  hard_recovers hw hu hf hp he := (h.h_primed ..).recovers hw (he.pale h hf hu hp)
  mask_recovers ct _ _ hw hc :=
    (h.m_primed ct).recovers hw ((h.m_primed ct).pale_zero fun _ => hc)
  tile_recovers _ hw := u.recovers hw (u.pale_zero fun he => (he rfl).elim)
  base hn _ _ _ _ := h.base _ _ _ _ hn
  flare hn _ _ _ _ := h.flare _ _ _ _ hn
  foot _ hb := Armor.page_foot hb
  record hn hf hl _ := h.record _ hn hf hl

theorem Equations.static [Chief] [Equations] [Axis.Theory] [ClockTheory] [FocusTheory]
    [Armor.Theory] [Kiln.Theory]
    (hp : p.Ready k) : Static k p (p.device k) := by
  rw [device]
  exact assembled_static (Armor.Theory.jacket hp) (Kiln.Theory.primed hp)

end

/-! ## Armor as echo box -/

variable {t : Tune} {σ β ρ : Type}
  {r : Rig t σ β ρ s} {a : Setup t σ β ρ s}
  {B : Board t σ β ρ}

theorem Address.Fit.hits {I : Address s} {b θ q} (hf : I.Fit r b θ q) :
    (r.snap b).fit I.wing ((r.snap b).hit I.wing q)
      (θ r.seat.tile 0) (θ r.seat.mask 0) q :=
  ⟨rfl, hf.tile, hf.mask⟩

namespace Rig
open Armor

open Classical in
private def barePulse (h : Label) (d : Pixel KC) :=
  if h.Vertex then d.along else d.virtual

private theorem barePulse_tone (h : Label) (d : Pixel KC) (c) :
    oscillate d h c = ((barePulse h d).shift 1).tone c c⁻¹ := by
  rw [Bell.shift_one, barePulse, oscillate]
  split
  · rfl
  · exact (Bell.virtual_tone ..).symm

private def hardPlate (r : Rig t σ β ρ s) (a : Setup t σ β ρ s)
    (e : Bool) (i : s.Lane) (h : Label) (x : Cases β ρ × Spot) : Plate where
  pulse := barePulse h (hPixel (r.snap x.1) e i h x.2)
  lamp o := if o = e then hLamp a.mill i h else 0

private def maskPlate (r : Rig t σ β ρ s) (a : Setup t σ β ρ s)
    (e : Bool) (x : Cases β ρ × Spot) : Plate where
  pulse := (mPixel (r.snap x.1) e x.2).along
  lamp o := if o = e then mLamp a.mill else 0

namespace Sound
variable [Finite ρ] [Armor.Theory]
    (sr : r.Sound a B)
include sr

theorem jacket (b) : Jacket r.key (r.snap b) :=
  Armor.Theory.jacket (sr.ready b)

theorem jewelry : Jewelry r.snap a.mill :=
  Armor.Theory.jewelry sr.ready sr.mill

section
variable {e : Bool} {i : s.Lane} {h : Label}
    (hh : (Address.hard e i h).Eligible a.mill.tests)
include hh

private theorem hard_lacquer :
    Lacquer r (.hard e i h) (hardPlate r a e i h) where
  linear x := by
    unfold hardPlate
    change (barePulse _ _).Linear
    unfold barePulse
    split
    · exact Pixel.linear_along _
    · exact Pixel.linear_virtual _
  silent hv x := by
    simp only [hardPlate, barePulse, ite_eq_right (show ¬ h.Vertex from hv)]
    exact ⟨rfl, rfl⟩
  emboss G := by
    have hp := sr.jewelry.hard hh.2.1 hh.2.2 G
    simp only [hardPlate, barePulse]
    by_cases hv : h.Vertex
    · simp only [ite_eq_left hv]
      exact hp.along hv
    · simp only [ite_eq_right hv]
      exact hp.virtual hv
  lamp G _ := G.const _

private theorem hard_ringing (b θ) :
    Ringing r (.hard e i h) (hardPlate r a e i h) b θ (r.hard b θ) where
  unit := ⟨h.band, rfl, rfl⟩
  strike {κ} hk := by
    rcases show κ = h.band from hk with rfl
    have j := sr.jacket b
    have ha : Active (r.snap b).mill.tests h := by rw [sr.mill]; exact ⟨hh.2.1, hh.1⟩
    let ct := θ r.seat.tile 0
    let cm := θ r.seat.mask 0
    refine ⟨(hButton (r.snap b) ct cm h.band).pulse, hCut _ cm e i, {
      op := (Armor.hard_op _ _ _ _ · h.band)
      law := j.h_law ct cm h.whole_band
      on_ := j.h_on ct cm e ha hh.2.2
      allows hf := h_allows hf.hits hf.face
      box _ := h_box
      pulse hf := (j.h_pulse ha hh.2.2 hf.hits hf.face).trans (barePulse_tone ..)
      lamp := ?_
    }⟩
    intro q hf o
    have l := j.h_light ha hh.2.2 hf.hits hf.face o
    rw [sr.mill] at l
    erw [Address.tilt, mul_one]
    exact l

end

theorem hard_echo (e i h) (hh : (Address.hard e i h).Eligible a.mill.tests) :
    (Address.hard e i h).Echo r r.hard :=
  ⟨_, sr.hard_lacquer hh, sr.hard_ringing hh⟩

private theorem mask_lacquer (e) :
    Lacquer r (.mask e) (maskPlate r a e) where
  linear _ := Pixel.linear_along _
  silent hv := False.elim hv
  emboss G := (sr.jewelry.mask G).along trivial
  lamp G _ := G.const _

private theorem mask_ringing (e b θ) :
    Ringing r (.mask e) (maskPlate r a e) b θ (r.mask b θ) where
  unit := by
    refine ⟨(fun _ => 1), (mPlan_has r.key (r.snap b) _ _).mpr ?_, ?_⟩
    · exact ⟨one_ne_zero, IntK.one, Price.one.mono (neg_nonpos.mpr (r.key.pos _).le)⟩
    · rw [Address.tilt, KC.ofK_one, inv_one]
  strike {κ} hk := by
    have j := sr.jacket b
    let ct := θ r.seat.tile 0
    change (mPlan r.key (r.snap b) ct).Has κ at hk
    have ha := (mPlan_has ..).mp hk
    refine ⟨(mButton (r.snap b) ct κ).pulse, mCut e, {
      op := (Armor.mask_op _ _ _ · κ)
      law := j.m_law ct hk.1
      on_ := j.m_on ct e ha
      allows hf := m_allows hf.tile hf.face
      box _ := m_box
      pulse hf := by
        rw [Address.siren, inv_one, Pulse.tone_one]
        exact j.m_pulse ha hf.tile hf.face
      lamp := ?_
    }⟩
    intro q hf o
    have l := j.m_light ha hf.tile hf.face o
    rw [sr.mill] at l
    refine l.trans ?_
    change (if o = e then _ else _) = (if o = e then _ else _) * _
    split
    · exact div_eq_mul_inv ..
    · exact (zero_mul _).symm

theorem mask_echo (e) :
    (Address.mask e).Echo r r.mask :=
  ⟨_, sr.mask_lacquer e, sr.mask_ringing e⟩

end Sound
end Rig

/-! ## Gilded seeds -/

section
variable [Chief] [Equations]

theorem Device.Well.slices {k : Key} {p : Snap s K} {ct cm f d u seed}
    (he : (p.device k).Well ct cm f d u seed)
    (h : Armor.Jacket k p)
    (hf : p.Periodic f.trial) (hu : p.Periodic u) :
    (Armor.hard k p ct cm).plan.Sliced seed := by
  induction he with
  | zero => exact Plan.Sliced.zero
  | add _ _ ha hb =>
    simpa only [zero_sub, sub_neg_eq_add] using ha.sub (Plan.Sliced.zero.sub hb)
  | write ht =>
    rw [Equations.write]
    exact h.sliced ct cm ht hf hu d

namespace Rig

theorem nibEntry_value (p : Pigment t β ρ) (n : Nib s) (j i k b θ x) :
    (r.nibEntry p n j i k).slice b (θ, x) =
      Armor.write (r.snap b) (θ r.seat.tile 0) (θ r.seat.mask 0)
        (r.veil b θ) r.drum (p b θ) n j (θ r.seat.hard, x) i k := by
  rw [← Equations.write r.key]
  rfl

theorem Permitted.starter [Finite ρ] [Armor.Theory] {p}
    (h : r.Permitted a B.D p) (sr : r.Sound a B) :
    r.Starter a B.D r.hard p where
  permitted := h
  lit _ _ i k := by
    rw [Address.lit_iff]
    intro b θ x hne
    rw [nibEntry_value] at hne
    exact Armor.write_foot (fun e => hne (congrArg (fun z => z i k) e))
  start {n j} hn _ i k F := by
    refine ⟨_, sr.jewelry.ribbon_gold hn.1 F i k, ?_⟩
    intro b θ q hf
    rw [nibEntry_value]
    exact congrArg (fun z => z i k) ((sr.jacket b).read hn.1
      (sr.veiled.trial.periodic b θ) (h.legible.periodic b θ) hf.hits hf.face _ _ _)
  sliced {d} _ b θ := by
    rw [h.legible.focus_emit sr.veiled]
    exact Device.Well.slices (.emit ..) (sr.jacket b)
      (sr.veiled.trial.periodic b θ) (h.legible.periodic b θ)

end Rig
end

/-! ## Screening -/

namespace Rig

/-- Situation after applying the helmet construction. -/
structure Casting (r : Rig t σ β ρ s) (a : Setup t σ β ρ s)
    (B : Board t σ β ρ) (G J : B.Page) : Prop where
  slow : r.Slow a B J
  fast : B.At (Set.Iio r.seat.packet) G
  perk : r.Perk a B G J
  glint : r.Glint a B.D (B.read G)

namespace Casting

variable {G J : B.Page} (c : r.Casting a B G J)
    {d : MI σ} {y : Sheet β t.key ρ}
include c

theorem stable (d) (hd : d ∈ B.D) : Hull.Stable (B.read G d) :=
  (c.fast.stage c.slow.ok).sound.stable hd

variable [Finite ρ]

theorem reg (hd : d ∈ B.D) (hy : B.read G d y) (n : t.Note) (b θ) :
    UniformZ B.w (Clocks.focus n (y.slice b) θ) :=
  UniformZ.focus_slice (c.fast.vigil_read.uniform hd hy b.1) n θ

section
variable [SpotTheory]

theorem revealsH [FourierTheory] (hd : d ∈ B.D) (hy : B.read G d y)
    (ho : ∀ b, Clocks.Only r.seat.hard (y b)) :
    r.RevealsH a.mill.tests y :=
  let ⟨_, hg⟩ := c.glint d hd
  hg.revealsH c.slow.sound hy ho

theorem revealsM (hd : d ∈ B.D) (hy : B.read G d y)
    (ho : ∀ b, Clocks.Only r.seat.mask (y b)) :
    r.RevealsM y :=
  let ⟨_, hg⟩ := c.glint d hd
  hg.revealsM c.slow.sound hy ho

variable [FourierTheory]

theorem peel [IntegrationTheory] : r.Peel B G where
  hard hd hy ho b θ h :=
    have v := c.revealsH hd hy ho
    ⟨v.repeats.across b θ h.band, fun e i _ => v.peel b θ h e i⟩
  period hd hy ho := (c.revealsH hd hy ho).repeats
  mask hd hy ho b θ :=
    have v := c.revealsM hd hy ho
    ⟨fun _ _ hz => funext fun x => v.repeats.maskField b θ x _ _ hz, v.peel b θ⟩
  soft hd hy ho b θ _ hj := (c.revealsM hd hy ho).soft (c.reg hd hy _ b θ).lifts hj

variable [Armor.Theory]

theorem hard_fine (hd : d ∈ B.D) (hy : B.read G d y)
    (ho : ∀ b, Clocks.Only r.seat.hard (y b)) (b θ) :
    (r.hard b θ).plan.Fine (r.hs y b θ) := by
  have v := c.revealsH hd hy ho
  have u := c.reg hd hy r.seat.hard b θ
  refine (c.slow.sound.jacket b).h_fine _ _ ⟨u.lifts, v.periodic b θ, ?_⟩ ?_
    ⟨_, u⟩ (fun h _ => v.soft b θ h)
  · intro κ hk hn
    funext x
    change Clock.mode (r.hs y b θ) κ x = 0
    by_contra hx
    obtain ⟨h, rfl, hs, h0, _⟩ := v.footprint hk hx
    apply hn
    have ha : Armor.Active (r.snap b).mill.tests h := by
      rw [c.slow.sound.mill]
      exact ⟨h0, hs⟩
    exact ⟨h, ha, rfl⟩
  · intro κ hk
    refine Armor.h_onFace (c.slow.sound.ready b) ?_
    intro x hn
    by_contra hx
    obtain ⟨h, rfl, _, _, hx'⟩ := v.footprint hk.1 hx
    exact hn ⟨h, rfl, hx'⟩

theorem mask_fine [IntegrationTheory] (hd : d ∈ B.D) (hy : B.read G d y)
    (ho : ∀ b, Clocks.Only r.seat.mask (y b)) (b θ) :
    (r.mask b θ).plan.Fine (r.ms y b θ) := by
  have v := c.revealsM hd hy ho
  have u := c.reg hd hy r.seat.mask b θ
  refine (c.slow.sound.jacket b).m_fine _ ⟨u.lifts, v.repeats b θ, ?_⟩ ?_ ⟨_, u⟩ ?_
  · intro κ hk hn
    funext x
    change Clock.mode (r.ms y b θ) κ x = 0
    by_contra hx
    have hp := v.spectrum u.lifts hk hx
    refine hn ⟨?_, cartInt_k.mp (cartInt_pi.mp hk 0), hp 0⟩
    intro h0
    have hz : κ = 0 := funext fun i => by fin_cases i; exact h0
    rw [hz, Clock.mode_DC] at hx
    exact hx (congrFun (only_slice_iff.mpr ho b).mean_zero (θ, x))
  · intro κ _
    refine Armor.m_onFace (c.slow.sound.ready b) ?_
    intro x hn
    by_contra hx
    exact hn (v.footprint hx)
  · intro j hj
    exact v.soft u.lifts (cartInt_pi.mpr fun _ => cartInt_k.mpr hj.2.1)

theorem hard_screen :
    Hornet.Screen r.seat.hard r.hard B.D (B.read G) where
  toAwake := c.slow.sound.hard_awake
  fine hd hy ho := c.hard_fine hd hy ho
  μ_lifts b e := by
    have l := (Armor.Theory.lantern (c.slow.sound.prepared b)).h_lifts e
    refine LiftsOn.comp (f := fun (z : Clock (Fin 23) × Site t.key ρ) =>
      (z.1, z.2.2.1, z.2.1 r.seat.tile 0, z.2.1 r.seat.mask 0, z.2.2.2)) l ?_ (fun _ => id)
    have hz : LiftsOn (fun z : Clock (t.key r.seat.hard) × Site t.key ρ => z.2.1)
        (Prod.fst ⁻¹' Clock.lattice (t.key r.seat.hard)) :=
      .fst (.snd .id)
    refine .pair (.fst .id) (.pair (.fst (.snd (.snd .id))) ?_)
    refine .pair ((hz.apply r.seat.tile).apply 0) ?_
    refine .pair ((hz.apply r.seat.mask).apply 0) ?_
    exact .snd (.snd (.snd .id))

theorem mask_screen [IntegrationTheory] :
    Hornet.Screen r.seat.mask r.mask B.D (B.read G) where
  toAwake := c.slow.sound.mask_awake
  fine hd hy ho := c.mask_fine hd hy ho
  μ_lifts b e := by
    have l := (Armor.Theory.lantern (c.slow.sound.prepared b)).m_lifts e
    refine LiftsOn.comp (f := fun (z : Clock (Fin 1) × Site t.key ρ) =>
      (z.1, z.2.2.1, z.2.1 r.seat.tile 0, z.2.2.2)) l ?_ (fun _ => id)
    have hz : LiftsOn (fun z : Clock (t.key r.seat.mask) × Site t.key ρ => z.2.1)
        (Prod.fst ⁻¹' Clock.lattice (t.key r.seat.mask)) :=
      .fst (.snd .id)
    refine .pair (.fst .id) (.pair (.fst (.snd (.snd .id))) ?_)
    refine .pair ((hz.apply r.seat.tile).apply 0) ?_
    exact .snd (.snd (.snd .id))

variable [IntegrationTheory] [ChirpPair.CloudTheory] [ClockTheory] [RingTheory]
  [Stave.Theory] [Stave.ShadeTheory] [GenericTheory]

theorem hard_open : Hornet.Open r.seat.hard r.hard B.D (B.read G) :=
  c.glint.hard_open c.slow.sound.built c.stable c.hard_screen c.slow.sound.hard_echo

theorem mask_open : Hornet.Open r.seat.mask r.mask B.D (B.read G) :=
  c.glint.mask_open c.slow.sound.built c.stable c.mask_screen c.slow.sound.mask_echo

end

/-! ## Thermal opening -/

theorem tile_open [Kiln.Theory] : Hornet.Open r.seat.tile r.tile B.D (B.read G) := by
  let k : Kiln.Batch s t σ β ρ := {
    key := r.key
    seat := r.seat
    snap := r.snap
    gear := a.gear
    mill := a.mill
    mast := a.mast
    A := a.air
    D := B.D
    G := B.read G
    J := B.read J
  }
  refine Kiln.Theory.works k {
    prepared := c.slow.sound.prepared
    stock := c.slow.sound.commission.stocked
    alg := (c.slow.post.stage c.slow.ok).sound.toAlg
    base := ?_
    frame := ?_
  }
  · intro f hf
    exact c.slow.post.floor_read c.slow.zero (c.slow.air f hf)
  · intro d hd
    exact ⟨_, _, le_rfl, c.slow.width_le d, c.perk.frame hd, fun _ => c.perk.thermal hd⟩

end Casting
end Rig

/-! ## Openness to score insertion -/

namespace Hornet

variable {a : t.Note} {h : Family a β ρ} {p : Cases β ρ → Snap s K}
    {k : Key} {kind : Which}

theorem realized {l : Score.Line σ β ρ a}
    (ep : ∀ b θ, l.pilot b θ = (h b θ).pilot k (p b) kind) :
    Realized a h l where
  ops b θ := by rw [ep]; rfl
  saneF b θ := by rw [ep]; rfl
  saneY b θ := by rw [ep]; rfl
  strict b θ := by rw [ep]; rfl

theorem Open.shows {D : Set (MI σ)} {G : Score.Gr t σ β ρ}
    {ct l d} (o : Open a h D G) (w : Awake a h)
    (u : ∀ b θ, (h b θ).Primed k (p b) kind (ct θ))
    (ep : ∀ b θ, l b θ = (h b θ).pilot k (p b) kind)
    (ed : ∀ b θ, d b θ = (h b θ).toFocus.filter) :
    AxisShows k p kind ct D G a l d := by
  refine ⟨_, o.tint w, fun b θ => ?_⟩
  rw [ep]
  exact ⟨(u b θ).align, rfl, rfl, (ed b θ).symm⟩

end Hornet

namespace Rig.Casting
variable [Chief] [Equations] [Armor.Theory] [Kiln.Theory]
  [SpotTheory] [FourierTheory]
  [IntegrationTheory] [ChirpPair.CloudTheory] [ClockTheory] [RingTheory]
  [Stave.Theory] [Stave.ShadeTheory] [GenericTheory]
  [Finite ρ] {G J : B.Page} (c : r.Casting a B G J)
include c

theorem bonus : r.Bonus a B G J where
  toPerk := c.perk
  peel := c.peel
  shows_hard :=
    c.hard_open.shows c.slow.sound.hard_awake c.slow.sound.hard_primed
      (Equations.pilot_hard r)
      (fun b θ => Equations.hardFilter _ (r.snap b) (θ r.seat.tile 0) (θ r.seat.mask 0))
  shows_mask :=
    c.mask_open.shows c.slow.sound.mask_awake c.slow.sound.mask_primed
      (Equations.pilot_mask r)
      (fun b θ => Equations.maskFilter _ (r.snap b) (θ r.seat.tile 0))
  shows_tile :=
    c.tile_open.shows c.slow.sound.tile_awake c.slow.sound.tile_primed
      (Equations.pilot_tile r)
      (fun b _ => Equations.tileFilter _ (r.snap b))

theorem closure [Axis.Theory] (i : Fin 3) :
    (r.line a B.D i).Closure B.toHall (B.read G) := by
  have sr := c.slow.sound
  rcases show i = 0 ∨ i = 1 ∨ i = 2 from by omega with rfl | rfl | rfl
  · refine c.hard_open.closure sr.hard_awake c.stable
      (Hornet.realized (Equations.pilot_hard r)) ?_
    intro m hm
    obtain ⟨p, hp, rfl⟩ := (r.takes_hard ..).mp hm
    exact c.glint.stock (hp.starter sr) c.stable
  · refine c.mask_open.closure sr.mask_awake c.stable
      (Hornet.realized (Equations.pilot_mask r)) ?_
    intro m hm
    rw [(r.takes_mask ..).mp hm]
    exact Hornet.stock_zero c.stable
  · refine c.tile_open.closure sr.tile_awake c.stable
      (Hornet.realized (Equations.pilot_tile r)) ?_
    intro m hm
    rw [(r.takes_tile ..).mp hm]
    exact Hornet.stock_zero c.stable

end Rig.Casting
end

public section

/-- Correctness for the ordinary pen. -/
theorem compileTheory
    [Chief] [Equations] [Armor.Theory] [Kiln.Theory]
    [SpotTheory] [FourierTheory]
    [IntegrationTheory] [ChirpPair.CloudTheory] [ClockTheory] [RingTheory]
    [Stave.Theory] [Stave.ShadeTheory] [GenericTheory]
    [HelmetTheory] [Axis.Theory] [FocusTheory] [ArcTheory] :
    Theory where
  static := Equations.static
  engine he := by
    refine he.build_engine (fun b => Equations.static (he.sound.ready b)) ?_
    intro J hs
    obtain ⟨G, hg, step, perk, glint⟩ := HelmetTheory.helmet hs
    have c : Rig.Casting _ _ _ _ _ := ⟨hs, step.faster he.room_ok hs.post hg, perk, glint⟩
    exact ⟨G, hg, step, c.bonus, c.closure⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pen.compileTheory

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
