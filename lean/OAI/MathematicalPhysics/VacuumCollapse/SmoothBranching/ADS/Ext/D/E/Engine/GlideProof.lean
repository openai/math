module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GlideTrips
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.EEngineGlideWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VoucherCalder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Stack
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeRates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Shelter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.OrthPrice

/-!
# Symmetries for the era oscillator

We supply the certificates in `TourTheory` (ADS `dann`; F D). An important
step for the support properties is that modewise certificates splice,
so that the geometry of each sector can be checked independently.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc Rotate Axis

namespace Dock

variable [Zoom] {i : Type} [Finite i]

/-! ## Spliceable mode certificates

Frequency ranges closed under negation; twin windows for slice tests;
matching kernels for the horns and retained parts.

We formulate the other checks *at allowed frequencies*. With negation
closure this is particularly easy to splice.
-/

def Balanced (d : Dock i) :=
  ∀ ⦃k⦄, d.plan.Has k → d.plan.Has (-k)

def Twin (s t : Set Window) :=
  ∀ w ∈ t, ∃ v ∈ s, w.S = v.S ∧ w.chart = v.chart ∧
    ∀ z ∈ w.S, ∃ c : KC, w.v z = c • star (v.v z)

def Supported (s : Set K4) (f : MF) :=
  Lifts f ∧ ∀ x, x ∉ s → NearZ x {z | f z = 0}

def Plays (φ : Rotate.Map) (U s t : Set K4) (u v : MF → MF) :=
  ∀ f g, Supported s f → Supported t g → FieldMatch φ U f g →
    ∀ x ∈ U, (x ∈ s ∨ φ.iso.pos x ∈ t) → v g (φ.iso.pos x) = φ.mat (u f x)

structure Orbits (d : Dock i) (φ : Rotate.Map) (U : Set K4) : Prop where
  neg : d.Balanced
  twin (k) : d.plan.Has k → Twin (d.plan.windows k) (d.plan.windows (-k))
  plays (k) : d.plan.Has k →
    let k' := φ.freq false k
    let P := Plays φ U (d.plan.face k) (d.plan.face k')
    P (d.horn.C k) (d.horn.C k') ∧ P (d.horn.T k) (d.horn.T k') ∧
      ∀ r, P (d.buzz r k) (d.buzz r k')

variable {d : Dock i} {φ : Rotate.Map} {U : Set K4}

theorem Balanced.freq (b : d.Balanced) (φ : Rotate.Map) {k} (hk : d.plan.Has k) :
    d.plan.Has (φ.freq false k) := by
  unfold Map.freq
  cases xor φ.star false
  · exact hk
  · exact b hk

theorem Supported.inBand {k f} (h : Supported (d.plan.face k) f) (hk : d.plan.Has k) :
    InBand d.plan k f := ⟨h.1, h.2, fun e => (e hk.2).elim⟩

theorem plays_iff (b : d.Balanced) (u : Kernel i) :
    KernelMatch φ U false d.plan d.plan u u ↔
      ∀ k, d.plan.Has k →
        Plays φ U (d.plan.face k) (d.plan.face (φ.freq false k)) (u k) (u (φ.freq false k)) := by
  constructor
  · intro h k hk f g hf hg m x hx e
    have hk' := b.freq φ hk
    exact h k hk.1 (hf.inBand hk) (hg.inBand hk') m x hx
      (e.imp (And.intro hk) (And.intro hk'))
  · intro h k _ f g hf hg m x hx e
    have hk : d.plan.Has k := by
      rcases e with e | e
      · exact e.1
      · simpa only [Map.freq_freq] using b.freq φ e.1
    exact h k hk f g ⟨hf.lifts, hf.face⟩ ⟨hg.lifts, hg.face⟩ m x hx
      (e.imp And.right And.right)

theorem of_kernel (b : d.Balanced)
    (twin : ∀ k, d.plan.Has k → Twin (d.plan.windows k) (d.plan.windows (-k)))
    (C : KernelMatch φ U false d.plan d.plan d.horn.C d.horn.C)
    (T : KernelMatch φ U false d.plan d.plan d.horn.T d.horn.T)
    (B : ∀ r, KernelMatch φ U false d.plan d.plan (d.buzz r) (d.buzz r)) :
    d.Orbits φ U :=
  ⟨b, twin, fun k hk =>
    ⟨(plays_iff b _).mp C k hk, (plays_iff b _).mp T k hk,
      fun r => (plays_iff b _).mp (B r) k hk⟩⟩

theorem Orbits.merge {g e : Dock i} {p} (a : g.Orbits φ U) (b : e.Orbits φ U)
    (h : Pair g e p) : (Dock.merge g e p).Orbits φ U where
  neg _ hk := merge_has.mpr ((merge_has.mp hk).imp (a.neg ·) (b.neg ·))
  twin k hk := by
    rcases merge_has.mp hk with l | r
    · simpa [Dock.merge, h.left k l, h.left _ (a.neg l)] using a.twin k l
    · simpa [Dock.merge, h.right k r, h.right _ (b.neg r)] using b.twin k r
  plays k hk := by
    rcases merge_has.mp hk with l | r
    · simpa [Dock.merge, h.left k l, h.left _ (a.neg.freq φ l)] using a.plays k l
    · simpa [Dock.merge, h.right k r, h.right _ (b.neg.freq φ r)] using b.plays k r

/-! ## Polar symmetry -/

open scoped ComplexConjugate Matrix

theorem slice_conj {A : KM} {v} (h : SW.Slice v A) (c : KC) :
    SW.Slice (c • star v) (A.map conj) := by
  have e : A.map conj *ᵥ star v = 0 := by
    change _ *ᵥ (conj ∘ v) = 0
    funext j
    rw [← RingHom.map_mulVec, h.2, Pi.zero_apply, map_zero]
  exact ⟨h.1.map _, by rw [Matrix.mulVec_smul, e, smul_zero]⟩

theorem Orbits.polar (h : d.Orbits φ U) (s : d.Safe) : d.plan.Polar := by
  intro k hk _ x _ _ A hA w hw z hz e
  obtain ⟨v, hv, eS, ec, hdir⟩ := h.twin k hk w hw
  obtain ⟨c, hc⟩ := hdir z hz
  have hj : (v.jac z).map conj = w.jac z := by
    refine Matrix.ext fun _ _ => ?_
    simp [Window.jac, ec]
  have hz' : z ∈ v.S := eS ▸ hz
  have hY := hA hv hz' (by rwa [← ec])
  have g := s.calibrated.good k hk v hv
  have a := (hY.smul (v.e z)).smul v.scale⁻¹
  simp only [Window.Y, Window.metric, smul_inv_smul₀ (g.e z hz'), inv_smul_smul₀ g.scale] at a
  have a' := slice_conj a c
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hj] at a'
  rw [hc]
  exact (a'.smul w.scale).smul _

/-! ## Operators -/

theorem Orbits.turns [VentTheory] [Axis.Theory] [GraftTheory]
    (h : d.Orbits φ U) (s : d.Safe) : d.Turns φ U := by
  have buzz (r) : d.Aligns φ U (d.buzz r).play := fun _ _ _ =>
    VentTheory.play_shift (s.buzz r).linear (s.basic_buzz r) (s.mode_buzz r)
      ((plays_iff h.neg _).mpr fun k hk => (h.plays k hk).2.2 r)
  have trim (r) : d.Aligns φ U (d.trim r) := by
    intro k f g hf hg m θ θ' hθ x hx
    rw [Dock.trim, Dock.trim, Pi.sub_apply, Pi.sub_apply, map_sub, m hθ hx, buzz r hf hg m hθ hx]
  have c := s.calibrated
  refine ⟨buzz, ?_, ?_⟩
  · intro r k f g hf hg m
    exact trim r (c.C_response hf).1 (c.C_response hg).1 (VentTheory.play_shift
      s.C.linear (fun h => (c.C_response h).1) (Axis.Theory.mode_play c.bounded c.C_safe)
      ((plays_iff h.neg _).mpr fun k hk => (h.plays k hk).1) hf hg m)
  · intro r k f g hf hg m
    exact trim r (c.T_response hf).1 (c.T_response hg).1 (VentTheory.play_shift
      s.T.linear (fun h => (c.T_response h).1) (Axis.Theory.mode_play c.bounded c.T_safe)
      ((plays_iff h.neg _).mpr fun k hk => (h.plays k hk).2.1) hf hg m)

end Dock

open Place

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {U : Set K4} {φ : Rotate.Map}

omit [Request] [Design] [Forecast] in
theorem Dock.Plays.zero {s t} : Plays φ U s t 0 0 :=
  fun _ _ _ _ _ _ _ _ => (map_zero _).symm

/-! ## Pure pulse sector -/

namespace Aurora.Weather

variable {a : Atlas b}

theorem Law.lit_az (h : Law a) (x t z) :
    lit b ((Iso.az t z).pos x) ↔ lit b x := by
  have f (u t z) : lit b u → lit b ((Iso.az t z).pos u) := by
    rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq, e, _⟩ := h.axes p t z hp
    exact ⟨q, hq, e⟩
  refine ⟨fun l => ?_, f x t z⟩
  simpa only [← Iso.symm_az, Iso.pos_symm_pos] using f _ (-t) (-z) l

variable [Size]

theorem neg_hail (η : K) : -hail b η = hail b (-η) := by
  rw [hail, hail, Pi.single_neg]

theorem Crystal.plays (w : Law a) {u : Kernel (Reed b)} (c : Crystal u)
    (ax : ∃ t z, φ.iso = .az t z) (η) (hη : Snow b η) :
    Dock.Plays φ U {x | lit b x} {x | lit b x}
      (u (hail b η)) (u (φ.freq false (hail b η))) := by
  intro f g _ _ m x hx hx'
  obtain ⟨t, z, e⟩ := ax
  have l : lit b x := hx'.elim id (fun h => (w.lit_az x t z).mp (e ▸ h))
  rw [c.point _ x f (fun _ => f x) rfl, c.point _ _ g (fun _ => φ.mat (f x)) (m hx)]
  have eq := c.rotate x l η hη φ t z e
  unfold Map.freq
  cases xor φ.star false
  · exact eq η (.inl rfl) _
  · simp only [Bool.cond_true, neg_hail]
    exact eq (-η) (.inr rfl) _

theorem Ice.orbits (w : Law a) {d : Dock (Reed b)} (h : Ice a d)
    (ax : ∃ t z, φ.iso = .az t z) : d.Orbits φ U where
  neg k hk := by
    obtain ⟨η, hη, rfl⟩ := (h.has k).mp hk
    exact (h.has _).mpr ⟨-η, ⟨hη.1.neg, neg_ne_zero.mpr hη.2.1, hη.2.2.neg⟩, neg_hail η⟩
  twin k hk w hw := by
    obtain ⟨v, hv, e, e', hvw⟩ := h.twin k hk w hw
    exact ⟨v, hv, e, e', fun z hz => ⟨1, by rw [one_smul, hvw z hz]⟩⟩
  plays k hk := by
    obtain ⟨η, hη, rfl⟩ := (h.has k).mp hk
    simp only [h.face]
    refine ⟨h.C.plays w ax η hη, h.T.plays w ax η hη, ?_⟩
    rintro (_ | _ | date)
    · rw [h.safe.full]; exact .zero
    · rw [h.wall]; exact .zero
    · intro f g _ _ m x hx _
      rw [h.mac, h.mac, m hx]

end Aurora.Weather

/-! ## Oracle port -/

section Servo

open scoped Matrix

omit [Request] [Design] [Forecast] in
theorem price_phase_iff (i : Iso) (x : K4) {c : K} (hc : ExactPrice 0 c) (p : ℝ) :
    Price p (c • (i.m *ᵥ x)) ↔ Price p x := by
  refine Iff.trans ?_ i.price_m_mulVec
  constructor
  · intro h
    simpa only [inv_smul_smul₀ hc.ne_zero, neg_zero, zero_add] using hc.inv.price.smul h
  · intro h
    simpa only [zero_add] using hc.price.smul h

variable {i : G.Issue} {z : Slip} {l : Load} {a a' : Air} {c : K} {r : Oracle}

theorem phase_global (h : Campaign.Legacy i z r) (φ : Rotate.Map) (hc : ExactPrice 0 c) :
    PhaseDomain φ r.Ω c r.Ω r.Ω where
  ne_zero := hc.ne_zero
  near x hx := ⟨_, h.valid.wide x hx⟩
  sub := .rfl
  mapsTo := by
    rw [h.aperture]
    intro x hx
    have e := price_phase_iff φ.iso x.2 hc
    refine ⟨(e _).mpr hx.1, ?_⟩
    rintro ⟨p, hp, hx'⟩
    exact hx.2 ⟨p, hp, (e p).mp hx'⟩

theorem dilation (h : Campaign.Legacy i z r) (g : G.Mic.Light i)
    (hc : ExactPrice 0 c) : ∀ z ∈ r.Ω, G.Mic.Dilation i c z.2 := by
  rw [h.aperture]
  have le : 3 * G.Mic.pitch i ≤ G.Mic.scale i := by
    linarith only [g.pitch_pos, g.pitch_small]
  exact fun _ hz => Or.inr (Or.inr
    ⟨hz.1.mono (by rw [neg_mul]; exact neg_le_neg le), hz.2.mono le, 0, hc,
      (abs_zero (α := ℝ)).le.trans g.scale_pos.le⟩)

theorem phase_region (h : Campaign.Legacy i z r) (hw : WideZ U) :
    PhaseDomain .ident (r.view U) 1 r.Ω r.Ω where
  ne_zero := one_ne_zero
  near x hx := by
    obtain ⟨w, hw⟩ := hw
    refine NearZ.inter ⟨_, h.valid.wide x hx.1⟩ ⟨w, ?_⟩
    rintro y ⟨p, hp, e⟩
    exact hw _ hx.2 ⟨p, hp, e.1⟩
  sub := Set.inter_subset_left
  mapsTo x hx := by simpa using hx.1

theorem global_match (h : Campaign.Legacy i z r)
    (ha : Dance (.openSet i.y i.h) a a' φ.iso)
    (hp : 0 < c) (hc : ExactPrice 0 c) :
    r.Matches l a a' φ Set.univ r.Ω c := by
  have d : Campaign.Dance i a a' φ.iso := by
    refine ⟨a - a', (sub_add_cancel a a').symm, ?_⟩
    cases ha with
    | beat h e => exact .inl ⟨h, e⟩
    | rest h e => exact .inr ⟨h, e⟩
  intro g g' hg hg' m
  obtain ⟨m, n⟩ := h.symmetry d hg hg' m
  exact ⟨m, n c _ hp (phase_global h _ hc)⟩

theorem halo (ha : Salute (.openSet i.y i.h) U a a') {x} (hx : x ∈ U) :
    a = a' ∨ Campaign.halo i x := by
  refine ha.imp_right fun h => (h.2 x hx).trans_right ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) i.y.nextScale.Hdiam_pos.le

variable [G.Fares] [G.Restricted]

theorem echo_trip (h : Campaign.Legacy i z r) {E} (hE : E ∈ (r.cue l).move)
    (a a' : Air) {x f g} (hf : Lifts f) (hg : Lifts g)
    (e : ∀ y, Trip (.openSet i.y i.h) l x y → f y = g y) :
    E a f x = E a' g x := by
  obtain ⟨_, _, _, _, _, rfl, ride⟩ := h.echo hE
  exact ride.congr_trip (.openSet i.y i.h) rfl rfl a a' hf hg (fun y t _ => e y t)

theorem region_match (h : Campaign.Legacy i z r)
    (cl : Closed (.openSet i.y i.h) l U) (hw : WideZ U)
    (ha : Salute (.openSet i.y i.h) U a a') :
    r.Matches l a a' .ident U (r.view U) 1 := by
  intro g g' hg hg' m
  have e : Set.EqOn g g' U := fun x hx => by simpa using (m hx).symm
  refine (h.equal hg hg' hw e ?_ ?_ ?_).imp
    (fun f x hx => by simpa using (f hx).symm)
    (fun n z hz => by simpa using (n z hz.1 hz.2).symm)
  · intro f hf x hx
    rcases halo ha hx with rfl | p
    · rfl
    exact h.sky_cue hf x p a a'
  · intro f hf z _ hx
    rcases halo ha hx with rfl | p
    · rfl
    exact h.ether_sky hf _ _ p a a'
  · intro E hE f g hf hg m x hx
    exact echo_trip h hE a a' hf hg (fun _ t => m (cl hx t))

end Servo

theorem Trip.of_depth {X Y}
    (hf : Fuzzy (b.ann.level X) (b.ann.level Y))
    (ha : ∀ t, b.dial.Admit b.ann t X ↔ b.dial.Admit b.ann t Y)
    (hx : |b.ann.level X| ≤ 2 * b.dial.Hdiam)
    (hy : |b.ann.level Y| ≤ 2 * b.dial.Hdiam) :
    Trip b .full X Y :=
  ⟨fun t _ _ => ha t, by decide, .of_le hx, .of_le hy, .of_le hx, .of_le hy, fun _ => hf⟩

/-! ## E hard sector -/

namespace Aurora

variable {a : Atlas b}

theorem step_trip (h : Weather.Dawn a) {X Y} (s : b.Step X Y) :
    Trip b .full X Y := by
  have g : Band.Shelter a := ⟨h.field, h.width, h.regular⟩
  obtain ⟨hf, ha, hx, hy⟩ := g.shutter_set s
  have cap {x} (m : Band.Mark b x) : |x| ≤ 2 * b.dial.Hdiam := by
    rw [abs_of_pos m.pos]
    exact m.le_H.le.trans (le_mul_of_one_le_left (m.pos.trans m.le_H).le (by norm_num))
  exact .of_depth hf ha (cap hx) (cap hy)

variable [Size] [Socket]

theorem Proscenium.orbits (g : Weather.Dawn a) {d : Dock (Loft b)}
    (h : Proscenium d) (ax : ∃ t z, φ.iso = .az t z) (cl : Closed b .full U) :
    d.Orbits φ U := by
  obtain ⟨C, T, B⟩ := h.hm (fun _ _ s hx => cl hx (step_trip g s)) ax
  refine Dock.of_kernel (fun _ => h.neg) ?_ C T B
  intro k hk w hw
  obtain ⟨v, hv, e, e', t⟩ := h.twin (h.neg hk) w hw
  rw [neg_neg] at hv
  exact ⟨v, hv, e', e, t⟩

end Aurora

/-! ## G sector -/

section G

open G Geo G.Head G.Lyre

variable [Camera] [Flute] [G.Calendar] [G.Fares]
variable {i : Issue}

omit [Camera] [Flute] [G.Calendar] [G.Fares] in
theorem hall_cap {y : Slip} {b : T.Glide.Ann K} {X} (h : X ∈ Wx.hall y b) :
    |b.level X| ≤ 2 * y.nextDial.Hdiam := by
  refine (h.2 1 one_pos).trans ?_
  rw [Dial.Hdiam, ← mul_assoc, two_mul, add_halves, map_one]
  exact mul_le_mul_of_nonneg_right (by
    have : 5 ≤ c 42 := by eprice []
    norm_num
    exact_mod_cast this) y.nextScale.W_pos.le

theorem holds_region (hc : i.Credible) (cl : Closed (.openSet i.y i.h) .full U)
    (e : EChi) : (i.alter e).Holds U := by
  obtain ⟨a, ha⟩ := G.Calendar.launch i.y i.concert hc.ready rfl
  have s := ha.stage
  have ladder := s.outfit.fly.ladder (show Wx.Range 1 from ⟨le_rfl, by norm_num⟩)
  intro h _ l t hat hx t' pass
  have wing : i.roll.wing h = ((a h.band).coil h.seat).wing :=
    congrArg Spindle.wing (s.spindle h)
  have swoop : Swoop (i.roll.wing h)
      ((i.roll.chart h).pos (l, t')) ((i.roll.chart h).pos (l, t)) := by
    have v := ha.valid h.band
    have ap := ((v.tuned h.seat).legal (v.fits h.seat) (fun _ _ => rfl)).aperture
    rw [← wing] at ap
    exact hat.swoop ap pass
  have x := hall_cap (s.lamp _ _ swoop.lamp_stop)
  have y := hall_cap (s.lamp _ _ swoop.lamp_start)
  rw [wing] at swoop
  have j := ladder.swoop swoop
  exact cl hx.1 (.of_depth j.fuzzy j.admit x y)

variable [Size]

omit [Camera] [Flute] [G.Calendar] [G.Fares] in
theorem skin_orbits {m : Menu} {s : Skin m} (p : s.Parade) (h : s.Motion φ U) :
    s.dock.Orbits φ U := by
  have a := p.same h
  have n : s.dock.Balanced := fun k => (p.has conjugator k).mpr
  refine Dock.of_kernel n ?_ a.C a.T ?_
  · intro k _ w hw
    change w = s.window (-k) at hw
    subst w
    obtain ⟨S, ch, c, v⟩ := s.double k
    exact ⟨s.window k, rfl, S, ch, fun z _ => ⟨c, v z⟩⟩
  · rintro (_ | _ | d)
    · exact (Dock.plays_iff n _).mpr fun _ _ => .zero
    · exact a.buzz
    · exact a.buzz

theorem alter_orbits [Shell] (hc : i.Credible) (cl : Closed (.openSet i.y i.h) .full U)
    (ax : Axial φ) {e : EChi} (u : i.Usage (some e))
    (l : ∀ x t z, (Iso.az t z).pos x ∈ e.apron ↔ x ∈ e.apron) :
    (i.alter e).dock.Orbits φ U := by
  apply skin_orbits (hc.suite.piece _ u).toParade
  obtain ⟨t, z, ht⟩ := ax
  exact ⟨⟨t, z, ht⟩, holds_region hc cl _,
    fun _ _ => ht.symm ▸ hc.suite.az_cut .., fun _ _ _ => ht.symm ▸ l ..⟩

end G

/-! ## Tour for an honest office -/

open Elastic Elastic.Symbol

omit [Zoom] in
public theorem tourTheory [Touch.Battery] [FrameTheory] [G.Head.Flute]
    [Boards] [Quill] [Wicket] [Ingot] [Size] [Socket] [Geo.Camera] [G.Bank]
    [Charter] [Calder] [G.Fares] [G.Restricted] [G.Calendar] [G.Shell]
    [VentTheory] [Axis.Theory] [GraftTheory] [AuroraWeatherTheory] :
    TourTheory := by
  constructor
  intro _ i z o h
  have p := h.package
  have ax : ∃ t z, (Rotate.Map.ident).iso = .az t z := ⟨0, 0, Iso.az_zero.symm⟩
  have legacy := p.guide.legacy
  have safe := p.sound.safe
  have orbits {φ : Rotate.Map} (ax : ∃ t z, φ.iso = .az t z)
      {U} (cl : Closed (.openSet i.y i.h) .full U) : o.rig.dock.Orbits φ U := by
    have g := alter_orbits p.guide.credible cl (φ := φ) ax p.usage p.dawn.law.lit_az
    have E := p.authentic.proscenium.orbits p.dawn (φ := φ) ax cl
    have P := p.ice.orbits p.dawn.law (φ := φ) (U := U) ax
    rw [p.coupled.eq]
    exact g.merge (E.merge P p.coupled.inner) p.coupled.outer
  exact {
    servo e hp hc _ :=
      ⟨phase_global legacy _ hc, fun _ _ => trivial, global_match legacy e hp hc,
       p.done.link p.haze e.axial (dilation legacy p.haze.toLight hc)⟩
    local_servo cl hw ha :=
      ⟨phase_region legacy hw, fun _ hz => hz.2, region_match legacy cl hw ha,
       p.done.link p.haze ax (fun _ _ => Or.inl rfl)⟩
    turns h := (orbits h .univ).turns safe
    local_turns cl _ := (orbits ax cl).turns safe
    polar := (orbits (φ := .ident) ax .univ).polar safe
    echo := echo_trip legacy
  }

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.D.E.Engine.tourTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
