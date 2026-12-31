module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.InkExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationSurface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio.Shine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Reel comparison for the palette

At a polarizer, compare the two crossings on each side, using relative
spin from the geometry of each reel. We use the *same* mark screens
throughout the comparison. In contrast to the endpoint prism flags
they're distinct for stable and unstable sockets. We use twist separation
to split the two helicities.

This file also sets up the centered crossings used for sensor readings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped FilterAll
section
open scoped VacuumCollapse.Extensions.Matrix

open Code Geo Stab Bichar Ch Param Ultra
open Hb (Socket)
open scoped ComplexConjugate Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Phase alignment at edge nodes -/

def edge : Node → Prop
  | .body .. => False
  | _ => True

lemma role_edge (l : Layout) {e : Link} (h : edge e.src) (w) :
    l.role e ≠ .operation w := by
  cases e with
  | mk n _ _ =>
    cases n
    · simp only [Layout.role, Layout.roleHead]; split_ifs <;> simp
    · cases h
    · simp only [Layout.role, Layout.roleTail]; split_ifs <;> simp

variable [Cal.Device] [Cal.Program] [Built] [Scale] [Bench] [Stock] [Colors]
variable {τ : Hy Trial} {x : Hy Socket} {i j : Hy ℤ}

structure Pin (τ : Hy Trial) (x : Hy Socket) : Prop where
  mem : Ev (x ∈ circuit.sockets)
  wired : Wired τ (x.bridge circuit).bank
  side : Ev (edge (x.bridge circuit))

lemma Pin.zero [ColorsOK] (h : Pin τ x) (i : Hy ℤ) :
    Ev (let f := cut τ x i; f.phase f.center = 0) := by
  have t := h.wired.1
  rcases either x with m | ⟨e, k⟩
  · filter_upwards [phase_main t (cord_mem h.mem) i, m] with _ a b; rwa [b]
  have m : Ev (e ∈ circuit.links) := by
    filter_upwards [k, h.mem] with _ k m
    rw [k] at m
    exact circuit.link_mem_sockets.mp m
  filter_upwards [phase_unstable t m i, k, h.side, t.lens m] with _ a k s l
  rw [k] at s ⊢
  refine a.trans ?_
  by_contra g
  obtain ⟨w, e⟩ := l.operation (.inl g)
  exact role_edge layout s w e

omit [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Colors] in
lemma full_eq {b : Hy Bow} {D E : Hy ℝ} (h : FullBVP b 0 D) (e : Ev (D = E)) :
    FullBVP b 0 E := by
  obtain ⟨_, s, p, h⟩ := h
  refine ⟨_, s, p, fun w hw => ?_⟩
  obtain ⟨h, k⟩ := h w hw
  exact ⟨{ h with jac := h.jac.trans (.of_ev_eq (filter_all _ => congrArg (· ^ 2) ¡e)) }, k⟩

variable [Scope]
open Geo.Rain (bow)

structure Arch [Rain] (τ : Hy Trial) (p : Hy Span) (i j : Hy ℤ) : Prop where
  trip : Ride τ p i j
  edge : Ev (edge (p.node circuit))

variable [Venue]
abbrev Pairing := Socket → Spin.Pair
abbrev scene [UIdx] (τ : Trial) := (Venue.site (factory τ.req)).i
abbrev Setting (τ : Hy Trial) (k : Hy Pairing) :=
  Panel τ cal.P (scene τ) (cleanG τ) (cut τ) k
abbrev Staple (τ : Hy Trial) (k : Hy Pairing) :=
  Thread τ cal.P (scene τ) (cleanG τ) (cut τ) k

lemma setting [WarpAPI] (h : Trial.Live τ) : ∃ k : Hy Pairing, Setting τ k :=
  WarpAPI.panel h

variable {p q : Hy Span} {k : Hy Pairing} {r : Hy Reel}

abbrev sash [UIdx] (τ : Trial) (r : Reel) := r.atMark (cut τ)

namespace Arch
variable [Rain] (h : Arch τ p i j)
include h

section
omit [Venue]

lemma src : Pin τ p.src :=
  ⟨h.trip.src_mem, h.trip.slot.2, h.edge⟩

lemma dst : Pin τ p.dst :=
  ⟨h.trip.dst_mem, ⟨h.trip.live, filter_all _ => by
    dsimp only; rw [(¡h.trip.slot.1).node]; exact ¡h.trip.slot.2.2⟩,
    filter_all _ => by rw [(¡h.trip.slot.1).node]; exact ¡h.edge⟩

lemma lower : hasSocket (p.node circuit) .stable p.src :=
  h.trip.slot.1.mono fun m => ⟨m.src, rfl, m.enters⟩

lemma upper : hasSocket (p.node circuit) .unstable p.dst :=
  h.trip.slot.1.mono fun m => ⟨m.dst, m.node, m.exits⟩

end

lemma staple (s : Setting τ k) : ∃ r : Hy Reel, Staple τ k (p.node circuit) r :=
  s.reel h.trip.bright.mem

variable [ColorsOK]

lemma center (f : Staple τ k (p.node circuit) r) :
    CenteredBow r (bow τ p i) (sash τ r p.src i) (sash τ r p.dst j) where
  metric := filter_all _ => (¡h.trip.bright.metric).trans (¡f.globalMetric).symm
  src := h.trip.src
  dst := h.trip.dst
  duration := h.trip.bright.duration
  cross := f.cross h.lower h.upper h.trip.time
  delta := f.delta h.trip.time
  zero_src := h.src.zero i
  zero_dst := h.dst.zero j
  full := full_eq h.trip.bright.full (filter_all _ => by rw [¡f.rate])
  inner := h.trip.bright.inner
  ratio := h.trip.bright.ratio

lemma ripple [WarpAPI] [AdvancedAPI] : Ripple (bow τ p i) :=
  let ⟨_, s⟩ := setting h.trip.live
  let ⟨_, f⟩ := h.staple s
  AdvancedAPI.ripple f.raw (h.center f)

end Arch

/-! ## Comparing to mark screens -/

variable [WriterMap] [Cal.BootPlan]

open Iris (Prism)
open EAlg.Reduced (decode)

def centerSpot (f : Face) : Phase :=
  (sp f.center, covGrad f (f.center 0) (sp f.center))

def jewel [UIdx] (τ : Trial) (x : Socket) (i : ℤ) :=
  pane τ x ((cut τ x i).center 0) (centerSpot (cut τ x i))

def glimmer [UIdx] (τ : Trial) (k : Pairing) (i : ℤ) (x : Socket) :=
  turn (jewel τ x i) (k x)

/-- Common data for reading phases. -/
structure Ground (τ : Hy Trial) (k : Hy Pairing) : Prop where
  light : Ev (Ray.Backlit (blank τ) (scene τ) strip)
  setting : Setting τ k

structure SetStone (τ : Hy Trial) (k : Hy Pairing) (x : Hy Socket) (i : Hy ℤ) : Prop where
  inlaid : Inlaid (enamel τ x.cord 0) (jewel τ x i) (k x)
  metric : Ev (scene τ (cut τ x i).center = decode (jewel τ x i).u)

variable [ColorsOK]

namespace Pin
variable (h : Pin τ x)
include h

omit [Venue] [Scope] [WriterMap] [Cal.BootPlan] in
lemma mark (i : Hy ℤ) :
    Glazed τ x.cord 0 i ((cut τ x i).center 0) (centerSpot (cut τ x i)) := by
  refine glazed h.mem h.wired drop_zero (.of_forall rfl) (.of_forall rfl) (.of_eq ?_)
  filter_upwards [loc_zero (sharp_cut h.wired.1 h.mem i) (h.zero i)] with _ e
  have p : (cut τ x i).pos 0 0 = sp (cut τ x i).center := by simpa only [Face.sp_loc] using! congrArg sp e
  rw [spot, p]
  rfl

end Pin

variable [BuiltOK] [ColorsGloss] [StockOK] [Cal.BootPlanOK] [Cal.BootSpecs] [WriterOK] [DrumClean]

lemma Pin.set (h : Pin τ x) (g : Ground τ k) (i : Hy ℤ) : SetStone τ k x i := by
  have live := h.wired.1
  have t : Twin (jewel τ x i) (enamel τ x.cord 0) :=
    twins live (uniform live) (h.mark i)
  have s : Ev (Seat (blank τ) ((cut τ x i).center 0) (centerSpot (cut τ x i))
      (jewel τ x i)) :=
    t.valid.mono fun h => seat_film h
  have e : Ev (scene τ (cut τ x i).center = decode (jewel τ x i).u) := by
    filter_upwards [s, g.light, rad_cut live h.mem i] with _ s l r
    rw [s.base, centerSpot, tx_sp]
    exact l.metric _ (lt_trans r (by norm_num))
  refine ⟨⟨t, ?_⟩, e⟩
  filter_upwards [s, e, g.setting.pos h.mem i] with _ s e a
  rw [← e, s.freq]
  exact a

lemma middle {e : Hy Link} (g : Ground τ k)
    (h : Pin τ (.link e .stable)) (h' : Pin τ (.link e .unstable)) (i : Hy ℤ) :
    Rime (conj (glimmer τ k i (.link e .stable)) * glimmer τ k i (.link e .unstable))
      (Geo.twist (scene τ) (cut τ) k e i) := by
  have a := h.set g i
  refine (a.inlaid.twist (h'.set g i).inlaid).rw_right ?_
  exact filter_all _ => by rw [← ¡a.metric]; rfl

end

/-! ## Relative spin -/

section

open Code Geo Stab Ch Param Ultra
open scoped ComplexConjugate

def Calm (x : Hy Sash) :=
  Ev (x.face.phase x.face.center = 0)

section

variable {r : Hy Reel}

lemma bothPeel {s : Hb.End} {x y : Hy Sash} {e f : Hy Spin.Pair}
    (hx : Calm x) (hy : Calm y) (h : PairPeels r s x y e f)
    {ρ : Hy ℝ} (hs : Std YY ρ) (hp : Ev (0 < ρ)) :
    ∃ (a b : Hy Hb.Address) (z : Hy ℂ), PeelPair r s x y a b ρ ∧ Silver z ∧
      Ev (r.screen s a = Spin.rot e z) ∧ Ev (r.screen s b = Spin.rot f z) := by
  obtain ⟨a, b, i, j, k, l⟩ := h ρ hs hp
  obtain ⟨z, u⟩ := l ((hx.and hy).mono fun h => h.1.trans h.2.symm)
  exact ⟨_, _, _, ⟨i, j, k.left, k.right.left, k.right.right⟩, u.left, u.right.left, u.right.right⟩

variable [Scale] [AdvancedAPI]
variable {x y x' y' : Hy Sash} {e f e' f' : Hy Spin.Pair}
variable {b b' : Hy Bow} {u v u' v' : Hy ℂ} {g : Hy Bichar.Met} {c c' : Hy Helices}

lemma common (raw : Raw r) (geo : Ev (r.g = g)) (spin : Ev (r.cell.Spins r.P r.g))
    (h : CenteredBow r b x y) (h' : CenteredBow r b' x' y')
    (vx : Ev (x.val = x'.val)) (vy : Ev (y.val = y'.val))
    (px : PairPeels r .stable x x' e e') (py : PairPeels r .unstable y y' f f')
    (t : Tide b g e f u v c) (t' : Tide b' g e' f' u' v' c') :
    ∃ m : Hy ℂ, Measured c u v m ∧ Measured c' u' v' m := by
  obtain ⟨_, s, p, run⟩ := AdvancedAPI.spin raw spin h h' vx vy
  obtain ⟨_, _, _, a, i, l, l'⟩ := bothPeel h.zero_src h'.zero_src px s p
  obtain ⟨_, _, _, d, j, k, k'⟩ := bothPeel h.zero_dst h'.zero_dst py s p
  obtain ⟨_, u, z, z'⟩ := run a d
  exact ⟨_, t geo i j l k u z, t' geo i j l' k' u z'⟩

end

/-! ## Polarization arches -/

variable [Cal.Device] [Cal.Program] [Built] [Scale] [Bench] [Stock] [Colors] [Scope] [Rain] [BuiltOK]
variable {τ : Hy Trial} {g : Hy Gate}

section
variable [BowAPI]
variable (hg : Ev (g ∈ layout.emitters)) (h : Wired τ g.outBank)
variable (j : Hy (Fin 2))
include hg h

lemma polar_in (b : Bool) :
    Arch τ (polarLeft g j b) (-⌊τ.N g.outBank⌋) 0 := by
  refine ⟨ride ⟨?_, h⟩ ?_, .of_forall (by intro; trivial)⟩
  · exact filter_all _ => (¡BuiltOK.valid).polarLeft_ok ¡hg j b
  · filter_upwards [integral_floor h] with _ e
    rw [Int.cast_neg, Int.cast_zero, e]
    exact neg_add_cancel _

lemma polar_out (b : Bool) :
    Arch τ (polarRight g j b) 0 ⌊τ.N g.outBank⌋ := by
  refine ⟨ride ⟨?_, h⟩ ?_, .of_forall (by intro; trivial)⟩
  · exact filter_all _ => (¡BuiltOK.valid).polarRight_ok ¡hg j b
  · filter_upwards [integral_floor h] with _ e
    rw [Int.cast_zero, zero_add, e]
    rfl

lemma polar_link (b : Bool) : Ev (polarLink g j b ∈ circuit.links) :=
  (polar_in hg h j b).trip.dst_mem.mono fun m => circuit.link_mem_sockets.mp m

end

/-! ## Comparing -/

attribute [local instance] Iris.makeFlags paint

variable [Venue] [WriterMap] [Cal.BootPlan] [DrumClean] [Ch.Gait] [Ch.Master] [CartoonAPI]
variable [ColorsOK] [ColorsGloss] [StockOK] [Cal.BootPlanOK] [Cal.BootSpecs] [WriterOK]
variable [CurvatureAPI] [ConformalAPI] [AngleAPI] [Ink] [Pigment] [PigmentAPI] [FlagsOK]

variable {k : Hy Pairing}
open Geo.Rain (bow)
section
variable {p q : Hy Span} {i j : Hy ℤ}

lemma Arch.tide (h : Arch τ p i j) (g : Ground τ k) :
    Tide (bow τ p i) (scene τ) (k p.src) (k p.dst)
      (glimmer τ k i p.src) (glimmer τ k j p.dst) (glint τ p) :=
  h.trip.tide g.light (h.src.set g i).inlaid (h.dst.set g j).inlaid

abbrev Print (τ : Hy Trial) (k : Hy Pairing) (p : Hy Span) (i j : Hy ℤ) :=
  Measured (glint τ p) (glimmer τ k i p.src) (glimmer τ k j p.dst)

lemma Ground.compare [AdvancedAPI] (g : Ground τ k) (h : Arch τ p i j)
    (l : Arch τ q i j) (e : (p.node circuit : Hy Node) = (q.node circuit : Hy Node)) :
    ∃ m : Hy ℂ, Print τ k p i j m ∧ Print τ k q i j m := by
  obtain ⟨r, f⟩ := h.staple g.setting
  exact common f.raw f.geometry f.spin (h.center f) (l.center (e ▸ f))
    (.of_forall rfl) (.of_forall rfl)
    (f.pair i h.lower (e.symm ▸ l.lower)) (f.pair j h.upper (e.symm ▸ l.upper))
    (h.tide g) (l.tide g)

end

variable [BowAPI] [AdvancedAPI]

lemma Ground.split (s : Ground τ k) (hg : Ev (g ∈ layout.emitters))
    (w : Wired τ g.outBank) (j : Hy (Fin 2)) :
    ‖let z := fun b => glint τ (polarLeft g j b) * glint τ (polarRight g j b)
     wedge (z false) (z true)‖ ≐[Budget.level YY] 1 := by
  have h := polar_in hg w j
  have l := polar_out hg w j
  have tw (b) := middle (e := polarLink g j b) s (l b).src (h b).dst 0
  obtain ⟨_, a, b⟩ := s.compare (h false) (h true) rfl
  obtain ⟨_, c, d⟩ := s.compare (l false) (l true) rfl
  refine split_foil (s.setting.separated ?_ 0) ?_ (foiled a c (tw false)) (foiled b d (tw true))
  · exact filter_all _ => ⟨¡(polar_link hg w j false), ¡(polar_link hg w j true),
      fun e => Bool.false_ne_true (congrArg Link.bit e), rfl, rfl⟩
  · exact ((a.src.bar.mul c.dst).mul a.reading).mul c.reading

end

/-! ## Palette assembly -/

section

open Code Geo Stab Param Ultra
open Ch (blank strip)

variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Scope] [Venue] [Cal.SiteCore]
  [Cal.SiteData] [Cal.CoreSeed] [Channel] [Cal.Fork] [Cal.CoreSeedOK] [ChannelOK] [SurfaceChannel]
  [Ch.Gait] [Ch.Master] [Ch.CartoonAPI] [DrumClean]

lemma backlit [Scale] {τ : Hy Trial} (h : Trial.Live τ) :
    Ev (Ray.Backlit (blank τ) (scene τ) strip) := by
  have c : Ev (∀ z ∈ strip, ContDiffAt ℝ 1 (blank τ) z) := by
    rw [ev_forall]
    intro z
    rw [ev_imp]
    intro m
    exact ((clean_at h m).field.of_le (j := 1) (.of_forall (by omega))).cd
  filter_upwards [c, SurfaceChannel.ticket h.tiny, (Ch.live_story h).carrier] with _ c s a
  have e : Set.EqOn (scene τ) (Ch.picture (blank τ)) strip :=
    fun _ m => s.i _ (le_trans (le_of_lt m) (by norm_num))
  exact ⟨Ch.isOpen_strip, c,
    fun _ m => (a.reg_picture m).congr (e.eventuallyEq_of_mem (Ch.isOpen_strip.mem_nhds m)),
    fun _ m => e m⟩

attribute [local instance] Iris.makeFlags paint

variable [Colors] [WriterMap] [Cal.BootPlan] [ColorsOK] [ColorsGloss] [StockOK] [Cal.BootPlanOK]
  [Cal.BootSpecs] [WriterOK] [BuiltOK] [FlagsOK] [CurvatureAPI] [ConformalAPI] [Ch.AngleAPI]
  [Ink] [Pigment] [PigmentOK] [PigmentExec]
  [Rain] [BowAPI] [WarpAPI] [AdvancedAPI] [PigmentAPI]

theorem paletteOK : PaletteOK := by
  refine palette (fun h => lighting h) ?_ (fun ct p _ cw hw => PigmentExec.raw ct p cw hw)
  intro _ _ _ hg h
  obtain ⟨_, s⟩ := setting h.1
  exact Ground.split ⟨backlit h.1, s⟩ hg h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Pass.Studio.paint SmoothBranching.CPU.Pass.Studio.paletteOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Studio
