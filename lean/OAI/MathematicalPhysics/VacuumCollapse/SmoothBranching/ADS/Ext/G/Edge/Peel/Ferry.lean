module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Edge.Peel.Cargo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.EdgePeelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond.Surf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorBreeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Bell.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe.API

/-!
# From activation and probes to an outgoing checkpoint

Assembly of the peel. In `Cargo` we gave a criterion for peeling the
end state to an actual output checkpoint. Here we supply it from
`Day.EndSheet` and the probe theory, using also wall and frequency
certification from the collar equations and phase dictionaries.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Edge.Peel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix

open Set ZoomCalc Ultra AxK
open Profile Bell Respond
open scoped Matrix FastInstances FastInstances.Elementwise FastOrder
sb_fix_matrix
open scoped FastAdd

variable [Zoom] {d : Day} {W : Cmd K}

structure Load (d : Day) (W : Cmd K) : Prop extends Large d, Day.EndSheet d W

abbrev Visitors := Label K → Probe.Doublet

abbrev cost (d : Day) := 0.98 * (HG * (d.height : ℝ))

theorem principal_le : principal d ≤ cost d := by
  unfold cost
  rw [mul_comm 0.98, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)) (by norm_num)

def shipment (d : Day) (W : Cmd K) (v : Visitors) : Cargo where
  μ := W.μ 0
  q := W.q
  y := (d.topAct W).y 0
  g := (d.topAct W).g 0
  a := (d.topAct W).a 0
  probe := v
  p := cost d
  χ := yardCurtain
  phase := d.guestPhase

/-! ## Physical evaluation

After stripping a *trivial* guest phase, this is just the profile
itself, with fringe control on isotropic discs at cost 100. -/

section
variable [Profile.Theory]
variable {X X₀ : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
  [Reps X X₀] [AddCommGroup X₀] [Module ℝ X₀] [RepsCart X X₀]
variable {Y Y₀ : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  [Reps Y Y₀] [AddCommGroup Y₀] [Module ℝ Y₀] [RepsCart Y Y₀]

theorem evaluate {p : ℝ} {M : Mesh X} {a : Profile.Prism X} {f : Ang → X → Y}
    (h : Pat M a p f) (k : Profile.Sound soloPad M (fun _ => a))
    (b : ∀ s x, a.Ψ s x = 0) :
    Fringe (isotropic M.s) p (f 0) := by
  have w := (((h.afterGuest k).fixLeft (x := 0) trivial).fixLeft (x := 0) trivial)
  refine (w.restrict ?_).congr fun x _ => ?_
  · exact Mesh.pad_mono (Mesh.disc_mono (by norm_num [gloss]) Subset.rfl)
  · change a.stripGuest f 0 x = _
    unfold Profile.Prism.stripGuest
    have e : build 0 0 0 (fun s => a.Ψ s x) = 0 := by
      funext i
      cases i <;> first | rfl | exact b _ _
    rw [e, sub_zero]

end

abbrev concert := Concert.top false

theorem valid : d.Valid concert 0 := ⟨trivial, (by intro h; cases h), by intro h; cases h⟩

theorem step_78 : step d ≤ 0.78 * d.k :=
  mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem step_79 : step d ≤ 0.79 * d.k :=
  mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

namespace Load
open scoped RealArith
variable (h : Load d W)
include h

theorem ret : d.ret ∈ Icc d.ret 1 := ⟨le_rfl, (shift h.sound).lo.2⟩

theorem allowed' : Allowed d concert 0 (step d) W :=
  h.allowed.mono step_79

theorem ordered : Ordered d concert 0 W :=
  h.allowed'.mono (by dsimp [Day.tickCost, step]; rarith [h.high])

theorem q : Stored (step d) (3 * σG) d.booth.optPer W.q :=
  (h.allowed'.q.fixLeft (x := 0) trivial).toStored h.poem.dummy

theorem big : 10^200 ≤ d.k := by exact_mod_cast h.tall

theorem works [Respond.Theory] : Works d concert 0 :=
  Respond.Theory.works h.sound h.big valid

theorem music [Bell.Theory] : d.Orchestra concert soloPad (fun _ => 0) :=
  (Bell.Theory.catalog h.sound).sound valid.visible

theorem μ [Bell.Theory] [Profile.Theory] :
    Swatch Yard d.booth.trueSpace (step d) (W.μ 0) :=
  ⟨evaluate h.allowed'.μ h.music.wall (fun _ _ => rfl), h.poem.tiled.μ 0⟩

-- As for Surf, the drum rate and its inverse are bounded.

theorem framed : d.seed.drum.Framed := by
  have a := h.sound.good.ticks.rate_mem.1
  have b := lt_of_lt_of_le (by norm_num : (0 : K) < 0.999) a
  refine ⟨b.ne', h.sound.good.frugal.data 4, ?_, h.sound.good.frugal.data 5⟩
  apply (Price.ofNat 2).of_abs_le
  change |d.seed.rate⁻¹| ≤ |(2 : K)|
  rw [abs_of_pos (inv_pos.mpr b)]
  exact (inv_anti₀ (by norm_num) a).trans (by norm_num)

variable [Respond.Theory]

theorem reply : Returns d concert 0 W (d.topAct W) :=
  h.works.reply h.ordered

theorem tiled : (d.topAct W).Tiled d := h.reply.tiled h.poem.tiled

theorem change : Hemmed d concert 0 (step d) (d.topAct W - d.topAct 0) :=
  (h.reply.hem.sub (h.works.reply .zero).hem).reprice (fun _ _ => h.near.mono step_78)

theorem profile [Bell.Theory] [Profile.Theory] (v) :
    (shipment d W v).Profile d where
  μ := h.μ
  q := h.q
  y := (evaluate h.change.yard.fst h.music.yard (fun _ _ => rfl)).congr fun x hx =>
    congrArg (_ - ·) (h.works.zero.y 0 x hx)
  g := (evaluate h.change.ice.fst (h.music.ice h.ret) (fun _ _ => rfl)).congr fun x hx =>
    congrArg (_ - ·) (h.works.zero.g 0 x hx)
  a := (evaluate h.change.reel.fst (h.music.reel h.ret) (fun _ _ => rfl)).congr fun x hx =>
    congrArg (_ - ·) (h.works.zero.a 0 x hx)
  tilesY := fun _ t x _ => congrArg Prod.fst (h.tiled.yard 0 t x)
  tilesG := fun _ t x _ => congrArg Prod.fst (h.tiled.ice 0 t x)
  tilesA := fun _ t x _ => congrArg Prod.fst (h.tiled.reel 0 t x)
  skew := h.reply.collar.skew 0
  symm := h.reply.symm 0
  lofted := fun _ a _ b c => congrArg Prod.fst (h.reply.lofty h.poem.lofty 0 a b c)

/-! ## The wall -/

variable [SpoolTheory] {x : KV 4}

omit [SpoolTheory] in
theorem fabric (a : x ∈ Yard) (b : x ∈ Foam (1/4)) :
    (d.topAct W).g 0 x = d.seed.drum.fabric ((d.topAct W).y 0) x :=
  (h.reply.through.g _ _ (yard_subset_ice a) b).trans (h.reply.fabric _ _ a)

variable [Bell.Theory]
open Filter

theorem germ (a : x ∈ Yard) (b : x ∈ Foam (1/4)) :
    (d.topAct W).g 0 =ᶠ[nhdsZ x] d.seed.drum.fabric ((d.topAct W).y 0) := by
  have c := h.music.yard.cozy
  have s : (yardM concert).Sat (Foam (1/4)) :=
    sat_foam (Price.one.of_abs_le (by norm_num))
  exact mem_of_superset (c.nhds a) fun _ k => h.fabric (c.sub a k) ((s a k).mpr b)

variable [ArcTheory] [Profile.Theory]

theorem jet [SurfTheory] [Drums.Theory] (hx : z x = 0) :
    WAction.jet ((d.topAct W).g 0) x = WAction.jet d.seed.drum.blank x := by
  have a := brink_yard (wall_brink hx)
  have e := h.germ a (brink_foam (wall_brink hx))
  have f : HolAt ((d.topAct W).g 0) x :=
    h.reply.hem.ice.fst.holAt (h.music.ice h.ret) (i := 0) trivial 0 (yard_subset_ice a)
  rw [← Letter.bundle_eq_jet f, Letter.bundle_congr e, Letter.bundle_eq_jet (f.congr e)]
  have k := (SurfTheory.wake h.sound h.big valid h.reply.collar h.reply.hem.yard.fst
    h.reply.small.y h.ordered.μ).wall 0 x hx
  rw [map_zero] at k
  exact k.jet (h.reply.collar.wave _ _ a)

variable [Silk.Ward] [Drums.FrameTheory]

theorem cauchy (v) (hx : z x = 0) :
    d.seed.drum.CauchyAt d.seed.charge ((shipment d W v).seed d).pot ((d.topAct W).y 0) x := by
  have a := h.reply.collar.wall 0 x hx
  rw [map_zero] at a
  refine ⟨a.1, a.2.trans ?_⟩
  have f : HolAt (d.seed.pot + W.μ 0) x :=
    (show HolAt d.seed.pot x from ⟨_, h.sound.good.ready.pot.hol x⟩).add
      (h.ordered.μ.holAt h.music.wall (i := 0) trivial 0 (brink_yard (wall_brink hx)))
  have e : d.seed.pot + W.μ 0 =ᶠ[nhdsZ x] ((shipment d W v).seed d).pot :=
    mem_nhdsZ.mpr ⟨_, (((shipment d W v).hand d).pot_eq h.sound (wall_brink hx)).symm⟩
  obtain ⟨_, i, _⟩ := Silk.Ward.initial h.framed
  exact i.congr (Silk.around_of_wall hx) f (f.congr e) (e.mono fun _ hy _ => hy) _

theorem shore [SurfTheory] [Drums.Theory] (v) : (shipment d W v).Shore d where
  fabric _ hx := (h.fabric (brink_yard hx) (brink_foam hx)).symm
  wave _ hx := h.reply.collar.wave 0 _ (brink_yard hx)
  jet _ := h.jet
  cauchy _ := h.cauchy v

end Load

/-! ## Frequencies -/

theorem listen (h : d.Sound) {j i x}
    (a : InWindow d.booth.toTicks d.pencil j i (Check.wide true) x) : d.listening i j x := by
  obtain ⟨n, hn, b⟩ := a
  exact ⟨0, .zero, n, hn, b.trans (mul_le_mul_of_nonneg_right
    (by norm_num [Check.wide]) h.good.ticks.pitch_pos.le)⟩

theorem frequency [Bell.Theory] (h : d.Sound) (v) :
    (shipment d W v).Frequency d := by
  have s := (Bell.Theory.singles h).guest
  constructor
  · refine ⟨Fringe.pi fun i => ?_, fun l _ _ ht x _ => funext fun i => s.period l i ht x⟩
    have b := s.fringe (.id (s := (labels d).set)) (fun _ => id) i
    exact (b.restrict (Pad.prod_mono le_rfl (Mesh.pad_mono
      (Mesh.disc_mono (by norm_num [gloss]) Subset.rfl)))).mono (by norm_num [Check.phasePrice])
  · intro l hl i x hx k
    exact (s.phase i hl x (front_ice h hx) (listen h k)).mono (by norm_num [gain, Check.phaseGain])
  · intro l _ i x hx _
    change Price _ (d.guestPhase l i x - _)
    rw [s.wall l i hx, sub_self]
    exact .zero

/-! ## Miscellaneous -/

theorem helm [PorchTheory] [ArcTheory] [ElemTheory] (h : d.Sound) : Helm d where
  hol := h.optics.holAt_a
  safe t e _ hx b := by
    refine h.optics.optSafe hx ?_ ?_ (by norm_num)
    · rw [e]
      exact (mem_disc.mp b).fst
    · exact (mem_disc.mp b).snd

theorem off {x} (hx : Check.onset true ≤ z x) : yardCurtain x = 0 := by
  refine yardCurtain_zero (le_trans ?_ hx)
  have a : High 0 (300 * wallUnit) :=
    ((Price.ofNat 300).mul wallUnit_exact.price).high (by rw [zero_add]; exact wallFee_pos)
  have b := (abs_lt.mp a.abs_lt_mon).2
  rw [mon_zero] at b
  change _ ≤ 1/100
  linarith only [b]

theorem mean_goal : mean d ≤ 3.10 * (HG * d.height) := by
  rw [mul_comm 3.10, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)) (by norm_num)

theorem single_goal : single d ≤ 2.8 * (HG * d.height) := by
  rw [mul_comm 2.8, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by norm_num) (by positivity)) (by norm_num)

theorem coda_le (h : d.Sound) : d.coda ≤ night d :=
  add_le_add le_rfl (div_lt_self h.good.slide_pos (by norm_num)).le

theorem on_ice (h : d.Sound) : front d ⊆ d.booth.Ice d.coda :=
  fun _ hx => ice_mono h.good.ticks (coda_le h) (scene_ice hx)

theorem on_reel (h : d.Sound) : back d ⊆ d.booth.Reel d.coda :=
  Booth.reel_mono h.good.ticks (coda_le h)

/-! ## Mean residual identification -/

namespace Load

variable [Respond.Theory] (h : Load d W) {v : Visitors} (k : Probe.Guest d W v)
include h k

theorem residual {x} (hx : x ∈ front d) : Price (mean d)
    (WAction.B omega ((d.topAct W).g 0) x + ∫ᶻ l, (v l).soft.E x ∂(labels d)) := by
  have e : ∫ᶻ l, (v l).soft.E x ∂(labels d) =
      Metre.batch d.guestGrid (fun l => (d.guestDebt W l).E 0 x) :=
    (integralZ_congr (g := fun l => (d.guestDebt W l).E 0 x)
      (fun l hl => congrArg (fun r => Probe.Reply.E r x) (k.link l hl))).trans
      (Metre.batch_integral ..).symm
  rw [e, ← h.reply.ein _ _ (front_ice h.sound hx)]
  exact (h.E 0 x (on_ice h.sound hx)).mono mean_goal

theorem optical {x} (hx : x ∈ back d) : Price (mean d)
    (d.booth.kl ((d.topAct W).g 0) ((d.topAct W).a 0) (clean (d.seed.loft + W.q)) x +
      ∫ᶻ l, (v l).soft.O x ∂(labels d)) := by
  have e : ∫ᶻ l, (v l).soft.O x ∂(labels d) =
      Metre.batch d.guestGrid (fun l => (d.guestDebt W l).O 0 x) :=
    (integralZ_congr (g := fun l => (d.guestDebt W l).O 0 x)
      (fun l hl => congrArg (fun r => Probe.Reply.O r x) (k.link l hl))).trans
      (Metre.batch_integral ..).symm
  rw [e, ← h.reply.opt _ _ (back_reel h.sound hx)]
  exact (h.O 0 x (on_reel h.sound hx)).mono mean_goal

end Load

variable [ArcTheory] [SpoolTheory] [Respond.Theory] [SurfTheory] [Bell.Theory]
  [Profile.Theory] [Drums.FrameTheory] [Drums.Theory] [Silk.Ward]

theorem Load.packed (h : Load d W) {v : Visitors} (k : Probe.Guest d W v) :
    (shipment d W v).Packed d where
  toLarge := h.toLarge
  mass := (Bell.Theory.catalog h.sound).soon.labels_mass
  profile := h.profile v
  shore := h.shore v
  freq := frequency h.sound v
  price := principal_le
  off _ := off
  lift := k.lift
  book := k.book
  lofted l hl := by
    change Lofted _ (v l).soft.a
    rw [k.link l hl]
    exact fun _ a _ b c => congrArg Prod.fst (h.lofty l hl 0 a b c)
  residual _ hx := h.residual k (lane_scene hx)
  optical _ hx := h.optical k (Booth.rink_reel hx)
  leg l hl i x hx := (k.leg l hl i x _ fun θ =>
    h.head l hl θ x (on_ice h.sound (lane_scene hx))).mono single_goal

variable [ElemTheory] [GenericTheory] [IntegrationTheory] [AxK.Theory]
  [Letter.Theory] [PorchTheory] [Metre.Theory] [Probe.Theory]

theorem discharge (hd : d.Sound) (big : 10^200 ≤ d.k) (c : d.CubeCapability)
    (a : d.Ignites) (b : d.pencil.Near d.seed.pen (0.27 * d.k / HG)) :
    ∃ s : Seed K, s.CloseTo d.seed (d.k / (5 * HG)) ∧
      ∃ w, Check.Output s (night d) w d.soon HG d.height := by
  obtain ⟨W, hh⟩ := Metre.Theory.activate hd big a c
  have h : Load d W := ⟨⟨hd, by exact_mod_cast big⟩, hh⟩
  obtain ⟨v, k⟩ := Probe.Theory.guest hd big h.ordered h.poem.tiled
  exact (h.packed k).clear (helm hd) b

omit [Zoom] in
theorem make [Request] [Design] [Block] [Foundry] [Foundry.Cubic] :
    Foundry.Peel where
  peel := (Foundry.Cubic.cubic.and (.height (10^200))).mp
    (fun _ hd pair => discharge hd pair.2 pair.1)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Edge.Peel.make

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Edge.Peel
