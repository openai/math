module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.BridgeAngle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Performance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.ExtraSmall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Pact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Teller
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Shape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Street
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWardrobeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Bridge rays and their interactions

Develops the kinematics, including the axial peg estimates, on
both bridge and mating pieces. Uses it to classify interactions
between *different cells*, including also the interactions
with the arching pieces; and to verify scanner transversality.

* `incidence`: starting from the kinematics. For all relevant
  crossings we have very strong transversality estimates using
  the peg band widths, leading to exact-price gap tests.
* `kinematics`: the kinematics itself, including velocities
  and comparison of the momentum with the Schwarzschild
  calculation. `Dance.aimed` gives the tests on all relevant
  ink patches.
* `twinArc`: verifying gaps in scanner tests (uses somewhat
  less precision).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Angle

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open ZoomCalc ZoomCalc.Cart DSL Silo Stave Spark Heng
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

noncomputable section
open scoped KSolve

variable [Grain] [Zoom]

local notation "P" => K.real Grain.p

private theorem pp : 0 < P := by
  simpa only [map_zero] using K.real_strictMono Grain.pos

private theorem pt : P ≤ 1 / 10 ^ 120 := by
  simpa only [map_one, map_ofNat, map_pow, map_div₀] using K.real_strictMono.monotone Grain.tiny

private theorem pgap (m n : ℕ) (h : n < m := by decide) :
    P ^ m ≤ 1e-30 * P ^ n ∧ 0 < P ^ m := by
  refine ⟨(pow_le_pow_of_le_one pp.le (by ksolve [pt]) (show n + 1 ≤ m from h)).trans ?_,
    pow_pos pp _⟩
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (by ksolve [pt]) (pow_pos pp _).le

section Scale
variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [Province.Trust] [ExtraSmall]
variable [AlmanacTables] [Desk] [Calendar]

private theorem scale {p : Province} (hp : p.OK) :
    0 < p.hall.s ∧ p.hall.s ≤ p.hall.d ∧ p.hall.d ≤ P ^ 30 := by
  have k := K.real_strictMono.monotone ExtraSmall.tiny
  simp only [map_pow, map_ofNat, map_div₀] at k
  refine ⟨?_, ?_, hp.margin.trans (by ksolve [k, pow_pos pp 30])⟩
  · rw [hp.depot.s_eq]
    exact season.pos _
  · rw [hp.depot.s_eq, hp.depot.d_eq, ← season.one]
    apply season.anti
    rw [T.sVal, T.hVal, T.εVal]
    price []

end Scale

/-! ## Peg test for crossings -/

section Ping

/-- Raywise test, with a peg band `U`. -/
structure Ping (U : Set K) (σ : K) (x : K4) (g : Geod.Mat4 K) (v k : K4) : Prop where
  frame : Heng.Frame σ x g
  ray : Ray g v
  peg : Heng.peg x g v ∈ U
  symbol : ∃ c : K, |c| ∈ Set.Icc 0.1 10 ∧ size (c • k - g *ᵥ Heng.dir v) ≤ P ^ 20

def Spaced (U V : Set K) : Prop :=
  ∀ ⦃u⦄, u ∈ U → ∀ ⦃v⦄, v ∈ V → P ^ 8 ≤ |u - v|

theorem Spaced.symm {U V : Set K} (h : Spaced U V) : Spaced V U :=
  fun _ hv _ hu => (h hu hv).trans_eq (abs_sub_comm ..)

variable [GenericTheory]

theorem heard {U V : Set K} {σ : K} {x : K4} {g g' : Geod.Mat4 K}
    {v v' k k' : K4} (w : Ping U σ x g v k) (w' : Ping V σ x g' v' k')
    (gap : Spaced U V) (hs : σ ≤ P ^ 30) :
    ExactPrice 0 (Geod.bil g (Heng.dir v) (Heng.dir v')) ∧
    ExactPrice 0 (k ⬝ᵥ Heng.dir v') := by
  have a : Apart x g g' v v' (P ^ 8) := by
    refine ⟨pow_pos pp _, by ksolve [pgap 8 0], ?_, .inr (gap w.peg w'.peg)⟩
    rw [← sub_sub_sub_cancel_right g g' (Geod.Round.schwarz x)]
    apply le_trans (b := 100 * σ + 100 * σ) _ (by rw [← pow_mul]; ksolve [hs, pgap 30 (8 * 2)])
    rw [sub_eq_add_neg]
    refine (size_add_le ..).trans (add_le_add w.frame.close ?_)
    rw [size_neg]
    exact w'.frame.close
  have p : Low 0 (P ^ 8) := by
    simpa using (ExactPrice.real Grain.pos.ne').low.pow 8
  refine ⟨(a.ring w.frame w'.frame w.ray w'.ray).exact_zero p, ?_⟩
  obtain ⟨c, hc, hk⟩ := w.symbol
  have pe : ExactPrice 0 (c * (k ⬝ᵥ Heng.dir v')) :=
    (a.chime w.frame w'.frame w.ray w'.ray
      (hk.trans (by rw [← pow_mul]; ksolve [pgap 20 (8 * 2)]))).exact_zero p
  have cheap : Low 0 (0.1 : K) := by zprice []
  have d : ExactPrice 0 c :=
    ⟨(Price.ofNat 10).of_abs_le (hc.2.trans (le_abs_self _)),
      cheap.of_abs_le ((abs_of_nonneg (by norm_num)).trans_le hc.1)⟩
  simpa only [sub_self, mul_div_cancel_left₀ _ d.ne_zero] using pe.div d

end Ping

section

variable [Request] [Design] [Forecast] [PiecerAll]

def Heard (σ : K) (a : Take) (U : Set K) : Prop :=
  ∀ ⦃e v z⦄,
    let f := a.half e v
    let x := f.win.pos z
    (Bright (f.light z) ∨ Bright (f.mark a.short z)) →
      Ping U σ x (f.shot.g x) (f.shot.head 0 z) (f.shot.gradient z)

omit [Grain] [Request] [Design] [Forecast] [PiecerAll] in
theorem visible {f : Half K} {r : Gear} {z : Coord K} {s : Bool} (h : f.Groom r)
    (hz : Bright (f.light z) ∨ Bright (f.mark s z)) : f.Visible z := by
  have pos {t : K} (ht : Bright t) : 0 < t := by
    obtain ⟨a, ha, h⟩ := ht
    simpa only [map_zero] using (K.real_strictMono ha).trans_le h
  refine .inl ⟨s, ?_⟩
  rcases hz with hz | hz
  · exact (h.haze_light s (pos hz)).symm ▸ one_pos
  · exact (h.haze_mark (pos hz)).symm ▸ one_pos

theorem Heard.intro [Geod.LensTheory] {σ : K} {a : Take} (c : a.Clean) {U : Set K}
    (h : ∀ e v z,
      let f := a.half e v
      let x := f.win.pos z
      f.Visible z → 0 < f.ink z →
        Ping U σ x (a.b.nom v x) (f.guide.heading z) (f.grad z)) :
    Heard σ a U := by
  intro e v z f x hz
  have g : f.Groom _ := (c.solo.fit.broad e).groom v
  have vi := visible g hz
  have k := g.check (.inl vi)
  have i : Bright (f.ink z) := ⟨1, one_pos, by rw [map_one, k]⟩
  have m : f.shot.g = a.b.nom v := c.solo.fit.metric ..
  rw [g.head i, g.gradient i, m]
  exact h e v z vi (k.symm ▸ one_pos)

theorem Heard.duet [GenericTheory] {σ : K} (hs : σ ≤ P ^ 30)
    {a b : Take} {U V : Set K} (ha : Heard σ a U) (hb : Heard σ b V) (gap : Spaced U V)
    {t : Toll} (ht : 0 ≤ t.charge) (i : Bool) :
    a.Duet b t i .clear := by
  have cost (a : Take) : 0 ≤ (a.costume t).h :=
    div_nonneg ht (by positivity)
  have p (e v) {z z'} :
      let f := a.half e v
      let g := b.half i v
      (Bright (f.light z) ∨ Bright (f.mark a.short z)) → Bright (g.light z') →
        f.win.pos z = g.win.pos z' →
        ExactPrice 0 (f.shot.ring g.shot z z') ∧ ExactPrice 0 (f.shot.chime g.shot z z') := by
    intro f g hz hz' eq
    have b' : Ping V σ (f.win.pos z) (g.shot.g (f.win.pos z))
        (g.shot.head 0 z') (g.shot.gradient z') := by
      rw [eq]
      exact hb (.inl hz')
    exact heard (ha hz) b' gap hs
  refine ⟨?_, nofun, ?_⟩
  · constructor
    · intro _ e v
      exact ⟨fun h k eq => (p e v (.inl h) k eq).1.low.mono (add_nonneg (cost _) (cost _)),
        fun h k eq => (p e v (.inr h) k eq).2.low.mono (add_nonneg (cost _) (cost _))⟩
    all_goals nofun
  · intro _ _ _ _ v x e z z' hz hz'
    have eq u hu := (hz.pos u hu).trans (hz'.pos u hu).symm
    exact {
      ring := fun _ h k => ⟨0, fun u hu =>
        (p e (v u) (.inl (h u hu)) (k u hu) (eq u hu)).1, fun h => (lt_irrefl _ h).elim⟩
      chime := fun _ h k => ⟨0, fun u hu =>
        (p e (v u) (.inr (h u hu)) (k u hu) (eq u hu)).2, fun h => (lt_irrefl _ h).elim⟩
      sep := nofun
      phase := nofun
    }

end

/-! ### Use of the peg test -/

def bridge (t : ℝ) : Set K :=
  {u | |u - K.real t| ≤ P ^ 20}

def arch : Set K := Set.Icc 0.41 0.42

theorem spaced_bridge {t w : ℝ} (h : Grain.p ^ 7 ≤ |t - w|) : Spaced (bridge t) (bridge w) := by
  intro u hu v hv
  simp only [bridge, Set.mem_ofPred_eq] at hu hv
  have g := K.real_strictMono.monotone h
  rw [map_pow, abs_eq_max_neg, K.real_strictMono.monotone.map_max, map_neg,
    ← abs_eq_max_neg, map_sub] at g
  ksolve [hu, hv, g, pgap 8 7, pgap 20 7]

theorem spaced_arch {t : ℝ} (h : t ∈ Set.Icc 2.5 2.7) : Spaced arch (bridge t) := by
  intro u hu v hv
  simp only [bridge, Set.mem_ofPred_eq] at hv
  have g : 2 ≤ K.real t := by
    rw [← map_ofNat K.real]
    exact K.real_strictMono.monotone ((by norm_num : (2 : ℝ) ≤ 2.5).trans h.1)
  ksolve [g, hu.2, hv, pgap 8 0, pgap 20 0]

section
variable [Request] [Design] [Forecast] [PiecerAll]
variable [Block] [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Desk] [Calendar]

omit [Grain] [Rider] in
theorem valid {p : Province} {s : Stagebill} {a : Take} {t}
    (hs : s.OK p) (h : a.Pays s t) : a.Valid p :=
  ⟨h.plays, s.i, s.w, by rw [h.eq]; exact hs⟩

omit [Grain] in
theorem cost [Cash] {p : Province} {s : Stagebill} {a : Take} {t}
    (hp : p.OK) (hs : s.OK p) (h : a.Pays s t) : 0 ≤ t.charge := by
  have h' := h.fees
  rw [h.eq] at h'
  have m := (Cash.audit hp hs).means h'
  have free : 0 ≤ t.fee := by
    rcases m.fee with h | ⟨_, h⟩
    · rw [h]
      price [Calendar.dw_nonneg, m.η]
    · exact h.ge
  exact (mul_nonneg (by positivity) (free.trans m.cap_fee)).trans m.cap_charge

variable [Film] [Geod.LensTheory]

theorem bridge_heard {p : Province} {a : Take} {u} (hp : p.OK) (ha : a.Valid p)
    (k : Aimed a u) : Heard p.hall.s a (bridge u) := by
  obtain ⟨_, _, e⟩ := ha.event
  rw [← e.hall]
  refine Heard.intro (Film.clean hp ha) ?_
  intro _ _ _ _ _ _ hi
  have b := k hi
  have bp := b.peg
  have bs := b.symbol
  rw [map_pow] at bp bs
  exact ⟨b.frame, b.ray, bp, _, (by rw [Set.mem_Icc]; ksolve [b.time.1, b.time.2]), bs⟩

end

section
variable [Request] [Design] [Forecast] [PiecerAll]
variable [Block] [Aperture] [Vista] [Bell] [Rider]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [Province.Trust] [ExtraSmall]

variable [Film] [Geod.LensTheory]

section
variable [AlmanacTables] [Desk] [Calendar]

theorem arch_heard [Arch.Scope] {p : Province} {a : Take} (hp : p.OK)
    (ha : a.Valid p) (ra : a.role = .arc) : Heard p.hall.s a arch := by
  obtain ⟨_, _, e⟩ := ha.event
  rw [← e.hall]
  refine Heard.intro (Film.clean hp ha) ?_
  intro _ _ _ _ _ vi _
  obtain ⟨fr, ray, _, peg, c, hc, hs⟩ := Arch.Scope.ray hp ra ha _ _ _ (.inl vi)
  refine ⟨fr, ray, peg, c, ⟨hc.1, hc.2.trans (by norm_num)⟩, hs.trans ?_⟩
  rw [e.hall]
  exact (pow_le_of_le_one hp.depot.d_pos.le (hp.depot.d_small.trans (by ksolve []))
    (s_pos (by decide +kernel)).ne').trans (by ksolve [scale hp, pgap 30 20])

variable [Kinematics] [Cash] [GenericTheory]

theorem duet {p : Province} {a b : Take} {t} {s s' : Stagebill}
    (hp : p.OK) (hs : s.OK p) (hs' : s'.OK p)
    (ra : Part a.role) (rb : Part b.role) (ne : a.cell ≠ b.cell)
    (ha : a.Pays s t) (hb : b.Pays s' t) (i) : a.Duet b t i .clear := by
  have a := valid hs ha
  have b := valid hs' hb
  obtain ⟨_, _, u, v, gap⟩ := Kinematics.pair hp a ra b rb ne
  obtain ⟨_, s, d⟩ := scale hp
  exact Heard.duet (s.trans d) (bridge_heard hp a u) (bridge_heard hp b v)
    (spaced_bridge gap) (cost hp hs ha) _

theorem mixed [Arch.Scope] {r : Role} (hr : Part r) : Role.Mixed .arc r := by
  intro p g hp hg _ _ _ _ _ _ roles ha hb i
  have a := valid (hg.day _) ha
  have b := valid (hg.day _) hb
  have ht := cost hp (hg.day _) ha
  obtain ⟨_, s, d⟩ := scale hp
  rcases roles with ⟨ra, rfl⟩ | ⟨rfl, rb⟩
  · obtain ⟨_, h, v⟩ := Kinematics.ray hp b hr
    exact Heard.duet (s.trans d) (arch_heard hp a ra) (bridge_heard hp b v)
      (spaced_arch h) ht _
  · obtain ⟨_, h, u⟩ := Kinematics.ray hp a hr
    exact Heard.duet (s.trans d) (bridge_heard hp a u) (arch_heard hp b rb)
      (spaced_arch h).symm ht _

end

omit [Zoom]

variable [Arch.Scope] [Kinematics] [Cash] [GenericTheory]

public theorem incidence : Incidence where
  bm := by
    intro _ _ _ _ p g hp hg _ a _ b _ _ roles ha hb
    have ne : a.cell ≠ b.cell := by
      intro e
      have r : a.role.rank = b.role.rank := congrArg Year.Cell.rank e
      rcases roles with ⟨ra, rb⟩ | ⟨ra, rb⟩ <;> rw [ra, rb] at r <;> (revert r; decide)
    rcases roles with ⟨ra, rb⟩ | ⟨ra, rb⟩
    · exact duet hp (hg.day _) (hg.day _) (.inl ra) (.inr rb) ne ha hb
    · exact duet hp (hg.day _) (hg.day _) (.inr ra) (.inl rb) ne ha hb
  archBridge hp := mixed (.inl rfl) hp
  archMate hp := mixed (.inr rfl) hp
  duet := duet

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.Angle.incidence
end

/-! ## Kinematics

On each run we have a precise description of longitude speed.
Compare angular and temporal momentum with those for Schwarzschild.
-/

namespace Bearings

open AxK Geod.Round ZoomCalc.BigZ

section
open scoped KSize
omit [Grain]

/-- The point in the bridge chart, on an ink patch. -/
structure Port (s : K) (x : K4) : Prop where
  lat : |x 3| ≤ 0.93
  radius : x 2 ∈ Set.Icc 0 0.25
  small : s ∈ Set.Ioc 0 1e-20

variable {s : K} {x : K4}

theorem Port.dom (p : Port s x) : physical s x ∈ polarDom := by
  have hi : 2 ≤ (K.pi : K) := by
    simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.two_le_pi
  exact ⟨by show 0 < 3 + s * x 2; ksolve [p.small.1, p.radius.1],
    by show |x 3| < _; ksolve [p.lat, hi]⟩

theorem dot_axis (y u : K4) : AxK.axis y ⬝ᵥ u = y 1 * u 2 - y 2 * u 1 := by
  rw [dotProduct, Fin.sum_univ_four]
  show 0 * u 0 + -y 2 * u 1 + y 1 * u 2 + 0 * u 3 = _
  ring

variable [AxK.Theory]

theorem Port.rad (p : Port s x) : srad (cart s x) = 3 + s * x 2 :=
  srad_polar p.dom

theorem Port.bind (p : Port s x) : |srad (cart s x) - 3| ≤ s := by
  ksolve [p.rad, p.small.1, p.radius.1, p.radius.2]

theorem Port.band (p : Port s x) : cart s x ∈ band :=
  p.bind.trans (by ksolve [p.small.2])

theorem pair (y u : K4) :
    (schwarz y *ᵥ u) 0 = (-1 + 2 / srad y) * u 0 ∧
    AxK.axis y ⬝ᵥ (schwarz y *ᵥ u) = AxK.axis y ⬝ᵥ u := by
  simp only [schwarz, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, KerrK.square, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dt_dotProduct]
  have dy : AxK.axis y ⬝ᵥ dr y = 0 := by
    rw [dot_axis]
    show y 1 * ((srad y)⁻¹ * y 2) - y 2 * ((srad y)⁻¹ * y 1) = _
    ring
  constructor
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, show dr y 0 = 0 from rfl,
      show (dt : K4) 0 = 1 from rfl, smul_eq_mul]
    ring
  · have e : AxK.axis y ⬝ᵥ dt = 0 := by rw [dotProduct_comm, dt_dotProduct]; rfl
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, e, dy,
      smul_zero, add_zero, sub_zero]

variable [GenericTheory]

theorem read {y u : K4} {g : Geod.Mat4 K} (f : Heng.Frame s y g)
    (hr : Ray g u) (ht : |u 0| ≤ 6) (near : |srad y - 3| ≤ s) :
    |(g *ᵥ u) 0 + u 0 / 3| ≤ 1e5 * s ∧
    |AxK.axis y ⬝ᵥ (g *ᵥ u) - AxK.axis y ⬝ᵥ u| ≤ 1e5 * s := by
  have t : size (g *ᵥ u - schwarz y *ᵥ u) ≤ 5000 * s := by
    rw [← Matrix.sub_mulVec]
    ksize [f.close, f.speed hr.null, ht]
  obtain ⟨time, m⟩ := pair y u
  constructor
  · have z : |(schwarz y *ᵥ u) 0 + u 0 / 3| ≤ 10 * s := by
      rw [time, show u 0 / 3 = (1 / 3) * u 0 by ring, ← add_mul]
      have b : |-1 + 2 / srad y + 1 / 3| ≤ s := by ksolve [near, f.small]
      ksolve [b, ht]
    have e : |(g *ᵥ u) 0 - (schwarz y *ᵥ u) 0| ≤ 5000 * s := by ksize [t]
    ksolve [e, z]
  · rw [← m, ← dotProduct_sub, dot_axis]
    have b : |y 1| ≤ 4 ∧ |y 2| ≤ 4 := by
      show |ksp y 0| ≤ 4 ∧ |ksp y 1| ≤ 4
      ksize [f.position]
    ksize [t, b]

end

/-- Pointwise estimates in Cartesian coordinates. `s` is the
thickness, `σ` the sign. -/
structure Ski (s : K) (y u : K4) (σ : K) (pitch : ℝ) : Prop where
  sign : |σ| = 1
  thin : s ∈ Set.Ioc 0 (P ^ 30)
  near : |srad y - 3| ≤ s
  time : |u 0 - σ * K.sqrt 27| ≤ 7 * P ^ 30
  rad : |dr y ⬝ᵥ u| ≤ 100 * s
  axis : |AxK.axis y ⬝ᵥ u + σ * K.real pitch * 9| ≤ 100 * P ^ 30

namespace Ski
variable {s σ : K} {pitch : ℝ} {y u : K4} {g : Geod.Mat4 K}
  (h : Ski s y u σ pitch)
include h

theorem rapid : 5 ≤ |σ * K.sqrt 27| ∧ |σ * K.sqrt 27| ≤ 5.5 := by
  rw [abs_mul, h.sign]
  ksolve []

theorem launch : |u 0| ∈ Set.Icc 4 6 := by
  rw [Set.mem_Icc]
  ksolve [h.time, h.rapid, pgap 30 0]

theorem radial : |dr y ⬝ᵥ Heng.dir u| ≤ 1e9 * s := by
  rw [Heng.dir, dotProduct_smul, smul_eq_mul]
  rw [abs_mul, abs_inv]
  refine (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ ?_)).trans
    (h.rad.trans (by ksolve [h.thin.1]))
  exact (by norm_num : (1 : K) ≤ 4).trans h.launch.1

theorem peg [AxK.Theory] [GenericTheory]
    (f : Heng.Frame s y g) (hu : Ray g u) (hp : |K.real pitch| ≤ 1) :
    |Heng.peg y g u - K.real (Real.sqrt 27 * pitch)| ≤ K.real (Grain.p ^ 20) := by
  rw [map_mul, ← K.sqrt_real, map_ofNat, map_pow]
  change |(_ / (g *ᵥ u) 0 - _)| ≤ _
  rw [← dot_axis]
  obtain ⟨t, a⟩ := read f hu h.launch.2 h.near
  have ht : |(g *ᵥ u) 0 + σ * K.sqrt 27 / 3| ≤ 1e6 * P ^ 30 := by
    ksolve [t, h.thin.2, h.time]
  have ha : |AxK.axis y ⬝ᵥ (g *ᵥ u) + σ * K.real pitch * 9| ≤ 1e6 * P ^ 30 := by
    ksolve [a, h.thin.2, h.axis]
  have en : 1 ≤ |(g *ᵥ u) 0| := by ksolve [ht, h.rapid, pgap 30 0]
  have err :
      |AxK.axis y ⬝ᵥ (g *ᵥ u) - K.sqrt 27 * K.real pitch * (g *ᵥ u) 0| ≤ P ^ 20 := by
    rw [show _ - _ =
        (AxK.axis y ⬝ᵥ (g *ᵥ u) + σ * K.real pitch * 9) -
        K.sqrt 27 * K.real pitch * ((g *ᵥ u) 0 + σ * K.sqrt 27 / 3) by
          linear_combination σ * K.real pitch / 3 * K.sq_sqrt (show (0 : K) ≤ 27 by norm_num)]
    refine (abs_sub _ _).trans ((add_le_add ha ?_).trans
      (show 1e6 * P ^ 30 + (6 * 1) * (1e6 * P ^ 30) ≤ _ by ksolve [pgap 30 20]))
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (by ksolve []) hp (abs_nonneg _) (by norm_num))
      ht (abs_nonneg _) (by norm_num)
  rw [div_sub' (by ksolve [en]), mul_comm ((g *ᵥ u) 0), abs_div]
  exact le_trans (div_le_self (abs_nonneg _) en) err

end Ski

theorem ski [AxK.Theory] {f : Plate} (hf : f.Ready) {s σ ε : K} {q x w : K4}
    (p : Port s x) (hs : s ≤ P ^ 30)
    (h : f.Line σ ε q x w) (view : f.View σ x)
    (he : ε ≤ P ^ 30) :
    Ski s (cart s x) (tangent s x w) σ f.pitch := by
  refine ⟨h.sign, ⟨p.small.1, hs⟩, p.bind, ?_, ?_, ?_⟩
  · rw [tangent_time]
    exact h.time.trans (by ksolve [he])
  · rw [dr_tangent p.dom]
    have w2 : |w 2| ≤ 100 := by
      ksolve [hf.speedBox h.latitude view.label, h.slope, h.pace.1, h.pace.2, he, pgap 30 0]
    rw [abs_mul, abs_of_pos p.small.1, mul_comm]
    exact mul_le_mul_of_nonneg_right w2 p.small.1.le
  · rw [axis_tangent, mul_pow, mul_assoc]
    let r := 3 + s * x 2
    let c := K.cos (x 3)
    let z := σ * K.real f.pitch
    have c₀ : 0.56 ≤ c := (hf.cos_gap (by ksolve [p.lat])).1
    have z₀ : |z| ≤ 1 := by
      unfold z
      rw [abs_mul, h.sign, one_mul]
      exact hf.pitchNear.le
    have w₁ : |c ^ 2 * w 1 + z| ≤ P ^ 30 := by
      have b : |w 1 + z / c ^ 2| ≤ _ := h.pitch.trans he
      rw [← mul_div_cancel₀ z (by ksolve [c₀] : c ^ 2 ≠ 0), ← mul_add, abs_mul]
      have c₁ : c ≤ 1 := K.cos_le_one _
      exact (mul_le_of_le_one_left (abs_nonneg _) (by ksolve [c₀, c₁])).trans b
    have r₀ : |r - 3| ≤ P ^ 30 := (p.rad ▸ p.bind).trans hs
    change |r ^ 2 * (c ^ 2 * w 1) + z * 9| ≤ _
    rw [show _ + _ = r ^ 2 * (c ^ 2 * w 1 + z) - (r - 3) * (r + 3) * z by ring]
    refine (abs_sub ..).trans ((add_le_add ?_ ?_).trans
      (show 16 * P ^ 30 + P ^ 30 * 7 ≤ _ by ksolve [pgap 30 0]))
    · rw [abs_mul]
      have b : 0 ≤ r ∧ r ≤ 4 := by ksolve [r₀, pgap 30 0]
      exact mul_le_mul (by ksolve [b]) w₁ (abs_nonneg _) (by norm_num)
    · rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) z₀).trans ?_
      rw [abs_mul]
      exact mul_le_mul r₀ (by ksolve [r₀, pgap 30 0]) (abs_nonneg _) (pgap 30 0).2.le

theorem bodkin [AxK.Theory] [GenericTheory] {s σ : K} {y u k : K4}
    {g : Geod.Mat4 K} {pitch : ℝ}
    (h : Ski s y u σ pitch) (hp : |K.real pitch| ≤ 1)
    (f : Heng.Frame s y g) (hu : Geod.bil g u u = 0)
    (symbol : size (9 • k + g *ᵥ u) ≤ K.real (Grain.p ^ 20)) :
    Bodkin s y g u k (Real.sqrt 27 * pitch) := by
  have r : Ray g u := ⟨by ksolve [h.launch.1], hu⟩
  refine ⟨f, r, h.launch, h.peg f r hp, h.radial, ?_⟩
  rw [Heng.dir, Matrix.mulVec_smul, neg_div, neg_smul, div_eq_inv_mul, mul_smul,
    ← neg_add', ← smul_add, size_neg, size_smul]
  have small : |(u 0)⁻¹| ≤ 1 := by
    rw [abs_inv]
    exact inv_le_one_of_one_le₀ (by ksolve [h.launch.1])
  rw [show (9 : K) • k = 9 • k by simpa using Nat.cast_smul_eq_nsmul K 9 k]
  exact (mul_le_of_le_one_left (size_nonneg _) small).trans symbol

end Bearings

/-! ### Collect from lantern and veil tests -/

open Bearings
open AxK

section
omit [Zoom] [Grain]

def target (m : Plate) : ℝ := Real.sqrt 27 * m.pitch

theorem targets (m : Plate) (hm : m.Ready) :
    target m ∈ Set.Icc 2.5 2.7 := by
  have l : 5.1 ≤ Real.sqrt 27 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have u : Real.sqrt 27 ≤ 5.3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have v : 0 ≤ m.pitch := (by norm_num : (0 : ℝ) ≤ 0.499).trans hm.pitch.1
  exact ⟨le_trans (by norm_num) (mul_le_mul l hm.pitch.1 (by norm_num) (Real.sqrt_nonneg _)),
    (mul_le_mul u hm.pitch.2 v (by norm_num)).trans (by norm_num)⟩

theorem apart (b : Board) {i j : Track} (ne : i ≠ j) :
    b.p ^ 7 ≤ |target (b.plate i) - target (b.plate j)| := by
  rw [target, target, ← mul_sub, abs_mul]
  have one : 1 ≤ |Real.sqrt 27| :=
    le_trans (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (le_abs_self _)
  refine le_trans ?_ (le_mul_of_one_le_left (abs_nonneg _) one)
  change _ ≤ |b.pitch i - b.pitch j|
  rcases lt_or_gt_of_ne ne with h | h
  · rw [abs_sub_comm]
    exact (le_sub_iff_add_le'.mpr (b.pitch_sep h)).trans (le_abs_self _)
  · exact (le_sub_iff_add_le'.mpr (b.pitch_sep h)).trans (le_abs_self _)
end

section

variable [Request] [Design] [Forecast] [PiecerAll]
variable [Block] [Tube] [Screen]

/-- Fixing a bridge or mate take and its lantern. -/
structure Dance (a : Take) (i : Track) (g : Stick) : Prop where
  half (e v) : a.half e v =
    dress a.b.hall.s e (veil i a.b e v) (bulb g a.b e v)
  band (v) : a.band v = fun _ => a.b.hall.d ^ s 630
  ready : g.plate.Ready
  d : a.b.hall.d ∈ Set.Ioc 0 (P ^ 30)
  spin : a.b.hall.s ∈ Set.Ioc 0 (P ^ 30)
  glows : ∃ w, Lantern.Glows g a.b w
  lit : ∃ t, Lantern.Lit g a.b t
  follows : Follows g a.b
  frame {y} : y ∈ Geod.Round.band → ∀ v, Heng.Frame a.b.hall.s y (a.b.nom v y)
  good (e v) : Veil.Good g.plate e (bulb g a.b e v) (veil i a.b e v)
  patch {e v q} : 0 < (veil i a.b e v).P 41 q →
    let x := (bulb g a.b e v).run q
    x 2 ∈ Set.Icc 0.021 0.241 ∧ |x 3| ≤ 0.93

namespace Dance

variable {a : Take} {i : Track} {g : Stick} (d : Dance a i g)
include d

theorem tiny {n : ℕ} (hn : 0 < n) : a.b.hall.d ^ n ≤ P ^ 30 :=
  (pow_le_of_le_one d.d.1.le (d.d.2.trans (by ksolve [pgap 30 0])) hn.ne').trans d.d.2

theorem point {e v b} (hi : 0 < (a.half e v).ink b) :
    ∃ q ∈ g.plate.slab 0, enc a.b.hall.s e q = b ∧
      let x := (bulb g a.b e v).run q
      (a.half e v).win.pos b = cart a.b.hall.s x ∧
      Port a.b.hall.s x ∧
      (g.plate ≠ .eq → 0 < Wing.sign e * x 3) := by
  let q := dec a.b.hall.s e b
  have h : enc a.b.hall.s e q = b := enc_dec d.spin.1.ne' ..
  rw [d.half] at hi
  change 0 < (veil i a.b e v).P 41 q at hi
  have u : 41 ∈ Veil.levels := ⟨le_rfl, by norm_num⟩
  have hq := Plate.slab_mono (by norm_num : (0 : K) ≤ 0.001) ((d.good e v).slab u hi)
  refine ⟨_, hq, h, ?_, ?_, ?_⟩
  · obtain ⟨_, gl⟩ := d.glows
    rw [← h, d.half]
    exact gl.pos hq ..
  · obtain ⟨⟨l, u⟩, lat⟩ := d.patch hi
    exact ⟨lat, ⟨le_trans (by norm_num) l, u.trans (by norm_num)⟩, d.spin.1,
      d.spin.2.trans (by ksolve [pgap 30 0])⟩
  · intro k
    exact lt_of_lt_of_le (by norm_num) ((d.good e v).wing u hi k)

theorem meet {e e' v b b'} (hi : 0 < (a.half e v).ink b)
    (hj : 0 < (a.half e' v).ink b')
    (eq : (a.half e v).win.pos b = (a.half e' v).win.pos b') :
    (Wing.sign e : K) • (a.half e v).guide.heading b =
      (Wing.sign e' : K) • (a.half e' v).guide.heading b' := by
  obtain ⟨q, hq, rfl, h, _, w⟩ := d.point hi
  obtain ⟨q', hq', rfl, h', _, w'⟩ := d.point hj
  rw [h, h'] at eq
  rw [d.half, d.half]
  exact d.follows.meet hq hq' (fun k => ⟨w k, w' k⟩) eq

theorem aimed [AxK.Theory] [GenericTheory] : Aimed a (target g.plate) := by
  intro v e b
  dsimp only
  intro hi
  obtain ⟨q, hq, rfl, h, p, _⟩ := d.point hi
  rw [h, d.half]
  let f := (bulb g a.b e v).half
  obtain ⟨_, gl⟩ := d.glows
  have sh := gl.shape e v
  have sk := ski sh.ready p d.spin.2 (sh.line hq) (sh.view hq) (d.tiny (s_pos (by decide)))
  rw [← show f.guide.heading _ = tangent _ _ (Plate.heading _ q)
    from d.follows.speed hq e v] at sk
  refine bodkin sk d.ready.pitchNear.le (d.frame p.band _) ?_ ?_
  · rw [← gl.metric e v, ← d.follows.position hq]
    exact (d.follows.facts hq e v).2.2
  · rw [← gl.metric e v, ← d.follows.position hq]
    obtain ⟨_, b⟩ := d.lit
    obtain ⟨_, _, l⟩ := (b e).bright
    exact (l hq v).symbol

end Dance
end

section

variable [Request] [Design] [Forecast] [PiecerAll]
variable [Block] [Aperture] [Vista] [Bell] [Rider]
variable [Tube] [Screen]

variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [Province.Trust] [ExtraSmall]
variable [PaidLantern] [OrbitalTheory] [Checked] [Single]

theorem dance [AlmanacTables] [Desk] [Calendar] {p : Province} {a : Take}
    (hp : p.OK) (ha : a.Valid p) (r : Part a.role) :
    ∃ i, a.cell = (stick i).cell ∧ Dance a i (stick i) := by
  obtain ⟨i, h⟩ := findPlays r ha.plays
  obtain ⟨j, w, e⟩ := ha.event
  let b : Stagebill := ⟨j, a.b, w⟩
  have hs : b.OK p := e
  obtain ⟨s, sd, d⟩ := scale hp
  have thin := sd.trans d
  have t := PaidLantern.ok hp (stick i) (board.ready _)
  refine ⟨i, h.cell, ?_⟩
  exact {
    half := h.half hs rfl
    band := h.band hs rfl
    ready := board.ready _
    d := e.hall.symm ▸ ⟨hp.depot.d_pos, d⟩
    spin := e.hall.symm ▸ ⟨s, thin⟩
    glows := ⟨_, t.glows hs⟩
    lit := ⟨⟨10 ^ 99 * Lantern.cost b, 0, 0, 0⟩, t.lit hs _ ⟨le_rfl, le_rfl, le_rfl⟩⟩
    follows := (OrbitalTheory.orbital hp t).follows hs
    frame := by
      intro y hy v
      have n := hp.depot.round e.taut v
      rw [e.hall]
      exact Heng.of_slate (thin.trans (by ksolve [pgap 30 0])) hy (n.symm _ hy)
        ((hp.depot.service n).slate _ hy)
    good := ((Single.tests hp _).year hs).good
    patch := by
      intro _ _ _ hi
      have p := Single.patch hp hs hi
      exact ⟨p.radius, p.latitude⟩
  }

omit [Zoom]
variable [AxK.Theory] [GenericTheory]

public theorem kinematics : Kinematics where
  ray hp ha r := by
    obtain ⟨_, _, d⟩ := dance hp ha r
    exact ⟨_, targets _ d.ready, d.aimed⟩
  pair hp ha r hb r' ne := by
    obtain ⟨i, e, d⟩ := dance hp ha r
    obtain ⟨j, e', d'⟩ := dance hp hb r'
    have h : i ≠ j := by rintro rfl; exact ne (e.trans e'.symm)
    exact ⟨_, _, d.aimed, d'.aimed, apart board h⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.Angle.kinematics
end

/-! ## Scanner

Scanning rays are restricted in inclination where we meet
an inked bridge ray.
-/

section

variable {a : Hall K} {μ : K}

omit [Grain] in
theorem width {X : K} {x : ℝ} (h : a.Margin X x) : a.coneWidth X 0.03 ≤ 0.01 := by
  have m := h.X_exact
  have k : |(1000 : K)| < |X| :=
    ((Price.ofNat 1000).high (neg_neg_of_pos h.x_pos)).abs_lt m.low
  unfold Hall.coneWidth Hall.aperture
  ksolve [k, h.X_pos, h.eta_tiny]

variable {y : K4} {ξ : KV 3}

omit [Grain] in
theorem scanpeg [GenericTheory] {g : Geod.Mat4 K} (f : Heng.Frame a.s y g)
    (hξ : ξ ⬝ᵥ ξ = 1) (hm : μ ≤ 0.01) (h : a.Cone μ y ξ)
    (hs : 0 < a.s) (hr : a.R y ∈ Set.Icc 0 0.25) :
    scanPeg y g ξ ≤ 2 ∨ 4 ≤ |scanPeg y g ξ| := by
  have l : Hall.length ξ = 1 := by
    show K.sqrt _ = _
    rw [hξ, K.sqrt_one]
  have b : |Hall.radius y - 3| ≤ 0.01 := f.band
  obtain ⟨r, t⟩ := max_le_iff.mp (h.2.trans hm)
  rw [Hall.radial, l, mul_one] at r
  have root := (f.scan_info hξ).tangent (by
    show |Hall.spatialPart y ⬝ᵥ ξ| ≤ _
    rw [div_le_iff₀ hs, abs_div, div_le_iff₀ (by ksolve [b])] at r
    have k : |Hall.radius y| ≤ 4 := by ksolve [b]
    exact r.trans ((mul_le_mul (mul_le_mul_of_nonneg_left f.small (by norm_num)) k
      (abs_nonneg _) (by norm_num)).trans (by norm_num)))
  change Hall.pPhi y ξ / (-OpticK.root g ξ) ≤ _ ∨ _ ≤ |Hall.pPhi y ξ / (-OpticK.root g ξ)|
  rw [Hall.inclination, l, mul_one] at t
  rcases min_le_iff.mp t with c | c
  · left
    have d : -Hall.pPhi y ξ / Hall.radius y ≤ 0.26 := by ksolve [c, hr.2]
    rw [div_le_iff₀ (by ksolve [b])] at d
    rw [div_neg, ← neg_div, div_le_iff₀ (by ksolve [root.1])]
    ksolve [d, root.1, b]
  · right
    have d : 0.99 ≤ |-Hall.pPhi y ξ / Hall.radius y| := by ksolve [(max_le_iff.mp c).2]
    rw [abs_div, abs_neg, le_div_iff₀ (by ksolve [b])] at d
    rw [abs_div, abs_neg, le_div_iff₀ (by ksolve [root.1])]
    ksolve [d, root.1, root.2, b]

theorem scanning [GenericTheory] {g : Geod.Mat4 K}
    {v k : K4} {t : ℝ} (ht : t ∈ Set.Icc 2.5 2.7) (b : Bodkin a.s y g v k t)
    (hξ : ξ ⬝ᵥ ξ = 1) (hm : μ ≤ 0.01) (h : a.Cone μ y ξ)
    (hs : 0 < a.s) (hr : a.R y ∈ Set.Icc 0 0.25)
    {band : K} (hb : band ∈ Set.Icc 0 (P ^ 30)) :
    let p := scan g ξ
    100 * band ^ 2 * (p ⬝ᵥ p) ≤ (p ⬝ᵥ v) ^ 2 ∧
    100 * band ^ 2 * (p ⬝ᵥ p) ≤ (p ⬝ᵥ (g⁻¹ *ᵥ k)) ^ 2 := by
  have g' : 0.1 ≤ |peg y g v - scanPeg y g ξ| := by
    have l := K.real_strictMono.monotone (show 5 / 2 ≤ t from le_trans (by norm_num) ht.1)
    have r := K.real_strictMono.monotone (show t ≤ 3 from ht.2.trans (by norm_num))
    rw [map_div₀, map_ofNat, map_ofNat] at l
    rw [map_ofNat] at r
    have a := b.peg
    rw [map_pow] at a
    ksolve [scanpeg b.frame hξ hm h hs hr, l, r, a, pgap 20 0]
  have gap := b.frame.scan_gap hξ b.ray (by norm_num) (by norm_num) g'
  have tile := gap.tile (b.symbol.trans (by rw [map_pow]; ksolve [pgap 20 0]))
  have sq_bound {z : K} (hz : 1e-23 ≤ |z|) :
      100 * band ^ 2 * (scan g ξ ⬝ᵥ scan g ξ) ≤ z ^ 2 := by
    rw [← sq_abs z]
    have h₀ : band ≤ 1e-30 := hb.2.trans (by ksolve [pgap 30 0])
    refine (mul_le_mul_of_nonneg_left (b.frame.scan_info hξ).bound
      (by positivity)).trans ?_
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hz _)
    ksolve [pow_le_pow_left₀ hb.1 h₀ 2]
  refine ⟨sq_bound (by ksolve [gap.hard, b.time.1]), sq_bound ?_⟩
  rw [abs_mul, abs_div] at tile
  ksolve [tile, b.time.1]

end

section
variable [Request] [Design] [Forecast] [PiecerAll]

open Flare
variable [Block] [Tube] [Screen] {a : Take} {i : Track} {g : Stick}
  (d : Dance a i g)
include d

theorem bandwidth (v y) : a.band v y ∈ Set.Icc 0 (P ^ 30) := by
  rw [d.band]
  exact ⟨pow_nonneg d.d.1.le _, d.tiny (s_pos (by decide))⟩

theorem time_gap [GenericTheory] [AxK.Theory]
    {e v b} (hi : 0 < (a.half e v).ink b) :
    10 ^ 100 * a.band v ((a.half e v).win.pos b) ≤ |(a.half e v).guide.heading b 0| := by
  refine (mul_le_mul_of_nonneg_left (bandwidth d v _).2 (by positivity)).trans
    (le_trans ?_ (d.aimed hi).time.1)
  ksolve [pgap 30 1, pt]

variable [GenericTheory] [AxK.Theory]

theorem gap (hw : a.b.hall.coneWidth a.b.slip.X 0.03 ≤ 0.01)
    {e v b} (hi : 0 < (a.half e v).ink b) :
    let y := (a.half e v).win.pos b
    Gap a 0 v y ((a.half e v).guide.heading b) ∧
    Gap a 0 v y ((a.b.nom v y)⁻¹ *ᵥ (a.half e v).grad b) := by
  intro y
  have r : a.b.hall.R y ∈ Set.Icc 0 0.25 := by
    obtain ⟨_, _, _, eq, p, _⟩ := d.point hi
    show ((srad y - 3) / _) ∈ _
    rw [show y = _ from eq, p.rad, add_sub_cancel_left,
      mul_div_cancel_left₀ _ d.spin.1.ne']
    exact p.radius
  constructor
  · intro _ hξ _ h _
    exact (scanning (targets _ d.ready) (d.aimed hi) hξ hw h d.spin.1 r
      (bandwidth d v _)).1
  · intro _ hξ _ h _
    exact (scanning (targets _ d.ready) (d.aimed hi) hξ hw h d.spin.1 r
      (bandwidth d v _)).2

theorem litmus (hw : a.b.hall.coneWidth a.b.slip.X 0.03 ≤ 0.01)
    (c : a.Clean) : Litmus a 0 := by
  have pos {v e b} (l : 0 < (a.half e v).light b) : 0 < (a.half e v).ink b :=
    lt_of_lt_of_le (by norm_num) (c.ink l)
  refine {
    hard := fun l => (gap d hw (pos l)).1
    tile := ?_
    duo := ?_
    time := fun l => time_gap d (pos l)
  }
  · intro v e b f
    have g : (a.half e v).Groom _ := (c.solo.fit.broad e).groom v
    exact (gap d hw ((g.check (.inl (.inr f))).symm ▸ one_pos)).2
  · intro _ e e' _ _ _ l l' eq
    have ne : (Wing.sign e : K) ≠ 0 := by cases e <;> simp [Wing.sign]
    refine ⟨(Wing.sign e)⁻¹ * Wing.sign e', ?_⟩
    rw [mul_smul, ← d.meet (pos l) (pos l') eq, inv_smul_smul₀ ne]
end

open Flare
variable [Request] [Design] [Forecast] [PiecerAll]
variable [Block] [Aperture] [Vista] [Bell] [Rider]
variable [Tube] [Screen]
variable [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [T.Bridge.Outlook] [Geod.RoundTheory]
variable [Margin] [Province.Trust] [ExtraSmall]
variable [PaidLantern] [OrbitalTheory] [Checked] [Single]
variable [Film] [GenericTheory] [AxK.Theory]

omit [Zoom]

theorem always {r} (hr : Part r) : Always r := by
  intro _ _ _ _ p hp s hs hs' a eq plays hb _
  have v : a.Valid p := ⟨plays, s.i, s.w, by rw [hb]; exact hs⟩
  obtain ⟨_, _, d⟩ := dance hp v (eq.symm ▸ hr)
  exact litmus d (by
    rw [hb, hs.hall, hs.edition.slip, hs']
    exact width (hp.conditions.margin Calendar.today)) (Film.clean hp v)

public theorem twinArc : TwinArc where
  bridge hp := always (.inl rfl) hp
  mate hp := always (.inr rfl) hp

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.Angle.twinArc

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Angle
