module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorGGeoTorCross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorBreeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Orb.LiftOff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Launch sky regularity

The round metric on the mixed domain (with or without the tide).
We can afford to use the plain width through the logarithmic layer
for the nonstationary correction. We also track one derivative,
for use in estimating the gap.

* `Aurora.jac_port`, `Aurora.round_screen`: shape and estimates.
* `Tor.Note.round`, `Tor.Note.sky`: estimates for launch windows.
* `Canvas`: common conditions; the momenta, ray and energy
  after combination with a script.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

open ZoomCalc Set
open scoped FastAdd
open scoped Matrix Orb.Rapid

section
variable [Zoom]

namespace Tor

theorem Gate.healthy {g : KMat 4 4} {p : KV 3} (h : Healthy g) (e : ExactPrice 0 p) :
    Gate g p := by
  refine ⟨h.price,e.price,⟨by simpa using h.price.detZ, h.det_low⟩,
    ⟨by zprice [h.inv_price], h.time_low⟩,⟨?_,?_⟩,?_⟩
  · simp only [radicand]
    have a := Price.ktx (Price.zero (A := K)) e.price
    zprice [a,h.inv_price]
  · change Low 0 (_ ^ 2 - _ * quadForm g (Fin.cons 0 p))
    zprice +sign [h.time_neg,h.time_low,h.spatial_pos p e.low.ne_zero,h.spatial_low p e.low]
  · change 0 < _ ^ 2 - _ * quadForm g (Fin.cons 0 p)
    zprice +sign [h.time_neg,h.spatial_pos p e.low.ne_zero]

variable [ArcTheory]

theorem Gate.ray [ElemTheory] :
    Fringe (Mesh.disc 0 domain).pad 0 (fun x => Orb.ray x.1 x.2) := by
  let i := Light.id (r := 0) (S := domain)
  let p : Star _ _ _ := ⟨i.snd, fun {x} hx => momentum hx⟩
  let h := Gate.fringe.neg
  exact (((i.fst.fringe (fun _ hx => metric hx)).invMatrix
    (fun _ hx => (det hx).low)).mulVec
    ((show Star _ _ _ from ⟨fringe_light h,h.price⟩).event p).fringe).mono (zero_add _).ge

namespace Quiet

variable {A : Type} [AddCommGroup A] [Prices A] [Arcs A] [Module K A] [Cart A]
  {B : Type} [AddCommGroup B] [Prices B] [Arcs B] [Module K B] [Cart B]
  {x : A} {n : ℕ}

theorem big {f : A → B} (h : Hol f (disc 0 x))
    (p : ∀ y ∈ disc 0 x, Price 0 (f y)) : Quiet n f x :=
  wide h (fun _ hy => (p _ hy).sub (p _ mem_disc_self))

theorem one {f : A → B} (h : HolAt f x) (p : ∀ v, Price 0 v → Price 0 (difZ f x v)) :
    Quiet 1 f x :=
  step h p (fun _ _ => .zero (h.holAt_difZ_const _))

/-- A width-price bound (or the corresponding variation)
gives a price-zero first derivative. -/
theorem tiny {f : A → B} {r} (h : Hol f (disc r x))
    (p : ∀ y ∈ disc r x, Price r (f y)) : Quiet 1 f x :=
  .one ⟨_,h⟩ (fun _ hv => (h.price_difZ_disc p mem_disc_self hv).mono (by rarith))

end Quiet

section

variable {A : Type} [AddCommGroup A] [Prices A] [Arcs A] [Module K A] [Cart A]
  {B : Type} [AddCommGroup B] [Prices B] [Arcs B] [Module K B] [Cart B]
  {A' B' : Type} [Reps A A'] [Reps B B']
  {M : Mesh A} {p : ℝ} {f : A → B} {x : A}

omit [ArcTheory] [Module K B] [Cart B] in
theorem Light.range (h : Light M.pad p f) (c : M.Cozy) (hx : x ∈ M.s) :
    Hol f (disc M.cost x) ∧ MapsTo f (disc M.cost x) (disc p (f x)) := by
  have g : Light (Mesh.disc M.cost M.s).pad p f :=
    h.comp (i := fun y => y) ⟨.id, fun a => ⟨⟨a.plot.1, fun _ ht =>
      c.disc a.zero (a.plot.2 ht)⟩,a.maps⟩⟩
  have d := Mesh.cozy_disc (fun _ hy => (c.disc hy).trans (c.sub hy))
  exact ⟨g.hol d hx, fun _ hy => g.high d hx hy⟩

theorem Light.quiet (h : Light M.pad M.cost f) (c : M.Cozy) (hx : x ∈ M.s) :
    Quiet 1 f x := by
  obtain ⟨a,b⟩ := h.range c hx
  simpa only [sub_add_cancel] using
    (Quiet.tiny (a.sub (.const (f x))) (fun _ hy => (mem_disc.mp (b hy)).price)).add
      (.const (f x))

end
end Tor

theorem Fringe.quiet [ArcTheory]
    {A A₀ : Type} [AddCommGroup A] [Prices A] [Arcs A] [Module K A] [Cart A] [Reps A A₀]
    {B B₀ : Type} [AddCommGroup B] [Prices B] [Arcs B] [Module K B] [Cart B] [Reps B B₀]
    {x : A} {p : ℝ} {f : A → B} {M : Mesh A}
    (h : Fringe M.pad p f) (c : M.Cozy) (hx : x ∈ M.s) (l : M.cost ≤ p) :
    Tor.Quiet 1 f x :=
  .one (h.holAt c hx) (fun _ hv =>
    ((h.hol_disc c hx).price_difZ_disc
      (fun _ hy => h.price (c.sub hx (c.disc hx hy))) mem_disc_self hv).mono (by rarith [l]))

end

open Tor TS

variable [Request] [Design] [Block]
variable [ArcTheory] [Aurora] [Aria] [Aurora.Sound] [Aria.Sound]

namespace Aurora
open scoped KArith

/-- Slope of the boost. -/
def slope (y : K) := difZ boost y 1

def dent : KMat 4 4 :=
  Matrix.single 2 3 1

open Filter

variable {y : K} {x : KV 4}

omit [ArcTheory] [Aurora.Sound] in
theorem locally_boost (hy : y ∈ strip) :
    Aria.booth.boost =ᶠ[nhdsZ y] boost :=
  ((cozy_strip width_pos.le).around hy).mono (fun _ hz =>
    Aria.Sound.boost_eq _ (strip_two hz))

theorem holAt_boost (hy : y ∈ strip) : HolAt boost y :=
  (Aria.tune.quiet hy).hol.congr (locally_boost hy)

theorem jac_port (h : x 3 ∈ strip) :
    Cal.Jac port x = 1 + slope (x 3) • dent := by
  ext i j
  change difZ (fun u => port u i) x (Pi.single j 1) = _
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, dent,
    Matrix.single_apply]
  have d := HasDifZ.id (x := x) (v := Pi.single j 1)
  by_cases q : 2 = i
  · subst i
    refine Eq.trans (((d.apply 2).add ((holAt_boost h).hasDifZ_comp (f := fun y : KV 4 => y 3) (d.apply 3))).difZ) ?_
    simp only [Pi.single_apply, true_and]
    split_ifs <;> simp [slope]
  rw [ite_eq_right (show ¬ (2=i ∧ 3=j) from fun p => q p.1), mul_zero, add_zero,
    show (fun u => port u i) = (fun u => u i) by
      fin_cases i
      · rfl
      · rfl
      · exact (q rfl).elim
      · rfl,
    (d.apply i).difZ, Pi.single_apply]

theorem melody_slope : Melody strip width 0 slope :=
  (Aria.tune.diff (cozy_strip width_pos.le) (show Price 0 (1:K) by zprice [])).congr
    (cozy_strip width_pos.le) (fun _ hy => difZ_congr (locally_boost hy) _)

omit [ArcTheory] [Aria] [Aria.Sound] in
theorem slope_price (y : K) : Price (s 360) (slope y) :=
  Sound.boost_bound y 1 (by decide) (fun _ => 1) (price_pi_iff.mpr fun _ => by zprice [])

omit [ArcTheory] [Aurora] [Aurora.Sound] [Aria] [Aria.Sound] in
theorem dent_price : Price 0 dent := by
  intro i j
  rw [dent, Matrix.single_apply]
  split <;> zprice []

omit [ArcTheory] [Aurora.Sound] [Aria] [Aria.Sound] in
theorem zone_strip (h : x ∈ Aria.zone) : x 3 ∈ strip :=
  Fog.of_le ((show |x 3| ≤ 1.55 from h.2).trans (by karith))

theorem round_shift (h : x ∈ Aria.zone) (t φ : K) :
    round (vec4 t φ (x 2) (x 3)) = round x := by
  unfold round
  rw [jac_port (zone_strip h), jac_port (by exact zone_strip h)]
  dsimp only
  rw [show sky (port (vec4 t φ (x 2) (x 3))) = sky (port x) from Sound.stationary _ h t φ]
  rfl

open Orb

variable [ElemTheory]

omit [Aria] [Aria.Sound] in
theorem sky_price (h : x ∈ yard) : Price 0 (sky x) := by
  obtain ⟨p,b⟩ := depth_exists (yard_lat h)
  exact (((spot h b).tank (.const x) (fun _ _ => mem_disc_self)).sky_swing (fun _ _ => h)).front

theorem round_pullback (h : x ∈ Aria.zone) :
    Price (s 360) (round x - sky (port x)) := by
  unfold round
  rw [jac_port (zone_strip h)]
  dsimp only
  rw [mul_add, mul_one, add_sub_right_comm, Matrix.transpose_add, Matrix.transpose_one]
  nth_rw 1 [add_mul,one_mul,add_sub_cancel_left]
  zprice [sky_price h, slope_price (x 3), dent_price]

theorem round_screen (h : x ∈ Aria.zone) :
    Price (s 360) (round x - screen (x 3)) :=
  (round_pullback h).sub_trans ((price_sky h).mono (by price []))

theorem round_healthy [Silo.Warden.LowTheory] (h : x ∈ Aria.zone)
    (l : Low 0 (K.cos (x 3))) : Healthy (round x) :=
  (healthy_screen l).transfer (by
    unfold Matrix.IsSymm round
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      (Sound.symm _ h).eq, mul_assoc]) ((round_screen h).high (by price []))

theorem round_price (h : x ∈ Aria.zone) : Price 0 (round x) := by
  zprice [sky_price h,round_pullback h]

end Aurora

namespace Tor.Note

open Aurora Orb
variable (a : Note)

/-- Evaluate sky freezing the Killing coordinates. -/
private def glass (z : TS K) := port z.mute.loc

variable {z : TS K}

theorem zone (hz : a.desk.Hole z) : z.loc ∈ Aria.zone := Aria.yard a.aperture hz

private theorem yard (hz : a.desk.Hole z) : glass z ∈ yard := a.zone hz.mute

private theorem glass_light : Light a.desk.hole width glass :=
  let f : Fee a.desk.hole _ _ _ _ := Fee.id
  let b := Aria.tune.toLight.comp (f.y.map (fun _ hz => Booth.Thick.strip hz))
  ((Light.const 0).vector4 (.const 0) (f.rad.add b) f.y).congr (fun z hz => by
    dsimp only
    rw [Aria.Sound.boost_eq _ (strip_two (Booth.Thick.strip hz))]
    rfl)

variable [ElemTheory]

private theorem bare : Fringe a.desk.hole 0 (fun z => sky (glass z)) where
  lift := Sound.reg.lifts.comp a.glass_light.lift (fun _ hz => subset_kThick (a.yard hz))
  price hz := sky_price (a.yard hz)
  arc {g} h :=
    (show Hol sky (disc width (glass (g 0))) by
      rw [← kBall_eq_disc]; exact Sound.reg.hol _ (a.yard h.zero))
      (a.glass_light.arc h) (fun _ ht => a.glass_light.change h ht)

omit [Aria] [Aria.Sound] in
private theorem stain_small {x} (h : x ∈ Aurora.yard) :
    Price width (stain x) := by
  obtain ⟨p,b⟩ := depth_exists (yard_lat h)
  exact (((spot h b).tank (.const x) (fun _ _ => mem_disc_self)).stain_swing
    (fun _ _ => h)).front.mono (by price [])

private theorem bare_quiet (hz : a.desk.Hole z) : Quiet 1 (fun z => sky (glass z)) z := by
  let f z := (blackSpin, glass z 2, glass z 3)
  have l : Light a.desk.hole width f :=
    .pair (.const _) (.pair (a.glass_light.apply 2) (a.glass_light.apply 3))
  have t := a.yard hz
  obtain ⟨p,b⟩ := depth_exists (yard_lat t)
  obtain ⟨g,r⟩ := sail_disc (z := f z)
    (show High 0 blackSpin by unfold blackSpin; zprice [])
    ((spot t b).rad.high spin_cost) (yard_lat t)
  obtain ⟨u,v⟩ := l.range a.desk.cozy hz
  have d := Quiet.tiny ((a.bare.hol_disc a.desk.cozy hz).sub
    (g.comp u (fun _ hy => (mem_disc.mp (v hy)).mono width_pos.le)))
    (fun _ hy => stain_small (a.yard (a.desk.cozy.sub hz (a.desk.cozy.disc hz hy))))
  simpa only [sub_add_cancel] using
    d.add ((Quiet.big g r).comp (l.quiet a.desk.cozy hz))

theorem round_band :
    Fringe a.desk.hole 0 (fun z => Aurora.round z.loc) ∧
    ∀ z, a.desk.Hole z → Quiet 1 (fun z => Aurora.round z.loc) z := by
  let f : Fee a.desk.hole _ _ _ _ := Fee.id
  have sl := melody_slope.toLight.comp (f.y.map (fun _ hz => Booth.Thick.strip hz))
  let J (t : K) := 1 + t • dent
  let k (x : K × KMat 4 4) := (J x.1)ᵀ * x.2 * J x.1
  have eq (z) (hz : a.desk.Hole z) :
      k (Aurora.slope (z.2.1 2), sky (glass z)) = Aurora.round z.loc := by
    change _ = (Cal.Jac port z.loc)ᵀ * sky (port z.loc) * _
    rw [jac_port (zone_strip (a.zone hz)),
      ← show sky (glass z) = _ from Sound.stationary _ (a.zone hz) 0 0]
    rfl
  have p (y) := (slope_price y).mono (show 0 ≤ (s 360 : ℝ) by price [])
  constructor
  · have j := (Fringe.const (show Price 0 (1:KMat 4 4) by zprice [])).add
      (((sl.fringe (fun _ _ => p _)).smul (Fringe.const dent_price)).mono (zero_add _).ge)
    exact ((((j.transpose.matMul a.bare).matMul j).mono (by rarith)).congr (fun _ => eq _))
  intro z hz
  have u (x) (hx : Price 0 x) : Quiet 1 k x := by
    apply Quiet.big
    · have j : Hol (fun y => J y.1) (disc 0 x) :=
        .add (.const _) (Hol.id.fst.smul (.const _))
      exact (j.transposeZ.matMulZ Hol.id.snd).matMulZ j
    intro y hy
    have r : Price 0 y := by zprice [hx,hy]
    unfold k J
    zprice [r.fst,r.snd,dent_price]
  exact ((u _ ((p (z.2.1 2)).pair (a.bare.price hz))).comp
    (f := fun z : TS K => (Aurora.slope (z.2.1 2),sky (glass z)))
    ((sl.quiet a.desk.cozy hz).pair (a.bare_quiet hz))).congr
      ((a.desk.cozy.around hz).mono (fun _ => eq _))

theorem round : Fringe a.desk.hole 0 (fun z => Aurora.round z.loc) :=
  a.round_band.1

theorem round_quiet (hz : a.desk.Hole z) : Quiet 1 (fun z => Aurora.round z.loc) z :=
  a.round_band.2 _ hz

theorem round_healthy [Silo.Warden.LowTheory] (hz : a.desk.Hole z) :
    Healthy (Aurora.round z.loc) :=
  Aurora.round_healthy (a.zone hz) hz.crown.cos_low

/-! ## Evolved sky -/

omit [ElemTheory] in
theorem sky_close (hz : a.desk.Hole z) :
    Price (2 * (s 800 : ℝ)) (Aria.sky z.loc - Aurora.round z.loc) := by
  have h := Aria.Sound.bound _ (a.zone hz)
  unfold Aria.tide at h
  zprice [h]

omit [ElemTheory] [ArcTheory] [Aurora] [Aria] [Aurora.Sound] [Aria.Sound] in
theorem sky_disc {z'} (h : Narrow a.τ lambda width (z'-z)) :
    z'.loc ∈ Aria.skyDisc z.loc :=
  ⟨show High _ (Weave.size * (z'-z).1) by zprice [h.t,a.slow],
    h.lon.mono (by price []), h.r, h.lat⟩

theorem sky : Fringe a.desk.hole 0 (fun z => Aria.sky z.loc) := by
  let f : Fee a.desk.hole _ _ _ _ := Fee.id
  have l : Light a.desk.hole _ loc := f.coarse.fst.event f.coarse.snd.fst
  exact {
    lift := Aria.Sound.lift.comp l.lift (fun _ => a.zone)
    price := fun {z} hz => by zprice [a.sky_close hz,a.round.price hz]
    arc := fun h => Aria.Sound.hol _ (a.zone h.zero) (l.arc h)
      (fun _ ht => a.sky_disc (h.plot.2 ht))
  }

theorem sky_quiet (hz : a.desk.Hole z) : Quiet 1 (fun z => Aria.sky z.loc) z := by
  have h := (a.sky.sub a.round).reprice (fun _ => a.sky_close)
  simpa only [sub_add_cancel] using
    (h.quiet a.desk.cozy hz (show width ≤ _ by price [])).add (a.round_quiet hz)

theorem sky_healthy [Silo.Warden.LowTheory] (hz : a.desk.Hole z) :
    Healthy (Aria.sky z.loc) :=
  (a.round_healthy hz).transfer (Aria.Sound.symm _ (a.zone hz)) ((a.sky_close hz).high (by price []))

end Tor.Note

namespace Tor

/-- Physical spatial momentum. -/
def physical (A : TS K → K) (z : TS K) : KV 3 :=
  z.2.2 + (gradTS A z).2.1

def energy (g : KV 4 → KMat 4 4) (A : TS K → K) (z : TS K) : K :=
  OpticK.root (g z.loc) (physical A z)

def vector (g : KV 4 → KMat 4 4) (A : TS K → K) (z : TS K) : KV 4 :=
  Orb.ray (g z.loc) (physical A z)

/-- Sky conditions for the two backgrounds. -/
structure Canvas (a : Note) (g : KV 4 → KMat 4 4) : Prop where
  fringe : Fringe a.desk.hole 0 (fun z => g z.loc)
  quiet {z} : a.desk.Hole z → Quiet 1 (fun z => g z.loc) z
  healthy {z} : a.desk.Hole z → Healthy (g z.loc)

variable [ElemTheory] {a : Note} {A : TS K → K}

theorem Note.old_canvas [Silo.Warden.LowTheory] (a : Note) : Canvas a Aurora.round :=
  ⟨a.round,a.round_quiet,a.round_healthy⟩

theorem Note.canvas [Silo.Warden.LowTheory] (a : Note) : Canvas a Aria.sky :=
  ⟨a.sky,a.sky_quiet,a.sky_healthy⟩

namespace Script
variable (h : Script a A) {z : TS K}
include h

theorem momentum : Fringe a.desk.hole 0 (physical A) :=
  (a.desk.fee.mom a.desk.well).fringe.add
    (((h.grad.mono spin_cost.le).restrict a.desk.short_flat).snd.fst)

theorem momentum_exact (hz : a.desk.Hole z) : ExactPrice 0 (physical A z) :=
  ⟨h.momentum.price hz, fun l =>
    (hz.crown.unit.add (((h.grad.price (hz.flat a.desk.look)).snd.fst.apply 0).high spin_cost)).low
      (l.apply 0)⟩

theorem proj_quiet (hz : a.desk.Deep z) : Quiet 1 (project A) z :=
  .one (h.hol_proj hz) (fun _ => h.dp hz)

theorem momentum_quiet (hz : a.desk.Hole z) : Quiet 1 (physical A) z := by
  have d := h.grad.holAt a.desk.cozy (hz.flat a.desk.look)
  refine .one (HolAt.id.snd.snd.add d.snd.fst) (fun v hv => ?_)
  unfold physical
  rw [((HasDifZ.id (x := z)).snd.snd.add (d.hasDifZ v).snd.fst).difZ]
  exact hv.snd.snd.add (((h.hessian (hz.flat a.desk.look) hv).mono (by price [])).snd.fst)

end Script

namespace Canvas
variable {g : KV 4 → KMat 4 4} (c : Canvas a g) (h : Script a A) {z : TS K}
include c h

theorem gate (hz : a.desk.Hole z) : Gate (g z.loc) (physical A z) :=
  .healthy (c.healthy hz) (h.momentum_exact hz)

theorem point :
    a.desk.hole.Map (Mesh.disc 0 Gate.domain).pad (fun z => (g z.loc, physical A z)) :=
  (fringe_light (c.fringe.pair h.momentum)).map (fun _ => c.gate h)

theorem energy : Fringe a.desk.hole 0 (energy g A) :=
  by have t := Gate.fringe.comp (c.point h); exact t

theorem vector : Fringe a.desk.hole 0 (vector g A) :=
  by have t := Gate.ray.comp (c.point h); exact t

theorem vector_quiet (hz : a.desk.Hole z) : Quiet 1 (Tor.vector g A) z :=
  (Gate.ray.quiet Gate.cozy (c.point h |>.maps hz) le_rfl).comp
    (f := fun z => (g z.loc, physical A z)) ((c.quiet hz).pair (h.momentum_quiet hz))

end Canvas
end Tor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
