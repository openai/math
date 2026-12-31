module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Cross

/-!
# Angular resolution and the lens principle

An almost-aligned velocity field faces a clearance problem for
WKB strips: we need a genuinely nonzero speed through an offset
band, and its approximate leading coefficient. The speed probes
a cross product (Lorentzian pairing of two directions). Use
*both* null identities before estimating; this takes us to
second order in the angular mismatch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open DSL Stave Wing ZoomCalc Ultra Set
open scoped Matrix

variable [Zoom]

attribute [local irreducible] High Low Hol

namespace Shot
open scoped KArith RealArith
variable {h : ℝ} {r : Gear} {f : Shot K} {u : K4 → K4} {a b : Coord K} {s t : K}

def energy (G : M4) (v : K4) : K := (v ⬝ᵥ (G *ᵥ v)) / 2

theorem energy_smul (G : M4) (v : K4) (m : K) :
    energy G (m • v) = m^2 * energy G v := by
  rw [energy, energy, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul,smul_eq_mul,sq,mul_assoc,mul_div_assoc,mul_div_assoc]

theorem energy_sub {G : M4} {v w : K4} (g : G.IsSymm)
    (hv : v ⬝ᵥ (G *ᵥ v) = 0) (hw : w ⬝ᵥ (G *ᵥ w) = 0) :
    energy G (v-w) = -(v ⬝ᵥ (G *ᵥ w)) := by
  have sym : w ⬝ᵥ (G *ᵥ v) = v ⬝ᵥ (G *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ←Matrix.mulVec_transpose, g.eq, dotProduct_comm]
  rw [energy, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hv, hw, sym]
  karith

/-- First-order relative precision for quadratic energy. -/
theorem energy_motion {G H : M4} {v w : K4} {m p q : ℝ} (hm : 0 ≤ m)
    (g : Price p G) (v₀ : Price q v) (dG : Price (p+m) (H-G)) (dv : Price (q+m) (w-v)) :
    Price (2*q+p+m) (energy H w - energy G v) := by
  have W : Price q w := by
    simpa only [sub_add_cancel] using (dv.mono (by rarith [hm])).add v₀
  unfold energy
  rw [←sub_div]
  suffices Price (2*q+p+m) (w ⬝ᵥ (H *ᵥ w) - v ⬝ᵥ (G *ᵥ v)) from
    (this.div (by zprice [] : Low 0 (2:K))).mono (by rarith)
  have g₁ := W.dotZ (dG.mulVec W)
  have g₂ := dv.dotZ (g.mulVec W)
  have g₃ := v₀.dotZ (g.mulVec dv)
  rw [Matrix.sub_mulVec, dotProduct_sub] at g₁
  rw [sub_dotProduct] at g₂
  rw [Matrix.mulVec_sub, dotProduct_sub] at g₃
  exact (g₁.mono (by rarith)).sub_trans
    ((g₂.mono (by rarith)).sub_trans (g₃.mono (by rarith)))

variable [ArcTheory]

/-- Read the scale of a vector along a ruling by the core coordinate. -/
theorem Spot.scale (s₀ : Spot h r f a) {p} (hp : Price p (s • f.head 0 a)) :
    Price (p - 17*h) s := by
  have hv : f.head 0 a = f.core a *ᵥ Pi.single 3 1 := by
    rw [head, difZ_congr s₀.match_hit, ←unit_last, Matrix.mulVec_single_one]
    rfl
  have e : Price (-(17*h)) (f.core a)⁻¹ := s₀.inv_core.price
  have i := (e.mulVec hp).apply 3
  rw [hv, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr s₀.center.core_low.ne_zero),
    Matrix.one_mulVec, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at i
  exact i.mono (by rarith)

structure Focus (h : ℝ) (r : Gear) (f : Shot K) (a : Coord K) (u : K4 → K4)
    (s : K) : Prop extends Thin r f a u where
  solo : Solo h r f
  aims : Price (3*r.pitch) (u (f.chart.pos a) - s • f.head 0 a)

namespace Focus
variable (c : Focus h r f a u s)
include c

section
omit [ArcTheory]

theorem i : Working h r f a := c.solo.lit c.light
theorem gap : 10^6*r.b < r.pitch := c.solo.valid.lt_pitch
theorem n : 0 ≤ h := c.solo.nonneg
theorem room : 1000*h ≤ r.b := by rarith [c.n,c.solo.room]

theorem nudge (e : Price (r.pitch-r.b) (b-a)) : Near (10*h) a b :=
  e.high (by rarith [c.n,c.room,c.gap])

end

theorem scale_price : Price (-101*r.b) s := by
  have k : Price (-100*r.b) (s • f.head 0 a) := by
    simpa only [sub_add_cancel] using
      (c.aims.sub_symm.mono (by rarith [c.n,c.room,c.gap])).add c.price
  exact (c.i.spot.scale k).mono (by rarith [c.n,c.room])

theorem scale_low : Low (101*r.b) s := by
  rw [Low]
  intro hs
  have k := c.low.sub (c.aims.high (by rarith [c.n,c.room,c.gap]))
  rw [sub_sub_cancel, Low] at k
  have hp : Price (-(4*h)) (f.head 0 a) := c.i.spot.head.price
  exact k ((hs.smul_price hp).mono (by rarith [c.n,c.room]))

theorem scale (e : Price (r.pitch-r.b) (b-a)) (ht : f.Aligns r b u t) :
    Price (r.pitch-301*r.b) (t-s) ∧ Price (-101*r.b) t := by
  unfold Aligns at ht
  have n := c.n
  have w := c.room
  have g := c.gap
  have nb := c.nudge e
  have l : r.pitch-300*r.b ≤ 3*r.pitch := by rarith [n,w,g]
  have d := (slice (dropV c.i.spot.head)).price_sub (nb.weaken (by rarith [n])) e
  have p : Price (r.pitch-300*r.b) ((t-s) • f.head 0 b) := by
    rw [sub_smul]
    refine ((ht.sub_symm.mono l).sub_trans ((c.nearby e).sub_trans
      (c.aims.mono l))).sub_trans ?_
    rw [←smul_sub]
    exact (c.scale_price.smul d.sub_symm).mono (by rarith [n,w])
  have q := (c.i.spot.shift (nb.weaken (by rarith [n]))).scale p
  exact ⟨q.mono (by rarith [n,w]), by
    simpa using (q.mono (by rarith [n,w,g])).add c.scale_price⟩

theorem split_price : Price (-r.b) (f.separation a) :=
  c.i.spot.separation.price.mono (by rarith [c.n,c.room])

variable [IntegrationTheory] [ElemTheory]

theorem speed (z) :
    let b := f.wing.enter z a
    let G := f.g (f.chart.pos b)
    let v := f.head (f.ray z) a
    f.wing.speed u f.g z a = -(v ⬝ᵥ (G *ᵥ u (f.chart.pos b))) := by
  have e : (fun i => f.wing.jac z a i 3) = f.head (f.ray z) a := by
    funext i
    rw [Wing.jac, Matrix.of_apply, Wing.direction, unit_last, difZ_dir_zero, difZ_right,
      difZ_congr (c.i.persists.mono fun _ j => j.hit z)]
    rfl
  rw [Wing.speed,e]
  rfl

theorem expansion (z) :
    Price (3*r.pitch-1000*r.b)
      (f.wing.speed u f.g z a - f.ray z ^ 2 * s * f.separation a) := by
  let b := f.wing.enter z a
  let μ := f.ray z
  let v := f.head μ a
  let w := f.head 0 b
  let G := f.g (f.chart.pos a)
  let H := f.g (f.chart.pos b)
  let y := u (f.chart.pos b)
  have n := c.n
  have g := c.gap
  have j := c.room
  have m := c.solo.meet.ray_price z
  have e : Price (r.pitch-r.b) (b-a) := by
    rw [show b-a = f.skew z a from add_sub_cancel_left a _]
    exact c.solo.skew_price z a
  have nb := (c.nudge e).weaken (show h ≤ _ by rarith [n])
  have B := c.i.spot.shift nb
  have A := c.i.spot.orbit z
  obtain ⟨t,ht⟩ := c.aligns e
  obtain ⟨dt,T⟩ := c.scale e ht
  have ha : f.chart.pos b = f.hit μ a := c.i.hit z
  have E : energy H (v-w) = -(v ⬝ᵥ (H *ᵥ w)) := by
    apply energy_sub
    · rw [show H = _ from congrArg f.g ha]
      exact A.spot.patch.symm A.small
    · rw [show H = _ from congrArg f.g ha]
      exact A.dual.null
    · rw [show H = _ from congrArg f.g B.center.zero.symm]
      exact B.halo.dual.null
  refine Price.sub_trans (b := t * energy H (v-w)) ?_ ?_
  · -- Replace earlier velocity by its aligned version at b.
    have hY : Price (-h) H := B.metric_core.price
    have hV : Price (-(4*h)) v :=
      (dropV c.i.spot.head).bound (μ,a) (A.near (by rarith [n]))
    rw [c.speed z,E]
    suffices hp : Price (3*r.pitch-1000*r.b) (-(v ⬝ᵥ (H *ᵥ (y-t • w)))) by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        neg_sub', ←mul_neg] at hp
      exact hp
    unfold Aligns at ht
    exact (hV.dotZ (hY.mulVec ht)).neg.mono (by rarith [n,j])
  rw [mul_comm _ s,mul_assoc]
  refine Price.sub_trans (b := t * (μ^2 * f.separation a)) ?_ ?_
  · -- Energy around core.
    have hG : Price (-h) G := c.i.spot.metric_core.price
    have hM := c.i.spot.mismatch.price
    have err := energy_motion (G := G) (H := H) (v := μ • f.mismatch a) (w := v-w)
      (m := r.pitch-2*r.b) (by rarith [n,j,g]) hG (m.smul hM)
      (((slice c.i.spot.metric_core).price_sub nb e).mono (by rarith [n,j]))
      ((c.i.estimates z).head.mono (by rarith [n,j]))
    rw [energy_smul] at err
    rw [←mul_sub]
    exact (T.mul err).mono (by rarith [n,j])
  · rw [←sub_mul]
    exact (dt.mul ((m.pow 2).mul c.split_price)).mono (by norm_num; rarith [n,j])

theorem center : High (400*r.b) (f.wing.speed u f.g 0 a) := by
  have e := c.expansion 0
  rw [c.solo.meet.ray_zero, sq, zero_mul, zero_mul, zero_mul, sub_zero] at e
  exact e.high (by rarith [c.n,c.room,c.gap])

omit [ArcTheory] [ElemTheory] in
theorem portal {z k} (hk : IntK k) (hz : |z-k| ≤ 2*r.port) :
    f.ray z = f.tau * (z-k) := by
  have p := c.solo.meet.ray_period (z-k) k (cartInt_k.mpr hk)
  rw [sub_add_cancel] at p
  exact p.trans (c.solo.meet.ray_port (by rwa [c.solo.meet.port c.tiled]))

theorem period {z k} (hk : IntK k) (hz : z-k ∈ r.portal) :
    Price (3*r.pitch-1000*r.b)
      (f.wing.speed u f.g z a - (f.tau*(z-k))^2 * s * f.separation a) := by
  rw [Gear.portal, ite_eq_left c.tiled] at hz
  rw [←c.portal hk ((abs_le.mpr hz).trans (by karith [c.solo.valid.port_pos]))]
  exact c.expansion z

omit [ArcTheory] [ElemTheory] in
theorem displacement {z} (hz : z ∈ r.band (1/10) (9/10)) :
    ∃ p ∈ Icc r.pitch (r.pitch+r.b),
      ExactPrice p (f.ray z) ∧ ∀ t ∈ disc r.offset z, High p (f.ray t - f.ray z) := by
  rw [Gear.band, ite_eq_left c.tiled] at hz
  obtain ⟨k,hk,lo,hi⟩ := hz
  have v := c.solo.valid
  have pos := v.port_pos
  have b : |z-k| ≤ r.port := abs_le.mpr ⟨by karith [lo,pos],by karith [hi,pos]⟩
  have l : Low r.offset (z-k) := by zprice +sign [v.port_low, pos, lo]
  obtain ⟨q,hq⟩ := exists_exact l.ne_zero
  have p := hq.low_iff.mp l
  rw [c.portal hk (b.trans (by karith [pos]))]
  refine ⟨r.pitch+q, ⟨?_, by rarith [p,v.offset_le]⟩, c.solo.meet.tau.mul hq, ?_⟩
  · have n : Price 0 (z-k) := Price.one.of_le (by karith [lo,pos]) (by karith [hi,v.port_le])
    rarith [hq.price_iff.mp n]
  · intro t ht
    have i := mem_disc.mp ht
    have s := i.abs_lt v.port_low
    rw [abs_of_pos pos] at s
    rw [c.portal hk ((abs_sub_le t z k).trans (by karith [s,b])),
      ←mul_sub, sub_sub_sub_cancel_right]
    exact c.solo.meet.tau.price.mul_high (i.mono p)

theorem band {z} (hz : z ∈ r.band (1/10) (9/10)) :
    ∃ p ∈ Icc (2*r.pitch - 210*r.b) (2*r.pitch + 210*r.b),
      ExactPrice p (f.wing.speed u f.g z a) ∧
      ∀ t ∈ disc r.offset z, High p (f.wing.speed u f.g t a - f.wing.speed u f.g z a) := by
  obtain ⟨m,⟨m₁,m₂⟩,hm,d⟩ := c.displacement hz
  obtain ⟨x,hx⟩ := exists_exact c.scale_low.ne_zero
  obtain ⟨y,hy⟩ := exists_exact c.separation.ne_zero
  let p := m + m + x + y
  have lo : 2*r.pitch - 210*r.b ≤ p := by
    unfold p
    rarith [m₁,hx.price_iff.mp c.scale_price,hy.price_iff.mp c.split_price,c.n,c.room]
  have hi : p ≤ 2*r.pitch + 210*r.b := by
    unfold p
    rarith [m₂,hx.low_iff.mp c.scale_low,hy.low_iff.mp c.separation,c.n,c.room]
  have hp : p < 3*r.pitch - 1000*r.b := by rarith [hi,c.n,c.room,c.gap]
  refine ⟨p,⟨lo,hi⟩,?_,?_⟩
  · have k := (c.expansion z).high hp
    rw [sq] at k
    simpa only [add_sub_cancel] using (((hm.mul hm).mul hx).mul hy).add k
  · intro t ht
    refine ((c.expansion t).high hp).sub_trans
      (High.sub_trans ?_ ((c.expansion z).high hp).sub_symm)
    rw [←sub_mul, ←sub_mul, sq_sub_sq]
    have j : Price m (f.ray t) := by
      simpa only [add_sub_cancel] using hm.price.add (d t ht).price
    exact (((j.add hm.price).mul_high (d t ht)).mul_price hx.price).mul_price hy.price

end Focus

theorem Thin.resolution [IntegrationTheory] [ElemTheory]
    (i : Thin r f a u) (q : Solo h r f) : Resolved r f f.wing a u := by
  obtain ⟨s,hs⟩ := i.aligns (a' := a) (by rw [sub_self]; exact .zero)
  have c : Focus h r f a u s := ⟨i,q,hs⟩
  exact ⟨c.center, c.band, fun ht _ _ => Focus.period ⟨i,q,ht⟩⟩

end Shot

/-! ## Assembly -/

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [GenericTheory] [IntegrationTheory] [RenderIntegrationTheory] [Fiddle.Theory]

theorem guarantees {t : Fiddle.Renderer} (ht : t.Valid) (h : ℝ) (r : Gear) :
    Guarantees stage (render t) h r where
  legal q := q.legal
  render q e := Shot.View.render ⟨q,e⟩ ht
  quality q := q.wing
  fold q := q.fold
  formulas q _ i := (q.work i).formulas
  estimates q _ i := (q.work i).estimates
  resolved q _ _ c := c.resolution q
  probes q p := (p.scene q).probes
  alike q q' _ _ _ _ c := c.alike q q'
  affine q q' e _ _ := Shot.affine q q' e

omit [Zoom] in
theorem lensTheory : Theory where
  create := by
    obtain ⟨t,ht⟩ := Fiddle.Theory.renderer
    exact ⟨⟨render t, stage⟩,fun h r => guarantees ht h r⟩
  solo q := q.snapshot

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Lens.lensTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens
