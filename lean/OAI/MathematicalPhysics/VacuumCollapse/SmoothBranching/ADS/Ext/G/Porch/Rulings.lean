module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorchDawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDirection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean

/-!
# Geometry of exact rulings

In this file we prove, given low-order controls and exact pencil
score as in the ground hypotheses, geometric statements about the
ray charts, including uniform Jacobi bounds. We need these estimates
even on angular separation derivatives along the radius (e.g.
for constructing polarizations and the feedback).

* `Scene.fan`, `Scene.window_fan`: analytic continuation condition.
* `Leg` is a scene with a selected pencil and leg. `Leg.chart`,
  `Leg.ray` give exact ray properties for use throughout the stage.
* `Scene.skin_disc`, `Scene.skin_cord`, `Scene.skin_ice`,
  `Scene.brine`, combined with `Scene.cheap`, give the needed
  regularity of the chart maps and other fields.
* `Scene.christ` gives Christoffel symbol bounds at annular scale.
* `Leg.jacobi` gives our desired `Jacobi` statement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Porch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped ZoomCalc.KGrow KArith

open scoped FastAdd FastOrder

/-!
# Continuing from apertures

Our apertures are intervals of radii with endpoints included.
Sometimes we also restrict to a time interval (pulse).
We record a direction condition allowing values asserted on
these regions to give germ identities up to and including the
endpoints, or even price bounds on analytic discs. This is useful
when we differentiate.
-/

section

open ZoomCalc AxK Set
open scoped Matrix

variable [Zoom]

open Filter

/-- Each nearby point can launch a ray making at least one whole
positive shell of parameters land in the set. -/
def Fan (x : KV 4) (U : Set (KV 4)) :=
  ∀ ⦃r : ℝ⦄, 0 ≤ r → ∀ y ∈ disc r x, ∃ v, Price r v ∧
    ∃ a, 0 < a ∧ ∀ t : K, 0 < t → ExactPrice a t → y + t • v ∈ U

namespace Fan

variable {x : KV 4} {U : Set (KV 4)} {p r : ℝ}

lemma mono (h : Fan x U) {V} (l : U ⊆ V) : Fan x V := by
  intro r hr y hy
  obtain ⟨v, hv, a, ha, w⟩ := h hr y hy
  exact ⟨v, hv, a, ha, fun _ t k => l (w _ t k)⟩

section

variable [ArcTheory] {B : Type} [AddCommGroup B] [Module K B]
  [Prices B] [Arcs B] [Cart B] {f g : KV 4 → B}

lemma price (h : Fan x U) (hr : 0 ≤ r) (d : Hol f (disc r x))
    (b : ∀ y ∈ U, Price p (f y)) : ∀ y ∈ disc r x, Price p (f y) := by
  intro y hy
  obtain ⟨v, hv, a, ha, w⟩ := h hr y hy
  obtain ⟨t, t', e, test⟩ := arc_exists_pos_test (fun _ : Unit => (d.center hy).line hv) ha
  have k := test () p (b _ (w t t' e)) 0 .zero
  rwa [zero_smul, add_zero] at k

lemma eq (h : Fan x U) (d : HolAt f x) (e : HolAt g x)
    (b : EqOn f g U) : f =ᶠ[nhdsZ x] g := by
  obtain ⟨r, t⟩ := d.sub e
  let m := max 0 r
  have j : disc m x ⊆ disc r x := fun _ hy => (mem_disc.mp hy).mono (le_max_right _ _)
  refine eventually_of_mem (disc_mem_nhdsZ m) (fun y hy => eq_of_price fun p =>
    h.price (le_max_left _ _) (t.mono j) ?_ y hy)
  intro z hz
  rw [b hz, sub_self]
  exact .zero

end

lemma step {l u x y : K} (hr : 0 ≤ r) (wid : Low 0 (u-l))
    (hx : x ∈ Icc l u) {a} (ha : 0 < a) (d : High (a+r) (y-x)) :
    ∃ w, Price r w ∧ ∀ t : K, 0 < t → ExactPrice a t → y+t*w ∈ Icc l u := by
  have half (t : K) (tp : 0 < t) (e : ExactPrice a t) :
      |y-x| ≤ t*mon r ∧ t*mon r ≤ (u-l)/4 := by
    have z := d.abs_lt (e.low.mul (ExactPrice.mon r).low)
    rw [abs_of_pos (mul_pos tp (mon_pos _))] at z
    have h : High 0 (t*mon r) := (e.price.mul (.mon _)).high (add_pos_of_pos_of_nonneg ha hr)
    exact ⟨z.le, by kgrow [hx.1, hx.2, wid, h]⟩
  rcases le_total (x+x) (l+u) with m|m
  · refine ⟨_, .mon _, fun t tp e => ?_⟩
    obtain ⟨d, b⟩ := half t tp e

    exact ⟨by karith [(abs_le.mp d).1, hx.1], by karith [(abs_le.mp d).2, m, b]⟩
  · refine ⟨_, (Price.mon _).neg, fun t tp e => ?_⟩
    obtain ⟨d, b⟩ := half t tp e
    exact ⟨by karith [(abs_le.mp d).1, m, b], by karith [(abs_le.mp d).2, hx.2]⟩

variable [AxK.Theory] [SpoolTheory]

lemma radius_step {y : KV 4} (hy : 0 < srad y) (t a b : K)
    (hb : 0 < srad y + t*b) :
    srad (y + t • (b • dr y + a • dt)) = srad y + t*b := by
  rw [smul_add, ← add_assoc, smul_smul, smul_smul, ← shiftT_eq_add_smul, srad_shiftT]
  have f := z_setZ hy (t:=z y - t*b) (by unfold z; karith [hb])
  rw [setZ, sub_sub_cancel] at f
  unfold z at f
  karith [f]

lemma box {l u L U : K} (lo : 0 < l) (wx : Low 0 (u-l))
    (wr : Low 0 (U-L)) (rx : Low 0 (srad x)) (hx : srad x ∈ Icc l u) (xt : x 0 ∈ Icc L U) :
    Fan x {z | srad z ∈ Icc l u ∧ z 0 ∈ Icc L U} := by
  intro r hr y hy
  obtain ⟨p, hp, d⟩ := mem_disc.mp hy
  obtain ⟨q, rq, qp⟩ := exists_between hp
  have h : q-r+r < p := by rwa [sub_add_cancel]
  have ha := sub_pos.mpr rq
  obtain ⟨a, pa, a'⟩ := step hr wr xt ha ((d 0).high h)
  obtain ⟨b, pb, b'⟩ := step hr wx hx ha ((price_srad_sub d).high h)
  have rad : 0 < srad y := by kgrow [price_srad_sub d, hr.trans_lt hp, rx, hx.1, lo]
  refine ⟨_, ((pb.smul (price_dr y)).add (pa.smul price_dt)).mono (add_zero _).ge,
    _, ha, fun t tp e => ⟨?_, ?_⟩⟩
  · rw [radius_step rad t a b (lo.trans_le (b' t tp e).1)]
    exact b' t tp e
  · change y 0 + t * (b * 0 + a * dt 0) ∈ Icc L U
    rw [mul_zero, dt_zero, mul_one, zero_add]
    exact a' t tp e

end Fan

namespace Scene

variable (s : Scene)

/-- Nominal lower edge of the annulus. -/
def low := s.b.m * (3 + (8 + s.e/2)*s.b.gap)

def high := K.pi/2 + (2-s.e)*s.b.halo

lemma edges : 0 < s.low ∧ 1 ≤ s.high - s.low := by
  have e : 0 < 8+s.e/2 := by karith [s.range.1]
  have a : 3+(8+s.e/2)*s.b.gap ≤ 4 := by
    karith [s.range.2*s.ticks.gap_pos, s.ticks.gap_le]
  unfold low high
  exact ⟨by karith [s.ticks.m_pos, e*s.ticks.gap_pos*s.ticks.m_pos],
    by karith [a*s.ticks.m_pos, s.ticks.m_le, s.range.2*s.ticks.halo_pos, s.ticks.halo_pos, piL]⟩

lemma width : Low 0 (s.high - s.low) := by kgrow [s.edges.2]

variable [AxK.Theory] [SpoolTheory] {x : KV 4}

lemma fan (hx : x ∈ s.Dom) : Fan x s.Dom := by
  have w : Low 0 (x 0 + 1 - x 0) := by
    rw [add_sub_cancel_left]
    exact ExactPrice.one.low
  have t := Fan.box s.edges.1 s.width w (s.radius hx).low hx ⟨le_rfl, by karith⟩
  exact t.mono (fun _ hy => hy.1)

/-- Annulus with time tested for pulse membership. -/
def Window := {x | x ∈ s.Dom ∧ s.Close (x 0)}

lemma window_fan (hx : x ∈ s.Window) : Fan x s.Window := by
  obtain ⟨h, j, m, d⟩ := hx
  let c := (1.5-s.e/2)*s.b.pitch
  have a : s.b.pitch ≤ c := by
    dsimp [c]
    karith [s.range.2*s.ticks.pitch_pos]
  have w : Low 0 (s.b.center j + c - (s.b.center j - c)) := by
    refine s.pitch.low.of_abs_le ?_
    rw [abs_of_pos s.ticks.pitch_pos]
    exact le_trans (by karith [a, s.ticks.pitch_pos]) (le_abs_self _)

  have z : x 0 ∈ Icc (s.b.center j-c) (s.b.center j+c) := by
    dsimp [c]; exact ⟨by karith [(abs_le.mp d).1], by karith [(abs_le.mp d).2]⟩
  refine (Fan.box s.edges.1 s.width w (s.radius h).low h z).mono ?_
  rintro y ⟨r, l, u⟩
  refine ⟨r, j, m, ?_⟩
  change |_ - _| ≤ c
  exact abs_le.mpr ⟨by karith [l], by karith [u]⟩

end Scene
end

/-!
# Pencil charts, rays, and regularity

The two maps of a pencil over an exterior day are inverse in both
orders on the aperture and thus even on germs there. This gives us
the exact chart and ray statements.

The maps are also very well behaved on our analytic discs at the
prescribed rates, and even respect the meshes with a variable loss
in the radial direction near the wall. We obtain the texture
conclusions (leaving a price bound for the first derivative of the
metric, which will follow from absolute bounds in the Jacobi
calculation).
-/

section
open scoped RealArith

open ZoomCalc AxK Set
open scoped Matrix

variable [Zoom]

open Filter

section

/-- Coordinate unit vector. -/
def E (i : Fin 4) : KV 4 := Pi.single i 1

lemma price_E (i) : Price 0 (E i) := by
  intro j; rw [E, Pi.single_apply]; split; exact .one; exact .zero

lemma cap_E (i) : Cap 1 (E i) := .of_unit (by simp [E])

lemma rebuild (v : KV 4) : v = ∑ i, v i • E i := by
  funext j
  simp [E, Finset.sum_apply, Pi.single_apply]

variable [ArcTheory] {x : KV 4}

lemma rebuild_d {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : KV 4 → B} (h : HolAt f x) (v : KV 4) :
    difZ f x v = ∑ i, v i • difZ f x (E i) := by
  nth_rw 1 [rebuild v]
  simp only [h.difZ_dir_sum, h.difZ_dir_smul]

variable {f g : KV 4 → KV 4}

lemma jac_entry (h : HolAt f x) (i j) : Cal.Jac f x i j = difZ f x (E j) i :=
  h.difZ_apply i (E j)

lemma jac_mv (h : HolAt f x) (v) : Cal.Jac f x *ᵥ v = difZ f x v := by
  rw [rebuild_d h]
  funext i
  rw [Finset.sum_apply]
  change ∑ j, Cal.Jac f x i j * v j = ∑ j, v j * difZ f x (E j) i
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [jac_entry h]
  exact mul_comm _ _

lemma jac_pair (h : HolAt f x) (k : HolAt g (f x))
    (e : (fun y => g (f y)) =ᶠ[nhdsZ x] (fun y => y)) :
    Cal.Jac g (f x) * Cal.Jac f x = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, jac_mv h, jac_mv k, ← k.difZ_comp h,
    difZ_congr e, difZ_id, Matrix.one_mulVec]

end

/-- Global controls for one chart map. -/
structure Link (r : ℝ) (P : KV 4 → KV 4) : Prop where
  lift : LiftsOn P Set.univ
  hol (x) : Hol P (disc r x)
  turn (v : KV 4) : Price 0 v →
    Fringe (Mesh.disc r Set.univ).pad 0 (fun x => difZ P x v)

namespace Link

variable {r : ℝ} {P : KV 4 → KV 4}

lemma germ (h : Link r P) (x) : HolAt P x := ⟨_, h.hol x⟩

variable [ArcTheory]

lemma disc_map (h : Link r P) (x) {w} (d : r ≤ w) :
    MapsTo P (disc w x) (disc w (P x)) := by
  intro y hy
  have b : y ∈ disc r x := (mem_disc.mp hy).mono d
  exact ((h.hol x).high_sub_of_difZ
    (fun _ _ v hv => (h.turn v hv).price trivial) b (mem_disc_self ..)
    (mem_disc.mp hy)).mono (zero_add _).ge

lemma jac (h : Link r P) : Fringe (Mesh.disc r Set.univ).pad 0 (Cal.Jac P) :=
  Fringe.pi fun i => Fringe.pi fun j =>
    ((h.turn _ (price_E j)).apply i).congr fun x _ => (jac_entry (h.germ x) i j).symm

lemma price_jac (h : Link r P) (x) : Price 0 (Cal.Jac P x) := h.jac.price trivial

lemma offset {f : KV 4 → Bool → KV 4} {d} (k : Stored 0 r d f) (c : Calm f)
    (i) (e : ∀ x, f x i = P x - x) : Link r P := by
  have g : P = fun x => f x i + x := funext fun x => by rw [e, sub_add_cancel]
  rw [g]
  refine ⟨(k.lift.apply i).add .id, fun x => ((k.hol x).apply i).add .id, fun v hv => ?_⟩
  have d (x) : Price 0 (difZ f x v) := by
    have p := c (n:=1) (by decide) x (v:=fun _ => v) (fun _ => hv)
    rwa [iterZ_one] at p
  have b := k.fringe_disc.diff Mesh.cozy_disc_univ hv
  refine ((((b.reprice (fun x _ => d x)).apply i).add (.const hv))).congr fun x _ => ?_
  have h : HolAt f x := ⟨_, k.hol x⟩
  rw [(h.apply i).difZ_add .id, h.difZ_apply, difZ_id]

end Link

/-- Scene with a selected pencil and leg. -/
structure Leg extends Scene where
  t : Tilt
  i : Bool

def Scene.leg (s : Scene) (t : Tilt) (i : Bool) : Leg := ⟨s, t, i⟩

def dial : ℝ := σG/2

omit [Zoom] in
lemma dial_pos : 0 < dial := by unfold dial; rarith

namespace Leg

variable (l : Leg)

abbrev pen := l.p l.t
abbrev P := l.pen.P l.i
abbrev Q := l.pen.Q l.i
abbrev q := l.pen.q l.i
abbrev dq := l.pen.dq l.i
abbrev y := l.pen.y l.i
abbrev k := l.pen.ray l.g l.i
abbrev speed := l.pen.speed l.g l.i
abbrev angular := l.pen.angular l.i

/-- Metric pullback frame. -/
abbrev J := Cal.Jac l.P
abbrev N := Cal.Jac l.Q

variable {x ξ : KV 4}

lemma P_rad (hx : x ∈ l.Dom) : srad (l.P x) = srad x :=
  sub_eq_zero.mp ((l.ok.fleet.score l.t).p_rad l.i x hx)

lemma Q_rad (hx : x ∈ l.Dom) : srad (l.Q x) = srad x :=
  sub_eq_zero.mp ((l.ok.fleet.score l.t).q_rad l.i x hx)

lemma mapsP (hx : x ∈ l.Dom) : l.P x ∈ l.Dom :=
  ⟨hx.1.trans_eq (l.P_rad hx).symm, (l.P_rad hx).trans_le hx.2⟩

lemma mapsQ (hx : x ∈ l.Dom) : l.Q x ∈ l.Dom :=
  ⟨hx.1.trans_eq (l.Q_rad hx).symm, (l.Q_rad hx).trans_le hx.2⟩

lemma PQ (hx : x ∈ l.Dom) : l.P (l.Q x) = x :=
  sub_eq_zero.mp ((l.ok.fleet.score l.t).pq l.i x hx)

lemma QP (hx : x ∈ l.Dom) : l.Q (l.P x) = x :=
  sub_eq_zero.mp ((l.ok.fleet.score l.t).qp l.i x hx)

lemma qP (hx : x ∈ l.Dom) : l.q (l.P x) = x 0 :=
  congrFun (l.QP hx) 0

lemma label (hx : ξ ∈ l.Window) : l.Close (l.q (l.P ξ)) := by
  rw [l.qP hx.1]; exact hx.2

lemma spark_here (hx : x ∈ l.Dom) (hc : l.Close (l.q x)) :
    Spark l.b.toTicks x (l.g x) l.i (l.dq x) := l.spark hx hc

lemma stroke (hx : x ∈ l.Dom) (hc : l.Close (l.q x)) :
    difZ l.Q x (l.k x) = l.speed x • dr (l.Q x) :=
  sub_eq_zero.mp ((l.ok.fleet.score l.t).null l.i x hx hc)

variable [ArcTheory]

lemma fwd : Link dial l.P :=
  .offset (l.ok.fleet.send l.t) (l.ok.fleet.calm_send l.t) l.i fun _ => rfl

lemma rev : Link dial l.Q :=
  .offset (l.ok.fleet.recv l.t) (l.ok.fleet.calm_recv l.t) l.i fun _ => rfl

lemma dP (ξ v) : l.J ξ *ᵥ v = difZ l.P ξ v :=
  jac_mv (l.fwd.germ ξ) v

lemma dQ (x v) : l.N x *ᵥ v = difZ l.Q x v :=
  jac_mv (l.rev.germ x) v

omit [ArcTheory] in
lemma dq_row (x) : l.dq x = (l.N x) 0 := rfl

lemma dot (x v) : l.dq x ⬝ᵥ v = difZ l.Q x v 0 := by rw [← l.dQ]; rfl

lemma df (x v) : difZ l.q x v = l.dq x ⬝ᵥ v := by
  rw [l.dot]
  exact (l.rev.germ x).difZ_apply 0 v

lemma null (hx : x ∈ l.Dom) (hc : l.Close (l.q x)) :
    l.dq x ⬝ᵥ l.k x = 0 := by
  rw [l.dot, l.stroke hx hc, Pi.smul_apply, show dr (l.Q x) 0 = 0 from rfl, smul_zero]

variable [AxK.Theory] [SpoolTheory]

lemma pq_germ (hx : x ∈ l.Dom) :
    (fun y => l.P (l.Q y)) =ᶠ[nhdsZ x] (fun y => y) :=
  (l.fan hx).eq ((l.fwd.germ _).comp (l.rev.germ x)) .id (fun _ => l.PQ)

lemma qp_germ (hx : x ∈ l.Dom) :
    (fun y => l.Q (l.P y)) =ᶠ[nhdsZ x] (fun y => y) :=
  (l.fan hx).eq ((l.rev.germ _).comp (l.fwd.germ x)) .id (fun _ => l.QP)

lemma left (hx : x ∈ l.Dom) : l.J (l.Q x) * l.N x = 1 :=
  jac_pair (l.rev.germ _) (l.fwd.germ _) (l.pq_germ hx)

lemma right (hx : ξ ∈ l.Dom) : l.N (l.P ξ) * l.J ξ = 1 :=
  jac_pair (l.fwd.germ _) (l.rev.germ _) (l.qp_germ hx)

lemma chart : Chart l.b l.pen l.i l.e where
  P_rad _ := l.P_rad
  Q_rad _ := l.Q_rad
  PQ _ := l.PQ
  QP _ := l.QP
  jacL _ := l.left
  jacR _ := l.right
  mapsP := fun _ => l.mapsP
  mapsQ := fun _ => l.mapsQ
  discP x := l.fwd.disc_map x
  discQ x := l.rev.disc_map x

lemma pairing (hx : ξ ∈ l.Dom) (v) : l.dq (l.P ξ) ⬝ᵥ (l.J ξ *ᵥ v) = v 0 := by
  rw [l.dot, ← l.dQ, Matrix.mulVec_mulVec, l.right hx, Matrix.one_mulVec]

lemma orthogonal (hx : ξ ∈ l.Dom) (v) :
    l.dq (l.P ξ) ⬝ᵥ l.angular ξ v = 0 := by
  change _ ⬝ᵥ difZ l.P ξ _ = _
  rw [← l.dP, l.pairing hx]; rfl

lemma stream (hx : ξ ∈ l.Window) :
    l.k (l.P ξ) = l.speed (l.P ξ) • (l.J ξ *ᵥ dr ξ) := by
  have h := l.stroke (l.mapsP hx.1) (l.label hx)
  have u := l.left (l.mapsP hx.1)
  rw [l.QP hx.1] at h u
  rw [← Matrix.mulVec_smul, ← h, ← l.dQ, Matrix.mulVec_mulVec, u, Matrix.one_mulVec]

lemma flow (hx : ξ ∈ l.Window) :
    difZ l.P ξ (dr ξ) = (l.speed (l.P ξ))⁻¹ • l.k (l.P ξ) := by
  have n : ExactPrice 0 (l.speed (l.P ξ)) :=
    (l.spark_here (l.mapsP hx.1) (l.label hx)).sharp
  rw [l.stream hx, inv_smul_smul₀ n.ne_zero, l.dP]

lemma radial (hx : ξ ∈ l.Window) : Cap 10 (difZ l.P ξ (dr ξ)) := by
  rw [l.flow hx]
  have h := l.spark_here (l.mapsP hx.1) (l.label hx)
  exact (h.quick.smul h.slow).mono (by karith)

end Leg

/-! ## Differentiating the direction map -/

section
open scoped KArith.Vector

variable {x : KV 4}

lemma hol_sdir [AxK.Theory] {p : ℝ} (h : Low p (srad x)) : Hol sdir (disc p x) :=
  hol_pi_iff.mpr fun i => (hol_dr h).apply i.succ

variable [AxK.Theory]

lemma Bank.r_hol {b} (h : Bank b x) : HolAt srad x :=
  let ⟨_, u⟩ := exists_exact h.rad.ne'
  ⟨_, hol_srad u.low⟩

lemma Bank.dr_hol {b} (h : Bank b x) : HolAt dr x :=
  let ⟨_, u⟩ := exists_exact h.rad.ne'
  ⟨_, hol_dr u.low⟩

variable [ArcTheory]

lemma d_srad (x : KV 4) (h : 0 < srad x) (v) :
    HasDifZ srad x v (dr x ⬝ᵥ v) := by
  obtain ⟨_, u⟩ := exists_exact h.ne'
  rw [← difZ_srad h]
  exact HolAt.hasDifZ ⟨_, hol_srad u.low⟩ _

lemma d_sdir (h : 0 < srad x) (v) :
    HasDifZ sdir x v ((srad x)⁻¹ • (ksp v - (dr x ⬝ᵥ v) • sdir x)) := by
  have a : HasDifZ ksp x v (ksp v) :=
    hasDifZ_pi_iff.mpr fun i => HasDifZ.id.apply i.succ

  have t := ((d_srad x h v).inv h.ne').smul a
  rw [div_eq_mul_inv, ← inv_pow] at t
  exact (show (- (dr x ⬝ᵥ v) * ((srad x)⁻¹)^2) • ksp x + (srad x)⁻¹ • ksp v =
    (srad x)⁻¹ • (ksp v - (dr x ⬝ᵥ v) • sdir x) by rw [sdir]; kmodule K) ▸ t

lemma d_dr (h : 0 < srad x) (v) :
    HasDifZ dr x v
      ((srad x)⁻¹ • (v - (v 0) • dt - (dr x ⬝ᵥ v) • dr x)) := by
  refine hasDifZ_pi_iff.mpr fun i => ?_
  cases i using Fin.cases with
  | zero =>
    rw [Pi.smul_apply, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply,
      dt_zero, smul_eq_mul (v 0), mul_one, sub_self, Pi.smul_apply, show dr x 0 = 0 from rfl,
      smul_zero, sub_self, smul_zero]
    exact HasDifZ.const _
  | succ i =>
    rw [Pi.smul_apply, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply,
      dt_eq, Pi.single_eq_of_ne (Fin.succ_ne_zero i), smul_zero, sub_zero]
    exact (d_sdir h v).apply i

end

namespace Leg
variable (l : Leg) [ArcTheory] [AxK.Theory] {x : KV 4}

lemma dy (hx : x ∈ l.Dom) (v) :
    difZ l.y x v =
      (srad (l.Q x))⁻¹ • (ksp (difZ l.Q x v) -
        (dr (l.Q x) ⬝ᵥ difZ l.Q x v) • l.y x) := by
  have h : HolAt sdir (l.Q x) := ⟨_, hol_sdir (l.radius (l.mapsQ hx)).low⟩
  exact (h.difZ_comp (l.rev.germ x) v).trans
    (d_sdir (l.bank (l.mapsQ hx)).rad _).difZ

lemma y_k (hx : x ∈ l.Dom) (hc : l.Close (l.q x)) :
    difZ l.y x (l.k x) = 0 := by
  rw [l.dy hx, l.stroke hx hc, dotProduct_smul, (l.bank (l.mapsQ hx)).radial.dot,
    ksp_smul, show ksp (dr (l.Q x)) = l.y x from rfl,
    smul_eq_mul, mul_one, sub_self, smul_zero]

lemma ray (hx : x ∈ l.Dom) (hc : l.Close (l.q x)) :
    Ray l.b l.g l.pen l.i x := by
  have a := l.spark_here hx hc
  have t := l.transv hx hc
  exact {
    near := a.phase
    dq := a.small.mono (by karith)
    k := a.slow.mono (by karith)
    speed_bound := a.tight
    speed := a.sharp
    T := by
      change ExactPrice 0 ((l.p l.t).dq l.i x ⬝ᵥ _)
      kgrow [t.1, t.2]
    null := l.null hx hc
    y := l.y_k hx hc
    Q := l.stroke hx hc }

end Leg

/-! ## Regularity with conormal fees -/

variable {U : Set (KV 4)} {r f : ℝ}

lemma Link.map [ArcTheory] {u : ℝ} {P} (h : Link u P) (d : u ≤ r)
    (round : Round U) (rad : ∀ x ∈ U, srad (P x) = srad x) :
    (Mesh.cord r f U).pad.Map (Mesh.cord r f U).pad P := by
  refine ⟨h.lift.mono (subset_univ _), fun {g} a => ?_⟩
  refine ⟨⟨?_, ?_⟩, fun _ ht => round (a.maps ht) (rad _ (a.maps ht)).symm⟩
  · exact h.hol (g 0) a.plot.1 (fun _ ht => ((a.plot.2 ht).1).mono d)
  · intro t ht
    refine ⟨h.disc_map (g 0) d (a.plot.2 ht).1, ?_⟩
    dsimp only [z]
    rw [rad _ a.zero, rad _ (a.maps ht)]
    exact (a.plot.2 ht).2

namespace Scene
variable (s : Scene)

/-- Price bound to be obtained from metric derivative estimates. -/
def Cheap : Prop :=
  ∀ x ∈ s.Dom, ∀ v, Price 0 v → Price 0 (difZ s.g x v)

lemma round : Round s.Dom :=
  fun _ _ hx e => ⟨hx.1.trans_eq e, e.symm.trans_le hx.2⟩

omit [Zoom] in
lemma pace : σG/100 ≤ dial := by unfold dial; rarith

lemma cord_disc (d : dial ≤ r) :
    (Mesh.cord r f U).pad ≤ (Mesh.disc dial univ).pad :=
  Mesh.pad_mono (Mesh.cord_le_disc.trans (Mesh.disc_mono d (subset_univ _)))

lemma soft [ArcTheory] [AxK.Theory] (h : s.Cheap) (d : dial ≤ r) (w : U ⊆ s.Dom) :
    Soft s.b s.g (Mesh.cord r f U) := by
  have G : Fringe (Mesh.disc dial univ).pad 0 s.g :=
    s.ok.stored.fringe_disc.restrict (Mesh.pad_mono (Mesh.disc_mono pace .rfl))
  have m : Fringe (Mesh.cord r f U).pad 0 s.g := G.restrict (cord_disc d)
  exact {
    metric := m
    inv := m.invMatrix fun _ hx => (s.metric (w hx)).det.low
    dg := fun v hv =>
      ((G.diff Mesh.cozy_disc_univ hv).restrict (cord_disc d)).reprice
        fun _ hx => h _ (w hx) _ hv
    T := s.ok.T.fringe_cord (pace.trans d) }

abbrev pad := (Mesh.disc dial s.Dom).pad

lemma cord_le (d : dial ≤ r) (w : U ⊆ s.Dom) : (Mesh.cord r f U).pad ≤ s.pad :=
  Mesh.pad_mono (Mesh.cord_le_disc.trans (Mesh.disc_mono d w))

lemma pad_le :
    s.pad ≤ (Mesh.disc 0 {x | ExactPrice 0 (srad x)}).pad :=
  Mesh.pad_mono (Mesh.disc_mono dial_pos.le (fun _ hx => s.radius hx))

variable [SpoolTheory]

lemma radius_pad : Fringe s.pad 0 srad := fringe_srad.restrict s.pad_le

lemma inv_pad [ArcTheory] : Fringe s.pad 0 (fun x => (srad x)⁻¹) :=
  (s.radius_pad.inv fun _ hx => (s.radius hx).low).mono (neg_zero).ge

lemma dr_pad : Fringe s.pad 0 dr := fringe_dr.restrict s.pad_le

lemma sdir_pad : Fringe s.pad 0 sdir :=
  Fringe.pi fun i => s.dr_pad.apply i.succ

end Scene

variable [ArcTheory] [AxK.Theory] [SpoolTheory]

lemma Leg.texture (l : Leg) (d : dial ≤ r) (w : U ⊆ l.Dom) (ru : Round U)
    (h : Soft l.b l.g (Mesh.cord r f U)) :
    Texture l.g l.pen l.i (Mesh.cord r f U) := by
  let M := Mesh.cord r f U
  have c : M.pad ≤ (Mesh.disc dial univ).pad := Scene.cord_disc d
  have e : M.pad ≤ l.pad := l.cord_le d w
  have j : M.pad.Map M.pad l.Q :=
    l.rev.map d ru fun _ hx => l.Q_rad (w hx)
  have y : Fringe M.pad 0 l.y :=
    (l.sdir_pad.restrict e).comp j
  have n := l.rev.jac.restrict c
  have u : Fringe M.pad 0 l.dq := n.row 0
  have k : Fringe M.pad 0 l.k := (h.inv.mulVec u).mono (zero_add _).ge
  have dr := l.dr_pad.restrict e
  refine {
    P := l.fwd.map d ru fun _ hx => l.P_rad (w hx)
    Q := j
    dP := l.fwd.jac.restrict c
    dQ := n
    dq := u
    y := y
    dy := fun v hv => ?_
    k := k
    speed := (dr.dot k).mono (zero_add _).ge }
  have F := (l.rev.turn v hv).restrict c
  have g : Fringe M.pad 0 (fun x => ksp (difZ l.Q x v)) :=
    Fringe.pi fun i => F.apply i.succ
  have d := (((dr.comp j).dot F).smul y).mono (q:=0) (by rw [zero_add, zero_add])
  exact ((((l.inv_pad.restrict e).comp j).smul (g.sub d)).mono (zero_add _).ge).congr
    fun _ hx => (l.dy (w hx) v).symm

namespace Scene
variable (s : Scene)

lemma skin_cord (h : s.Cheap) (d : dial ≤ r) (ru : Round U) (w : U ⊆ s.Dom) :
    Skin s.b s.g s.f (Mesh.cord r f U) :=
  let a := s.soft (f:=f) h d w
  ⟨a, fun t i => (s.leg t i).texture d w ru a⟩

lemma skin_disc (h : s.Cheap) (d : dial ≤ r) (ru : Round U) (w : U ⊆ s.Dom) :
    Skin s.b s.g s.f (Mesh.disc r U) :=
  Mesh.cord_self r U ▸ s.skin_cord h d ru w

section
omit [ArcTheory] [AxK.Theory]

variable {a : K}

omit [SpoolTheory] in
lemma range_later (t : a ∈ Icc s.e 1) : a ∈ Icc (-1) 1 :=
  ⟨s.range.1.trans t.1, t.2⟩

lemma ice_dom (t : a ∈ Icc s.e 1) : s.b.Ice a ⊆ s.Dom :=
  fun _ hx => ice_disc_dom s.ticks s.ok.frugal (s.range_later t) hx s.range.2
    (mem_disc_self ..)

omit [SpoolTheory] in
lemma round_ice : Round (s.b.Ice a) := by
  intro x y hx e
  simpa only [Ticks.Ice, Ticks.Lane, YardAt, mem_union, mem_ofPred_eq, z, ← e] using hx

omit [SpoolTheory] in
lemma round_sea : Round (s.b.Sea a) := by
  intro x y hx e
  refine ⟨s.round_ice hx.1 e, ?_⟩
  simpa only [mem_ofPred_eq, z, ← e] using hx.2

end

variable {a : K}

lemma skin_ice (h : s.Cheap) (d : dial ≤ r) (t : a ∈ Icc s.e 1) :
    Skin s.b s.g s.f (Mesh.wall r (s.b.Ice a)) :=
  s.skin_cord h d s.round_ice (s.ice_dom t)

lemma brine [ElemTheory] (h : s.Cheap) (d : r ∈ Icc dial wallFee) (t : a ∈ Icc s.e 1) :
    Brine s.b s.g s.f r a := by
  have b := belt_sea s.ticks s.ok.frugal ⟨dial_pos.le.trans d.1, d.2⟩ (s.range_later t)
  have w : s.b.Sea a ⊆ s.Dom := fun _ hx => s.ice_dom t hx.1
  have k := s.skin_cord (f:=wallFee) h d.1 s.round_sea w
  refine ⟨k, ?_, ?_⟩
  · refine (((b.fringe_omega_inv_sea.pow 2).smul k.metric).mono
      (by rw [Nat.cast_ofNat, neg_mul, mul_neg, add_zero])).congr ?_
    intro x _
    rw [physical, ← inv_pow]
  · refine (((b.fringe_omega.pow 2).smul k.inv).mono (by rarith)).congr ?_
    intro x hx
    have d : IsUnit (s.g x).det := isUnit_iff_ne_zero.mpr (s.metric (w hx)).det.ne_zero
    have z := (omega_pos_sea hx).ne'
    symm
    apply Matrix.inv_eq_right_inv
    rw [physical, smul_mul_assoc, Matrix.mul_smul, Matrix.mul_nonsing_inv _ d,
      inv_smul_smul₀ (pow_ne_zero _ z)]

end Scene
end

/-!
# Absolute tests through two metric orders

We use a scaled derivative D: the derivative oriented along
`srad x • v`. (Here scaling even in time.) We show boundedness
for the compactified metric, its scaled derivatives, and a further
scaled derivative. This yields also the price conclusion used for
regularity.

* `Lens` tests one derivative along a given variation.
* For the comparison calculation we iterate this device into
  `Mirror`.
* Conclusions: `Scene.lens_Dg`, `Scene.lens_g`, `Scene.cheap`.

-/

section

open ZoomCalc AxK Set
open scoped Matrix

variable [Zoom]

open Filter

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A]

/-- Derivative on radius scale. -/
def D (f : KV 4 → A) (v x : KV 4) := difZ f x (srad x • v)

variable [Arcs A] [Caps A]

/-- Absolute control at x, also charging for variation along d. -/
structure Lens (x d : KV 4) (c : K) (f : KV 4 → A) : Prop where
  nonneg : 0 ≤ c
  hol : HolAt f x
  point : Cap c (f x)
  test : Cap c (difZ f x d)

namespace Lens

variable {x d : KV 4} {a b : K} {f g : KV 4 → A}

lemma mono (h : Lens x d a f) (w : a ≤ b) : Lens x d b f :=
  ⟨h.nonneg.trans w, h.hol, h.point.mono w, h.test.mono w⟩

variable [Cart A]

lemma congr (h : Lens x d a f) (e : f =ᶠ[nhdsZ x] g) : Lens x d a g := by
  have p : f x = g x :=
    let ⟨_, t⟩ := eventually_nhdsZ_iff.mp e
    t x (by rw [sub_self]; exact .zero)
  exact ⟨h.nonneg, h.hol.congr e, p ▸ h.point, difZ_congr e d ▸ h.test⟩

lemma const {c : A} (h : Cap a c) (k : 0 ≤ a) : Lens x d a (fun _ => c) :=
  ⟨k, .const _, h, by rw [difZ_const]; exact Cap.zero.mono k⟩

lemma constant {c : K} (h : Cap a c) : Lens x d a (fun _ => c) :=
  const h h.nonneg

variable [ArcTheory]

lemma add (h : Lens x d a f) (k : Lens x d b g) :
    Lens x d (a+b) (fun y => f y + g y) :=
  ⟨add_nonneg h.nonneg k.nonneg, h.hol.add k.hol, h.point.add k.point,
    by rw [h.hol.difZ_add k.hol]; exact h.test.add k.test⟩

lemma sub (h : Lens x d a f) (k : Lens x d b g) :
    Lens x d (a+b) (fun y => f y - g y) :=
  ⟨add_nonneg h.nonneg k.nonneg, h.hol.sub k.hol, h.point.sub k.point,
    by rw [h.hol.difZ_sub k.hol]; exact h.test.sub k.test⟩

lemma neg (h : Lens x d a f) : Lens x d a (fun y => -f y) :=
  ⟨h.nonneg, h.hol.neg, h.point.neg, by rw [h.hol.difZ_neg]; exact h.test.neg⟩

lemma smul {f : KV 4 → K} (h : Lens x d a f) (k : Lens x d b g) :
    Lens x d (2*(a*b)) (fun y => f y • g y) := by
  have z := mul_nonneg h.nonneg k.nonneg
  refine ⟨by karith [z], h.hol.smul k.hol, (h.point.smul k.point).mono (by karith [z]), ?_⟩
  rw [h.hol.difZ_smul k.hol]
  exact ((h.test.smul k.point).add (h.point.smul k.test)).mono (by karith)

lemma mul {f g : KV 4 → K} (h : Lens x d a f) (k : Lens x d b g) :
    Lens x d (2*(a*b)) (fun y => f y * g y) := h.smul k

variable {F : KV 4 → Fin 4 → A}

lemma apply (h : Lens x d a F) (i) : Lens x d a (fun y => F y i) :=
  ⟨h.nonneg, h.hol.apply i, h.point i, by rw [h.hol.difZ_apply]; exact h.test i⟩

lemma pi (h : ∀ i, Lens x d a (fun y => F y i)) : Lens x d a F := by
  have p : HolAt F x := holAt_pi_iff.mpr fun i => (h i).hol
  refine ⟨(h 0).nonneg, p, fun i => (h i).point, fun i => ?_⟩
  rw [← p.difZ_apply]
  exact (h i).test

lemma comp {P : KV 4 → KV 4} (p : HolAt P x)
    (h : Lens (P x) (difZ P x d) a f) :
    Lens x d a (fun y => f (P y)) :=
  ⟨h.nonneg, h.hol.comp p, h.point, by rw [h.hol.difZ_comp p]; exact h.test⟩

lemma four {f : Fin 4 → KV 4 → A} (h : ∀ i, Lens x d a (f i)) :
    Lens x d (4*a) (fun y => ∑ i, f i y) := by
  simp only [Fin.sum_univ_four]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).mono (by karith)

lemma dot {f g : KV 4 → KV 4} (h : Lens x d a f) (k : Lens x d b g) :
    Lens x d (8*(a*b)) (fun y => f y ⬝ᵥ g y) :=
  (four (fun i => (h.apply i).mul (k.apply i))).mono (by karith)

lemma mv {f : KV 4 → KMat 4 4} {g : KV 4 → KV 4} (h : Lens x d a f) (k : Lens x d b g) :
    Lens x d (8*(a*b)) (fun y => f y *ᵥ g y) :=
  pi fun i => (apply h i).dot k

end Lens

/-- Testing a field, and its scaled derivative, against a variation. -/
structure Mirror (x d v : KV 4) (c : K) (f : KV 4 → A) : Prop where
  field : Lens x d c f
  ray : Lens x d c (D f v)

namespace Mirror

variable {x d v : KV 4} {a b : K} {f g : KV 4 → A}

lemma mono (h : Mirror x d v a f) (u : a ≤ b) : Mirror x d v b f :=
  ⟨h.field.mono u, h.ray.mono u⟩

lemma constant {c : K} (h : Cap a c) : Mirror x d v a (fun _ => c) :=
  ⟨.constant h, by
    unfold D
    simp only [difZ_const]
    exact .constant (Cap.zero.mono h.nonneg)⟩

variable [ArcTheory] [Cart A]

lemma add (h : Mirror x d v a f) (k : Mirror x d v b g) :
    Mirror x d v (a+b) (fun y => f y + g y) := by
  refine ⟨h.field.add k.field, (h.ray.add k.ray).congr ?_⟩
  exact (h.field.hol.eventually.and k.field.hol.eventually).mono
    fun _ u => (u.1.difZ_add u.2 _).symm

lemma sub (h : Mirror x d v a f) (k : Mirror x d v b g) :
    Mirror x d v (a+b) (fun y => f y - g y) := by
  refine ⟨h.field.sub k.field, (h.ray.sub k.ray).congr ?_⟩
  exact (h.field.hol.eventually.and k.field.hol.eventually).mono
    fun _ u => (u.1.difZ_sub u.2 _).symm

lemma neg (h : Mirror x d v a f) : Mirror x d v a (fun y => -f y) :=
  ⟨h.field.neg, h.ray.neg.congr (h.field.hol.eventually.mono fun _ u => (u.difZ_neg _).symm)⟩

lemma mul {f g : KV 4 → K} (h : Mirror x d v a f) (k : Mirror x d v b g) :
    Mirror x d v (4*(a*b)) (fun y => f y * g y) := by
  have z := mul_nonneg h.field.nonneg k.field.nonneg
  refine ⟨(h.field.mul k.field).mono (by karith [z]),
    (((h.ray.mul k.field).add (h.field.mul k.ray)).mono (by karith)).congr ?_⟩
  exact (h.field.hol.eventually.and k.field.hol.eventually).mono
    fun _ u => (u.1.difZ_mul u.2 _).symm

lemma apply {F : KV 4 → Fin 4 → A} (h : Mirror x d v a F) (i) :
    Mirror x d v a (fun y => F y i) :=
  ⟨h.field.apply i, (h.ray.apply i).congr
    (h.field.hol.eventually.mono fun _ u => (u.difZ_apply i _).symm)⟩

lemma pi {F : KV 4 → Fin 4 → A}
    (h : ∀ i, Mirror x d v a (fun y => F y i)) : Mirror x d v a F := by
  have l : Lens x d a F := .pi fun i => (h i).field
  exact ⟨l, .pi fun i => (h i).ray.congr
    (l.hol.eventually.mono fun _ u => u.difZ_apply i _)⟩

end Mirror

/-! ## Testing elementary fields -/

variable {x v w : KV 4}

lemma hol_pos [ArcTheory] {f : KV 4 → K} (h : HolAt f x) (k : 0 < f x) :
    ∀ᶠ y in nhdsZ x, 0 < f y := by
  obtain ⟨p, d⟩ := exists_exact k.ne'
  obtain ⟨q, t⟩ := h.contAtZ p
  refine eventually_of_mem (disc_mem_nhdsZ q) (fun y hy => ?_)
  have a := (mem_disc.mp (t hy)).abs_lt d.low
  rw [abs_of_pos k] at a
  karith [(abs_lt.mp a).1]

/-- Projection onto the spherical tangent, as a spatial vector. -/
def across (n v : KV 4) :=
  v - v 0 • dt - (n ⬝ᵥ v) • n

lemma Lens.across [ArcTheory] [AxK.Theory] {d : KV 4} {a b} {f g : KV 4 → KV 4}
    (h : Lens x d a f) (k : Lens x d b g) :
    Lens x d (3*b + 16*b*a^2) (fun y => across (f y) (g y)) := by
  have t : Lens x d 1 (fun _ => dt) := .const Radial.dt_small (by karith)
  exact ((k.sub ((k.apply 0).smul t)).sub ((h.dot k).smul h)).mono (by karith)

section
variable [ArcTheory] [AxK.Theory]

lemma D_dr (h : 0 < srad x) (v) : D dr v x = across (dr x) v := by
  rw [D, (d_dr h _).difZ, Pi.smul_apply, dotProduct_smul, smul_assoc, smul_assoc,
    ← smul_sub, ← smul_sub, inv_smul_smul₀ h.ne']
  rfl

namespace Bank
variable {b : Ticks K} (h : Bank b x)

include h

omit [ArcTheory] in
lemma dot_small (hv : Cap 10 v) : Cap 40 (dr x ⬝ᵥ v) :=
  (h.radial.small.dot hv).mono (by karith)

lemma lens_dr (hw : Cap 10 w) : Lens x (srad x • w) 100 dr := by
  have n := h.radial.small
  refine ⟨by karith, h.dr_hol, n.mono (by karith), ?_⟩
  change Cap 100 (D dr w x)
  rw [D_dr h.rad]
  exact ((hw.sub ((hw 0).smul Radial.dt_small)).sub ((h.dot_small hw).smul n)).mono (by karith)

lemma mirror_dr (hw : Cap 10 w) (hv : Cap 10 v) :
    Mirror x (srad x • w) v (10^7) dr :=
  ⟨(h.lens_dr hw).mono (by karith),
   ((((h.lens_dr hw).across (.const hv (by karith))).mono (by karith))).congr
     ((hol_pos h.r_hol h.rad).mono fun _ p => (D_dr p v).symm)⟩

omit h

def bit (b : Ticks K) (x : KV 4) := 2*b.m / srad x

def ratioSin (x : KV 4) := K.sin (srad x) / srad x

lemma D_bit (hp : 0 < srad x) (v) :
    D (bit b) v x = -bit b x * (dr x ⬝ᵥ v) := by
  have u := ((HasDifZ.const (2*b.m)).div (d_srad x hp (srad x • v)) hp.ne').difZ
  rw [dotProduct_smul, smul_eq_mul] at u
  unfold D bit; rw [u]
  apply (div_eq_iff (pow_ne_zero _ hp.ne')).mpr
  karith [div_mul_cancel₀ (2*b.m) hp.ne' * (srad x * (dr x ⬝ᵥ v))]

lemma D_red (hp : 0 < srad x) (v) :
    D b.lapse v x = bit b x * (dr x ⬝ᵥ v) := by
  obtain ⟨_, d⟩ := exists_exact hp.ne'
  have t : HolAt (bit b) x := .div (.const _) ⟨_, hol_srad d.low⟩ hp.ne'
  change difZ (fun y => 1 - bit b y) x _ = _
  have c : HolAt (fun _ => (1 : K)) x := .const _
  rw [c.difZ_sub t, difZ_const, zero_sub]
  change -D (bit b) v x = _
  rw [D_bit hp, neg_mul, neg_neg]

include h

lemma red_hol : HolAt b.lapse x :=
  .sub (.const _) (.div (.const _) h.r_hol h.rad.ne')

omit [AxK.Theory] [ArcTheory] in
lemma bit_small : Cap 1 (bit b x) := by
  have t : 1 - bit b x ∈ Icc 0.3 1 := h.red
  exact .both (by karith [t.2]) (by karith [t.1])

lemma lens_bit (hw : Cap 10 w) : Lens x (srad x • w) 40 (bit b) := by
  refine ⟨by karith, .div (.const _) h.r_hol h.rad.ne', h.bit_small.mono (by karith), ?_⟩
  change Cap _ (D (bit b) w x)
  rw [D_bit h.rad]
  exact (h.bit_small.neg.mul (h.dot_small hw)).mono (by karith)

lemma lens_push (hw : Cap 10 w) (hv : Cap 10 v) :
    Lens x (srad x • w) (10^6) (D b.lapse v) :=
  (((h.lens_bit hw).mul ((h.lens_dr hw).dot (.const hv (by karith)))).mono (by karith)).congr
    ((hol_pos h.r_hol h.rad).mono fun _ p => (D_red p v).symm)

lemma mirror_red (hw : Cap 10 w) (hv : Cap 10 v) :
    Mirror x (srad x • w) v (10^6) b.lapse :=
  have c : Lens x (srad x • w) 1 (fun _ => (1 : K)) :=
    .constant (.both (by karith) (by karith))
  ⟨(c.sub (h.lens_bit hw)).mono (by karith), h.lens_push hw hv⟩

omit h [AxK.Theory] in
lemma D_inv_red (p : 0 < b.lapse x) (a : HolAt b.lapse x) (v) :
    D (fun y => (b.lapse y)⁻¹) v x =
      -(D b.lapse v x) * ((b.lapse x)⁻¹ * (b.lapse x)⁻¹) := by
  rw [D, D, a.difZ_inv p.ne', div_eq_mul_inv, ← inv_pow, sq]

lemma lens_inv_red (hw : Cap 10 w) :
    Lens x (srad x • w) 1000 (fun y => (b.lapse y)⁻¹) := by
  have u : Cap 4 (b.lapse x)⁻¹ := .both (by karith [h.time.1]) h.time.2
  refine ⟨by karith, h.red_hol.inv h.light.ne', u.mono (by karith), ?_⟩
  change Cap _ (D _ w x)
  rw [D_inv_red h.light h.red_hol, D_red h.rad]
  exact ((h.bit_small.mul (h.dot_small hw)).neg.mul (u.mul u)).mono (by karith)

lemma mirror_inv_red (hw : Cap 10 w) (hv : Cap 10 v) :
    Mirror x (srad x • w) v (10^13) (fun y => (b.lapse y)⁻¹) := by
  have i := h.lens_inv_red hw
  refine ⟨i.mono (by karith),
    (((h.lens_push hw hv).neg.mul (i.mul i)).mono (by karith)).congr ?_⟩
  exact ((hol_pos h.red_hol h.light).and h.red_hol.eventually).mono
    fun _ u => (D_inv_red u.1 u.2 v).symm

variable [ElemTheory]

omit h in
lemma D_ratioSin (hp : 0 < srad x) (v) :
    D ratioSin v x = (K.cos (srad x) - ratioSin x) * (dr x ⬝ᵥ v) := by
  have t := d_srad x hp (srad x • v)
  rw [dotProduct_smul, smul_eq_mul] at t
  unfold D ratioSin
  rw [(t.sin.div t hp.ne').difZ]
  apply (div_eq_iff (pow_ne_zero _ hp.ne')).mpr
  karith [div_mul_cancel₀ (K.sin (srad x)) hp.ne' * (srad x * (dr x ⬝ᵥ v))]

lemma mirror_ratioSin (hw : Cap 10 w) (hv : Cap 10 v) :
    Mirror x (srad x • w) v (10^7) ratioSin := by
  have a := K.abs_cos_le_one (srad x)
  have c : Lens x (srad x • w) 80 (fun y => K.cos (srad y)) := by
    have t : HolAt K.cos (srad x) := ⟨_, hol_cos _⟩
    refine ⟨by karith, t.comp h.r_hol, a.trans (by karith), ?_⟩
    rw [(d_srad x h.rad _).cos.difZ, dotProduct_smul]
    have sn : Cap 1 (K.sin (srad x)) := K.abs_sin_le_one _
    have r : Cap 2 (srad x) := .both (by karith [h.rad]) (by karith [h.upper])
    exact (sn.neg.mul (r.mul (h.dot_small hw))).mono (by karith)

  have s : Lens x (srad x • w) 80 ratioSin := by
    have t : HolAt K.sin (srad x) := ⟨_, hol_sin _⟩
    have p : Cap 1 (ratioSin x) := by
      have z : (ratioSin x)^2 ≤ 1 := h.ratio.2
      exact le_of_sq_le_sq (by rw [sq_abs, one_pow]; exact z) (by karith)
    refine ⟨by karith, (t.comp h.r_hol).div h.r_hol h.rad.ne', p.mono (by karith), ?_⟩
    change Cap _ (D ratioSin w x)
    rw [D_ratioSin h.rad]
    exact ((Cap.sub (b:=1) (x:=K.cos (srad x)) a p).mul (h.dot_small hw)).mono (by karith)
  exact ⟨s.mono (by karith),
    (((c.sub s).mul ((h.lens_dr hw).dot (.const hv (by karith)))).mono (by karith)).congr
       ((hol_pos h.r_hol h.rad).mono fun _ p => (D_ratioSin p v).symm)⟩

lemma mirror_sch (hw : Cap 10 w) (hv : Cap 10 v) :
    Mirror x (srad x • w) v (10^31) b.sch := by
  have r := h.mirror_dr hw hv
  have t (i) : Mirror x (srad x • w) v 1 (fun _ => dt i) :=
    .constant (Radial.dt_small i)
  have s := h.mirror_ratioSin hw hv
  refine Mirror.pi fun i => Mirror.pi fun j => ?_
  have tt := (t i).mul (t j)
  have rr := (r.apply i).mul (r.apply j)
  let one : KMat 4 4 := 1
  have e : Mirror x (srad x • w) v 1 (fun _ => one i j) := .constant (by
    rw [show one = 1 from rfl, Matrix.one_apply]
    split <;> exact .both (by karith) (by karith))
  change Mirror _ _ _ _ (fun y =>
    -b.lapse y * (dt i * dt j) + (b.lapse y)⁻¹ * (dr y i * dr y j) +
      (ratioSin y)^2 * (one i j - dt i * dt j - dr y i * dr y j))
  simp only [sq]
  have a := ((h.mirror_red hw hv).neg.mul tt).add ((h.mirror_inv_red hw hv).mul rr)
  exact (a.add ((s.mul s).mul ((e.sub tt).sub rr))).mono (by karith)

lemma sch_hol : HolAt b.sch x :=
  have z : Cap 10 (0 : KV 4) := Cap.zero.mono (by karith)
  (h.mirror_sch z z).field.hol

end Bank

end

/-! ## Applying annulus bounds -/

namespace Scene
variable (s : Scene)

lemma g_hol (x) : HolAt s.g x := ⟨_, s.ok.stored.hol x⟩

def residual := s.g - s.b.sch

lemma ann (hx : x ∈ s.Dom) : AnnBound 1 2 s.residual x :=
  fun n hn i j k => (s.ok.poised.ann x hx n hn i j k).trans
    (s.tol.trans (by karith [s.breeze.fine]))

def weight (x : KV 4) (i : Fin 4) := bif i == 0 then srad x else 1

lemma weight_eq (x i) : srad x • E i = weight x i • probe x i := by
  unfold probe weight E
  rw [← Pi.single_smul, ← Pi.single_smul, smul_eq_mul, smul_eq_mul]
  cases i == 0 <;> simp

lemma weight_cap (hx : x ∈ s.Dom) (i) : Cap 2 (weight x i) := by
  unfold weight
  cases i == 0
  · exact Cap.both (u:=1) (by karith) (by karith)
  · exact Cap.both (u:=srad x) (by karith [(s.bank hx).rad]) (by karith [(s.bank hx).upper])

variable [ArcTheory]

omit [Caps A] in
lemma expand_D [Cart A] {f : KV 4 → A} (h : HolAt f x) (v) :
    D f v x = ∑ i, v i • D f (E i) x := by
  unfold D
  rw [h.difZ_dir_smul, rebuild_d h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [h.difZ_dir_smul, smul_comm]

lemma use_probes [Cart A] {f : KV 4 → A} (h : HolAt f x)
    (hx : x ∈ s.Dom) (hw : Cap 10 w) (a : ∀ j, Cap 1 (difZ f x (probe x j))) :
    Cap 80 (D f w x) := by
  rw [expand_D h]
  have t i : Cap (2*1) (D f (E i) x) := by
    rw [D, weight_eq, h.difZ_dir_smul]
    exact (s.weight_cap hx i).smul (a i)
  exact (Cap.sum _ fun i => (hw i).smul (t i)).mono
    (by rw [Finset.card_univ, Fintype.card_fin]; karith)

variable [AxK.Theory]

lemma ratio (hx : x ∈ s.Dom) (hw : Cap 10 w) :
    Lens x (srad x • w) 40 (fun y => (srad x)⁻¹ * srad y) := by
  have h := s.bank hx
  refine ⟨by karith, .mul (.const _) h.r_hol, ?_, ?_⟩
  · rw [inv_mul_cancel₀ h.rad.ne']; exact .both (by karith) (by karith)
  · rw [((HasDifZ.const (srad x)⁻¹).mul (d_srad x h.rad _)).difZ, zero_mul, zero_add,
      dotProduct_smul, smul_eq_mul, inv_mul_cancel_left₀ h.rad.ne']
    exact h.dot_small hw

variable [ElemTheory]

lemma residual_hol (hx : x ∈ s.Dom) : HolAt s.residual x :=
  (s.g_hol x).sub (s.bank hx).sch_hol

omit [ArcTheory] [AxK.Theory] [ElemTheory] in
lemma probe_once (hx : x ∈ s.Dom) (i) : Cap 1 (difZ s.residual x (probe x i)) := by
  have e := s.ann hx 1 (by decide) (fun _ => i)
  rw [iterZ_one] at e
  exact e

lemma mirror_residual (hx : x ∈ s.Dom) (hw : Cap 10 w) (i) :
    Mirror x (srad x • w) (E i) (10^5) s.residual := by
  have h := s.residual_hol hx
  constructor
  · have c : Cap 1 (s.residual x) := s.ann hx 0 (by decide) Fin.elim0
    exact ⟨by karith, h, c.mono (by karith),
      (s.use_probes h hx hw (s.probe_once hx)).mono (by karith)⟩
  · have t := h.holAt_difZ_const (probe x i)
    have d : Lens x (srad x • w) 80 (fun y => difZ s.residual y (probe x i)) := by
      refine ⟨by karith, t, (s.probe_once hx i).mono (by karith),
        s.use_probes t hx hw (fun j => ?_)⟩
      have e := s.ann hx (1+1) (by decide) ![j, i]
      rw [iterZ_succ] at e
      simp only [iterZ_one] at e
      exact e
    refine (((s.ratio hx hw).smul ((Lens.constant (s.weight_cap hx i)).smul d)).mono
      (by karith)).congr ?_
    refine h.eventually.mono fun y hy => ?_
    dsimp only [D]
    rw [← hy.difZ_dir_smul, ← weight_eq, ← hy.difZ_dir_smul,
      smul_smul, mul_right_comm, inv_mul_cancel₀ (s.bank hx).rad.ne', one_mul]

lemma mirror_g (hx : x ∈ s.Dom) (hw : Cap 10 w) (i) :
    Mirror x (srad x • w) (E i) (10^32) s.g := by
  have t := (s.bank hx).mirror_sch hw ((cap_E i).mono (by karith))
  have u : (fun y => s.residual y + s.b.sch y) = s.g := funext fun _ => sub_add_cancel _ _
  exact u ▸ (((s.mirror_residual hx hw i).add t).mono (b:=10^32) (by karith))

lemma lens_Dg (hx : x ∈ s.Dom) (hw : Cap 10 w) (i) :
    Lens x (srad x • w) (10^32) (D s.g (E i)) :=
  (s.mirror_g hx hw i).ray

lemma lens_g (hx : x ∈ s.Dom) (hw : Cap 10 w) :
    Lens x (srad x • w) (10^32) s.g :=
  (s.mirror_g hx hw 0).field

lemma lens_inv (hx : x ∈ s.Dom) (hw : Cap 10 w) :
    Lens x (srad x • w) (10^36) (fun y => (s.g y)⁻¹) := by
  have h := s.lens_g hx hw
  have det := (s.metric hx).det.ne_zero
  have c := (s.solid hx).cap_inv
  refine ⟨by karith, h.hol.matrix_invZ det, c.mono (by karith), ?_⟩
  rw [((h.hol.hasDifZ _).matrix_invZ det).difZ]
  exact ((c.matMul h.test).matMul c).neg.mono (by karith)

lemma Dg (hx : x ∈ s.Dom) (i) : Cap (10^32) (D s.g (E i) x) :=
  (s.lens_Dg hx ((cap_E i).mono (by karith)) i).point

lemma cheap : s.Cheap := by
  intro x hx v hv
  rw [rebuild_d (s.g_hol x)]
  refine Price.sum fun i _ => ?_
  have p : Price 0 (D s.g (E i) x) := fun j k => by kgrow [(s.Dg hx i j k).abs]
  rw [D, (s.g_hol x).difZ_dir_smul] at p
  have t := (s.radius hx).low.inv.smul p
  rw [inv_smul_smul₀ (s.radius hx).ne_zero, neg_zero, zero_add] at t
  exact ((hv i).smul t).mono (zero_add _).ge

lemma dm_cap (hx : x ∈ s.Dom) (i j k) :
    Cap (10^32) (srad x * EE.Spot.dm s.g x i j k) := by
  have e := ((s.g_hol x).hasDifZ (E i)).entryZ j k
  change Cap _ (_ * difZ (fun y => s.g y j k) x (E i))
  rw [e.difZ]
  have g := s.Dg hx i
  rw [D, (s.g_hol x).difZ_dir_smul] at g
  exact g j k

lemma christ (hx : x ∈ s.Dom) (i j k) :
    Cap (10^35) (srad x * EE.Spot.christ s.g x i j k) := by
  have h : Cap 1 (EE.half : K) := by
    rw [EE.half, map_inv₀, map_ofNat, ← one_div]
    exact .both (by karith) (by karith)
  rw [EE.Spot.christ, EE.christ, mul_left_comm, Finset.mul_sum]
  refine (h.mul (Cap.sum _ (b:=10*(10^32+10^32+10^32)) ?_)).mono ?_
  · intro a
    rw [mul_left_comm, mul_sub, mul_add (srad x)]
    exact ((s.solid hx).cap_inv i a).mul
      (((s.dm_cap hx j k a).add (s.dm_cap hx k j a)).sub (s.dm_cap hx a j k))
  · rw [Finset.card_univ, Fintype.card_fin]; karith

end Scene

end

/-!
# Radial ray equation

In label coordinates with ray X=P and V its radial derivative,
we derive the geodesic equation, with radius as parameter. It
controls speed, radial acceleration, and differentiated acceleration.
All estimates are on radius scale.

For the derivation use the metric and the eikonal gradient. In
particular, if g denotes metric along X, p the covector there, and
a the speed, then:

* p = a gV, V·p = 0;
* δp·V = (a/2) V·δg V. By Hessian symmetry also ∂ᵣp·δX = δp·V.
* Differentiate p = a gV radially and use the preceding adjoint
  relation to obtain the acceleration up to a speed-derivative
  term. This term in turn follows by differentiating the radius
  constraint.

We differentiate freely up to the edges since we get germ
identities by the fan condition.
-/

section

open ZoomCalc AxK Set
open scoped Matrix

variable [Zoom]

namespace Leg

variable (l : Leg)

def V (ξ : KV 4) := difZ l.P ξ (dr ξ)
def a (ξ : KV 4) := l.speed (l.P ξ)
def mom (ξ : KV 4) := l.dq (l.P ξ)
def coat (ξ : KV 4) := l.g (l.P ξ)
def normal (ξ : KV 4) := dr (l.P ξ)

/-- Scaled radial derivative of velocity. -/
def accel (ξ : KV 4) := D l.V (dr ξ) ξ

/-- Ambient force vector from metric derivatives.
The difference from the scaled acceleration is proportional to velocity. -/
def force (ξ : KV 4) : KV 4 :=
  (l.coat ξ)⁻¹ *ᵥ
    ((1/2 : K) • (fun i => l.V ξ ⬝ᵥ (D l.g (E i) (l.P ξ) *ᵥ l.V ξ)) -
     (D l.g (l.V ξ) (l.P ξ) *ᵥ l.V ξ))

/-- Rate difference from affine parametrization. -/
def fuel (ξ : KV 4) :=
  l.normal ξ ⬝ᵥ l.force ξ + across (l.normal ξ) (l.V ξ) ⬝ᵥ l.V ξ

variable [ArcTheory]

lemma dq_hol (x) : HolAt l.dq x :=
  holAt_pi_iff.mpr fun _ => ((l.rev.germ x).apply 0).holAt_difZ_const _

lemma mom_hol (ξ) : HolAt l.mom ξ := (l.dq_hol _).comp (l.fwd.germ ξ)

lemma G_hol (ξ) : HolAt l.coat ξ := (l.g_hol _).comp (l.fwd.germ ξ)

lemma hess (x v w) :
    difZ l.dq x v ⬝ᵥ w = difZ l.dq x w ⬝ᵥ v := by
  have t : HolAt l.q x := (l.rev.germ x).apply 0
  have e v w : difZ (fun y => difZ l.q y w) x v = difZ l.dq x v ⬝ᵥ w := by
    simp only [l.df]
    rw [(((l.dq_hol x).hasDifZ v).dotZ (HasDifZ.const w)).difZ, dotProduct_zero, add_zero]
  rw [← e, ← e, t.difZ_comm]

lemma symmetric (ξ v w) :
    difZ l.mom ξ v ⬝ᵥ difZ l.P ξ w = difZ l.mom ξ w ⬝ᵥ difZ l.P ξ v := by
  have e w : difZ l.mom ξ w = difZ l.dq (l.P ξ) (difZ l.P ξ w) :=
    (l.dq_hol _).difZ_comp (l.fwd.germ ξ) w
  rw [e, e, l.hess]

variable [AxK.Theory] {ξ : KV 4}

omit [ArcTheory] in
lemma det (hx : ξ ∈ l.Dom) : IsUnit (l.coat ξ).det :=
  isUnit_iff_ne_zero.mpr (l.metric (l.mapsP hx)).det.ne_zero

lemma normal_hol (hx : ξ ∈ l.Dom) : HolAt l.normal ξ :=
  (l.bank (l.mapsP hx)).dr_hol.comp (l.fwd.germ ξ)

lemma V_hol (hx : ξ ∈ l.Dom) : HolAt l.V ξ :=
  ((l.fwd.germ ξ).holAt_difZ _).comp (f:=fun y => (y, dr y)) (.pair .id (l.bank hx).dr_hol)

lemma a_hol (hx : ξ ∈ l.Dom) : HolAt l.a ξ :=
  (l.normal_hol hx).dotZ (((l.G_hol ξ).matrix_invZ (l.det hx).ne_zero).mulVecZ
    (l.mom_hol ξ))

lemma accel_hol (hx : ξ ∈ l.Dom) : HolAt l.accel ξ :=
  ((l.V_hol hx).holAt_difZ _).comp (f:=fun y => (y, srad y • dr y))
    (.pair .id ((l.bank hx).r_hol.smul (l.bank hx).dr_hol))

variable [SpoolTheory]

lemma tangent (hx : ξ ∈ l.Dom) (v) :
    dr (l.P ξ) ⬝ᵥ (l.J ξ *ᵥ v) = dr ξ ⬝ᵥ v := by
  have p := (l.bank (l.mapsP hx)).r_hol
  have e := (l.fan hx).eq (p.comp (l.fwd.germ ξ)) (l.bank hx).r_hol (fun _ => l.P_rad)
  have t := difZ_congr e v
  rwa [p.difZ_comp (l.fwd.germ ξ), difZ_srad (l.bank (l.mapsP hx)).rad,
    difZ_srad (l.bank hx).rad, ← l.dP] at t

lemma radial_pair (hx : ξ ∈ l.Dom) : l.normal ξ ⬝ᵥ l.V ξ = 1 := by
  rw [V, normal, ← l.dP, l.tangent hx, (l.bank hx).radial.dot]

lemma across_pair (hx : ξ ∈ l.Dom) :
    across (l.normal ξ) (l.V ξ) ⬝ᵥ l.V ξ + l.normal ξ ⬝ᵥ l.accel ξ = 0 := by
  have h := (l.bank (l.mapsP hx)).dr_hol
  have e : difZ l.normal ξ (srad ξ • dr ξ) = across (l.normal ξ) (l.V ξ) := by
    unfold normal
    rw [h.difZ_comp (l.fwd.germ ξ), (l.fwd.germ ξ).difZ_dir_smul,
      ← l.P_rad hx]
    exact D_dr (l.bank (l.mapsP hx)).rad _

  have p := l.normal_hol hx
  have q := l.V_hol hx
  have eq := (l.fan hx).eq (p.dotZ q) (.const 1) (fun _ => l.radial_pair)
  have z := difZ_congr eq (srad ξ • dr ξ)
  rw [((p.hasDifZ _).dotZ (q.hasDifZ _)).difZ, difZ_const, e] at z
  exact z

variable (hx : ξ ∈ l.Window)
include hx

omit [ArcTheory] [SpoolTheory] in
lemma a_ne : l.a ξ ≠ 0 :=
  (l.spark_here (l.mapsP hx.1) (l.label hx)).sharp.ne_zero

omit [ArcTheory] [SpoolTheory] in
lemma a_cap : Cap 2 (l.a ξ) :=
  (l.spark_here (l.mapsP hx.1) (l.label hx)).fast.2.trans (by karith)

lemma identity : l.mom ξ = l.a ξ • (l.coat ξ *ᵥ l.V ξ) := by
  have e : (l.coat ξ)⁻¹ *ᵥ l.mom ξ = l.a ξ • l.V ξ := by
    rw [V, ← l.dP]; exact l.stream hx
  rw [← Matrix.mulVec_smul, ← e, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (l.det hx.1), Matrix.one_mulVec]

lemma cone : l.mom ξ ⬝ᵥ l.V ξ = 0 := by
  rw [mom, V, ← l.dP, l.pairing hx.1]; rfl

lemma d_identity (w) :
    difZ l.mom ξ w =
      difZ l.a ξ w • (l.coat ξ *ᵥ l.V ξ) +
      l.a ξ • (difZ l.g (l.P ξ) (difZ l.P ξ w) *ᵥ l.V ξ + l.coat ξ *ᵥ difZ l.V ξ w) := by
  have v := l.V_hol hx.1
  have g := l.G_hol ξ
  have a := l.a_hol hx.1
  have e := (l.window_fan hx).eq (l.mom_hol ξ) (a.smul (g.mulVecZ v)) (fun _ => l.identity)
  have d : difZ l.coat ξ w = difZ l.g (l.P ξ) (difZ l.P ξ w) :=
    (l.g_hol _).difZ_comp (l.fwd.germ ξ) w
  have z := ((a.hasDifZ w).smul ((g.hasDifZ w).mulVecZ (v.hasDifZ w))).difZ
  rw [difZ_congr e, z, d]

lemma variation (w) :
    difZ l.mom ξ w ⬝ᵥ l.V ξ =
      l.a ξ * ((1/2) * (l.V ξ ⬝ᵥ (difZ l.g (l.P ξ) (difZ l.P ξ w) *ᵥ l.V ξ))) := by
  have p := l.mom_hol ξ
  have v := l.V_hol hx.1
  have e := (l.window_fan hx).eq (p.dotZ v) (.const 0) (fun _ => l.cone)
  have z := difZ_congr e w
  rw [((p.hasDifZ w).dotZ (v.hasDifZ w)).difZ, difZ_const,
    l.identity hx, smul_dotProduct, smul_eq_mul] at z

  have n := l.cone hx
  rw [l.identity hx, smul_dotProduct, smul_eq_mul] at n
  have s : (l.coat ξ).IsSymm := l.ok.symm _
  have t := congrArg (fun y => y ⬝ᵥ l.V ξ) (l.d_identity hx w)
  rw [add_dotProduct, smul_dotProduct, (mul_eq_zero.mp n).resolve_left (l.a_ne hx),
    smul_zero, zero_add, smul_dotProduct, dotProduct_comm (_ + _), dotProduct_add,
    transpose_pair (l.coat ξ), s.eq, smul_eq_mul] at t
  karith [t, z]

lemma ham (i) :
    difZ l.mom ξ (dr ξ) i =
      l.a ξ * ((1/2) * (l.V ξ ⬝ᵥ (difZ l.g (l.P ξ) (E i) *ᵥ l.V ξ))) := by
  let w := l.N (l.P ξ) *ᵥ E i
  have p : difZ l.P ξ w = E i := by
    have j := l.left (l.mapsP hx.1)
    rw [l.QP hx.1] at j
    unfold w
    rw [← l.dP, Matrix.mulVec_mulVec, j, Matrix.one_mulVec]
  have e : difZ l.mom ξ (dr ξ) ⬝ᵥ difZ l.P ξ w = difZ l.mom ξ w ⬝ᵥ l.V ξ :=
    l.symmetric ξ _ _
  rw [l.variation hx, p, E, dotProduct_single, mul_one] at e
  exact e

lemma scaled_mom :
    difZ l.mom ξ (srad ξ • dr ξ) =
      l.a ξ • ((1/2 : K) • (fun i => l.V ξ ⬝ᵥ (D l.g (E i) (l.P ξ) *ᵥ l.V ξ))) := by
  funext i
  rw [(l.mom_hol ξ).difZ_dir_smul, Pi.smul_apply, l.ham hx, Pi.smul_apply, Pi.smul_apply]
  rw [D, (l.g_hol _).difZ_dir_smul, l.P_rad hx.1, Matrix.smul_mulVec, dotProduct_smul]
  simp only [smul_eq_mul]
  karith

lemma torque :
    l.a ξ • l.force ξ = D l.a (dr ξ) ξ • l.V ξ + l.a ξ • l.accel ξ := by
  have p : difZ l.g (l.P ξ) (difZ l.P ξ (srad ξ • dr ξ)) = D l.g (l.V ξ) (l.P ξ) := by
    rw [(l.fwd.germ ξ).difZ_dir_smul, D, l.P_rad hx.1]; rfl
  have t := l.d_identity hx (srad ξ • dr ξ)
  rw [p, l.scaled_mom hx, smul_add] at t
  rw [force, ← Matrix.mulVec_smul, smul_sub, t, add_sub_assoc, add_sub_cancel_left,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (l.det hx.1),
    Matrix.one_mulVec, Matrix.one_mulVec]
  rfl

lemma speed_eq : D l.a (dr ξ) ξ = l.a ξ * l.fuel ξ := by
  have u := congrArg (dotProduct (l.normal ξ)) (l.torque hx)
  rw [dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
    l.radial_pair hx.1] at u
  simp only [smul_eq_mul] at u
  rw [fuel]
  karith [u, l.across_pair hx.1 * l.a ξ]

lemma accel_eq : l.accel ξ = l.force ξ - l.fuel ξ • l.V ξ := by
  apply smul_right_injective _ (l.a_ne hx)
  dsimp only
  rw [smul_sub, l.torque hx, l.speed_eq hx, smul_smul, add_sub_cancel_left]

/-! ## Acceleration estimates

The scaled acceleration is an expression built just from position
and velocity, with bounds on the scaled variation. Transport such
controls to the acceleration field since we have the equation
even on germs. -/

variable [ElemTheory]

lemma jet_bound (u) (hp : Cap 10 (difZ l.P ξ u))
    (hv : Cap 10 (D l.V u ξ)) :
    Lens ξ (srad ξ • u) (10^90) l.accel ∧ Cap (10^85) (l.fuel ξ) := by
  have v : Lens ξ (srad ξ • u) 10 l.V :=
    ⟨by karith, l.V_hol hx.1, l.radial hx, hv⟩
  have p := l.fwd.germ ξ
  have e : difZ l.P ξ (srad ξ • u) = srad (l.P ξ) • difZ l.P ξ u := by
    rw [p.difZ_dir_smul, l.P_rad hx.1]
  have hd := l.mapsP hx.1
  have g (i) : Lens ξ (srad ξ • u) (10^32) (fun y => D l.g (E i) (l.P y)) :=
    Lens.comp p (by rw [e]; exact l.lens_Dg hd hp i)
  have gg : Lens ξ (srad ξ • u) (10^34) (fun y => D l.g (l.V y) (l.P y)) := by
    exact ((Lens.four (fun i => (v.apply i).smul (g i))).mono (by karith)).congr
      (.of_forall fun _ => (Scene.expand_D (l.g_hol _) _).symm)
  have i : Lens ξ (srad ξ • u) (10^36) (fun y => (l.coat y)⁻¹) :=
    Lens.comp (f:=fun x => (l.g x)⁻¹) p (by rw [e]; exact l.lens_inv hd hp)
  have n : Lens ξ (srad ξ • u) 100 l.normal :=
    Lens.comp (f:=dr) p (by rw [e]; exact (l.bank hd).lens_dr hp)
  have j : Lens ξ (srad ξ • u) (10^36)
      (fun y k => l.V y ⬝ᵥ (D l.g (E k) (l.P y) *ᵥ l.V y)) :=
    Lens.pi fun k => (v.dot ((g k).mv v)).mono (by karith)
  have h : Cap 1 (1/2 : K) := .both (by karith) (by karith)
  have f : Lens ξ (srad ξ • u) (10^80) l.force :=
    (i.mv (((Lens.constant h).smul j).sub (gg.mv v))).mono (by karith)
  have r : Lens ξ (srad ξ • u) (10^85) l.fuel :=
    ((n.dot f).add ((n.across v).dot v)).mono (by karith)
  have a := f.sub (r.smul v)
  exact ⟨(a.mono (by karith)).congr
    ((l.window_fan hx).eq a.hol (l.accel_hol hx.1) (fun _ y => (l.accel_eq y).symm)),
    r.point⟩

lemma acceleration :
    Cap (10^90) (l.accel ξ) ∧ Cap (10^90) (D l.a (dr ξ) ξ) := by
  have v : Cap 10 (0 : KV 4) := Cap.zero.mono (by karith)
  obtain ⟨p, r⟩ := l.jet_bound hx 0 (by rwa [difZ_dir_zero])
    (by rwa [D, smul_zero, difZ_dir_zero])
  exact ⟨p.point, by rw [l.speed_eq hx]; exact ((l.a_cap hx).mul r).mono (by karith)⟩

omit hx [AxK.Theory] [SpoolTheory] [ElemTheory] in
lemma D_smul {f : KV 4 → KV 4} (h : HolAt f ξ) (c : K) (u) :
    D f (c • u) ξ = c • D f u ξ := by rw [D, smul_comm, h.difZ_dir_smul, D]

lemma acceleration_d (u) (hp : Cap 10 (difZ l.P ξ u)) {m}
    (hv : Cap m (D l.V u ξ)) (hm : 1 ≤ m) :
    Cap (10^90 * m) (D l.accel u ξ) := by
  have h : 0 < m := by karith [hm]
  have z : Cap m⁻¹ m⁻¹ := (abs_of_pos (inv_pos.mpr h)).le
  have t : Cap 10 (difZ l.P ξ (m⁻¹ • u)) := by
    rw [(l.fwd.germ ξ).difZ_dir_smul]
    exact (z.smul hp).mono (by karith [hm*(inv_pos.mpr h), mul_inv_cancel₀ h.ne'])

  have r : Cap 10 (D l.V (m⁻¹ • u) ξ) := by
    rw [D_smul (l.V_hol hx.1)]
    exact (z.smul hv).mono (by karith [mul_inv_cancel₀ h.ne'])
  have g : Cap (10^90) (D l.accel (m⁻¹ • u) ξ) :=
    (l.jet_bound hx _ t r).1.test
  have a : Cap m m := (abs_of_pos h).le
  have b := a.smul g
  rwa [D_smul (l.accel_hol hx.1), smul_inv_smul₀ h.ne', mul_comm m] at b

end Leg
end

/-!
# Angular metric block

We give absolute estimates for the transported angular frame.
Radius preservation makes the angular columns of the chart tangent
to the spheres in their spatial part. The comparison metric acts
nearly as its angular spectral value there since the time components
are also small.

This supplies the zeroth order angular bounds in `Jacobi` and also a
precise bilinear estimate used later.
-/

section

open ZoomCalc AxK Set
open scoped Matrix

variable [Zoom]

/-- Test vector in the transverse two-plane. -/
structure Sail (n v : KV 4) : Prop where
  time : v 0 = 0
  orth : n ⬝ᵥ v = 0
  small : Cap 1 v

lemma launch {ξ} {w : KV 3} (o : w ⬝ᵥ sdir ξ = 0) (h : AbsV 1 w) :
    Sail (dr ξ) (ktx 0 w) where
  time := rfl
  orth := by
    change ktx 0 (sdir ξ) ⬝ᵥ _ = 0
    rw [ktx_dotProduct, dotProduct_comm, o, zero_mul, zero_add]
  small := Fin.cases (Cap.zero.mono (by karith)) (fun i => h i)

lemma rot_dot [AxK.Theory] (z : K) (v w : KV 4) :
    rot z v ⬝ᵥ rot z w = v ⬝ᵥ w := by
  rw [← rotM_mulVec z w, transpose_pair, transpose_rotM, rotM_mulVec, rot_neg_rot]

namespace Leg
variable (l : Leg) {ξ v w : KV 4}

def turn (ξ : KV 4) := rot (l.b.yaw * ξ 0 / l.b.lam)

variable [ArcTheory]

lemma deflection (hx : ξ ∈ l.Window) (h : Sail (dr ξ) v) :
    Cap (fleck l.b.toTicks) (l.J ξ *ᵥ v - l.turn ξ v) := by
  have e : ktx 0 (ksp v) = v := by rw [← h.time, ktx_ksp]
  have d : ksp v ⬝ᵥ sdir ξ = 0 := by
    have t : ktx 0 (sdir ξ) ⬝ᵥ ktx 0 (ksp v) = 0 := by rw [e]; exact h.orth
    rw [ktx_dotProduct, zero_mul, zero_add, dotProduct_comm] at t
    exact t

  rw [l.dP, ← e]
  exact fun i =>
    ((l.fair l.t).angular l.i ξ hx.1 hx.2 _ d (fun i => h.small i.succ) i).trans l.tol

variable [AxK.Theory]

omit [ArcTheory] in
lemma turn_cap (ξ : KV 4) (h : Cap 1 v) : Cap 2 (l.turn ξ v) := by
  refine Cap.of_quad ?_ (by karith)
  rw [turn, rot_dot]
  exact (h.dot h).hi.trans (by karith)

lemma sail (hx : ξ ∈ l.Window) (h : Sail (dr ξ) v) :
    Cap 3 (l.J ξ *ᵥ v) :=
  ((l.deflection hx h).plus (l.turn_cap ξ h.small)).mono (by karith [l.breeze.fine])

lemma angular_bound (hx : ξ ∈ l.Window) (w : KV 3) (o : w ⬝ᵥ sdir ξ = 0)
    (h : AbsV 1 w) : Cap 10 (l.angular ξ w) := by
  change Cap 10 (difZ l.P ξ _)
  rw [← l.dP]
  exact (l.sail hx (launch o h)).mono (by karith)

variable [SpoolTheory]

lemma weight (hx : ξ ∈ l.Window) (h : Sail (dr ξ) v) :
    Cap (20 * fleck l.b.toTicks)
      (l.coat ξ *ᵥ (l.J ξ *ᵥ v) - belt (l.P ξ) • l.turn ξ v) := by
  have t : l.turn ξ v 0 = 0 := h.time
  have d := l.deflection hx h
  have m := l.solid (l.mapsP hx.1)
  have e := d 0
  rw [Pi.sub_apply, t, sub_zero] at e
  have a := m.cap_sub.mv (l.sail hx h)
  rw [Matrix.sub_mulVec, Bank.sch, Radial.mv, l.tangent hx.1, h.orth,
    mul_zero, zero_smul, add_zero] at a
  have c : Cap 2 (-l.b.lapse (l.P ξ) - belt (l.P ξ)) :=
    .both (by karith [m.red.2, m.ratio.2]) (by karith [m.pos, m.light])
  have b : Cap 1 (belt (l.P ξ)) := .both (by karith [m.pos]) m.ratio.2
  have p := b.smul d
  rw [smul_sub] at p
  have q := p.add ((c.mul e).smul Radial.dt_small)
  rw [sub_add_eq_add_sub] at q
  exact (a.chain q).mono (by karith [l.breeze.fleck_pos])

lemma frame (hx : ξ ∈ l.Window) (h : Sail (dr ξ) v) (k : Sail (dr ξ) w) :
    Cap (300 * fleck l.b.toTicks)
      ((l.J ξ *ᵥ v) ⬝ᵥ (l.coat ξ *ᵥ (l.J ξ *ᵥ w)) - belt (l.P ξ) * (v ⬝ᵥ w)) := by
  have m := l.bank (l.mapsP hx.1)
  have b : Cap 1 (belt (l.P ξ)) := .both (by karith [m.pos]) m.ratio.2
  have a := (l.sail hx h).dot (l.weight hx k)
  rw [dotProduct_sub] at a
  have p := a.chain (show Cap _ ((l.J ξ *ᵥ v) ⬝ᵥ (belt (l.P ξ) • l.turn ξ w) -
      (l.turn ξ v) ⬝ᵥ (belt (l.P ξ) • l.turn ξ w)) from by
    rw [← sub_dotProduct]
    exact (l.deflection hx h).dot (b.smul (l.turn_cap ξ k.small)))
  rw [dotProduct_smul, turn, rot_dot] at p
  exact p.mono (by karith [l.breeze.fleck_pos])

lemma frame_all (hx : ξ ∈ l.Window) (t : v 0 = 0) (o : dr ξ ⬝ᵥ v = 0) :
    (l.J ξ *ᵥ v) ⬝ᵥ (l.coat ξ *ᵥ (l.J ξ *ᵥ v)) ∈
      Icc (0.1 * (v ⬝ᵥ v)) (2 * (v ⬝ᵥ v)) := by
  have z : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rcases z.eq_or_lt with d|d
  · simp only [dotProduct_self_eq_zero.mp d.symm, Matrix.mulVec_zero, dotProduct_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  let r := K.sqrt (v ⬝ᵥ v)
  let u := r⁻¹ • v
  have ru : r • u = v := smul_inv_smul₀ (K.sqrt_pos.mpr d).ne' _
  have p : u ⬝ᵥ u = 1 := by
    dsimp only [u]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ←mul_assoc, ←sq,
      inv_pow, show r^2 = v ⬝ᵥ v from K.sq_sqrt z, inv_mul_cancel₀ d.ne']
  have h : Sail (dr ξ) u :=
    ⟨by dsimp only [u]; rw [Pi.smul_apply, t, smul_zero],
      by dsimp only [u]; rw [dotProduct_smul, o, smul_zero], .of_unit p⟩
  have e := l.frame hx h h
  rw [p, mul_one] at e

  have m := (l.bank (l.mapsP hx.1)).ratio
  clear_value u
  rw [← ru, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, p]
  have R := sq_nonneg r
  exact ⟨by karith [R * e.lo, R * m.1, R * l.breeze.fine, R],
    by karith [R * e.hi, R * m.2, R * l.breeze.fine, R]⟩

lemma area (hx : ξ ∈ l.Window) (w : KV 3) (o : w ⬝ᵥ sdir ξ = 0) :
    l.angular ξ w ⬝ᵥ (l.coat ξ *ᵥ l.angular ξ w) ∈
      Icc (0.1 * (w ⬝ᵥ w)) (2 * (w ⬝ᵥ w)) := by
  have h : dr ξ ⬝ᵥ ktx 0 w = 0 := by
    change ktx 0 (sdir ξ) ⬝ᵥ _ = _
    rw [ktx_dotProduct, dotProduct_comm, o, zero_mul, zero_add]
  have d := l.frame_all hx rfl h
  rw [ktx_dotProduct, zero_mul, zero_add, l.dP] at d
  exact d

end Leg
end

/-!
# Jacobi bound

The angular Jacobi field (radius factor included) has size at
most a constant times radius. Its radial derivative is bounded,
by interpolation using the second order equation.

In the proof we commute angular and radial variations on labels
and use the differentiated acceleration estimate. The interpolation
step uses compactness and mean value in the zoom calculus.

-/

open ZoomCalc AxK Set
open scoped Matrix

variable [Zoom]

namespace Interpolation

variable {a b : K}

lemma peak [GenericTheory] [IntegrationTheory] (h : a ≤ b) {f : K → KV 4}
    (l : LiftsOn f (Icc a b)) :
    ∃ x ∈ Icc a b, ∃ i, ∀ y ∈ Icc a b, Cap |f x i| (f y) := by
  have c := MeasureZ.Finite.compact_set (R:=ℝ) (μ:=boxZ a b)
  rw [boxZ_set_k, uIcc_of_le h] at c
  choose x hx hx' using fun i => c.exists_isMaxOn (nonempty_Icc.mpr h) ((l.apply i).abs)
  obtain ⟨i, t⟩ := Cap.attained (fun i => f (x i) i)
  exact ⟨_, hx i, i, fun _ hy j => (hx' j hy).trans (t j)⟩

lemma sub_bound [IntegrationTheory] {f g : K → K} {m}
    (l : LiftsOn f (Icc a b)) (d : ∀ x ∈ Icc a b, HasDifZ f x 1 (g x))
    (h : ∀ x ∈ Icc a b, Cap m ((b-a) * g x)) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, Cap m (f x - f y) := by
  have main {x y} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (w : y < x) :
      Cap m (f x - f y) := by
    have s := Icc_subset_Icc hy.1 hx.2
    obtain ⟨z, hz, e⟩ := mean_valueZ w (l.mono s) (fun _ t => d _ (s ⟨t.1.le, t.2.le⟩))

    change |_ - _| ≤ m
    rw [e, mul_comm, abs_mul, abs_of_pos (sub_pos.mpr w)]
    refine le_trans ?_ (h z (s ⟨hz.1.le, hz.2.le⟩)).abs
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((sub_le_sub hx.2 hy.1).trans (le_abs_self _)) (abs_nonneg _)
  intro x hx y hy
  rcases lt_trichotomy x y with w|w|w
  · exact (main hy hx w).rev
  · rw [w, sub_self]; exact Cap.zero.mono (h x hx).nonneg
  · exact main hx hy w

lemma short (l : 0 < a) (u : b ≤ 2) (w : 1 ≤ b-a) {r} (hr : r ∈ Icc a b) :
    ∃ s t, a ≤ s ∧ t ≤ b ∧ r ∈ Icc s t ∧ r = 10^93 * (t-s) := by
  let d := r / 10^93
  have p := l.trans_le hr.1
  have z : 0 < d := div_pos p (by karith)
  have e : d * 10^93 = r := div_mul_cancel₀ _ (by karith)
  rcases le_total (r+d) b with h|h
  · exact ⟨r, r+d, hr.1, h, ⟨le_rfl, by karith [z]⟩, by karith [e]⟩
  · exact ⟨r-d, r, by karith [e, h, u, w, hr.2], hr.2, ⟨by karith [z], le_rfl⟩, by karith [e]⟩

lemma bound [GenericTheory] [IntegrationTheory]
    (l : 0 < a) (u : b ≤ 2) (w : 1 ≤ b-a)
    {f g h : K → KV 4}
    (lf : LiftsOn f (Icc a b)) (lg : LiftsOn g (Icc a b))
    (df : ∀ x ∈ Icc a b, HasDifZ f x 1 (g x))
    (dg : ∀ x ∈ Icc a b, HasDifZ g x 1 (h x))
    (small : ∀ x ∈ Icc a b, Cap (10*x) (f x))
    (control : ∀ x ∈ Icc a b, ∀ m, 1 ≤ m → Cap m (g x) → Cap (10^90 * m) (x • h x)) :
    ∀ x ∈ Icc a b, Cap (10^97) (g x) := by
  obtain ⟨r, hr, i, top⟩ := peak (by karith [w]) lg
  obtain ⟨s, t, a', b', p, e⟩ := short l u w hr
  have st : s < t := by karith [e, l, hr.1]
  have pos := sub_pos.mpr st
  have sub := Icc_subset_Icc a' b'
  obtain ⟨y, hy, d⟩ := mean_valueZ st ((lf.mono sub).apply i)
    (fun _ hx => (df _ (sub ⟨hx.1.le, hx.2.le⟩)).apply i)
  have j := ((small t (sub (right_mem_Icc.mpr st.le))).sub
    (small s (sub (left_mem_Icc.mpr st.le)))) i
  rw [Pi.sub_apply, d] at j

  have value : Cap (10^96) (g y i) := by
    have k := j.abs
    rw [abs_mul, abs_of_pos pos] at k
    exact le_of_mul_le_mul_right (k.trans (by karith [e, p.1, pos])) pos
  let m := |g r i|+1
  have v := abs_nonneg (g r i)
  have pin (x) (hx : x ∈ Icc s t) : Cap (m/2) ((t-s) * h x i) := by
    have z : Cap (10^90*m) (x * h x i) :=
      control x (sub hx) m (by dsimp [m]; karith [v])
        ((top x (sub hx)).mono (by dsimp [m]; karith)) i
    have n : 0 ≤ x := by karith [l, a', hx.1]
    have q : 2*10^90*(t-s) ≤ x := by karith [e, p.2, hx.1, pos]
    have k := z.abs
    rw [abs_mul, abs_of_nonneg n] at k
    change |_ * _| ≤ _
    rw [abs_mul, abs_of_pos pos]
    karith [q * abs_nonneg (h x i), k]
  have k := (sub_bound ((lg.mono sub).apply i)
    (fun _ hx => (dg _ (sub hx)).apply i) pin r p y ⟨hy.1.le, hy.2.le⟩).plus value
  intro x hx
  apply (top x hx).mono
  have q := k.abs
  dsimp only [m] at q
  karith [q]

end Interpolation

/-! ## Commutator calculation -/

variable [ArcTheory]

lemma varying {F : KV 4 → KV 4} {x} (h : HolAt F x) {V : KV 4 → KV 4}
    {v u} (g : HasDifZ V x v u) :
    difZ (fun y => difZ F y (V y)) x v =
      difZ (fun y => difZ F y (V x)) x v + difZ F x u := by
  let J (p : KV 4 × KV 4) := difZ F p.1 p.2
  have k : HolAt J (x, V x) := h.holAt_difZ _
  have a : difZ (fun y => difZ F y (V y)) x v = difZ J (x, V x) (v, u) :=
    ((HasDifZ.id.pair g).comp k).difZ
  have b : HasDifZ (fun y => (y, V x)) x v (v, 0) :=
    HasDifZ.id.pair (HasDifZ.const _)
  have b' : difZ (fun y => difZ F y (V x)) x v = difZ J (x, V x) (v, 0) := by
    have t := (b.comp k).difZ
    exact t
  have c₀ : HasDifZ (fun y => (x, y)) (V x) u (0, u) :=
    (HasDifZ.const x).pair HasDifZ.id
  have c : difZ (difZ F x) (V x) u = difZ J (x, V x) (0, u) := by
    have t := (c₀.comp k).difZ
    exact t
  have e : difZ (difZ F x) (V x) u = difZ F x u := by
    have t : HasDifZ (fun y => y) (V x) u u := .id
    have q := (t.linear h.difZLinear).difZ
    exact q
  rw [a, b', ← e, c, ← k.difZ_dir_add]
  simp

def downstream (F : KV 4 → KV 4) (x : KV 4) := difZ F x (dr x)

variable [AxK.Theory]

lemma commute {F : KV 4 → KV 4} {x} (h : HolAt F x) (p : 0 < srad x)
    {v} (hull : Sail (dr x) v) :
    difZ (D F v) x (dr x) = D (downstream F) v x := by
  have s : HasDifZ (fun y => srad y • v) x (dr x) v := by
    have a := (d_srad x p (dr x)).smul (HasDifZ.const v)
    rwa [dr_dot_self p, one_smul, smul_zero, add_zero] at a
  have d : HasDifZ dr x (srad x • v) v := by
    have a := d_dr p (srad x • v)
    rwa [Pi.smul_apply, hull.time, dotProduct_smul, hull.orth, smul_zero,
      zero_smul, zero_smul, sub_zero, sub_zero, inv_smul_smul₀ p.ne'] at a
  unfold D downstream
  rw [varying h s, varying h d, h.difZ_comm]

namespace Leg

variable (l : Leg) {ξ v : KV 4}

lemma Jacobi_d (hx : ξ ∈ l.Dom) (h : Sail (dr ξ) v) :
    srad ξ • difZ (D l.V v) ξ (dr ξ) = D l.accel v ξ := by
  have z := l.V_hol hx
  have r := l.bank hx
  rw [commute z r.rad h]
  have u : HolAt (downstream l.V) ξ :=
    (z.holAt_difZ _).comp (f:=fun y => (y, dr y)) (.pair .id r.dr_hol)
  have e : l.accel =ᶠ[nhdsZ ξ] (fun y => srad y • downstream l.V y) :=
    z.eventually.mono fun _ p => p.difZ_dir_smul _ _
  rw [D, D, difZ_congr e, r.r_hol.difZ_smul u, difZ_srad r.rad, dotProduct_smul, h.orth,
    smul_zero, zero_smul, zero_add]

lemma hol_D {F : KV 4 → KV 4} (hx : ξ ∈ l.Dom) (p : HolAt F ξ) (v) :
    HolAt (D F v) ξ :=
  (p.holAt_difZ _).comp (f:=fun y => (y, srad y • v))
    (.pair .id ((l.bank hx).r_hol.smul (.const _)))

lemma rate (hx : ξ ∈ l.Dom) (h : Sail (dr ξ) v) :
    D l.V v ξ = difZ l.P ξ v + difZ (fun y => difZ l.P y v) ξ (srad ξ • dr ξ) := by
  have r := l.bank hx
  have p := l.fwd.germ ξ
  have e : D l.P v = fun y => srad y • difZ l.P y v :=
    funext fun y => (l.fwd.germ y).difZ_dir_smul _ _
  have g := p.holAt_difZ_const v
  change D (downstream l.P) v ξ = _
  rw [← commute p r.rad h, e, r.r_hol.difZ_smul g, difZ_srad r.rad, r.radial.dot,
    one_smul, g.difZ_dir_smul]

variable [SpoolTheory]

structure Path (ξ : KV 4) where
  line : K → KV 4
  base : line (srad ξ) = ξ
  lift : LiftsOn line (Icc l.low l.high)
  maps : ∀ r ∈ Icc l.low l.high, line r ∈ l.Window
  rad : ∀ r ∈ Icc l.low l.high, srad (line r) = r
  same : ∀ r ∈ Icc l.low l.high, dr (line r) = dr ξ
  step : ∀ r ∈ Icc l.low l.high, HasDifZ line r 1 (dr (line r))

omit [ArcTheory] [AxK.Theory] in
lemma path (hx : ξ ∈ l.Window) : Nonempty (l.Path ξ) := by
  let line (r : K) := ξ + (r-srad ξ) • dr ξ
  have eq (r) : line r = setZ (K.pi/2-r) ξ := by
    rw [setZ, z, show K.pi/2-srad ξ-(K.pi/2-r) = r-srad ξ by karith]
  have a := (l.bank hx.1).rad
  have b (r) (hr : r ∈ Icc l.low l.high) : K.pi/2-r < K.pi/2 :=
    sub_lt_self _ (l.edges.1.trans_le hr.1)
  have rad (r) (h : r ∈ Icc l.low l.high) : srad (line r) = r := by
    have t := z_setZ a (b r h)
    rw [← eq, z] at t
    karith [t]
  have same (r) (h : r ∈ Icc l.low l.high) : dr (line r) = dr ξ := by
    rw [eq, dr_setZ a (b r h)]
  refine ⟨{
    line := line
    base := by simp [line]
    lift := (LiftsOn.const ξ).add ((LiftsOn.id.sub (.const _)).smul (.const _))
    maps := fun r h => ?_
    rad := rad
    same := same
    step := fun r h => ?_ }⟩
  · have t : line r 0 = ξ 0 := by
      unfold line
      rw [Pi.add_apply, Pi.smul_apply, show dr ξ 0 = 0 from rfl, smul_zero, add_zero]
    exact ⟨⟨by rw [rad r h]; exact h.1, by rw [rad r h]; exact h.2⟩,
      by rw [t]; exact hx.2⟩
  · rw [same r h]

    have d : HasDifZ (fun x => x) r 1 1 := .id
    have t := (HasDifZ.const ξ).add ((d.sub (.const (srad ξ))).smul (.const (dr ξ)))
    rwa [sub_zero, one_smul, smul_zero, add_zero, zero_add] at t

variable [ElemTheory] [GenericTheory] [IntegrationTheory]

lemma interpolated (hx : ξ ∈ l.Window) (h : Sail (dr ξ) v) :
    Cap (10^97) (D l.V v ξ) := by
  obtain ⟨p⟩ := l.path hx
  let S := Icc l.low l.high
  let f := fun r => D l.P v (p.line r)
  let g := fun r => D l.V v (p.line r)
  let g' := fun r => difZ (D l.V v) (p.line r) (dr (p.line r))
  have t r (hr : r ∈ S) : Sail (dr (p.line r)) v := by rwa [p.same r hr]
  have i r (hr : r ∈ S) : Cap 10 (difZ l.P (p.line r) v) := by
    rw [← l.dP]
    exact (l.sail (p.maps r hr) (t r hr)).mono (by karith)
  have e r (hr : r ∈ S) : f r = r • difZ l.P (p.line r) v := by
    unfold f D
    rw [p.rad r hr, (l.fwd.germ _).difZ_dir_smul]
  have pv : Price 0 v := fun j => Price.one.of_abs_le (by rw [abs_one]; exact h.small j)
  have d := l.fwd.turn v pv
  have jl := d.lift.comp p.lift (fun _ _ => trivial)
  have lf : LiftsOn f S := (LiftsOn.id.smul jl).congr fun r hr => (e r hr).symm
  have k := (d.diff Mesh.cozy_disc_univ (price_dr ξ)).lift.comp p.lift (fun _ _ => trivial)

  have lg : LiftsOn g S := by
    refine (jl.add (LiftsOn.id.smul k)).congr (fun r hr => ?_)
    dsimp only [g]
    rw [l.rate (p.maps r hr).1 (t r hr), p.rad r hr, p.same r hr,
      ((l.fwd.germ _).holAt_difZ_const v).difZ_dir_smul]
  have hi : l.high ≤ 2 := by
    unfold Scene.high
    karith [piU, l.ok.mem.1 * l.ticks.halo_pos, l.ticks.halo_le]
  suffices b : Cap (10^97) (g (srad ξ)) by
    simpa only [g, p.base] using b
  refine Interpolation.bound (h:=g') l.edges.1 hi l.edges.2 lf lg ?_ ?_ ?_ ?_ _ hx.1
  · intro r hr
    have a := (p.maps r hr).1
    have b := (p.step r hr).comp (l.hol_D a (l.fwd.germ _) v)
    rw [commute (l.fwd.germ _) (l.bank a).rad (t r hr)] at b
    exact b
  · intro r hr
    have a := (p.maps r hr).1
    exact (p.step r hr).comp (l.hol_D a (l.V_hol a) v)
  · intro r hr
    rw [e r hr, mul_comm]
    have s : Cap r r := (abs_of_pos (l.edges.1.trans_le hr.1)).le
    exact s.smul (i r hr)
  · intro r hr m hm hv
    have a := p.maps r hr
    have b := l.Jacobi_d a.1 (t r hr)
    rw [p.rad r hr] at b
    dsimp only [g']
    rw [b]
    exact l.acceleration_d a v (i r hr) hv hm

lemma lifted_rate (hx : ξ ∈ l.Window) (h : Sail (dr ξ) v) :
    Cap (10^98) (difZ (fun y => difZ l.P y v) ξ (srad ξ • dr ξ)) := by
  have b := (l.interpolated hx h).sub (l.sail hx h)
  rw [l.rate hx.1 h, l.dP, add_sub_cancel_left] at b
  exact b.mono (by karith)

lemma jacobi (hx : ξ ∈ l.Window) {c : ℕ} (hc : (10^100 : K) ≤ c) :
    Jacobi l.g l.pen l.i c ξ where
  flow := l.flow hx
  radial := l.radial hx
  angular_bound := l.angular_bound hx
  orthogonal v _ := l.orthogonal hx.1 v
  area := l.area hx
  angular' _ o h := (l.lifted_rate hx (launch o h)).mono (by karith [hc])
  radial' := (l.acceleration hx).1.mono (by karith [hc])
  speed' := ((l.acceleration hx).2.mono (by karith [hc])).abs

end Leg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Porch
