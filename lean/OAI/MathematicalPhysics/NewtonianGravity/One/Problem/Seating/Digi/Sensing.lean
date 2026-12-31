module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Digital
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Backstage
public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.StraightSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Ready
import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
import OAI.MathematicalPhysics.NewtonianGravity.One.Base
import OAI.MathematicalPhysics.NewtonianGravity.One.Train
import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
import OAI.MathematicalPhysics.NewtonianGravity.Three.CoreBasic
import OAI.MathematicalPhysics.NewtonianGravity.Three.Buffers
import OAI.MathematicalPhysics.NewtonianGravity.One.Gauge.ChartAPI
import OAI.MathematicalPhysics.NewtonianGravity.One.Guard
import OAI.MathematicalPhysics.NewtonianGravity.One.Late
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.Y.NC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Special
import OAI.MathematicalPhysics.NewtonianGravity.CoreNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Seating.Digi

open Three Filter
open scoped FastNormed FastBox FastBoxCLM FastCoord

variable {P : Problem}

section

variable {α : Type}

/-- A query plus the data needed for testing the sensors.
Even at an off-grid seat, not necessarily one presented to
a processor. Group element `g` designates a center. -/
public structure Snap (P : Problem) where
  q : P.Query
  p : Panel P.D
  g : Gr P.D.d
  e : ℝ
  a : Biv P.D.d
  c : Seat P.D.p P.D.d

namespace Snap

variable (x : Snap P)

@[expose] public section

def enc := x.q.enc x.p

def idx := x.q.setup.idx

def b : P.D.Base := x.enc.base x.a x.c

def θ : P.D.Inputs :=
  P.D.physical x.q.n x.q.setup.w x.e

/-- Normalized reading, in the processor's frame. -/
def cf : P.D.CF := x.θ.cf x.idx x.b

end

/-- Lose the rotation and similarity. -/
def rep : Snap P :=
  { x with
    g := Gr.atZeta _ x.g.zeta
    e := x.c.gr.resetEnergy x.e
    a := x.c.gr.resetAng x.a
    c := x.c.rep }

/-- In standard orientation and scale. This is the form of the
representative that greatly simplifies decoding. -/
structure Plain : Prop where
  group : x.g = Gr.atZeta _ x.g.zeta
  seat : x.c.gr = Gr.atZeta _ x.c.gr.zeta

lemma rep_plain : x.rep.Plain := ⟨rfl, rfl⟩

end Snap

public abbrev Travel (l : Filter α) (x : α → Snap P) : Prop :=
  Visit l (fun i => (x i).q) (fun i => (x i).p) (fun i => (x i).g)
    (fun i => (x i).e) (fun i => (x i).a) (fun i => (x i).c)

lemma represent {l : Filter α} {x : α → Snap P} (h : Travel l x) :
    Travel l (fun i => (x i).rep) :=
  h.rep

/-- Environment choice. -/
public abbrev Environs (P : Problem) :=
  P.Outer → Option P.D.Ext → P.D.Env

/-- Pointwise processor-width condition. -/
@[expose] public def Near (K : Environs P) (x : Snap P) : Prop :=
  let q := x.q
  q.setup.Near q.inst.j (K q.o q.site) q.n (q.k.processorWidth q.n)
    q.setup.w x.e x.b

/-- Background and choice of environments before choosing the geometry constants. -/
public structure Venue (P : Problem) where
  installed : P.Installed
  layouts : P.Layouts
  legible : P.Legible
  screen : P.ScreenOK
  backstage : P.Backstage
  input : P.GoodInput
  loaded : P.Loaded
  ready : P.ReadyDigital
  K : Environs P
  bounded o i : Dim.Bounded (P.setup i).idx (K o i)
  near ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃x : α → Snap P⦄ :
    Travel l x → ∀ᶠ i in l, Near K (x i)

private theorem width {D : Dim} {T : Setup D} {j : ℝ} {K : D.Env} {n : ℕ}
    {w e b} {k : Knobs} {a a' : ℝ}
    (h : T.Near j K n (scaleL n ^ (a * k.A)) w e b)
    (ha : a ≤ a') :
    T.Near j K n (scaleL n ^ (a' * k.A)) w e b :=
  have cmp := Real.rpow_le_rpow_of_exponent_le
    (one_le_pow₀ (n := n) one_le_two)
    (mul_le_mul_of_nonneg_right ha (k.lo_pos _).le)
  ⟨h.mem, h.mass.trans cmp, h.spin.trans cmp⟩

public theorem nonempty_venue (installed : P.Installed) (layouts : P.Layouts)
    (legible : P.Legible) (screen : P.ScreenOK) (backstage : P.Backstage)
    (input : P.GoodInput) (loaded : P.Loaded) (ready : P.ReadyDigital) :
    Nonempty (Venue P) := by
  obtain ⟨K, bounded, h⟩ := loaded.env
  exact ⟨⟨installed, layouts, legible, screen, backstage, input, loaded, ready, K, bounded,
    fun _ _ _ ht => (h ht).mono fun _ hi => width hi.self_of_nhds.near (by norm_num)⟩⟩

public lemma Near.decode {K : Environs P} {x : Snap P} (h : Near K x) :
    let q := x.q
    q.setup.Near q.inst.j (K q.o q.site) q.n (q.k.decodeWidth q.n)
      q.setup.w x.e x.b :=
  width h (by norm_num)

@[expose] public def Geom (C : P.Outer → ℝ) (x : Snap P) : Prop :=
  x.cf.Geometry (C x.q.o) (x.q.L ^ (-x.q.k.η)) x.q.order

/-- All the background data for installing an engine.
The hint delivers sensing geometry throughout seat range.
Constants, like environments, may depend on the outer design; not
on joint levels, panels or scale indices. -/
public structure Shop (P : Problem) extends Venue P where
  C : P.Outer → ℝ
  high o : 1 ≤ C o
  geom ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃x : α → Snap P⦄ :
    Travel l x → ∀ᶠ i in l, Geom C (x i)

lemma Geom.decode {C : P.Outer → ℝ} {x : Snap P} (h : Geom C x) (hC : 1 ≤ C x.q.o) :
    x.cf.Geometry (C x.q.o) (x.q.L ^ (-1.1 * x.q.k.η)) x.q.order :=
  h.mono (zero_lt_one.trans_le hC) le_rfl
    (Real.rpow_le_rpow_of_exponent_le x.q.one_le_L
      ((mul_le_mul_of_nonneg_right (by norm_num : (-1.1:ℝ) ≤ -1)
        (x.q.k.lo_pos _).le).trans_eq (neg_one_mul _)))

variable {l : Filter α} {x : α → Snap P}

namespace Venue

variable (V : Venue P)
include V

lemma good (h : Travel l x) :
    ∀ᶠ i in l, (x i).θ.Good (x i).idx (x i).b :=
  (V.near h).mono fun _ hi => (V.bounded _ _).good _ hi.mem

public lemma regular (h : Travel l x) :
    ∀ᶠ i in l, (x i).enc.RegularAt (x i).e (x i).a (x i).c :=
  V.ready.regular h

/-- Angular momentum at any seat. -/
public lemma angular (h : Travel l x) :
    ∀ᶠ i in l, P.D.J (x i).q.L⁻¹ (x i).b = (x i).q.L • (x i).a :=
  (V.regular h).mono fun i hi => hi.J (x i).q.L_pos.ne'

omit V in
private lemma same {y : Snap P} (good : y.θ.Good y.idx y.b) (hy : 0 < y.c.gr.sigma) :
    y.rep.cf = y.cf := by
  obtain ⟨f, hf, -, -, he, hb⟩ := Gr.symmetry P.D hy
  have ht : f.inputs y.θ = y.rep.θ :=
    (f.inputs_phys hf _ _ _).trans (congrArg (P.D.physical _ _) (he _))
  have hb' : f.base y.b = y.rep.b := by
    rw [hb]
    exact (y.enc.reset_base (Gr.Ready.refl P.D.hd hy) _).symm.trans
      (congrArg _ (Gr.resetSeat_rep P.D.hd _ hy))
  have := good.cf_symmetry f hf
  rw [ht, hb'] at this
  exact this

/-- Invariance allows checking hypotheses on the representative. -/
lemma same_cf (h : Travel l x) :
    ∀ᶠ i in l, (x i).rep.cf = (x i).cf :=
  ((V.good h).and h.sigma_pos).mono fun _ hi => same hi.1 hi.2

end Venue

namespace Snap.Plain

variable {y : Snap P} (h : y.Plain)
include h

lemma Q : y.c.gr.Q = 1 :=
  (congrArg Gr.Q h.seat).trans cayleyRot_zero

lemma sigma : y.c.gr.sigma = 1 :=
  congrArg Gr.sigma h.seat

lemma act : y.g.act y.q.y = Y.scale y.g.zeta 1 y.q.y := by
  have hg : y.g.Q = 1 := (congrArg Gr.Q h.group).trans cayleyRot_zero
  have hs : y.g.sigma = 1 := congrArg Gr.sigma h.group
  rw [Gr.act, Gr.lengthFactor, hs, one_pow, div_one, ContinuousLinearMap.comp_apply,
    hg, Y.act_one]

lemma spinor : y.b.2 = y.enc.w₀ + y.c.beta := by
  change y.enc.w y.c = _
  have hr : y.c.gr.rot = 0 := congrArg Gr.rot h.seat
  rw [Enc.w, h.sigma, hr, Real.sqrt_one, inv_one, one_smul, Spinor.cayley_zero,
    Spinor.one_mul P.D.hd]

end Snap.Plain

end

/-!
## Sensing geometry throughout seat range

At a typical query, for each panel, applying throughout the seats, we
get both the geometry needed to **use** the processor and that needed
to **decode** it. This uses a discrete hint for the layout,
independent of the actual seat.

We propagate geometric quality from a layout to the entire corresponding
seat region by

1. resetting (rotate and apply similarity) to use a representative;
2. applying the layout's guarantees in the **reference sensor frame**;
3. using geometric buffers, to allow the variation in both site configuration
   and frame.

Thus addressing in particular the spatial transverse clearance even if
the layout becomes very close to collinear. The hint even works across yaws;
the polarity (through-origin inversion) is accounted for by the hint.
-/

section
open Set
open scoped RealInnerProductSpace

namespace Snap

variable (x : Snap P)

/-- Template processor base, for standard-orientation seats. -/
def b₀ : P.D.Base :=
  (x.q.sign • x.g.act x.q.y, x.enc.w₀)

private lemma points_east {d : ℕ} {p : Biv d} (hp : ‖p‖ = 1)
    (hp' : ‖p - Match.poleSeed d‖ ≤ 0.01)
    {w : Spinor d} (hw : w ≠ 0) {r θ : ℝ}
    (h : w = r • Spinor.yaw θ (Spinor.meridian p))
    (hd : d = 3) :
    1 / 2 ≤ ⟪axis d 1, w.frame (axis d 2)⟫ := by
  subst d
  rw [Match.poleSeed, ite_eq_right (by decide), Geographic.east, cross_axis_20] at hp'
  have low {i} (hi : i < 3) :
      ⟪axis 3 i, axis 3 1⟫ - 0.01 ≤ ⟪axis 3 i, p⟫ := by
    have t := abs_real_inner_le_norm (axis 3 i) (p - axis 3 1)
    rw [norm_axis hi, one_mul, inner_sub_right] at t
    exact sub_le_comm.mp (abs_sub_le_iff.mp (t.trans hp')).2
  have front : 0 < 1 + ⟪north 3, p⟫ := by
    rw [north_three, add_comm, ← neg_lt_iff_pos_add]
    exact lt_of_lt_of_le (by norm_num) (low (by decide))
  have d3 := Or.inr (a := 3 = 2) (rfl : 3 = 3)
  have hr : r ≠ 0 := left_ne_zero_of_smul (h ▸ hw)
  have pole : w.pole = p := by
    rw [h, Spinor.pole_smul d3 hr, Spinor.pole_yaw d3, Spinor.pole_meridian d3 hp front]
  rw [Spinor.pole, (Spinor.isRot_frame d3 hw).wedgeMap_three, north_three] at pole
  rw [pole]
  exact le_trans (by norm_num) (low (by decide))

lemma weights : x.θ.w.site x.idx = Y.joined P.sep x.q.site :=
  (congrArg x.idx.site (P.setup_m x.q.site)).trans (P.t.site_dock P.m _)

/-- Template geometry is just that covered by `Sensor`, if
both changes of units lie within caps. -/
lemma layout {C D} (hs : x.q.Sensor C D) (hD : 1 ≤ D)
    (plain : x.Plain) (perf : x.q.Performs x.p) (hw : x.enc.w₀ ≠ 0)
    (ha : (x.θ.len x.idx x.b₀.1)⁻¹ * x.g.zeta ∈ Icc D⁻¹ D)
    (hb : (x.θ.c x.idx x.b₀.1)⁻¹ ∈ Icc D⁻¹ D) :
    (x.θ.cf x.idx x.b₀).Geometry C x.q.relief x.q.order := by
  have s : (if x.q.flip then (-1:ℝ) else 1) = x.q.sign := by
    rw [Query.sign]
    cases x.q.flip <;> rfl
  have hit := perf.hit .past
  refine hs.2 hD _ x.q.flip _ _ _ (Spinor.isRot_frame P.D.hd hw)
    (points_east hit.unit hit.pole hw rfl) ha hb ?_ ?_
  · intro i
    simp only [Dim.CF.X, Dim.Inputs.cf, s, b₀, plain.act, map_smul, Y.relPos_scale,
      Pi.smul_apply, smul_smul]
    exact congrArg (· • _) (mul_left_comm ..)
  · intro i
    simp only [Dim.CF.T, Dim.Inputs.cf, s, b₀, plain.act, x.weights, map_smul, Y.relVel_scale,
      one_smul, Pi.smul_apply, smul_smul]
    exact congrArg (· • _) (mul_comm ..)

end Snap

namespace Buffer

lemma cap {X : Type} [TopologicalSpace X] {S : Set X} (hc : IsCompact S)
    (f : X → ℝ) (h : ∀ x ∈ S, 0 < f x ∧ ContinuousAt f x) :
    ∀ᶠ d in atTop, ∀ x ∈ S, f x ∈ Icc d⁻¹ d := by
  have hf : ContinuousOn f S := fun _ hx => (h _ hx).2.continuousWithinAt
  obtain ⟨a, ha⟩ := hc.bddAbove_image hf
  obtain ⟨b, hb⟩ := hc.bddAbove_image (hf.inv₀ fun _ hx => (h _ hx).1.ne')
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop a, eventually_ge_atTop b]
    with d hd hi lo x hx
  exact ⟨(inv_le_comm₀ hd (h _ hx).1).mpr ((hb (mem_image_of_mem _ hx)).trans lo),
    (ha (mem_image_of_mem _ hx)).trans hi⟩

lemma caps {D : Dim} {i : D.Idx} {K} (hK : D.Bounded i K) :
    ∀ᶠ d in atTop, ∀ x ∈ K, ∀ g ∈ Gr.box D.d,
      (x.1.len i x.2.1)⁻¹ * g.zeta ∈ Icc d⁻¹ d ∧ (x.1.c i x.2.1)⁻¹ ∈ Icc d⁻¹ d := by
  refine ((cap (hK.compact.prod (Gr.isCompact_box D.d))
    (fun x => (x.1.1.len i x.1.2.1)⁻¹ * x.2.zeta) ?_).and
      (cap hK.compact (fun x => (x.1.c i x.2.1)⁻¹) ?_)).mono ?_
  · intro x hx
    have h := hK.good _ hx.1
    have hlen := h.ncAt_len.1.continuousAt.comp_of_eq
      (continuousAt_fst.fst.prodMk continuousAt_fst.snd.fst) rfl
    exact ⟨mul_pos (inv_pos.mpr h.len_pos) (Gr.positive_of_mem_box hx.2).zeta,
      (hlen.inv₀ h.len_pos.ne').mul continuousAt_snd.snd.snd⟩
  · intro x hx
    have h := hK.good _ hx
    have hc := h.ncAt_c.1.continuousAt.comp_of_eq
      (continuousAt_fst.prodMk continuousAt_snd.fst) rfl
    exact ⟨inv_pos.mpr h.c_pos, hc.inv₀ h.c_pos.ne'⟩
  · exact fun _ hd x hx g hg => ⟨hd.1 (x, g) ⟨hx, hg⟩, hd.2 x hx⟩

open scoped Topology

/-- Buffer property at cap `d`, geometry constant `c` and margin prefactor δ. -/
def Safe (i : P.D.Idx) (K : P.D.Env) (d c δ : ℝ) : Prop :=
  ∀ x : Snap P, x.idx = i → (x.θ, x.b) ∈ K →
    dist x.b x.b₀ ≤ δ * x.q.relief → x.q.Sensor c d →
    x.Plain → x.g ∈ Gr.box _ → x.q.Performs x.p →
    x.cf.Geometry (2*c) (x.q.relief / 2) x.q.order

/-- At one site on one design: choose caps for template geometry
holding on a thickening of our environment compactum. Once given
the sensor constant `c`, we can require `δ` small enough that
we can absorb base movement within that margin — first moving
from seat base to template within the thickening, then moving
the geometry from template to seat. -/
lemma safe {i : P.D.Idx} {K} (hK : P.D.Bounded i K) :
    ∀ᶠ d in atTop, ∀ c, ∀ᶠ δ in 𝓝 0, Safe (P := P) i K d c δ := by
  obtain ⟨a, ha, K'⟩ := hK.cthickening
  filter_upwards [caps K', eventually_ge_atTop 1] with d hd h1 c
  by_cases hc : 1 ≤ c
  swap
  · exact Eventually.of_forall fun _ _ _ _ _ hs => (hc hs.1).elim
  obtain ⟨b, hb, buf⟩ := K'.geometry_buffer hc
  filter_upwards [ge_mem_nhds ha, ge_mem_nhds hb] with δ hδ hδ' x hi hx he hs plain box perf
  subst i
  have close : dist (x.θ, x.b) (x.θ, x.b₀) ≤ δ * x.q.relief := by
    rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  have r := x.q.relief_pos.le
  have r' := x.q.relief_le
  have hx' := Metric.mem_cthickening_of_dist_le (x.θ, x.b₀) (x.θ, x.b) a K hx
    ((dist_comm ..).trans_le (close.trans ((mul_le_mul hδ r' r ha.le).trans_eq (mul_one _))))
  obtain ⟨h_len, h_vel⟩ := hd _ hx' _ box
  exact buf _ hx' _ ⟨r, r'⟩ x.q.order
    (x.layout hs h1 plain perf (K'.good _ hx').spin h_len h_vel) (x.θ, x.b)
    (close.trans (mul_le_mul_of_nonneg_right hδ' r))

/-- For a fixed outer design, choose a cap big enough to cover
all sites, in advance of sensor constants. -/
lemma design (V : Venue P) (o : P.Outer) :
    ∃ d, ∀ c, ∃ δ > 0, ∀ i, Safe (P := P) (P.setup i).idx (V.K o i) d c δ := by
  obtain ⟨d, hd⟩ := (eventually_all.mpr fun i => safe (P := P) (V.bounded o i)).exists
  exact ⟨d, fun c =>
    ((frequently_gt_nhds (0 : ℝ)).and_eventually (eventually_all.mpr fun i => hd i c)).exists⟩

end Buffer

namespace Venue

variable {α : Type} {l : Filter α} {x : α → Snap P}

-- Avoid speculative unfolding.
attribute [local irreducible] Enc.y Gr.act in
/-- At representatives, the base differs from template by a
tiny exterior-data error and the spinor error β. Thus it fits
any positive `relief`-proportional buffer fixed per design. -/
lemma close (V : Venue P) (h : Travel l x)
    (plain : ∀ i, (x i).Plain) {δ : P.Outer → ℝ} (hδ : ∀ o, 0 < δ o) :
    ∀ᶠ i in l, dist (x i).b (x i).b₀ ≤ δ (x i).q.o * (x i).q.relief := by
  have tiny : Tiny l (fun i => (x i).q.a) (fun i => (x i).b - (x i).b₀) := by
    have hy := (V.input.rooted V.layouts).tiny_y h
    exact ((moderate_sign.smul_tiny hy).prod h.tiny_beta).congr
      (.of_forall fun i => Prod.ext (smul_sub ..) (sub_eq_of_eq_add' (plain i).spinor).symm)
  simp only [dist_eq_norm]
  growth [tiny, (P.relief_unit.scale P.sep_u_a.subscale).comp_tendsto h.query,
    fun i => (x i).q.relief_pos, fun i => hδ (x i).q.o, h.above (fun o => (δ o)⁻¹)]

lemma gap (P : Problem) : ∀ᶠ q in P.queries, q.L ^ (-q.k.η) ≤ q.relief / 2 := by
  simp only [Real.rpow_neg (Query.L_pos _).le, Query.relief]
  change ∀ᶠ q in P.queries, q.u⁻¹ ≤ _
  growth [P.above_u.tendsto]

lemma performs (V : Venue P) (h : Travel l x) :
    ∀ᶠ i in l, (x i).q.Performs (x i).p :=
  ((h.query.eventually V.backstage.perform).and h.panel).mono fun _ t => t.1 _ t.2

public theorem shop (V : Venue P) : Nonempty (Shop P) := by
  choose d hd using Buffer.design V
  obtain ⟨c, sensor⟩ := V.layouts.sensor d
  choose δ hδ buf using fun o => hd o (c o)
  refine ⟨⟨V, fun o => max 1 (2 * c o), fun _ => le_max_left .., ?_⟩⟩
  intro α l x h
  have rep := represent h
  filter_upwards [h.query.eventually sensor, V.near rep, rep.box, V.performs rep,
      V.close rep (fun i => (x i).rep_plain) hδ, h.query.eventually (gap P), V.same_cf h]
    with i hs hi hb hp hi' hg heq
  have geom := buf _ _ _ rfl hi.mem hi' hs (x i).rep_plain hb hp
  rw [Geom, ← heq]
  exact geom.mono (mul_pos zero_lt_two (zero_lt_one.trans_le hs.1)) (le_max_right ..) hg

end Venue
end

/-!
## What can be learned from normalized readings?

This is a key step in §ZC (measurement and local prediction).
From the normalized sensor data, we can read the processor base
and levels up to rotation (spinor action) and Newtonian similarity; in particular
we recover masses and the invariant used for scheduling.

Then, once we have reference layout information, we can read the
position factor (dither) and even calibrate that frame relative to
the seat coordinates. Finally, once we have the reference processor
spinor, we read the seat and levels — at the representative mod
rotation and similarity, not just up to some unknown spinor sign.

All computations are to arbitrary power precision in the rate
calculus. We rely on:

* shape coordinate algorithms to handle the possibly
  degenerating exterior geometry;
* formulas well-conditioned on compact sets per outer design;
* arithmetic stable to power precision (e.g., multiplying by the
  flight scale).
-/

open NC

section
open Topology

-- Treat shared formula heads as irreducible to avoid speculative
-- unfolding in definitional comparisons.
attribute [local irreducible] makeY Spinor.J Y.angular Spinor.frame
  Dim.CF.base Dim.Weights.mass Dim.Inputs.cf

variable {α : Type}

/-! ### Postprocessing of normalized data -/

section
variable {D : Dim}

/-- Reconstruct in any chosen sensor normalization.
Returns masses, sticking data, energy and (flight-scaled)
angular momentum. -/
def unpack (i : D.Idx) (u : D.CF × D.Field × Spinor D.d) :=
  let b := u.1.base i u.2.2
  let θ := u.1.inputs i u.2.1 u.2.2
  (θ.w.mass i, b.1, θ.e, Y.angular b.1 + θ.lam • b.2.J)

lemma nc_unpack (i : D.Idx) {p : D.CF} (h : p.Good) (f : D.Field)
    {w : Spinor D.d} (hw : w ≠ 0) :
    NCAt (unpack i) (p, f, w) := by
  have ht := h.ncAt_inputs i f hw
  have hid := NCAt.id (x := (p, f, w))
  have hb := (h.ncAt_base i hw).comp (x := (p, f, w)) (hid.fst.pair hid.snd.snd)
  have mass := (h.pos.ncAt_mass i).comp (x := (p, f, w)) ht.snd.fst
  exact mass.pair (hb.fst.pair (ht.snd.snd.pair ((Y.nc_angular hb.fst).add
    (ht.fst.fst.smul (hb.snd.Spinor_J D.hd)))))

lemma unpack_cf {i : D.Idx} {θ : D.Inputs} {b} (good : θ.Good i b) (h : θ.lam ≠ 0) :
    unpack i (θ.cf i b, θ.1, b.2) = (θ.w.mass i, b.1, θ.e, θ.lam • D.J θ.lam b) := by
  simp only [unpack, good.base_cf, good.inputs_cf, Dim.J, smul_add, smul_inv_smul₀ h]

end

/-- Canonical normalization: unit action and sensor axes. -/
def fixed (d : ℕ) : Spinor d := (2 : ℝ) • Spinor.one d

lemma fixed_ne {d : ℕ} (hd : d = 2 ∨ d = 3) : fixed d ≠ 0 :=
  smul_ne_zero two_ne_zero (Spinor.ne_zero_of_unit (Spinor.dot_one hd))

namespace Snap

variable (x : Snap P)

/-- To switch from a seat to canonical sensor normalization,
use this velocity similarity ratio and `axes` for rotation. -/
def rate := x.b.2.I
def axes := vadj x.b.2.frame

def sensed :=
  Y.act x.axes (Y.scale (x.rate⁻¹ ^ 2) x.rate x.b.1)

/-- The invariant readings at the seat, assembled in output
form for `unpack`. -/
def canonical :=
  (P.m, x.sensed, x.rate ^ 2 * x.e, x.rate⁻¹ • wedgeMap x.axes x.a)

def display (w : Spinor P.D.d) := unpack x.idx (x.cf, x.θ.1, w)

structure Sound : Prop where
  good : x.θ.Good x.idx x.b
  ang : x.θ.lam • P.D.J x.θ.lam x.b = x.a

lemma mass : x.θ.w.mass x.idx = P.m := P.setup_m _

lemma lam : x.θ.lam ≠ 0 := inv_ne_zero x.q.L_pos.ne'

namespace Sound

variable {x} (h : x.Sound)
include h

lemma here : x.display x.b.2 = (P.m, x.b.1, x.e, x.a) :=
  (unpack_cf h.good x.lam).trans (by rw [x.mass, h.ang]; rfl)

lemma rot : IsRot x.b.2.frame := Spinor.isRot_frame P.D.hd h.good.spin

lemma pos : 0 < x.rate := h.good.I_pos

lemma canonical : x.display (fixed _) = x.canonical := by
  -- Use a diagonal symmetry attaining the fixed normalization.
  obtain ⟨g, hg, hw⟩ := P.D.exists_spinor h.good.spin (fixed_ne P.D.hd)
  have r : g.intR = x.axes := by
    refine left_inv_eq_right_inv ?_ h.rot.isOrth.mul_vadj
    rw [← g.frame_spinor, hw, fixed, Spinor.frame_real P.D.hd two_ne_zero]
  have s : g.action = x.rate⁻¹ := by
    refine (inv_eq_of_mul_eq_one_left ?_).symm
    rw [rate, ← g.I_spinor, hw, fixed, Spinor.I_smul, Spinor.I, Spinor.dot_one P.D.hd]
    norm_num
  -- Unpack at that transformed input; normalized CF hasn't changed.
  have f : (g.inputs x.θ).1 = x.θ.1 :=
    have := congrArg Prod.fst (g.inputs_phys hg x.θ.lam x.θ.w x.e)
    this
  have w : (g.base x.b).2 = fixed _ := hw
  have key := unpack_cf (h.good.symmetry g) x.lam
  rw [h.good.cf_symmetry g hg, f, w] at key
  -- Read off.
  refine key.trans (Prod.ext x.mass (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · change Y.scale (g.action ^ 2) g.action⁻¹ (Y.act g.extR x.b.1) = x.sensed
    rw [hg, r, s, inv_inv, sensed, Y.act_scale]
  · change (g.action ^ 2)⁻¹ * x.e = x.rate ^ 2 * x.e
    rw [s, inv_pow, inv_inv]
  · change x.θ.lam • P.D.J x.θ.lam (g.base x.b) = x.rate⁻¹ • wedgeMap x.axes x.a
    rw [g.J_base hg, smul_comm, ← map_smul, h.ang, s, r]

omit h in
private lemma scalar (r L v e n : ℝ) (hr : r ≠ 0) (hv : v ≠ 0) :
    r ^ 2 * e * (L * (r⁻¹ * n)) ^ 2 = e * v ^ 2 * ((L / v) * n) ^ 2 := by
  field_simp

lemma z (he : x.e = x.q.e) (ha : x.a = x.q.ang) :
    x.canonical.2.2.1 * (x.q.L * ‖x.canonical.2.2.2‖) ^ 2 + 2 = x.q.x.z := by
  dsimp only [Snap.canonical, Run.z]
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h.pos).le,
    axes, h.rot.vadj.isOrth.norm_wedgeMap, he, ha, ← x.q.smul_ang, ← x.q.e_mul,
    norm_smul, Real.norm_of_nonneg (div_pos x.q.L_pos x.q.V_pos).le,
    scalar _ _ _ _ _ h.pos.ne' x.q.V_pos.ne']

end Sound
end Snap

/-! ### Compactness per design -/

namespace Venue
variable (V : Venue P) {l : Filter α} {x : α → Snap P} (t : Travel l x)
include V t

lemma sound : ∀ᶠ i in l, (x i).Sound := by
  filter_upwards [V.good t, V.angular t] with i good ang
  exact ⟨good, (congrArg _ ang).trans (inv_smul_smul₀ (x i).q.L_pos.ne' _)⟩

/-- On fibers (outer design fixed), we can pass to ordinary limits
of normalized readings. -/
lemma compact :
    ∀ᶠ u in fibers l (fun i => (x i).q.o),
    ∃ j θ b,
      (∀ᶠ i in u.2, (x i).q.site = j) ∧
      Tendsto (fun i => ((x i).θ, (x i).b)) u.2 (𝓝 (θ, b)) ∧
      θ.Good (P.setup j).idx b ∧
      Tendsto (fun i => (x i).cf) u.2 (𝓝 (θ.cf (P.setup j).idx b)) := by
  let y i := ((x i).θ, (x i).b)
  filter_upwards [fibers_self l _, fibers_eventually _ (V.near t)] with u ho h
  obtain ⟨j, hj⟩ : ∃ j, ∀ᶠ i in u.2, (x i).q.site = j :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun _ => ⟨_, rfl⟩)
  have mem : ∀ᶠ i in u.2, y i ∈ V.K u.1 j := by
    filter_upwards [hj, ho, h] with i hj ho h
    rw [← hj, ← ho]
    exact h.mem
  obtain ⟨⟨θ, b⟩, hmem, lim⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (V.bounded u.1 j).compact (u.2.map y) (le_principal_iff.mpr mem)
  have good := (V.bounded _ _).good _ hmem
  have cf := good.ncAt_cf.1.continuousAt.tendsto.comp (show Tendsto y u.2 _ from lim)
  refine ⟨j, θ, b, hj, lim, good, cf.congr' (hj.mono fun i hi => ?_)⟩
  dsimp only [Function.comp]
  rw [← hi]
  rfl

lemma spin :
    ∀ᶠ u in fibers l (fun i => (x i).q.o),
    ∃ w, w ≠ 0 ∧ Tendsto (fun i => (x i).b.2) u.2 (𝓝 w) :=
  (V.compact t).mono fun _ ⟨_, _, _, _, lim, good, _⟩ =>
    have hw := lim.snd_nhds.snd_nhds
    ⟨_, good.spin, hw⟩

lemma tame_cf :
    Tame 1 l (fun i => (x i).q.a)
      (fun i => ((x i).θ, (x i).b))
      (fun i y => y.1.cf (x i).idx y.2) :=
  NCGuard.tame (b := fun i => (x i).q.site)
    (f := fun j y => y.1.cf (P.setup j).idx y.2)
    ((V.compact t).mono fun _ ⟨_, _, _, hj, lim, good, _⟩ =>
      ⟨_, _, hj, lim, good.ncAt_cf⟩) t.above

end Venue

variable {S : Late P.Outer α} {x : α → Snap P}

lemma scale (h : Here S (fun i => (x i).q)) :
    Subscale S.l (fun i => (x i).q.a) S.L :=
  (P.sep_a_L.subscale.comp_tendsto h.query).trans h.subscale_L

lemma Venue.moderate_cf (V : Venue P) (h : Here S (fun i => (x i).q))
    (t : Travel S.l x) : S.Moderate (fun i => (x i).cf) :=
  late_moderate_iff.mpr ((V.tame_cf t).moderate.scale (scale h))

/-! ### First tier: level invariant and canonical normalized data -/

/-- Data available from normalized sensor readings. -/
structure Reading (S : Late P.Outer α) (x : α → Snap P) : Prop where
  here : Here S (fun i => (x i).q)
  travel : Travel S.l x
  length : Cheap S (fun i => (x i).q.L)
  site : Free S (fun i => (x i).q.site)
  sign : Cheap S (fun i => (x i).q.sign)
  cf : Cheap S (fun i => (x i).cf)

namespace Reading

variable (V : Venue P) (h : Reading S x)
include V h

lemma rep : Reading S (fun i => (x i).rep) :=
  ⟨h.here, represent h.travel, h.length, h.site, h.sign,
    h.cf.congr (EventuallyEq.symm (V.same_cf h.travel))⟩

attribute [local irreducible] Enc.base in
/-- Super-small changes of seat don't affect the availability
of these readings. -/
lemma move {c : α → Seat P.D.p P.D.d}
    (hc : Tiny S.l (fun i => (x i).q.L) (fun i => c i - (x i).c)) :
    Reading S (fun i => { x i with c := c i }) := by
  have d := hc.scale h.here.subscale_L'
  have sc := scale h.here
  refine ⟨h.here, ⟨h.travel.toBatch, h.travel.energy, h.travel.angular,
      (d.scale sc).trans h.travel.seat⟩, h.length, h.site, h.sign, ?_⟩
  have tb := (V.input.rooted V.layouts).neat_base h.travel
  have bd := (tb.tame.scale sc).tiny (x' := fun i => ((x i).a, c i))
    (Tiny.prod (by simp only [sub_self]; exact Tiny.zero) d)
  have cd := ((V.tame_cf h.travel).scale sc).tiny
    (x' := fun i => ((x i).θ, ({ x i with c := c i } : Snap P).b))
    (Tiny.prod (by simp only [sub_self]; exact Tiny.zero) bd)
  exact h.cf.near (late_near_iff.mpr cd).symm

omit V in
lemma field : Cheap S (fun i => (x i).θ.1) := by
  have hr : S.Safe (fun i => ‖(x i).q.L‖) := by
    growth [fun i => (x i).q.one_le_L]
  change Cheap S (fun i => ((x i).q.L⁻¹, (x i).q.L⁻¹ • 1, (x i).q.L⁻¹) : α → P.D.Field)
  nc [h.length.inv hr]

lemma display {w : α → Spinor P.D.d} (cw : Cheap S w)
    (hw : ∀ᶠ u in fibers S.l (fun i => (x i).q.o),
      ∃ s, s ≠ 0 ∧ Tendsto w u.2 (𝓝 s)) :
    Cheap S (fun i => (x i).display (w i)) := by
  refine NCGuard.cheap (f := fun j => unpack (P.setup j).idx)
    ?_ h.here.proj h.site (h.cf.pair (h.field.pair cw))
  refine ((V.compact h.travel).and hw).mono ?_
  rintro u ⟨⟨j, θ, b, hj, lim, good, lim_cf⟩, ⟨s, hs, lim_s⟩⟩
  have hf := lim.fst_nhds.fst_nhds
  exact ⟨j, _, hj, lim_cf.prodMk_nhds (hf.prodMk_nhds lim_s),
    nc_unpack _ good.good_cf θ.1 hs⟩

lemma canonical : Cheap S (fun i => (x i).canonical) := by
  have cw : Cheap S (fun _ => fixed P.D.d) := by
    refine Cheap.const fun _ _ => ?_
    unfold fixed
    nc
  refine (h.display V cw ?_).congr ((V.sound h.travel).mono fun _ t => t.canonical)
  exact .of_forall fun _ => ⟨_, fixed_ne P.D.hd, tendsto_const_nhds⟩

lemma mass : Cheap S (fun _ => P.m) :=
  (h.canonical V).fst

lemma z (he : ∀ i, (x i).e = (x i).q.e) (ha : ∀ i, (x i).a = (x i).q.ang) :
    Cheap S (fun i => (x i).q.x.z) :=
  have c := (h.canonical V).snd.snd
  ((c.fst.mul ((h.length.mul c.snd.norm).pow 2)).add
    (show Cheap S (fun _ => (2 : ℝ)) by nc)).congr
    ((V.sound h.travel).mono fun i t => t.z (he i) (ha i))

end Reading

/-! ### Second tier: recovery by shape coordinates -/

lemma Snap.unflip (x : Snap P) :
    x.q.sign • x.sensed =
      Y.act x.axes (Y.scale (x.rate⁻¹ ^ 2) x.rate
        (Gauge.encode x.q.y (x.enc.key (x.a, x.c)))) := by
  rw [sensed, ← map_smul, ← map_smul]
  have hb : x.b.1 = x.q.sign • Gauge.encode x.q.y (x.enc.key (x.a, x.c)) := rfl
  rw [hb, smul_smul, sign_self, one_smul]

namespace Reading

structure Calibration (S : Late P.Outer α) (x : α → Snap P) : Prop where
  axes : Cheap S (fun i => (x i).axes)
  rate : Cheap S (fun i => (x i).rate)
  zeta : Cheap S (fun i => (x i).c.gr.zeta)
  xi : Cheap S (fun i => (x i).c.xi)

variable (V : Venue P) (h : Reading S x)
include V h

lemma unit_rate : ModUnit S.l S.L (fun i => (x i).rate) := by
  refine ModUnit.scale (OuterUnit.modUnit (OuterUnit.of_lim ?_) h.travel.above) (scale h.here)
  refine (V.spin h.travel).mono ?_
  rintro _ ⟨w, hw, lim⟩
  exact ⟨w.I, (Spinor.I_pos hw).ne', NCAt.id.Spinor_I.1.continuousAt.tendsto.comp lim⟩

/-- Calibrate the frame relative to standard-orientation seats.
No need for reference spinor, nor to know the dither first. -/
lemma calibrate (plain : ∀ i, (x i).Plain) (hy : Cheap S (fun i => (x i).q.y)) :
    Calibration S x := by
  have sound := V.sound h.travel
  have cg : Cheap S (fun i => (x i).sensed) := (h.canonical V).snd.fst
  have unit := h.unit_rate V
  have ul : ModUnit S.l S.L (fun i => (x i).rate⁻¹ ^ 2) := by growth [unit]
  have hv : ∀ᶠ i in S.l, IsRot (x i).axes ∧ 0 < (x i).rate⁻¹ ^ 2 ∧ 0 < (x i).rate :=
    sound.mono fun _ t => ⟨t.rot.vadj, pow_pos (inv_pos.mpr t.pos) _, t.pos⟩
  have rooted := V.input.rooted V.layouts
  -- On the exterior shape patch of a representative the
  -- returned rotation, speed and position scalar are just
  -- the quantities we want; no residual ambiguity.
  obtain ⟨ax, r, z, xi⟩ := (rooted.fit h.travel).recover h.travel.box (scale h.here) hy
    (rooted.tiny_key h.travel) hv ul unit
    ((h.sign.smul cg).congr (.of_forall fun _ => Snap.unflip _))
  refine ⟨ax.congr (.of_forall fun i => ?_), r.congr (.of_forall fun i => ?_),
    z.congr (sound.mono fun i t => ?_), xi⟩
  · exact (congrArg ((x i).axes * ·) (plain i).Q).trans (mul_one _)
  · exact (congrArg ((x i).rate * ·) (plain i).sigma).trans (mul_one _)
  · dsimp only
    rw [← mul_pow, mul_inv_cancel₀ t.pos.ne', one_pow, one_mul]
    rfl

lemma dither (hy : Cheap S (fun i => (x i).q.y)) :
    Cheap S (fun i => (x i).c.gr.zeta) :=
  ((h.rep V).calibrate V (fun _ => Snap.rep_plain _) hy).zeta

end Reading

/-! ### Third tier: recovery with reference spinor -/

section
variable {d : ℕ}

def mirror (s : Spinor d × (V d →L[ℝ] V d) × ℝ) :=
  Spinor.read s.1 (vadj s.2.1) s.2.2

lemma nc_mirror (hd : d = 2 ∨ d = 3) {w : Spinor d} (hw : w ≠ 0) :
    NCAt mirror (w, vadj w.frame, w.I) := by
  have pos := Spinor.I_pos hw
  unfold mirror Spinor.read
  nc [hd, hw, pos.ne', (div_pos pos pos).ne']
  dsimp only
  rw [vadj_vadj, (Spinor.isRot_frame hd hw).isOrth.mul_vadj, cayleyDen_one]
  exact two_ne_zero

/-- Lift from frame and action near a known nonzero spinor.
"Near" is in terms of limits with fixed outer design: so both
spinors tend to a common limit. -/
lemma lift (hd : d = 2 ∨ d = 3) {κ : Type} {T : Late κ α} {o} (ho : T.proj =ᶠ[T.l] o)
    {w v : α → Spinor d}
    (cw : Cheap T w) (ca : Cheap T (fun i => vadj (v i).frame))
    (cr : Cheap T (fun i => (v i).I))
    (h : ∀ᶠ u in fibers T.l o, ∃ s, s ≠ 0 ∧ Tendsto w u.2 (𝓝 s) ∧ Tendsto v u.2 (𝓝 s)) :
    Cheap T v := by
  refine (NCFixed.cheap (f := mirror) ?_ ho (cw.pair (ca.pair cr))).congr ?_
  · refine h.mono ?_
    rintro u ⟨s, hs, tw, tv⟩
    have hf : NCAt (fun x => (vadj x.frame, x.I)) s := by nc [hd, hs]
    exact ⟨_, tw.prodMk_nhds (hf.1.continuousAt.tendsto.comp tv), nc_mirror hd hs⟩
  · refine (transfer o).mp (h.mono ?_)
    rintro u ⟨s, hs, tw, tv⟩
    have td := (Spinor.dot.continuous₂.tendsto _).comp (tw.prodMk_nhds tv)
    refine (td.eventually (lt_mem_nhds (Spinor.dot_self_pos hs))).mono fun i hi => ?_
    dsimp only [mirror]
    rw [vadj_vadj, Spinor.read_frame hd hi]
end

namespace Reading

variable (V : Venue P) (h : Reading S x)
include V h

lemma full (plain : ∀ i, (x i).Plain) (hy : Cheap S (fun i => (x i).q.y))
    (cw : Cheap S (fun i => (x i).enc.w₀)) :
    Cheap S (fun i => ((x i).c, (x i).e, (x i).a)) := by
  have cal := h.calibrate V plain hy
  have compact := V.spin h.travel
  have spin : Cheap S (fun i => (x i).b.2) := by
    refine lift P.D.hd h.here.proj cw cal.axes cal.rate ?_
    filter_upwards [compact, h.travel.tiny_beta.fibers h.travel.above] with u hu ht
    obtain ⟨s, hs, lim⟩ := hu
    refine ⟨s, hs, ?_, lim⟩
    have t := lim.sub ht
    rw [sub_zero] at t
    exact t.congr fun i => sub_eq_of_eq_add (plain i).spinor
  have d := (h.display V spin compact).congr ((V.sound h.travel).mono fun _ t => t.here)
  have beta : Cheap S (fun i => (x i).c.beta) :=
    (spin.sub cw).congr (.of_forall fun i => sub_eq_of_eq_add' (plain i).spinor)
  have gr : Cheap S (fun i => (x i).c.gr) := by
    have z : Cheap S (fun i => Gr.atZeta P.D.d (x i).c.gr.zeta) := by
      unfold Gr.atZeta
      nc [cal.zeta]
    exact z.congr (.of_forall fun i => (plain i).seat.symm)
  exact ((gr.pair cal.xi).pair beta).pair d.snd.snd

/-- Decode the seat and levels at its representative. -/
lemma recover (hy : Cheap S (fun i => (x i).q.y))
    (cw : Cheap S (fun i => (x i).enc.w₀)) :
    Cheap S (fun i => ((x i).rep.c, (x i).rep.e, (x i).rep.a)) :=
  (h.rep V).full V (fun i => (x i).rep_plain) hy cw

end Reading
end

variable {α : Type} {S : Late P.Outer α}

/-! ## Bus decoding at a snapshot -/

@[expose] public def signal (x : Snap P) :=
  x.q.inst.bus x.q.setup.w x.q.n x.p.setting x.e x.b

/-- Select from a finite set of operating modes (here the sites).
In each mode we have a power-precision decoder under installation hypotheses. -/
lemma multiplex {κ : Type} {T : Late κ α} {I A F : Type}
    [Encode I] [Finite I] [Nonempty I] [Encode A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
    {j : α → I} {w : α → A} {f : α → F}
    {r p : κ → ℝ} {R : κ → I → ℕ → A → F → Prop}
    (pred : ∀ᶠ u in T.outer, ∀ a, PredictA (r u) (p u) (R u a))
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in T.outer, r u ≤ ε * T.rate u)
    (hp : Tendsto p T.outer atTop) (hj : Free T j) (hw : Free T w) (hm : T.Moderate f)
    (h : ∀ᶠ i in T.l, R (T.proj i) (j i) (T.n i) (w i) (f i)) :
    Cheap T f := by
  refine Cheap.freeze hj ?_ fun k => ?_
  · exact Eventually.of_forall fun _ => ⟨_, Set.finite_univ,
      .of_forall fun _ => Set.mem_univ _⟩
  · let sub := Late.Ext.on T {i | j i = k (T.proj i)}
    refine cheap_of_predictA (R := fun u => R u (k u))
      (pred.mono fun u hu => hu _) hr hp (hw.on _) (hm.lift sub) ?_
    filter_upwards [sub.tendsto.eventually h, Late.mem_on] with i hi (hji : j _ = _)
    exact hji ▸ hi

lemma decode (M : Shop P) {x : α → Snap P}
    (h : Here S (fun i => (x i).q))
    (hn : ∀ᶠ i in S.l, S.n i = (x i).q.n) (t : Travel S.l x)
    (setting : Free S (fun i => (x i).p.setting))
    (bus : Free S (fun i => signal (x i)))
    (order : Free S (fun i => (x i).q.order))
    (site : Free S (fun i => (x i).q.site)) :
    Cheap S (fun i => (x i).cf) := by
  have k := P.outer_k.mono_left h.outer
  refine multiplex
    ((k.eventually M.installed).mono fun o ho j =>
      (ho.spec j).decode.predict _ (M.bounded o j) _ (M.high o))
    ?_ ((tendsto_knob_hi 5000).comp k) site (setting.pair (bus.pair order))
    (M.moderate_cf h t) ?_
  · intro ε he
    rw [h.rate]
    exact k.eventually (show ∀ᶠ k in hierarchy, k.req ≤ ε * k.prog by knobs)
  · filter_upwards [h.proj, hn, M.performs t, M.near t, M.geom t] with i ho hi hp hk hg
    rw [ho, hi]
    exact ⟨hp.config, _, _, _, hk.decode, rfl, rfl, hg.decode (M.high _)⟩

namespace Shop

@[expose] public def label (q : P.Query) (x : Tile P.D) := q.panel x.1.gr.zeta

/-- Snapshot using indicated seat, otherwise set by the original request. -/
@[expose] public def atSeat (q : P.Query) (x : Tile P.D) (c : Seat P.D.p P.D.d) : Snap P :=
  ⟨q, label q x, x.1.gr, q.e, q.ang, c⟩

variable (M : Shop P) {q : α → P.Query} {x : α → Tile P.D} {c : α → Seat P.D.p P.D.d}
  (h : Here S q) (hn : ∀ᶠ i in S.l, S.n i = (q i).n)
  (probe : Travel S.l (fun i => atSeat (q i) (x i) (c i)))
  (setting : Free S (fun i => (q i).setting (x i)))
  (bus : Free S (fun i => signal (atSeat (q i) (x i) (c i))))
include M h hn probe setting bus

/-- Enough for startup, using only the data available at the probe
(and no listening guards). -/
lemma start :
    Initial S q ∧ Reading S (fun i => atSeat (q i) (x i) (c i)) := by
  -- The setting encoding directly packages tag and program;
  -- thus parse the tag payload into its components.
  have set : Free S (fun i => ((q i).setting (x i)).data) := setting
  have head : Free S (fun i => ((q i).setting (x i)).head.data) := set.fst
  have performs := M.performs probe
  have prog : Free S (fun i => (q i).x.prog) :=
    head.snd.fst.congr (performs.mono fun _ perf => perf.prog)
  have tag : Free S (fun i => (q i).tag) :=
    head.snd.snd.snd.congr (performs.mono fun _ perf => perf.tag)
  change Free S (fun i => ((q i).song.msg (q i).i.natAbs, (q i).x.c, (q i).i, (q i).x.seed,
    (q i).site, (q i).flip, (q i).order)) at tag
  have hint := tag.snd.snd.snd.snd
  -- Sensor readings
  have L : Cheap S (fun i => (q i).L) :=
    Cheap.L.congr (hn.mono fun _ hi => congrArg ((2 : ℝ) ^ ·) hi)
  have sign : Cheap S (fun i => (q i).sign) := by
    refine Cheap.finite_bind (z := fun _ => Match.parity) hint.snd.fst ?_
    intro b
    cases b
    · exact Cheap.one
    · exact Cheap.one.neg
  have read : Reading S (fun i => atSeat (q i) (x i) (c i)) :=
    ⟨h, probe, L, hint.fst, sign, decode M h hn probe setting bus hint.snd.snd hint.fst⟩
  -- Initial information
  have mass := read.mass M.toVenue
  have z := read.z M.toVenue (fun _ => rfl) (fun _ => rfl)
  exact ⟨⟨⟨h, tag.snd.fst, prog, tag.snd.snd.fst, mass, z⟩, tag.snd.snd.snd.fst, tag.fst⟩, read⟩

-- Don't speculatively unfold layout coordinates.
attribute [local irreducible] Query.y in
/-- Under listenability, we can recover (up to symmetry) the input
seat or any tiny-shifted seat from the setting and the data at a probe seat.
The listening guard need only hold at input. -/
public theorem observe
    (close : Tiny S.l (fun i => (q i).L) (fun i => c i - (x i).1))
    (eligible : ∀ᶠ i in S.l, x i ∈ (q i).eligible)
    (listen : P.Listens) (can : ∀ᶠ i in S.l, (q i).listens (x i).1.gr.zeta) :
    ∀ d, Tiny S.l (fun i => (q i).L) (fun i => d i - (x i).1) → Observed S q d := by
  obtain ⟨init, read⟩ := M.start h hn probe setting bus
  have seat : Reading S (fun i => atSeat (q i) (x i) (x i).1) :=
    read.move M.toVenue close.symm
  -- Listen using the ability to read dither given layout.
  have seen := listen init (seat.dither M.toVenue) can
  have y := (M.legible seen).y
  -- Recover dither and panel, hence the reference spinor.
  have ζ := seat.dither M.toVenue y
  have aware : Aware S q (fun i => label (q i) (x i)) := by
    refine M.screen.aware seen ζ (eligible.mono fun i hi => ⟨?_, hi.2.2.2.2⟩)
    exact abs_le.mpr ⟨le_trans (by norm_num) hi.1.2.2.1, hi.1.2.2.2.trans (by norm_num)⟩
  have spin := (M.input.refs aware probe.panel).2
  -- Finally recover either seat (mod symmetry).
  intro d drift
  have found := (seat.move M.toVenue drift).recover M.toVenue y spin
  exact ⟨found.fst, found.snd.fst, found.snd.snd, seen⟩

end Shop
end OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Seating.Digi
