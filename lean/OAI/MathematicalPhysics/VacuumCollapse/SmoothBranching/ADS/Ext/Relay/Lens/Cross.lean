module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Precise

/-!
# Sharper paths: crossings

The Lens principle of sharper arcs tests ruling dependence by
estimating at a family of points, or a *crossing*. To handle
derivatives in probe conditions, include small shifts transverse
to the crossing. These need no liftability in the path parameter.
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

/-! ## Fixed valuation on the path -/

def Level (f : K → K) := ∃ p, ∀ t ∈ delta, ExactPrice p (f t)

namespace Level
variable {f g : K → K}

theorem mul (hf : Level f) (hg : Level g) : Level (fun t => f t * g t) :=
  let ⟨_,hf⟩ := hf; let ⟨_,hg⟩ := hg
  ⟨_, fun _ ht => (hf _ ht).mul (hg _ ht)⟩

theorem sqrt (hf : Level f) (h : ∀ t ∈ delta, 0 ≤ f t) :
    Level (fun t => K.sqrt (f t)) :=
  let ⟨_,hf⟩ := hf; ⟨_, fun _ ht => (hf _ ht).sqrt (h _ ht)⟩

theorem sqrt_arc [ElemTheory] (hf : Level f) (ha : Arc f) :
    Arc (fun t => K.sqrt (f t)) :=
  let ⟨_,h⟩ := hf
  ha.sqrt (h _ zero_mem_delta).low (fun _ ht => (h _ ht).price.sub (h _ zero_mem_delta).price)

theorem inv [ArcTheory] (hf : Level f) (ha : Arc f) : Arc (fun t => (f t)⁻¹) :=
  let ⟨_,h⟩ := hf; ha.inv (fun _ ht => (h _ ht).price) (h _ zero_mem_delta).low

theorem quotient [ArcTheory] (hg : Level g) (ha : Arc f) (hb : Arc g) :
    Arc (fun t => f t / g t) := by
  simp only [div_eq_mul_inv]
  exact ha.mul (hg.inv hb)

theorem congr (hf : Level f) (e : ∀ t ∈ delta, f t = g t) : Level g :=
  let ⟨_,hf⟩ := hf; ⟨_, fun _ ht => e _ ht ▸ hf _ ht⟩

theorem two : Level (fun _ => 2) :=
  let ⟨_,e⟩ := exists_exact (two_ne_zero (α := K))
  ⟨_,fun _ _ => e⟩

theorem steady [ArcTheory] (hf : Level f) (ha : Arc f) : Steady f := by
  obtain ⟨p,h⟩ := hf
  intro t ht
  have i := h _ zero_mem_delta
  rw [div_eq_mul_inv, ←mul_inv_cancel₀ i.ne_zero, ←sub_mul]
  simpa only [add_neg_cancel] using
    (ha.high_sub (fun _ ht => (h _ ht).price) ht zero_mem_delta).mul_price i.inv.price

theorem perturb {q} (hf : Level f) (hl : Low q (f 0))
    (he : ∀ t ∈ delta, High q (g t - f t)) : Level g :=
  let ⟨p,h⟩ := hf
  ⟨p,fun _ ht => by
    simpa only [add_sub_cancel] using (h _ ht).add
      ((he _ ht).mono ((h _ zero_mem_delta).low_iff.mp hl))⟩

end Level

theorem Steady.toLevel {f : K → K} (hf : Steady f) : Level f := by
  have e t (ht : t ∈ delta) : ExactPrice 0 (f t / f 0) := by
    simpa only [add_sub_cancel] using ExactPrice.one.add (hf t ht)
  have n : f 0 ≠ 0 := (div_ne_zero_iff.mp (e 0 zero_mem_delta).ne_zero).2
  obtain ⟨p,h⟩ := exists_exact n
  exact ⟨p, fun _ ht => by simpa only [zero_add,div_mul_cancel₀ _ n] using (e _ ht).mul h⟩

theorem arc_of_samples {X Y : Type} [AddCommGroup X] [Module K X]
    [Prices X] [Arcs X] [Cart X]
    [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
    [ArcTheory] {f : K → X → Y} {a : K → X} {p : ℝ} {c : K → Y} {v : K → X}
    (hf : ∀ t ∈ delta, HolAt (f t) (a t))
    (ha : ∀ d, High p d → Arc (fun t => f t (a t + d) - c t))
    (hv : Arc v) : Arc (fun t => difZ (f t) (a t) (v t)) := by
  refine arc_diag (fun t u => difZ (f t) (a t) (v u))
    (fun t ht => hv.linear (hf t ht).difZLinear) ?_
  intro u _
  refine arc_of_hasDifZ (fun t ht =>
    (((hf t ht).hasDifZ (v u)).sub (.const (c t))).congr_value (sub_zero _)) ?_
  obtain ⟨q,hq⟩ := ZoomCalc.exists_price (v u)
  filter_upwards [eventually_high_nhdsZ (x := (0 : K)) (p-q)] with s hs
  apply ha
  simpa only [sub_zero, sub_add_cancel] using hs.smul_price hq

namespace Shot
open scoped RealArith

structure Pass (h : ℝ) (r : Gear) (f : K → Shot K) (a : K → Coord K) : Prop extends
    Follows' r f a where
  work {t} : t ∈ delta → Working h r (f t) (a t)
  tile {d} : High (r.pitch/3) d →
    Arc (fun t => (f t).tile ((a t).1+d) - (f t).tile (a t).1)
  u {d μ} : High (r.pitch/3) d → High (r.pitch/3) μ →
    Arc (fun t => (f t).u μ ((a t).1+d) - (f t).u 0 (a t).1)
  optic : Level (fun t => (f t).opt 0 (a t) 0)

variable {h : ℝ} {r : Gear} {f : K → Shot K} {a : K → Coord K}
  {μ : K} {d : Coord K} {t : K}

namespace Pass

variable (c : Pass h r f a)
include c

theorem s (ht : t ∈ delta) : Spot h r (f t) (a t) := (c.work ht).spot
theorem base : Spot h r (f 0) (a 0) := c.s zero_mem_delta
theorem n : 0 ≤ h := c.base.nonneg
theorem slack : 10^20*h < r.pitch/3 := by rarith [c.n,c.base.good.pitch_high]
theorem third : h ≤ r.pitch/3 := by rarith [c.n,c.slack]

omit c in
theorem near (hm : High (r.pitch/3) μ) (hd : High (r.pitch/3) d) (t) :
    Near (r.pitch/3) (0,a t) (μ,a t+d) :=
  .pair (.zero hm) (.add hd)

theorem halo [ArcTheory] (hm : High (r.pitch/3) μ) (hd : High (r.pitch/3) d)
    (ht : t ∈ delta) : Halo h r (f t) μ (a t+d) :=
  ⟨(c.s ht).shift (.add (hd.mono c.third)), hm.mono (by rarith [c.n,c.slack])⟩

variable [ArcTheory]

/-- From samples shifted off a crossing. -/
theorem d_hit (hm : High (r.pitch/3) μ) (hd : High (r.pitch/3) d)
    {v} (hv : Arc v) :
    Arc (fun t => difZ (Function.uncurry (f t).hit) (μ,a t+d) (v t)) :=
  arc_of_samples (c := fun t => (f t).hit 0 (a t)) (fun t ht => (c.s ht).hit_inc.hol.at_disc
    ((near hm hd t).weaken c.third)) (fun _ he =>
      (c.hit (hd.add he.snd) (hm.add he.fst)).congr fun _ _ => by
        dsimp only; rw [←add_assoc]; rfl) hv

theorem d_u (hm : High (r.pitch/3) μ) (v) :
    Arc (fun t => difZ (Function.uncurry (f t).u) (μ,(a t).1) v) :=
  arc_of_samples (fun _ ht => (c.s ht).u_inc.hol.at_disc
    (Near.pair (.zero (hm.mono c.third)) .self))
    (fun _ he => c.u he.snd (hm.add he.fst)) (.const v)

theorem d_tile {e} (he : High (r.pitch/3) e) (v) :
    Arc (fun t => difZ (f t).tile ((a t).1+e) v) :=
  arc_of_samples (c := fun t => (f t).tile (a t).1) (fun _ ht =>
    (c.s ht).tile_inc.hol.at_disc (Near.add (he.mono c.third)))
    (fun _ hh => (c.tile (he.add hh)).congr fun _ _ => by dsimp only; rw [add_assoc]) (.const v)

theorem leaf (hd : High (r.pitch/3) d) (i) :
    Arc (fun t => (f t).leaf (a t+d) i) :=
  (c.d_tile hd.fst _).pair (.const _)

theorem jac (hm : High (r.pitch/3) μ) (hd : High (r.pitch/3) d) :
    Arc (fun t => (f t).jac μ (a t+d)) :=
  fun i j => c.d_hit hm hd (c.leaf hd j) i

theorem opt (hm : High (r.pitch/3) μ) (hd : High (r.pitch/3) d) :
    Arc (fun t => (f t).opt μ (a t+d)) :=
  fun i => arc_of_samples (c := fun t => (f t).u 0 (a t).1)
    (fun t ht => (c.s ht).hol_u.at_disc ((near hm hd t).weaken c.third))
    (fun _ he => (c.u (hd.fst.add he.snd.fst) (hm.add he.fst)).congr fun _ _ => by
      dsimp only; rw [←add_assoc]; rfl)
    (c.leaf hd i)

/-- Shift through the small discs perturbs any important denominator
by less than even the crudest estimate for its valuation. -/
theorem shift {X : Type} [Prices X] [Arcs X] [AddCommGroup X] [Module K X] [Cart X]
    {p q : ℝ} {x y : K → X} {u : K → X → K}
    (hl : Level (fun t => u t (x t))) (hb : Low q (u 0 (x 0)))
    (hu : ∀ t ∈ delta, FairZ p (x t) (u t))
    (hy : ∀ t, Near (r.pitch/3) (x t) (y t))
    (hp : p ≤ 10^8*h) (hq : q ≤ 10^8*h) : Level (fun t => u t (y t)) :=
  hl.perturb hb (fun t ht => ((hu t ht).high_sub
    ((hy t).weaken (by rarith [hp,c.slack,c.n])) (hy t).hi).mono (by rarith [hp,hq,c.slack,c.n]))

theorem first (hm : High (r.pitch/3) μ) (hd : High (r.pitch/3) d) :
    Level (fun t => (f t).opt μ (a t+d) 0) :=
  c.shift (x := fun t => (0,a t)) (y := fun t => (μ,a t+d))
    (u := fun t x => (f t).opt x.1 x.2 0) c.optic c.base.center.opt_low
    (fun _ ht => (dropV (c.s ht).opt).apply 0)
    (near hm hd) (by rarith [c.n]) (by rarith [c.n])

theorem screen (hm : High (r.pitch/3) μ) (hd : High (r.pitch/3) d) :
    Arc (fun t => (f t).screen μ (a t+d)) := by
  have a₁ : Arc (fun t => (f t).adapt μ (a t+d)) := by
    intro i j
    change Arc (fun t => if i = 0 then _ else _)
    by_cases hi : i = 0
    · simp only [ite_eq_left hi]; exact c.opt hm hd j
    · simp only [ite_eq_right hi]; exact .const _
  have a₂ := a₁.matrix_inv_of_arcZ (((c.first hm hd).congr
    (fun t _ => ((f t).adapt_det μ (a t+d)).symm)).inv a₁.detZ)
  have v := (c.jac hm hd).matMulZ a₂
  exact fun i j => ((v.transposeZ.matMulZ (c.g hd hm)).matMulZ v).entry (ys i) (ys j)

theorem base_screen : Arc (fun t => (f t).screen 0 (a t)) := by
  simpa only [add_zero] using c.screen .zero .zero

theorem core : Arc (fun t => (f t).core (a t)) := by
  intro i j
  have e := c.d_hit .zero .zero (.const (0,unit j))
  simp only [add_zero, difZ_right] at e
  change Arc (fun t => difZ ((f t).hit 0) (a t) (unit j)) at e
  exact (e.congr fun _ ht => difZ_congr (c.s ht).match_hit _) i

theorem ds (hm : High (r.pitch/3) μ) :
    Arc (fun t => difZ ((f t).screen μ) (a t) (0,1)) := by
  refine arc_of_samples (p := r.pitch/3) (c := 0) ?_
    (fun _ hd => (c.screen hm hd).sub (.const 0)) (.const _)
  intro t ht
  have k := (dropV (c.s ht).screen).hol.at_disc
    (Near.pair (.zero (hm.mono (by rarith [c.n,c.slack]))) .self)
  exact k.comp ((HolAt.const _).pair HolAt.id)

theorem head (hm : High (r.pitch/3) μ) (hd : High (r.pitch/3) d) :
    Arc (fun t => (f t).head μ (a t+d)) := by
  have e := c.d_hit hm hd (.const (0,0,1))
  simp only [difZ_right] at e
  exact e

theorem d_head {v} (hv : Arc v) :
    Arc (fun t => difZ (Function.uncurry (f t).head) (0,a t) (v t)) := by
  refine arc_of_samples (p := r.pitch/3) (c := 0) (fun _ ht =>
    (dropV (c.s ht).head).hol.at_disc mem_disc_self) ?_ hv
  rintro ⟨μ,d⟩ he
  simp only [Prod.mk_add_mk, zero_add, Pi.zero_apply, sub_zero]
  exact c.head he.fst he.snd

variable (hc : Level (fun t => ((f t).core (a t)).det))
include hc

theorem ratio : Arc (fun t => (f t).ratio (a t)) := by
  have j := c.jac .zero .zero
  simp only [add_zero] at j
  exact hc.quotient j.detZ c.core.detZ

theorem inv_core : Arc (fun t => ((f t).core (a t))⁻¹) :=
  c.core.matrix_inv_of_arcZ (hc.inv c.core.detZ)

theorem correction : Arc (fun t => (f t).correction (a t)) := by
  have i := c.d_hit .zero .zero (.const (1,0))
  simp only [add_zero,difZ_left] at i
  have v := (c.inv_core hc).mulVecZ i
  exact ⟨fun j => v j.castSucc, v 3⟩

theorem mismatch : Arc (fun t => (f t).mismatch (a t)) := by
  have i := c.d_head (.const (1,0))
  have j := c.d_head ((Arc.const 0).pair (c.correction hc))
  simp only [difZ_left] at i
  simp only [difZ_right] at j
  exact i.sub j

theorem separation : Arc (fun t => (f t).separation (a t)) := by
  have g := c.g .zero .zero
  simp only [add_zero] at g
  have i := g.congr (fun t ht => congrArg (f t).g (c.s ht).center.zero)
  exact Level.two.quotient ((c.mismatch hc).dotZ (i.mulVecZ (c.mismatch hc))) (.const _)

end Pass

structure Crossing (h : ℝ) (r : Gear) (f : K → Shot K) (a : K → Coord K) : Prop extends
    Pass h r f a where
  det : Level (fun t => ((f t).screen 0 (a t)).det)
  diag : Level (fun t => (f t).screen 0 (a t) 0 0)

namespace Crossing
variable [ArcTheory] (c : Crossing h r f a)
include c

theorem follows : Follows r f a :=
  ⟨c.hit, c.g, c.det.steady c.base_screen.detZ, c.diag.steady (c.base_screen.entry 0 0)⟩

theorem shift_det (hm : High (r.pitch/3) μ) (hd : High (r.pitch/3) d) :
    Level (fun t => ((f t).screen μ (a t+d)).det) :=
  c.shift (x := fun t => (0,a t)) (y := fun t => (μ,a t+d))
    (u := fun t x => ((f t).screen x.1 x.2).det) c.det c.base.condition.det
    (fun _ ht => dropV (c.s ht).screen_det)
    (Pass.near hm hd) (by rarith [c.n]) (by rarith [c.n])

theorem shift_diag (hm : High (r.pitch/3) μ) (hd : High (r.pitch/3) d) :
    Level (fun t => (f t).screen μ (a t+d) 0 0) :=
  c.shift (x := fun t => (0,a t)) (y := fun t => (μ,a t+d))
    (u := fun t x => (f t).screen x.1 x.2 0 0) c.diag c.base.condition.diag
    (fun _ ht => (dropV (c.s ht).screen).entry 0 0)
    (Pass.near hm hd) (by rarith [c.n]) (by rarith [c.n])

theorem inv (hm : High (r.pitch/3) μ) (hd : High (r.pitch/3) d) :
    Arc (fun t => ((f t).screen μ (a t+d))⁻¹) :=
  (c.screen hm hd).matrix_inv_of_arcZ ((c.shift_det hm hd).inv (c.screen hm hd).detZ)

theorem planeD (hm : High (r.pitch/3) μ) :
    Arc (fun t => (f t).planeD μ (a t)) := by
  have i := c.inv hm .zero
  simp only [add_zero] at i
  exact (Arc.const _).smul i

theorem compass [ElemTheory] (hm : High (r.pitch/3) μ) :
    Arc (fun t => root ((f t).screen μ (a t))) ∧ Arc (fun t => (f t).spin μ (a t)) := by
  have s := c.screen hm .zero
  have d := c.shift_det hm .zero
  have b := c.shift_diag hm .zero
  have h {t} (ht : t ∈ delta) := c.halo hm .zero ht
  simp only [add_zero] at s d b h
  have dp := d.sqrt (fun _ ht => (h ht).det_pos.le)
  have bp := b.sqrt (fun _ ht => (h ht).diag_pos.le)
  have dq := d.sqrt_arc s.detZ
  have x := s.entry 0 0
  have y := s.entry 0 1
  have bq := b.sqrt_arc x
  constructor
  · intro i j
    fin_cases i <;> fin_cases j
    · exact bp.inv bq
    · exact (bp.mul dp).quotient y.neg (bq.mul dq)
    · exact Arc.const 0
    · exact dp.quotient bq dq
  · have g := c.ds hm
    exact (Level.two.mul dp).quotient
      ((g.entry 0 1).sub ((b.quotient (g.entry 0 0) x).mul y)) ((Arc.const 2).mul dq)

end Crossing

structure Stop (h : ℝ) (r : Gear) (f : K → Shot K) (a : K → Coord K) : Prop extends
    Crossing h r f a where
  q : Arc (fun t => (f t).q (a t).1)
  p : Arc (fun t => (f t).p (a t).1)
  core_det : Level (fun t => ((f t).core (a t)).det)
  bill : Level (fun t => (f t).charge (a t))
  fare : Level (fun t => (f t).rate (a t))

theorem arc_pair {u v : K → M2} (hu : Arc u) (hv : Arc v) :
    Arc (fun t => pair (u t) (v t)) :=
  .sum (fun i _ => .sum (fun j _ => (hu.entry i j).mul (hv.entry i j)))

namespace Stop
variable [ArcTheory] (c : Stop h r f a)
include c

theorem pair_level (hm : High (r.pitch/3) μ) (hd : High (r.pitch/3) d) :
    Level (fun t => (f t).pair_q μ (a t+d)) :=
  c.shift (x := fun t => (0,a t)) (y := fun t => (μ,a t+d))
    (u := fun t x => (f t).pair_q x.1 x.2)
    ((c.bill.mul .two).congr (fun _ _ => div_mul_cancel₀ _ two_ne_zero)) c.base.pair_low
    (fun _ ht => dropV (c.s ht).cq) (Pass.near hm hd) (by rarith [c.n]) (by rarith [c.n])

theorem pair_arc (hm : High (r.pitch/3) μ) :
    Arc (fun t => (f t).pair_q μ (a t)) := by
  have i := c.inv hm .zero
  simp only [add_zero] at i
  exact arc_pair i c.q

theorem charge : Arc (fun t => (f t).charge (a t)) :=
  Level.two.quotient (c.pair_arc .zero) (.const 2)

theorem tilt_at (hd : High (r.pitch/3) d) (z : d.1 = 0) :
    Arc (fun t => (f t).tilt (a t+d)) := by
  have e t : (a t).1 = (a t+d).1 := by rw [Prod.fst_add,z,add_zero]
  have i := c.inv .zero hd
  exact (c.pair_level .zero hd).quotient
    (arc_pair i (c.p.congr fun t _ => congrArg (f t).p (e t)))
    (arc_pair i (c.q.congr fun t _ => congrArg (f t).q (e t)))

theorem tilt : Arc (fun t => (f t).tilt (a t)) := by
  simpa only [add_zero] using c.tilt_at .zero rfl

theorem rate : Arc (fun t => (f t).rate (a t)) := by
  refine arc_of_hasDifZ (fun _ ht =>
    ((slice (c.s ht).tilt).hol.at_disc mem_disc_self).hasDifZ (0,1)) ?_
  filter_upwards [eventually_high_nhdsZ (x := (0:K)) (r.pitch/3)] with s hs
  rw [sub_zero] at hs
  rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  exact c.tilt_at (.pair .zero hs) rfl

theorem gain : Arc (fun t => (f t).gain (a t)) :=
  c.fare.quotient c.charge c.rate

end Stop

namespace Stop
variable (c : Stop h r f a)
include c

theorem half : r.pitch/3 ≤ r.pitch/2 := by rarith [c.slack,c.n]
theorem lt : r.pitch/3 < r.pitch := by rarith [c.slack,c.n]

variable [ArcTheory]

theorem mist (hm : High (r.pitch/3) μ) {d} (hd : Arc d)
    (hs : ∀ t ∈ delta, High (r.pitch/2) (d t)) :
    Arc (fun t => (f t).mist μ (a t+d t) - (f t).hit 0 (a t)) := by
  have small t ht := (hs t ht).mono c.half
  refine (arc_diag (fun t u => (f t).hit μ (a t+d u) - (f t).hit 0 (a t)) ?_
    (fun _ ht => c.hit (small _ ht) hm)).congr ?_
  · intro t ht
    exact ((c.s ht).hit_inc.hol.arc ((Arc.const μ).pair ((Arc.const _).add hd))
      (fun _ hu => (Pass.near hm (small _ hu) t).weaken c.third)).sub (.const _)
  · intro t ht
    dsimp only
    rw [Shot.mist, ((c.work ht).near (.add ((small t ht).mono c.third))).light, mul_one]

theorem slide [ElemTheory] {ν} (hm : Price r.pitch μ) (hn : Price r.pitch ν) :
    Arc (fun t => (f t).slide μ ν (a t)) := by
  refine arc_slide (fun _ ht => ⟨c.s ht,hm,hn⟩) (c.inv_core c.core_det) ?_
  intro d hd hs
  simpa only [add_zero, sub_sub_sub_cancel_right] using (c.mist (hn.high c.lt) hd hs).sub
    (c.mist (hm.high c.lt) (.const 0) (fun _ _ => .zero))

theorem tile_slide {d} (hd : Arc d) (hs : ∀ t ∈ delta, High (r.pitch/2) (d t)) :
    Arc (fun t => (f t).tile ((a t).1 + d t) - (f t).tile (a t).1) :=
  arc_diag (fun t u => (f t).tile ((a t).1 + d u) - (f t).tile (a t).1)
    (fun _ ht => ((c.s ht).tile_inc.hol.arc ((Arc.const _).add hd)
      (fun _ hu => Near.add ((hs _ hu).mono (c.third.trans c.half)))).sub (.const _))
    (fun _ ht => c.tile ((hs _ ht).mono c.half))

end Stop

/-! ## Quadrature along a route

Even when the route is not holomorphic in the path parameter,
the weight and values on each section may be. A substitution for
each individual quadrature relies only on differentiation and
liftability (not monotonicity) of the route on each ruling.
-/

abbrev sectionAt (a : K → Coord K) (σ : K → K → K) (j t : K) : Coord K :=
  ((a t).1, σ t j)

variable {σ ds : K → K → K}

section
variable {A R : Type} [AddCommGroup A] [Prices A] [Module K A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

def RecipeOK (w : K → A) (u : A) : Prop :=
  LiftsOn w (boxZ 0 1).set ∧ (∫ᶻ j in 0..1, w j) = u

variable [ArcTheory] [IntegrationTheory]

theorem integrate_ok (b : Route a σ ds) (ht : t ∈ delta) {g : Shot K}
    (c : Halo h r g μ (a t)) {u w : K → Coord K → A} (lu : Stored h r g u)
    (lw : Stored h r g w)
    (d : ∀ x, Halo h r g μ x → HolAt (u μ) x ∧ HasDifZ (u μ) x (0,1) (w μ x))
    (z : u μ ((a t).1, 0) = 0) :
    RecipeOK (fun j => ds t j • w μ (sectionAt a σ j t)) (u μ (a t)) := by
  let F := fun j => u μ (sectionAt a σ j t)
  have e₀ : F 0 = 0 := by simp [F,sectionAt,b.start ht,z]
  have e₁ : F 1 = u μ (a t) := by simp [F,sectionAt,b.finish ht]
  have k {j} (hj : j ∈ Icc (0:K) 1) : Halo h r g μ (sectionAt a σ j t) :=
    c.before (b.into ht hj)
  have lf : LiftsOn F (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (lu.line μ (a t).1).comp (b.lifts ht) fun _ => k
  have lp : LiftsOn (fun j => ds t j • w μ (sectionAt a σ j t)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (b.lifts_ds ht).smul ((lw.line μ (a t).1).comp (b.lifts ht) fun _ => k)
  refine ⟨by rwa [boxZ_set_k], (integralZ_eq_sub lf lp ?_).trans (by rw [e₀,e₁,sub_zero])⟩
  intro j hj
  rw [uIoo_of_lt zero_lt_one] at hj
  obtain ⟨hol,v⟩ := d _ (k (Ioo_subset_Icc_self hj))
  refine (((HasDifZ.const (a t).1).pair (b.deriv ht hj)).comp hol).congr_value ?_
  simpa only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one] using (v.dir_smul (ds t j)).difZ

omit [ArcTheory] in
theorem fromRecipe (b : Route a σ ds) {u : K → A} {w : K → Coord K → A}
    (hu : ∀ t ∈ delta, RecipeOK (fun j => ds t j • w t (sectionAt a σ j t)) (u t))
    (hw : ∀ j ∈ Icc (0:K) 1, Arc (fun t => w t (sectionAt a σ j t))) : Arc u := by
  refine (arc_integralZ_finite ?_ (fun _ ht => (hu _ ht).1)).congr (fun _ ht => (hu _ ht).2)
  rw [boxZ_set_k, uIcc_of_le zero_le_one]
  exact fun _ hj => (b.weight hj).smul (hw _ hj)

end

section

private theorem flat {A R : Type} [AddCommGroup A] [Prices A] [Module K A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] (v : K → A) :
    integralZ (boxZ 0 0) v = 0 := calc
  _ = ∫ᶻ _ : K in 0..0, v 0 := by apply integralZ_congr; rw [boxZ_set_k]; simp
  _ = _ := by rw [integralZ_const, boxZ_mass_k, sub_self, zero_smul]

variable [ArcTheory] [TransferTheory] [FilterTheory]
  [GenericTheory] [IntegrationTheory] [RenderIntegrationTheory]

theorem Pass.plane_ok (c : Pass h r f a)
    (b : Route a σ ds) (hm : High (r.pitch/3) μ) (ht : t ∈ delta) :
    RecipeOK (fun j => ds t j • (f t).planeD μ (sectionAt a σ j t)) ((f t).plane μ (a t)) := by
  have q := (c.work ht).solo
  have ht' := c.halo hm .zero ht
  rw [add_zero] at ht'
  refine integrate_ok b ht ht' ?_ q.store_planeD ?_ (flat _)
  · obtain ⟨F,hF⟩ := q.render
    exact fun ν => ⟨Recipe.plane F (rep ν), fun _ k _ ha => View.plane ⟨q,hF⟩ k ha (.rep _)⟩
  · exact fun _ k => ⟨((dropV k.spot.plane).hol.at_disc (Near.pair
      (.zero (hm.mono (by rarith [c.n,c.slack]))) .self)).comp
        ((HolAt.const _).pair .id), k.d_plane⟩

theorem Pass.angle_ok [ElemTheory] (c : Pass h r f a)
    (b : Route a σ ds) (hm : High (r.pitch/3) μ) (ht : t ∈ delta) :
    RecipeOK (fun j => ds t j • (f t).spin μ (sectionAt a σ j t)) ((f t).angle μ (a t)) := by
  have q := (c.work ht).solo
  have ht' := c.halo hm .zero ht
  rw [add_zero] at ht'
  refine integrate_ok b ht ht' ?_ q.store_spin ?_ (flat _)
  · obtain ⟨F,hF⟩ := q.render
    exact fun ν => ⟨Recipe.angle F (rep ν), fun _ k _ ha => View.angle ⟨q,hF⟩ k ha (.rep _)⟩
  · exact fun _ k => ⟨((dropV k.spot.angle).hol.at_disc (Near.pair
      (.zero (hm.mono (by rarith [c.n,c.slack]))) .self)).comp
        ((HolAt.const _).pair .id), k.d_angle⟩

end

theorem level_section (e : Level (fun t => (f t).opt 0 (a t) 0)) (j) :
    Level (fun t => (f t).opt 0 (sectionAt a σ j t) 0) :=
  e.congr fun _ _ => difZ_congr_line (Filter.Eventually.of_forall fun _ => rfl)

theorem section_finish (b : Route a σ ds) (ht : t ∈ delta) :
    sectionAt a σ 1 t = a t := by simp [sectionAt, b.finish ht]

theorem Crossing.finish (c : Crossing h r f (sectionAt a σ 1))
    (b : Route a σ ds) : Crossing h r f a where
  hit hd hm := (c.hit hd hm).congr fun _ ht => by dsimp only; rw [section_finish b ht]
  g hd hm := (c.g hd hm).congr fun _ ht => by dsimp only; rw [section_finish b ht]
  tile := c.tile
  u := c.u
  work ht := section_finish b ht ▸ c.work ht
  optic := c.optic.congr fun _ ht => by rw [section_finish b ht]
  det := c.det.congr fun _ ht => by rw [section_finish b ht]
  diag := c.diag.congr fun _ ht => by rw [section_finish b ht]

/-! ## A criterion paying explicitly for screen conditioning

If the weighted screen probes are stable with a suitable budget, we
don't need separate hypotheses on accumulated angles. The angle
estimate here pays for movement, not absolute size (absolute would
require more).
-/

theorem Condition.root_inv [ArcTheory] [ElemTheory] {w} {G} (c : Condition w G) :
    Price (-27*w) (root G)⁻¹ := by
  have i := c.fair_root.price.matrix_invZ c.root_det
  rw [Fintype.card_fin,Nat.cast_ofNat] at i
  exact i.mono (by rarith)

private theorem level_aux {p} {g : K → K} (hl : Low p (g 0))
    (hd : ∀ t ∈ delta, High p (g t - g 0)) : Level g :=
  let ⟨q,i⟩ := exists_exact hl.ne_zero
  Level.perturb (f := fun _ => g 0) ⟨q,fun _ _ => i⟩ hl hd

structure Still (h : ℝ) (r : Gear) (f : K → Shot K) (a : K → Coord K) (w : ℝ) (u : K → K) :
    Prop where
  pass : Pass h r f a
  nonneg : 0 ≤ w
  stable : Stable w f a u

namespace Still
variable [ArcTheory] {w : ℝ} {u : K → K} (c : Still h r f a w u)
include c

omit [ArcTheory] in
theorem health : Condition w ((f 0).screen 0 (a 0)) :=
  let k := c.pass.base.condition
  ⟨c.nonneg,k.symm,k.det_pos,k.diag_pos,
    c.stable.screen _ zero_mem_delta, c.stable.inv _ zero_mem_delta⟩

theorem motion (ht : t ∈ delta) :
    Near (100*w) ((f 0).screen 0 (a 0)) ((f t).screen 0 (a t)) :=
  c.pass.base_screen.high_sub_zero c.stable.diff_screen ht

theorem crossing : Crossing h r f a := by
  have i := (FairZ.id c.nonneg c.health.price).det
  rw [Fintype.card_fin, Nat.cast_ofNat] at i
  exact
    { toPass := c.pass
      det := level_aux c.health.det (fun _ ht =>
        (i.high_sub ((c.motion ht).weaken (by rarith [c.nonneg])) (c.motion ht).hi).mono
          (by rarith [c.nonneg]))
      diag := level_aux c.health.diag (fun _ ht =>
        ((c.motion ht).hi.entry 0 0).mono (by rarith [c.nonneg])) }

variable [ElemTheory]

theorem root_change (ht : t ∈ delta) :
    Price 0 ((root ((f 0).screen 0 (a 0)))⁻¹ * root ((f t).screen 0 (a t))) := by
  have m := c.motion ht
  have i := c.health.fair_root.high_sub (m.weaken (by rarith [c.nonneg])) m.hi
  have j := c.health.root_inv.mul i.price
  rw [mul_sub, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr c.health.root_det.ne_zero)] at j
  simpa only [sub_add_cancel] using (j.mono (by rarith [c.nonneg])).add Price.one

theorem weighted (ht : t ∈ delta) :
    Price 0 (u t • (f t).spin 0 (a t) - u 0 • (f 0).spin 0 (a 0)) := by
  have i := c.health.fair_omega (c.stable.rate _ zero_mem_delta)
  have m := (c.motion ht).pair (mem_disc.mpr
    ((c.pass.ds .zero).high_sub_zero c.stable.diff_rate ht))
  have j := i.high_sub (m.weaken (by rarith [c.nonneg])) m.hi
  let x := (f 0).spin 0 (a 0)
  refine Price.sub_trans (b := u t • x) ?_ ?_
  · rw [←smul_sub]
    exact ((c.stable.weight _ ht).smul j.price).mono (by rarith [c.nonneg])
  · change Price 0 (_ - u 0 • x)
    rw [←sub_smul]
    exact ((c.stable.diff_weight _ ht).smul i.price).mono (by rarith [c.nonneg])

end Still

theorem Precise.upgrade [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [GenericTheory] [IntegrationTheory] [RenderIntegrationTheory]
    (p : Precise r f a) (q : ∀ t ∈ delta, Solo h r (f t)) : Along r f a := by
  obtain ⟨σ,ds,b,w,n,e⟩ := p.route
  have k {j} (hj : j ∈ Icc (0:K) 1) :
      Still h r f (sectionAt a σ j) w (fun t => ds t j) :=
    ⟨{ toFollows' := (e j hj).1
       work := fun ht => ((q _ ht).work (p.ink ht)).before (b.into ht hj)
       tile := p.tile
       u := p.u
       optic := level_section p.opt j },
     n, (e j hj).2⟩
  have l := k (right_mem_Icc.mpr zero_le_one)
  have c : Stop h r f a :=
    ⟨l.crossing.finish b, p.q,p.p,p.core,p.charge,p.rate⟩
  have ratio : Steady (fun t => (f t).ratio (a t)) ∧
      ∀ t ∈ delta, High r.cap ((f t).ratio (a t) - (f 0).ratio (a 0)) := by
    rcases p.ratio with ⟨z,i⟩ | i
    · have g := c.ratio c.core_det
      rw [z]
      exact ⟨Level.steady ⟨0,i⟩ g, fun _ ht =>
        g.high_sub (fun _ ht => (i _ ht).price) ht zero_mem_delta⟩
    · exact i
  refine
    { tau := p.tau
      port := p.port
      ink := p.ink
      route := ⟨σ,ds,b,fun _ hj => (k hj).crossing.follows⟩
      tile := p.tile
      u := p.u
      q := p.q
      p := p.p
      angle := ?_
      root_change := fun ht => by
        simpa only [section_finish b ht, section_finish b zero_mem_delta] using l.root_change ht
      opt := c.optic.steady (by simpa only [add_zero] using (c.opt .zero .zero).apply 0)
      core := c.core_det.steady c.core.detZ
      charge := c.bill.steady c.charge
      rate := c.fare.steady c.rate
      ratio_steady := ratio.1
      ratio := ratio.2 _ }
  intro t ht
  have e₁ := c.angle_ok b .zero ht
  have e₀ := c.angle_ok b .zero zero_mem_delta
  rw [←e₁.2, ←e₀.2, ←integralZ_sub, ←zero_add (0:ℝ)]
  refine price_integralZ_finite (by rw [boxZ_mass_k, sub_zero]; exact Price.one)
    (e₁.1.sub e₀.1) ?_
  rw [boxZ_set_k, uIcc_of_le zero_le_one]
  exact fun _ hj => (k hj).weighted ht

/-! ## The probes

Assemble full sharper arcs at an endpoint by using crossing
tests at all sections along a route.
-/

structure Scene (h : ℝ) (r : Gear) (f : K → Shot K) (a : K → Coord K) : Prop extends
    Stop h r f a where
  along : Along r f a
  route : ∃ σ ds, Route a σ ds ∧
    ∀ j ∈ Icc (0:K) 1, Crossing h r f (sectionAt a σ j)

theorem Along.scene (p : Along r f a) (q : ∀ t ∈ delta, Solo h r (f t)) : Scene h r f a := by
  obtain ⟨σ,ds,b,e⟩ := p.route
  have k (j) (hj : j ∈ Icc (0:K) 1) : Crossing h r f (sectionAt a σ j) :=
    { hit := (e j hj).hit
      g := (e j hj).g
      work := fun ht => ((q _ ht).work (p.ink ht)).before (b.into ht hj)
      tile := p.tile
      u := p.u
      optic := level_section p.opt.toLevel j
      det := (e j hj).det.toLevel
      diag := (e j hj).diagonal.toLevel }
  exact ⟨⟨(k _ (right_mem_Icc.mpr zero_le_one)).finish b, p.q, p.p,
    p.core.toLevel, p.charge.toLevel,p.rate.toLevel⟩, p, σ,ds,b,k⟩

namespace Scene

variable (c : Scene h r f a)
include c

theorem ray (ht : t ∈ delta) : (f t).ray = (f 0).ray :=
  funext fun _ => by rw [Shot.ray, Shot.ray, c.along.tau ht, c.along.port ht]

variable [IntegrationTheory]

theorem launch (z) : Price r.pitch ((f 0).ray z) :=
  c.base.meet.ray_price z

theorem reach (z) : High (r.pitch/3) ((f 0).ray z) :=
  (c.launch z).high c.lt

section
variable [ArcTheory] [ElemTheory]

theorem skew (z) : Arc (fun t => (f t).skew z (a t)) :=
  (c.slide (c.launch z) .zero).congr fun _ ht => by dsimp only; rw [Shot.skew,c.ray ht]

theorem unskew (z) : Arc (fun t => (f t).unskew z (a t)) :=
  (c.slide .zero (c.launch z)).congr fun _ ht => by dsimp only; rw [Shot.unskew,c.ray ht]

theorem drift (z) : Arc (fun t => (f t).drift z (a t)) :=
  ((c.tile_slide (c.unskew z).fst (fun _ ht =>
    ((c.s ht).backward z).high.fst)).neg.mul (.const (f 0).tau⁻¹)).congr fun _ ht => by
    dsimp only
    rw [Shot.drift, theta, theta, c.along.tau ht, ←sub_div, neg_sub, div_eq_mul_inv]
    rfl

theorem drift_small (z) (ht : t ∈ delta) :
    High r.cap ((f t).drift z (a t) - (f 0).drift z (a 0)) := by
  have v := c.base.good.valid
  have w : r.cap < r.pitch-r.b := by rarith [v.cap_le,v.cap_nonneg,v.lt_pitch]
  refine (((c.work ht).drift z).high w).sub_trans ?_
  refine High.sub_trans ?_ (((c.work zero_mem_delta).drift z).high w).sub_symm
  rw [c.along.port ht, ←sub_mul, sub_sub_sub_cancel_right]
  simpa only [add_zero] using (c.along.ratio ht).mul_price (c.base.meet.fold_price z)

variable {z : K}

theorem w_jac (hz : z ∈ r.portal) :
    Arc (fun t => (f t).wing.jac z (a t)) :=
  (c.jac (c.reach z) .zero).congr fun _ ht => by
    dsimp only; rw [add_zero,(c.work ht).jac hz,c.ray ht]

theorem det_level (hz : z ∈ r.portal) :
    Level (fun t => ((f t).wing.jac z (a t)).det) :=
  (c.shift (x := fun t => (0,a t)) (y := fun t => ((f 0).ray z,a t))
    (u := fun t x => ((f t).jac x.1 x.2).det)
    ((c.along.ratio_steady.toLevel.mul c.core_det).congr fun _ ht =>
      div_mul_cancel₀ _ (c.s ht).center.core_low.ne_zero) c.base.jac_low
    (fun _ ht => dropV (c.s ht).jac_det)
    (fun _ => Near.pair (.zero (c.reach z)) .self)
    (by rarith [c.n]) (by rarith [c.n])).congr fun _ ht => by
      rw [(c.work ht).jac hz,c.ray ht]

theorem w_cq (hz : z ∈ r.portal) :
    Steady (fun t => pair ((f t).wing.screen (f t).g 0 z (a t))⁻¹ ((f t).q (a t).1)) := by
  have i := c.pair_level (c.reach z) .zero
  simp only [add_zero] at i
  have e t (ht : t ∈ delta) : (f t).pair_q ((f 0).ray z) (a t) =
      pair ((f t).wing.screen (f t).g 0 z (a t))⁻¹ ((f t).q (a t).1) := by
    rw [(c.work ht).screen hz,c.ray ht]
  exact (i.congr e).steady ((c.pair_arc (c.reach z)).congr e)

omit [ElemTheory] in
theorem w_opt (hz : z ∈ r.portal) :
    Arc (fun t => (f t).wing.opt z (a t)) :=
  (c.opt (c.reach z) .zero).congr fun _ ht => by
    dsimp only; rw [add_zero,(c.work ht).opt hz,c.ray ht]

omit [ElemTheory] in
theorem w_first (hz : z ∈ r.portal) :
    Steady (fun t => (f t).wing.opt z (a t) 0) :=
  Level.steady ((c.first (c.reach z) .zero).congr fun _ ht => by
    rw [add_zero,(c.work ht).opt hz,c.ray ht]) ((c.w_opt hz).apply 0)

end
end Scene

theorem rot_price (x : K) : Price 0 (rot x) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Price.cos x
  · exact (Price.sin x).neg
  · exact Price.sin x
  · exact Price.cos x

theorem rot_arc [ElemTheory] {x : K → K} (hx : Arc x)
    (hp : ∀ t ∈ delta, Price 0 (x t - x 0)) : Arc (fun t => rot (x t)) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact hx.cos hp
  · exact (hx.sin hp).neg
  · exact hx.sin hp
  · exact hx.cos hp

theorem Condition.via {w G} {A B : M2} (c : Condition w G)
    (ha : Price 0 (A⁻¹ * root G)) (hb : Price 0 ((root G)⁻¹ * B)) :
    Price 0 (A⁻¹ * B) := by
  have i := ha.mul hb
  rwa [mul_assoc, ←mul_assoc (root G), Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr c.root_det.ne_zero), one_mul, add_zero] at i

theorem Condition.poll [ArcTheory] [ElemTheory] {w G} {A : M2} (c : Condition w G)
    (e : Price (27*w) (A - root G)) : Price 0 ((root G)⁻¹ * A) := by
  have i := c.root_inv.mul e
  rw [mul_sub, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr c.root_det.ne_zero)] at i
  simpa only [sub_add_cancel] using (i.mono (by rarith)).add Price.one

namespace Scene
variable (c : Scene h r f a)
include c

theorem budget : 27*h ≤ r.pitch-r.b := by
  rarith [c.n,c.base.good.valid.lt_pitch,c.base.good.room]

variable [ArcTheory] [IntegrationTheory] [ElemTheory]

theorem drift_root (z) (ht : t ∈ delta) :
    Price (27*h) (root ((f t).screen ((f t).ray z) (a t)) - root ((f t).screen 0 (a t))) := by
  have i := ((c.work ht).solo.span (dropV (c.s ht).root) (by rarith [c.n]) z).2
  rw [(c.work ht).meet.ray_zero] at i
  exact i.mono c.budget

theorem root_pass (z) (ht : t ∈ delta) :
    Price 0 ((root ((f 0).screen ((f 0).ray z) (a 0)))⁻¹ *
      root ((f t).screen ((f t).ray z) (a t))) :=
  c.base.condition.via
    ((c.base.orbit z).condition.poll ((c.drift_root z zero_mem_delta).sub_symm.mono (by
      rarith [min_le_right r.η h])))
    ((c.s ht).condition.via (c.along.root_change ht)
      ((c.s ht).condition.poll (c.drift_root z ht)))

theorem pol_pass (z) (ht : t ∈ delta) :
    Price 0 (((f 0).wing.pol z (a 0))⁻¹ * (f t).wing.pol z (a t)) := by
  rw [(c.work zero_mem_delta).pol, (c.work ht).pol, dyad, dyad, Matrix.mul_inv_rev,
    Matrix.inv_eq_left_inv (rot_orth _), mul_assoc, ←mul_assoc _ (root _)]
  exact ((rot_price _).transposeZ.mul ((c.root_pass z ht).mul (rot_price _))).mono (by rarith)

variable [TransferTheory] [FilterTheory] [GenericTheory]

theorem drift_angle (z) (ht : t ∈ delta) :
    Price 0 ((f t).angle ((f 0).ray z) (a t) - (f t).angle 0 (a t)) := by
  have i := ((c.work ht).solo.span (dropV (c.s ht).angle) (by rarith [c.n]) z).2
  rw [(c.work ht).meet.ray_zero, c.ray ht] at i
  exact i.mono (by rarith [c.budget,c.n])

variable [RenderIntegrationTheory]

theorem pol (z) : Arc (fun t => (f t).wing.pol z (a t)) := by
  obtain ⟨σ,ds,b,e⟩ := c.route
  have hm := c.reach z
  have x : Arc (fun t => (f t).angle ((f 0).ray z) (a t)) :=
    fromRecipe b (w := fun t => (f t).spin ((f 0).ray z))
      (fun _ => c.angle_ok b hm) (fun _ hj => ((e _ hj).compass hm).2)
  refine ((c.compass hm).1.matMulZ (rot_arc x.neg ?_)).congr ?_
  · intro t ht
    rw [neg_sub_neg]
    exact ((c.drift_angle z ht).sub_trans ((c.along.angle ht).sub_trans
      (c.drift_angle z zero_mem_delta).sub_symm)).sub_symm
  · intro t ht
    dsimp only
    rw [(c.work ht).pol, dyad,c.ray ht]

theorem pol_move (z) (ht : t ∈ delta) :
    High 0 (((f 0).wing.pol z (a 0))⁻¹ * (f t).wing.pol z (a t) - 1) := by
  have e : ((f 0).wing.pol z (a 0))⁻¹ * (f 0).wing.pol z (a 0) = 1 := by
    rw [(c.work zero_mem_delta).pol, dyad, Matrix.mul_inv_rev, mul_assoc,
      ←mul_assoc _ (root _), Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr (c.base.orbit z).condition.root_det.ne_zero),
      one_mul, Matrix.inv_eq_left_inv (rot_orth _), rot_orth]
  rw [←e]
  exact ((Arc.const _).matMulZ (c.pol z)).high_sub (fun _ => c.pol_pass z) ht zero_mem_delta

omit [ElemTheory] in
theorem w (z) : Arc (fun t => (f t).wing.w z (a t)) := by
  obtain ⟨σ,ds,b,e⟩ := c.route
  have x : Arc (fun t => (f t).plane ((f 0).ray z) (a t)) :=
    fromRecipe b (w := fun t => (f t).planeD ((f 0).ray z))
      (fun _ => c.plane_ok b (c.reach z)) (fun _ hj => (e _ hj).planeD (c.reach z))
  exact x.congr fun _ ht => by dsimp only; rw [(c.work ht).w,c.ray ht]

theorem probes [Fiddle.Theory] : Probes r f (fun t => (f t).wing) a := by
  have g : Arc (fun t => (f t).wing.warp.g ((f t).wing.warp.bend (a t))) :=
    (arc_pair (c.w 0) c.q).congr (fun _ ht => (c.work ht).formulas.g.symm)
  refine
    { core := c.core
      slope := c.tilt.congr fun _ ht => (c.work ht).formulas.slope.symm
      g := g
      leg := ((c.tilt.mul g).sub (arc_pair (c.w 0) c.p)).congr
        (fun _ ht => (c.work ht).formulas.leg.symm)
      gain := c.gain.congr fun _ ht => (c.work ht).formulas.gain.symm
      stretch := (c.fare.inv c.rate).congr fun _ ht => (c.work ht).formulas.stretch.symm
      theta := ?_
      u := ?_
      skew := c.skew
      unskew := c.unskew
      drift := c.drift
      drift_small := fun z _ ht => c.drift_small z ht
      primitive := c.w
      pol := c.pol
      pol_move := fun z _ ht => c.pol_move z ht
      jac := c.w_jac
      cq := c.w_cq
      jac_det := fun hz => (c.det_level hz).steady (c.w_jac hz).detZ
      opt := c.w_opt
      first := c.w_first }
  · intro d
    exact ((c.d_tile .zero d).mul (.const (f 0).tau⁻¹)).congr fun _ ht => by
      dsimp only; rw [add_zero,(c.work ht).solo.d_theta,c.along.tau ht,div_eq_mul_inv]
  · intro z d
    exact (c.d_u (c.reach z) (difZ (f 0).ray z d.1,d.2)).congr fun _ ht => by
      dsimp only; rw [(c.s ht).d_u,c.ray ht]

end Scene
end Shot
end

open ADS Lens ADS.ZoomCalc

theorem preciseTheory
    [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [GenericTheory] [IntegrationTheory] [RenderIntegrationTheory] :
    PreciseTheory where
  along := Shot.Precise.upgrade
  separation p q :=
    let c := p.scene q
    c.separation c.core_det

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Lens.preciseTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens
