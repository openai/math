module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Charges
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Coordinates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveReindex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Width of calculations on ink corridors

Throughout we charge a fee for joint Hol estimates and Prices
(`FairZ`); unbounded quantities such as position are estimated
relative to their value at one point. The estimates below cover
the basic computations through integration of the spin coefficient.
All widths allow the spatial labels and spectator to vary on a
common disc; evaluations on the prefix of a ray, from affine time
zero to its marked point, have the same estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Stave Wing ZoomCalc Ultra Set
open scoped Matrix

variable [Zoom]

section

omit [Zoom]
variable {A B : Type} [Prices A] [Prices B] {p q : ℝ}

abbrev Near [Sub A] (p : ℝ) (x y : A) := y ∈ disc p x

namespace Near

section
variable [Sub A] [Sub B] {x y : A} {a b : B} {w z : A × B}

theorem hi (h : Near p x y) : High p (y-x) := h
theorem weaken (h : Near q x y) (hp : p ≤ q) : Near p x y := h.hi.mono hp
theorem fst (h : Near p z w) : Near p z.1 w.1 := h.hi.fst
theorem snd (h : Near p z w) : Near p z.2 w.2 := h.hi.snd

theorem pair (h : Near p x y) (g : Near p a b) : Near p (x, a) (y, b) :=
  h.hi.pair g.hi

end

variable [AddCommGroup A] {x y : A}
theorem zero (hx : High p x) : Near p 0 x := mem_disc.mpr (by rwa [sub_zero])
theorem high (hx : Near p 0 x) : High p x := sub_zero x ▸ hx.hi
theorem add (hd : High p y) : Near p x (x+y) := mem_disc.mpr (by rwa [add_sub_cancel_left])
theorem self [PriceGroup A] : Near p x x := mem_disc_self

end Near
end

attribute [local irreducible] High Low Hol

namespace Shot
open scoped KArith RealArith
variable {ρ : Type}
local notation "V" => (ρ → K)
local notation "B" => (V × Coord K)
local notation "D" => (K × B)
variable {h : ℝ} {r : Gear} {f : (ρ → K) → Shot K}

namespace Quality

theorem b0 (q : Quality h r f) : 0 ≤ r.b :=
  q.valid.η_nonneg.trans q.valid.η_le

section Reindex
variable [ArcTheory] [Finite ρ] {ρ' : Type} [Finite ρ'] {π : (ρ' → K) → (ρ → K)}

private theorem rates_comp (q : Quality h r f) (p : Mild π)
    {v a} (ha : (f (π v)).Filled a) : Rates h r (f ∘ π) v a where
  knit hl := p.prodLeft.rate q.knit (v, a.1) ((q.rates ha).knit hl)
  fine hl := p.prodLeft.rate q.fine (v, a.1) ((q.rates ha).fine hl)
  tile := p.prodLeft.rate q.tile (v, a.1) (q.rates ha).tile
  hit {μ} _ hμ := p.prodLeft.prodRight.rateAt (μ, v, a)
    ((q.hol_hit ha).at_disc (Near.pair (.zero hμ) .self)) ((q.rates ha).hit hμ)
  u {μ} _ hμ := p.prodLeft.prodRight.rateAt (μ, v, a.1)
    ((q.hol_u _ _).at_disc (Near.pair (.zero hμ) .self)) ((q.rates ha).u hμ)

theorem trace_spec (q : Quality h r f) (p : Mild π) :
    Quality h r (f ∘ π) where
  valid := q.valid
  nonneg := q.nonneg
  room := q.room
  tau _ _ := q.tau _ _
  port _ _ := q.port _ _
  meets _ := q.meets _
  chart := q.chart.comp p q.b0
  shine := p.prodLeft.pre q.b0 q.shine
  canvas := p.prodLeft.pre q.b0 q.canvas
  hinge := p.prodLeft.pre q.b0 q.hinge
  knit := p.prodLeft.pre q.b0 q.knit
  fine := p.prodLeft.pre q.b0 q.fine
  plus := p.prodLeft.pre q.nonneg q.plus
  minus := p.prodLeft.pre q.nonneg q.minus
  q := p.prodLeft.pre q.nonneg q.q
  p := p.prodLeft.pre q.nonneg q.p
  ink := p.prodLeft.pre q.nonneg q.ink
  tile := p.prodLeft.pre q.nonneg q.tile
  lifts_g := p.prodLeft.uniform.lifts.post q.lifts_g
  lifts_hit := q.lifts_hit.comp
    (p.prodLeft.prodRight.uniform.lifts.mono (subset_univ _)) (fun _ hx => hx)
  lifts_u := q.lifts_u.comp
    (p.prodLeft.prodRight.uniform.lifts.mono (subset_univ _)) (fun _ hx => hx)
  hol_g ha := (q.hol_g ha).comp ((p.prodLeft.prodRight.uniform.mono' q.nonneg).hol _)
    (p.prodLeft.prodRight.maps_disc q.nonneg _)
  hol_hit ha := (q.hol_hit ha).comp ((p.prodLeft.prodRight.uniform.mono' q.nonneg).hol _)
    (p.prodLeft.prodRight.maps_disc q.nonneg _)
  hol_u _ _ := (q.hol_u _ _).comp ((p.prodLeft.prodRight.uniform.mono' q.nonneg).hol _)
    (p.prodLeft.prodRight.maps_disc q.nonneg _)
  rates ha := q.rates_comp p ha

theorem snapshot (q : Quality h r f) (v : V) : Solo h r (f v) :=
  q.trace_spec (.const v)

end Reindex
end Quality

/-- A marked filled point in a qualified family. -/
structure Site (h : ℝ) (r : Gear) (f : V → Shot K) (x : B) : Prop where
  good : Quality h r f
  ink : (f x.1).Filled x.2

abbrev Spot (h : ℝ) (r : Gear) (g : Shot K) (a : Coord K) :=
  Site h r (fun _ : Empty → K => g) (0, a)

theorem Solo.spot {g : Shot K} (q : Solo h r g) {a} (ha : g.Filled a) :
    Spot h r g a := ⟨q, ha⟩

namespace Site

variable {x : (ρ → K) × Coord K}

theorem meet (s : Site h r f x) : (f x.1).Meets h r := s.good.meets _
theorem center (s : Site h r f x) : (f x.1).Center h r x.2 := s.meet.center s.ink
theorem patch (s : Site h r f x) : (f x.1).Patch h x.2 := s.meet.patch s.ink
theorem nonneg (s : Site h r f x) : 0 ≤ h := s.good.nonneg

theorem before (s : Site h r f x) {t} (ht : t ∈ uIcc 0 x.2.2) :
    Site h r f (x.1, x.2.1, t) :=
  let ⟨_, hc, h⟩ := s.ink
  ⟨s.good, _, hc, h.trans (s.meet.aperture.stretch _ ht)⟩

theorem extent (s : Site h r f x) : Price (-h) x.2.2 :=
  s.meet.aperture.extent s.ink

end Site

theorem bright_of_tenth {a} (ha : 1/10 ≤ a) : Bright a :=
  ⟨1/10, by karith, by rwa [map_div₀, map_one, map_ofNat]⟩

theorem bright_pos {a} (ha : Bright a) : 0 < a :=
  let ⟨_, hc, h⟩ := ha
  lt_of_lt_of_le (by simpa using K.real_strictMono hc) h

theorem bright_shift {a b} (ha : Bright a) (hd : High 0 (b-a)) : Bright b := by
  obtain ⟨c, hc, h⟩ := ha
  refine ⟨c/2, half_pos hc, ?_⟩
  have ho : 0 < K.real (c/2) := by simpa using K.real_strictMono (half_pos hc)
  have he := hd.abs_lt (ExactPrice.real (half_pos hc).ne').low
  rw [abs_of_pos ho, abs_lt] at he
  simp only [map_div₀, map_ofNat] at he ⊢
  karith [he.1, h]

theorem filled_nine {g : Shot K} {a} (ha : 9/10 ≤ g.ink a) : g.Filled a :=
  bright_of_tenth ((by karith : (1:K)/10 ≤ 9/10).trans ha)

theorem price01 {a : K} (ha : a ∈ Icc 0 1) : Price 0 a :=
  Price.one.of_le ha.1 ha.2

theorem Quality.ink_fair (q : Quality h r f) (x : B) :
    FairZ h x (fun y => (f y.1).ink y.2) :=
  ⟨q.nonneg, q.ink.hol x, fun _ _ =>
    (price01 ((q.meets _).aperture.ink _)).mono (neg_nonpos.mpr q.nonneg)⟩

variable [ArcTheory] [Finite ρ] {x y : (ρ → K) × Coord K}

theorem Quality.ink_high (q : Quality h r f) (hy : Near h x y) :
    High 0 ((f y.1).ink y.2 - (f x.1).ink x.2) :=
  ((q.ink.hol x).high_sub_disc
    (fun _ _ => price01 ((q.meets _).aperture.ink _)) hy mem_disc_self hy.hi).mono (by rarith)

namespace Site

theorem near (s : Site h r f x) (hy : Near h x y) : Site h r f y :=
  ⟨s.good, bright_shift s.ink (s.good.ink_high hy)⟩

end Site

/-! ## Increment estimates -/

section

variable {X A : Type}
  [Prices X] [AddCommGroup X] [Module K X] [Arcs X]
  [Prices A] [AddCommGroup A] [Module K A] [Arcs A]
  {p q : ℝ} {z : X} {g : X → A}

structure Inc (p : ℝ) (z : X) (g : X → A) : Prop where
  nonneg : 0 ≤ p
  hol : Hol g (disc p z)
  bound (y : X) : Near p z y → Price (-p) (g y - g z)

namespace Inc

omit [ArcTheory] [Module K X] [Module K A] in
theorem pull {Y : Type} [Prices Y] [AddCommGroup Y] [Arcs Y] {y : Y} {i : Y → X}
    (h : Inc p (i y) g) (hi : Hol i (disc p y)) (hm : MapsTo i (disc p y) (disc p (i y))) :
    Inc p y (fun x => g (i x)) :=
  ⟨h.nonneg, h.hol.comp hi hm, fun _ hy => h.bound _ (hm hy)⟩

variable [Cart A]

omit [ArcTheory] [Module K X] in
theorem fair (h : Inc p z g) : FairZ p z (fun y => g y - g z) :=
  ⟨h.nonneg, h.hol.sub (.const _), h.bound⟩

variable [Cart X]

theorem of_hol (hg : Hol g (disc p z)) (hp : 0 ≤ p)
    (hd : ∀ y, Near p z y → ∀ d, Price 0 d → Price (-p) (difZ g y d)) :
    Inc p z g :=
  ⟨hp, hg, fun _ hy =>
    (hg.price_sub_of_difZ hd hy mem_disc_self hy.hi.price).mono (by rarith [hp])⟩

theorem dif {v : X → X} (h : Inc p z g) (hv : FairZ q z v) :
    FairZ (2*p+q) z (fun y => difZ g y (v y)) := by
  refine (h.fair.dif_fair hv).congr fun y hy => ?_
  have hz := h.hol.at_disc (disc_anti (by rarith [h.nonneg, hv.nonneg]) hy)
  beta_reduce
  rw [hz.difZ_sub (.const _), difZ_const, sub_zero]

theorem taylor {d : X} (h : Inc p z g) (hd : High p d) (hq : Price q d) :
    Price (2*q - 3*p) (g (z+d) - g z - difZ g z d) := by
  have ht := h.fair.taylor hd hq
  rwa [(h.hol.at_disc mem_disc_self).difZ_sub (.const _), difZ_const, sub_self,
    sub_zero, sub_zero] at ht

end Inc
end

namespace Site

theorem hit (s : Site h r f x) :
    Inc h ((0:K), x) (fun y => (f y.2.1).hit y.1 y.2.2) :=
  .of_hol (s.good.hol_hit s.ink) s.nonneg fun _ hy _ =>
    (s.good.rates (s.near hy.snd).ink).hit hy.fst.high

theorem tile (s : Site h r f x) :
    Inc h (x.1, x.2.1) (fun y => (f y.1).tile y.2) :=
  .of_hol (s.good.tile.hol _) s.nonneg fun _ hy _ =>
    (s.good.rates (s.near (hy.fst.pair (hy.snd.pair (.self (x := x.2.2))))).ink).tile

theorem u (s : Site h r f x) :
    Inc h ((0:K), x.1, x.2.1) (fun y => (f y.2.1).u y.1 y.2.2) :=
  .of_hol (s.good.hol_u _ _) s.nonneg fun _ hy _ =>
    (s.good.rates (s.near (hy.snd.fst.pair (hy.snd.snd.pair .self))).ink).u hy.fst.high

theorem metric (s : Site h r f x) :
    FairZ h ((0:K), x) (fun y => (f y.2.1).g ((f y.2.1).hit y.1 y.2.2)) :=
  ⟨s.nonneg, s.good.hol_g s.ink, fun _ hy =>
    (s.near (Near.snd hy)).patch.g (Near.fst hy).high⟩

theorem q (s : Site h r f x) : FairZ h x (fun y => (f y.1).q y.2.1) :=
  ⟨s.nonneg, (s.good.q.hol (x.1, x.2.1)).comp (Hol.id.fst.pair Hol.id.snd.fst)
    (fun _ hy => (Near.fst hy).pair (Near.snd hy).fst),
   fun _ hy => (s.near hy).center.q⟩

theorem p (s : Site h r f x) : FairZ h x (fun y => (f y.1).p y.2.1) :=
  ⟨s.nonneg, (s.good.p.hol (x.1, x.2.1)).comp (Hol.id.fst.pair Hol.id.snd.fst)
    (fun _ hy => (Near.fst hy).pair (Near.snd hy).fst),
   fun _ hy => (s.near hy).center.p⟩

theorem pos (s : Site h r f x) : Inc h x (fun y => (f y.1).chart.pos y.2) := by
  refine ⟨s.nonneg, ?_, fun y hy => ?_⟩
  · exact (s.hit.hol.comp ((Hol.const 0).pair .id) (fun _ hy => Near.pair .self hy)).congr
      (fun _ hy => (s.near hy).center.zero)
  · rw [← (s.near hy).center.zero, ← s.center.zero]
    exact s.hit.bound _ (.pair .self hy)

theorem core (s : Site h r f x) : FairZ (2*h) x (fun y => (f y.1).core y.2) := by
  refine .matrix (by rarith [s.nonneg]) fun i j => ?_
  have hd : Price 0 ((0, unit j) : B) := .pair .zero (unit_price j)
  refine (((s.pos.dif (.const₀ hd)).apply i).mono (by rarith)).congr ?_
  rintro ⟨_, _⟩ -
  beta_reduce
  rw [difZ_right]; rfl

theorem leaf (s : Site h r f x) (i) :
    FairZ (2*h) ((0:K), x) (fun y => (f y.2.1).leaf y.2.2 i) := by
  refine FairZ.pair (p := 2*h) (f := fun (y : D) => difZ (f y.2.1).tile y.2.2.1 (unit i).1) ?_
    ((FairZ.const₀ (unit_price i)).mono (by rarith [s.nonneg]))
  refine (((s.tile.dif (.const₀ (.pair .zero (unit_price i).fst))).mono
    (by rarith)).pull (Hol.id.snd.fst.pair Hol.id.snd.snd.fst)
      (fun _ hy => (Near.snd hy).fst.pair (Near.snd hy).snd.fst)).congr ?_
  intro y _
  exact difZ_right ..

theorem jac (s : Site h r f x) :
    FairZ (4*h) ((0:K), x) (fun y => (f y.2.1).jac y.1 y.2.2) := by
  refine .matrix (by rarith [s.nonneg]) fun i j => ?_
  have L := s.leaf j
  refine (((s.hit.dif (L.fst.pair ((FairZ.zero.mono L.nonneg).pair L.snd))).apply i).mono
    (by rarith)).congr ?_
  intro y _
  apply congrFun _ i
  refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
  change (f (y.2.1 + t • 0)).hit _ _ = _
  rw [smul_zero, add_zero]
  rfl

theorem opt (s : Site h r f x) :
    FairZ (4*h) ((0:K), x) (fun y => (f y.2.1).opt y.1 y.2.2) := by
  refine .pi' (fun j => ?_)
  have L := s.leaf j
  have U : Inc h ((0:K), x) (fun y => (f y.2.1).u y.1 y.2.2.1) :=
    Inc.pull (y := (0, x)) (i := fun y : D => (y.1, y.2.1, y.2.2.1)) s.u
      (Hol.id.fst.pair (Hol.id.snd.fst.pair Hol.id.snd.snd.fst))
      (fun _ hy => (Near.fst hy).pair ((Near.snd hy).fst.pair (Near.snd hy).snd.fst))
  refine ((U.dif (L.fst.pair ((FairZ.zero.mono L.nonneg).pair L.snd))).mono
    (by rarith)).congr fun y _ => ?_
  refine difZ_congr_line (Filter.Eventually.of_forall fun t => ?_)
  change (f (y.2.1 + t • 0)).u _ _ = _
  rw [smul_zero, add_zero]
  rfl

theorem head (s : Site h r f x) :
    FairZ (4*h) ((0:K), x) (fun y => (f y.2.1).head y.1 y.2.2) :=
  .pi' fun i => (s.jac.entry i 3).congr (fun _ _ => jac_last ..)

theorem adapt (s : Site h r f x) :
    FairZ (4*h) ((0:K), x) (fun y => (f y.2.1).adapt y.1 y.2.2) := by
  have h := s.opt.nonneg
  refine .matrix h (fun i j => ?_)
  simp only [Shot.adapt, Matrix.of_apply]
  split
  · exact s.opt.apply j
  split
  · exact FairZ.one.mono h
  · exact FairZ.zero.mono h

theorem frame (s : Site h r f x) :
    FairZ (40*h) ((0:K), x) (fun y => (f y.2.1).frame y.1 y.2.2) := by
  have h : Low h ((f x.1).adapt 0 x.2).det := by
    rw [adapt_det]
    exact s.center.opt_low
  exact (s.jac.matMul (s.adapt.matrix_inv h)).mono
    (by rw [Fintype.card_fin, Nat.cast_ofNat]; rarith [s.nonneg])

theorem screen (s : Site h r f x) :
    FairZ (100*h) ((0:K), x) (fun y => (f y.2.1).screen y.1 y.2.2) :=
  .matrix (by rarith [s.nonneg]) fun i j =>
    (((s.frame.transpose.matMul s.metric).matMul s.frame).entry (ys i) (ys j)).mono
      (by rarith [s.nonneg])

theorem core_det (s : Site h r f x) : FairZ (8*h) x (fun y => ((f y.1).core y.2).det) :=
  s.core.det.mono (by rw [Fintype.card_fin, Nat.cast_ofNat]; rarith)

theorem jac_det (s : Site h r f x) :
    FairZ (16*h) ((0:K), x) (fun y => ((f y.2.1).jac y.1 y.2.2).det) :=
  s.jac.det.mono (by rw [Fintype.card_fin, Nat.cast_ofNat]; rarith)

theorem screen_det (s : Site h r f x) :
    FairZ (200*h) ((0:K), x) (fun y => ((f y.2.1).screen y.1 y.2.2).det) :=
  s.screen.det.mono (by rw [Fintype.card_fin, Nat.cast_ofNat]; rarith)

end Site

omit [ArcTheory] in
theorem slice {U X A : Type} [Prices U] [Arcs U] [AddCommGroup U] [PriceGroup U]
    [Prices X] [Arcs X] [Sub X] [Prices A] [Arcs A] {v : U} {a : X} {g : U × X → A}
    (hg : FairZ h (v, a) g) : FairZ h a (fun y => g (v, y)) :=
  hg.pull ((Hol.const v).pair .id) (fun _ hy => Near.pair .self hy)

namespace Site

theorem ratio (s : Site h r f x) : FairZ (33*h) x (fun y => (f y.1).ratio y.2) :=
  ((slice s.jac_det).div s.core_det s.center.core_low).mono (by rarith)

theorem inv_core (s : Site h r f x) : FairZ (17*h) x (fun y => ((f y.1).core y.2)⁻¹) :=
  (s.core.matrix_inv s.center.core_low).mono (by rw [Fintype.card_fin, Nat.cast_ofNat]; rarith)

theorem correction (s : Site h r f x) : FairZ (20*h) x (fun y => (f y.1).correction y.2) := by
  have hd : Price 0 ((1, 0) : D) := .pair .one .zero
  refine ((((s.inv_core.mulVec (slice (s.hit.dif (.const₀ hd)))).linear
    unpackEquiv.toLinearMap (fun _ => unpack_price))).mono (by rarith [s.nonneg])).congr
    fun y _ => ?_
  beta_reduce
  rw [difZ_left]
  rfl

theorem mismatch (s : Site h r f x) : FairZ (40*h) x (fun y => (f y.1).mismatch y.2) := by
  have hd : Price 0 ((1, 0) : D) := .pair .one .zero
  have h₂ := (slice s.head).dif_fair
    ((FairZ.zero.mono s.correction.nonneg).pair s.correction)
  refine (((slice (s.head.dif hd)).minus h₂).mono (by rarith [s.nonneg])).congr ?_
  rintro ⟨_, _⟩ -
  beta_reduce
  rw [difZ_left, difZ_right]
  rfl

theorem metric_core (s : Site h r f x) :
    FairZ h x (fun y => (f y.1).g ((f y.1).chart.pos y.2)) :=
  (slice s.metric).congr fun _ hy => congrArg _ (s.near hy).center.zero

theorem separation (s : Site h r f x) : FairZ (100*h) x (fun y => (f y.1).separation y.2) :=
  ((s.mismatch.dot (s.metric_core.mulVec s.mismatch)).div
    (.const₀ (Price.ofNat 2)) (by zprice [] : Low 0 (2:K))).mono (by rarith [s.nonneg])

end Site

/-! ## Screen conditioning -/

/-- Fee for screen condition numbers. -/
structure Condition (w : ℝ) (G : M2) : Prop where
  nonneg : 0 ≤ w
  symm : G.IsSymm
  det_pos : 0 < G.det
  diag_pos : 0 < G 0 0
  price : Price (-w) G
  inv : Price (-w) G⁻¹

namespace Condition
variable {w : ℝ} {G : M2}

section
omit [ArcTheory]

theorem det (c : Condition w G) : Low (2*w) G.det := by
  have hd := c.inv.detZ
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Fintype.card_fin, Nat.cast_ofNat] at hd
  have hl := hd.inv (inv_ne_zero c.det_pos.ne')
  rwa [inv_inv, mul_neg, neg_neg] at hl

theorem diag (c : Condition w G) : Low (3*w) (G 0 0) := by
  have he : G.det ≤ G 0 0 * G 1 1 := by
    rw [Matrix.det_fin_two, c.symm.apply 0 1]
    exact sub_le_self _ (mul_self_nonneg _)
  zprice +sign [c.det, c.det_pos, c.price.entry 1 1, he]

theorem p (c : Condition w G) : Low (3*w/2) (K.sqrt (G 0 0)) :=
  c.diag.sqrt c.diag_pos.le

theorem q (c : Condition w G) : Low w (K.sqrt G.det) :=
  (c.det.sqrt c.det_pos.le).mono (by rarith)

theorem root_det (c : Condition w G) : Low w (root G).det := by
  have : (root G).det = (K.sqrt G.det)⁻¹ := by
    rw [Matrix.det_fin_two]
    change (K.sqrt (G 0 0))⁻¹ * (_ / _) - _ * 0 = _
    rw [mul_zero, sub_zero, ← mul_div_assoc, inv_mul_cancel₀ c.p.ne_zero, one_div]
  rw [this]
  exact ((c.price.detZ.sqrt).inv c.q.ne_zero).mono
    (by rw [Fintype.card_fin, Nat.cast_ofNat]; rarith)

end

variable [ElemTheory]

theorem fair_root (c : Condition w G) : FairZ (26*w) G root := by
  have nn : 0 ≤ 26*w := by rarith [c.nonneg]
  have g := FairZ.id c.nonneg c.price
  have d := g.det
  rw [Fintype.card_fin, Nat.cast_ofNat] at d
  have q := d.sqrt c.det
  have p := (g.entry 0 0).sqrt c.diag
  refine .matrix nn (fun i j => ?_)
  fin_cases i <;> fin_cases j
  · exact (p.inv c.p).mono (by rarith [c.nonneg])
  · exact ((g.entry 0 1).neg.div (p.mul q) (c.p.mul c.q)).mono (by rarith [c.nonneg])
  · exact FairZ.zero.mono nn
  · exact (p.div q c.q).mono (by rarith [c.nonneg])

theorem fair_omega (c : Condition w G) {d : M2} (hd : Price (-w) d) :
    FairZ (26*w) (G, d) (Function.uncurry omega) := by
  have a := FairZ.id c.nonneg (c.price.pair hd)
  have g := a.fst
  have h := a.snd
  have q := g.det
  rw [Fintype.card_fin, Nat.cast_ofNat] at q
  exact (((h.entry 0 1).minus
      (((h.entry 0 0).div (g.entry 0 0) c.diag).mul (g.entry 0 1))).div
    ((FairZ.const₀ (Price.ofNat 2)).mul (q.sqrt c.det))
    ((by zprice [] : Low 0 (2:K)).mul c.q)).mono (by rarith [c.nonneg])

end Condition

namespace Site

omit [ArcTheory] [Finite ρ] in
theorem screen_symm (s : Site h r f x) {μ} (hm : High h μ) :
    ((f x.1).screen μ x.2).IsSymm :=
  .submatrix (by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (s.patch.symm hm).eq, Matrix.mul_assoc]) _

omit [ArcTheory] [Finite ρ] in
theorem condition_at (s : Site h r f x) {w} (hw : h ≤ w) :
    Condition w ((f x.1).screen 0 x.2) :=
  let le := neg_le_neg ((min_le_right r.η _).trans hw)
  ⟨s.nonneg.trans hw, s.screen_symm .zero, s.center.det_pos, s.center.diagonal,
    s.center.screen.mono le, s.center.screen_inv.mono le⟩

omit [ArcTheory] [Finite ρ] in
theorem condition (s : Site h r f x) : Condition h ((f x.1).screen 0 x.2) :=
  s.condition_at le_rfl

theorem inv (s : Site h r f x) :
    FairZ (500*h) ((0:K), x) (fun y => ((f y.2.1).screen y.1 y.2.2)⁻¹) :=
  (s.screen.matrix_inv s.condition.det).mono
    (by rw [Fintype.card_fin, Nat.cast_ofNat]; rarith [s.nonneg])

theorem ds (s : Site h r f x) :
    FairZ (200*h) ((0:K), x) (fun y => difZ ((f y.2.1).screen y.1) y.2.2 (0, 1)) := by
  refine ((s.screen.dif (.pair .zero (.pair .zero (.pair .zero .one)))).mono (by rarith)).congr ?_
  rintro ⟨_, _, _⟩ -
  beta_reduce
  rw [difZ_right, difZ_right]

end Site

theorem chain {X A C : Type} [Prices X] [Arcs X] [AddCommGroup X] [Module K X] [Cart X]
    [Prices A] [Arcs A] [AddCommGroup A] [Module K A] [Cart A]
    [Prices C] [Arcs C] {p q : ℝ} {z : X} {i : X → A} {g : A → C}
    (hi : FairZ p z i) (hg : FairZ q (i z) g) : FairZ (2*p+q) z (fun y => g (i y)) :=
  hg.comp hi

namespace Site

theorem root [ElemTheory] (s : Site h r f x) :
    FairZ (300*h) ((0:K), x) (fun y => root ((f y.2.1).screen y.1 y.2.2)) :=
  (chain s.screen s.condition.fair_root).mono (by rarith [s.nonneg])

theorem spin [ElemTheory] (s : Site h r f x) :
    FairZ (10^4*h) ((0:K), x) (fun y => (f y.2.1).spin y.1 y.2.2) :=
  (chain ((s.screen.mono (by rarith [s.nonneg])).pair s.ds)
    ((s.condition_at (by rarith [s.nonneg] : h ≤ 200*h)).fair_omega s.ds.price)) |>.mono (by rarith [s.nonneg])

omit [ArcTheory] [Finite ρ] in
theorem pair_low (s : Site h r f x) :
    Low h (pair ((f x.1).screen 0 x.2)⁻¹ ((f x.1).q x.2.1)) := by
  have h := s.center.charge_low
  unfold Shot.charge at h
  zprice [h]

end Site

omit [ArcTheory] in
theorem fair_pair {X : Type} [Prices X] [Sub X] [Arcs X] {z : X} {p q : ℝ}
    {i j : X → M2} (hi : FairZ p z i) (hj : FairZ q z j) :
    FairZ (p+q) z (fun y => pair (i y) (j y)) :=
  let h := add_nonneg hi.nonneg hj.nonneg
  FairZ.sum h (fun _ _ => FairZ.sum h (fun _ _ => (hi.entry ..).mul (hj.entry ..)))

abbrev pair_q (g : Shot K) (μ : K) (a : Coord K) :=
  pair (g.screen μ a)⁻¹ (g.q a.1)

namespace Site

theorem cq (s : Site h r f x) :
    FairZ (501*h) ((0:K), x) (fun y => (f y.2.1).pair_q y.1 y.2.2) :=
  (fair_pair s.inv (s.q.pull Hol.id.snd (fun _ hy => Near.snd hy))).mono (by rarith)

theorem charge (s : Site h r f x) : FairZ (501*h) x (fun y => (f y.1).charge y.2) :=
  ((slice s.cq).div (.const₀ (Price.ofNat 2)) (by zprice [] : Low 0 (2:K))).mono (by rarith)

theorem tilt (s : Site h r f x) : FairZ (2000*h) x (fun y => (f y.1).tilt y.2) :=
  ((fair_pair (slice s.inv) s.p).div (slice s.cq) s.pair_low).mono (by rarith [s.nonneg])

theorem rate (s : Site h r f x) : FairZ (4000*h) x (fun y => (f y.1).rate y.2) :=
  ((s.tilt.dif (.pair .zero (.pair .zero .one))).mono (by rarith)).congr
    (fun y _ => difZ_right _ y.1 y.2 _)

theorem gain (s : Site h r f x) : FairZ (10^4*h) x (fun y => (f y.1).gain y.2) :=
  (s.charge.div s.rate s.center.rate_low).mono (by rarith [s.nonneg])

section
omit [ArcTheory] [Finite ρ]

theorem ratio_low (s : Site h r f x) : Low h ((f x.1).ratio x.2) := by
  zprice +sign [s.meet.port_pos, s.meet.port_low, s.center.ratio_lower]

theorem jac_low (s : Site h r f x) : Low (2*h) ((f x.1).jac 0 x.2).det := by
  have hl := s.ratio_low.mul s.center.core_low
  rw [Shot.ratio, div_mul_cancel₀ _ s.center.core_low.ne_zero] at hl
  exact hl.mono (by rarith)

end

end Site

/-! ## Slicing for a single shot -/

section
omit [ArcTheory] [Finite ρ]

variable {U X A : Type} [Prices U] [Arcs U] [AddCommGroup U] [PriceGroup U]
    [Prices X] [Arcs X] [Prices A] [Arcs A] {v : U} {a : X} {z : K}

theorem dropV [Sub X] {g : K × U × X → A}
    (hg : FairZ h (z, v, a) g) : FairZ h (z, a) (fun y => g (y.1, v, y.2)) :=
  hg.pull (Hol.id.fst.pair ((Hol.const v).pair Hol.id.snd))
    (fun _ hy => (Near.fst hy).pair (.pair .self (Near.snd hy)))

variable [AddCommGroup X] [AddCommGroup A]

theorem Inc.slice {g : U × X → A}
    (hg : Inc h (v, a) g) : Inc h a (fun y => g (v, y)) :=
  Inc.pull hg ((Hol.const v).pair .id) (fun _ hy => Near.pair .self hy)

theorem Inc.dropV {g : K × U × X → A}
    (hg : Inc h (z, v, a) g) : Inc h (z, a) (fun y => g (y.1, v, y.2)) :=
  Inc.pull hg (Hol.id.fst.pair ((Hol.const v).pair Hol.id.snd))
    (fun _ hy => (Near.fst hy).pair (.pair .self (Near.snd hy)))
end

namespace Spot
variable {g : Shot K} {a : Coord K}

theorem shift (s : Spot h r g a) {b} (hb : Near h a b) : Spot h r g b :=
  s.near (.pair .self hb)

theorem pos_inc (s : Spot h r g a) : Inc h a g.chart.pos :=
  s.pos.slice

theorem hit_inc (s : Spot h r g a) : Inc h ((0:K), a) (Function.uncurry g.hit) :=
  s.hit.dropV

theorem tile_inc (s : Spot h r g a) : Inc h a.1 g.tile :=
  s.tile.slice

theorem u_inc (s : Spot h r g a) : Inc h ((0:K), a.1) (Function.uncurry g.u) :=
  s.u.dropV

theorem match_hit (s : Spot h r g a) : g.hit 0 =ᶠ[nhdsZ a] g.chart.pos := by
  filter_upwards [disc_mem_nhdsZ h] with b hb using (s.shift hb).center.zero

theorem ratio_eq (s : Spot h r g a) :
    g.ratio a = 1 + difZ g.tile a.1 (g.correction a).1 :=
  Shot.ratio_eq (s.hit_inc.hol.at_disc mem_disc_self) (s.tile_inc.hol.at_disc mem_disc_self)
    s.match_hit s.center.core_low.ne_zero

end Spot

variable {g : Shot K} {a : Coord K} {μ : K}

/-- Displaced corridor. -/
structure Halo (h : ℝ) (r : Gear) (g : Shot K) (μ : K) (a : Coord K) : Prop where
  spot : Spot h r g a
  high : High (10^4*h) μ

omit [ArcTheory] in
theorem Spot.halo (s : Spot h r g a) : Halo h r g 0 a :=
  ⟨s, .zero⟩

namespace Halo

section
omit [ArcTheory]

theorem before (c : Halo h r g μ a) {t} (ht : t ∈ uIcc 0 a.2) :
    Halo h r g μ (a.1, t) :=
  ⟨c.spot.before ht, c.high⟩

theorem nonneg (c : Halo h r g μ a) : 0 ≤ h := c.spot.nonneg

theorem small (c : Halo h r g μ a) : High h μ :=
  c.high.mono (by rarith [c.nonneg])

theorem near {p} (c : Halo h r g μ a) (hp : p ≤ 10^4*h) :
    Near p ((0:K), a) (μ, a) :=
  .pair (.zero (c.high.mono hp)) .self

theorem screen_symm (c : Halo h r g μ a) : (g.screen μ a).IsSymm :=
  c.spot.screen_symm c.small

end

theorem opt (c : Halo h r g μ a) : Low h (g.opt μ a 0) :=
  ((dropV c.spot.opt).apply 0).low (y := (μ, a)) c.spot.center.opt_low (c.near (by rarith [c.nonneg]))

theorem jac (c : Halo h r g μ a) : Low (2*h) (g.jac μ a).det :=
  (dropV c.spot.jac_det).low (y := (μ, a)) c.spot.jac_low (c.near (by rarith [c.nonneg]))

theorem det_pos (c : Halo h r g μ a) : 0 < (g.screen μ a).det :=
  (dropV c.spot.screen_det).pos (y := (μ, a)) c.spot.center.det_pos.le c.spot.condition.det
    (c.near (by rarith [c.nonneg]))

theorem diag_pos (c : Halo h r g μ a) : 0 < g.screen μ a 0 0 :=
  ((dropV c.spot.screen).entry 0 0).pos (y := (μ, a)) c.spot.center.diagonal.le
    c.spot.condition.diag (c.near (by rarith [c.nonneg]))

private theorem stable {X A : Type} [Prices X] [Arcs X] [AddCommGroup X] [Module K X] [Cart X]
    [Prices A] [Arcs A] [AddCommGroup A] [Module K A] [Cart A]
    {p q : ℝ} {z t : X} {i : X → A} (hi : FairZ p z i)
    (hq : 0 ≤ q) (hb : Price (-q) (i z)) (ht : Near (2*p) z t) :
    Price (-q) (i t) := by
  rw [← sub_add_cancel (i t) (i z)]
  exact ((hi.price_sub (ht.weaken (by rarith [hi.nonneg])) ht.hi.price).mono
    (by rarith [hq])).add hb

theorem condition (c : Halo h r g μ a) :
    Condition (min r.η h) (g.screen μ a) :=
  let nn := le_min c.spot.good.valid.η_nonneg c.nonneg
  ⟨nn, c.screen_symm, c.det_pos, c.diag_pos,
    stable (t := (μ, a)) (dropV c.spot.screen) nn c.spot.center.screen (c.near (by rarith [c.nonneg])),
    stable (t := (μ, a)) (dropV c.spot.inv) nn c.spot.center.screen_inv
      (c.near (by rarith [c.nonneg]))⟩

theorem dual (c : Halo h r g μ a) : g.Dual μ a := by
  let s := c.spot
  have o := (dropV s.opt).hol
  have j := (dropV s.jac).hol
  have G := (dropV s.metric).hol.mono (disc_anti (by rarith [c.nonneg] : h ≤ 4*h))
  have k := ((j.transposeZ.matMulZ G).matMulZ j)
  let d (t : K) := (t, a)
  have hd : Hol d (disc (4*h) 0) := Hol.id.pair (.const _)
  have hm : MapsTo d (disc (4*h) 0) (disc (4*h) ((0:K), a)) :=
    fun _ ht => Near.pair ht .self
  intro i
  exact (((k.comp hd hm).entryZ 3 i).eqOn_disc_of_eventuallyEq ((o.comp hd hm).apply i).neg
    (s.patch.dual.mono fun _ he => he i)) (Near.zero (c.high.mono (by rarith [c.nonneg])))

end Halo

/-! ## Rendering

To show joint liftability we give actual real renderers for each snapshot.
They use `tau` as a scale for reading derivatives; this is also why
we keep a positive pitch even when not tiled. Importantly the hypothesis
about a representative of a position field is only on the region of the
corridor as a whole; every derivative renderer will use a whole disc
inside that region.
-/

section
omit [ArcTheory] [Finite ρ]

omit [Zoom] in
private theorem render_slice {X A C R S T : Type} [Reps X R] [Reps A S] [Reps C T]
    {i : X × A → C} {v : X} {w : Hy R} (hi : Lifts i) (hv : Reads v w) :
    Models (fun y => i (v, y)) (fun t => hi.model (w, t)) :=
  fun _ _ _ ht => hi.models trivial (hv.pair ht)

theorem Quality.render (q : Quality h r f) :
    ∃ F : Hy ((ρ → ℝ) → Shot ℝ),
      ∀ {v : V} {w : Hy (ρ → ℝ)}, Reads v w → Renders h (f v) (F w) := by
  refine ⟨(fun w => {
    g t := q.lifts_g.model (w, t)
    tau := rep (f 0).tau
    port := rep (f 0).port
    chart := {
      pos t := q.chart.pos.lifts.model (w, t)
      light t := q.chart.light.lifts.model (w, t)
      pad t := q.chart.pad.lifts.model (w, t)
      back j t := (q.chart.back j).lifts.model (w, t)
      share j t := (q.chart.share j).lifts.model (w, t)
    }
    ink t := q.ink.lifts.model (w, t)
    tile t := q.tile.lifts.model (w, t)
    q t := q.q.lifts.model (w, t)
    p t := q.p.lifts.model (w, t)
    shine t := q.shine.lifts.model (w, t)
    canvas t := q.canvas.lifts.model (w, t)
    hinge t := q.hinge.lifts.model (w, t)
    plus t := q.plus.lifts.model (w, t)
    minus t := q.minus.lifts.model (w, t)
    knit t := q.knit.lifts.model (w, t)
    fine t := q.fine.lifts.model (w, t)
    u z t := q.lifts_u.model (z, w, t)
    hit z t := q.lifts_hit.model (z, w, t)
  }), fun {v} {_} hv => {
    g := render_slice q.lifts_g hv
    tau := (q.tau v 0).symm ▸ Reads.rep _
    port := (q.port v 0).symm ▸ Reads.rep _
    chart := {
      pos := render_slice q.chart.pos.lifts hv
      light := render_slice q.chart.light.lifts hv
      pad := render_slice q.chart.pad.lifts hv
      back j := render_slice (q.chart.back j).lifts hv
      share j := render_slice (q.chart.share j).lifts hv
    }
    ink := render_slice q.ink.lifts hv
    tile := render_slice q.tile.lifts hv
    q := render_slice q.q.lifts hv
    p := render_slice q.p.lifts hv
    shine := render_slice q.shine.lifts hv
    canvas := render_slice q.canvas.lifts hv
    hinge := render_slice q.hinge.lifts hv
    plus := render_slice q.plus.lifts hv
    minus := render_slice q.minus.lifts hv
    knit := render_slice q.knit.lifts hv
    fine := render_slice q.fine.lifts hv
    u := fun _ hx _ ht => q.lifts_u.models hx (ht.fst.pair (hv.pair ht.snd))
    hit := fun _ hx _ ht => q.lifts_hit.models hx (ht.fst.pair (hv.pair ht.snd))
  }⟩

theorem Solo.render (q : Solo h r g) : ∃ G : Hy (Shot ℝ), Renders h g G :=
  let ⟨_, rh⟩ := Quality.render q
  ⟨_, rh (Reads.zero (A := Empty → K))⟩

end

local notation "Sq" n => Matrix (Fin n) (Fin n) ℝ

namespace Recipe

def axis (i : Fin 4) : Coord ℝ :=
  (fun j => if j.castSucc = i then 1 else 0, if 3 = i then 1 else 0)

def pair (u v : Sq 2) : ℝ := ∑ i, ∑ j, u i j * v i j

def rot (x : ℝ) : Sq 2 :=
  !![Real.cos x, -Real.sin x; Real.sin x, Real.cos x]

def root (G : Sq 2) : Sq 2 :=
  let p := Real.sqrt (G 0 0)
  let q := Real.sqrt G.det
  !![p⁻¹, -(G 0 1) / (p * q); 0, p/q]

def omega (G d : Sq 2) : ℝ :=
  (d 0 1 - d 0 0 / G 0 0 * G 0 1) / (2 * Real.sqrt G.det)

variable (F : Shot ℝ)

def core (a : Coord ℝ) : Sq 4 :=
  Matrix.of fun i j => Render.difZ F.tau F.chart.pos a (axis j) i

def leaf (a : Coord ℝ) (j : Fin 4) : ℝ × Coord ℝ :=
  (Render.difZ F.tau F.tile a.1 (axis j).1, axis j)

def jac (z : ℝ) (a : Coord ℝ) : Sq 4 :=
  Matrix.of fun i j => Render.difZ F.tau (Function.uncurry F.hit) (z, a) (leaf F a j) i

def opt (z : ℝ) (a : Coord ℝ) (j : Fin 4) : ℝ :=
  Render.difZ F.tau (Function.uncurry F.u) (z, a.1)
    ((leaf F a j).1, (leaf F a j).2.1)

def adapt (z : ℝ) (a : Coord ℝ) : Sq 4 :=
  Matrix.of fun i j => if i = 0 then opt F z a j else if i = j then 1 else 0

def screen (z : ℝ) (a : Coord ℝ) : Sq 2 :=
  let H := jac F z a * (adapt F z a)⁻¹
  (Hᵀ * F.g (F.hit z a) * H).submatrix ys ys

def charge (a : Coord ℝ) : ℝ :=
  pair (screen F 0 a)⁻¹ (F.q a.1) / 2

def tilt (a : Coord ℝ) : ℝ :=
  pair (screen F 0 a)⁻¹ (F.p a.1) / pair (screen F 0 a)⁻¹ (F.q a.1)

def rate (a : Coord ℝ) : ℝ :=
  Render.difZ F.tau (tilt F) a (0, 1)

def spin (z : ℝ) (a : Coord ℝ) : ℝ :=
  omega (screen F z a) (Render.difZ F.tau (screen F z) a (0, 1))

def angle (z : ℝ) (a : Coord ℝ) : ℝ :=
  Render.intervalIntegral 0 a.2 (fun t => spin F z (a.1, t))

end Recipe

section
omit [ArcTheory]

variable {G H : M2} {U W : Hy (Matrix (Fin 2) (Fin 2) ℝ)}

theorem read_unit (i : Fin 4) : Reads (unit i) (Recipe.axis i) := by
  constructor
  · intro j
    simp only [unit, Recipe.axis]
    split
    · exact .one
    · exact .zero
  · simp only [unit, Recipe.axis]
    split
    · exact .one
    · exact .zero

private theorem read_transpose {n : Type} {G : Matrix n n K} {U : Hy (Matrix n n ℝ)}
    (hg : Reads G U) : Reads Gᵀ Uᵀ :=
  fun i j => hg j i

theorem read_pair (hg : Reads G U) (hh : Reads H W) :
    Reads (pair G H) (Recipe.pair U W) :=
  Reads.sum fun i _ => Reads.sum fun j _ => (hg.entry i j).mul (hh.entry i j)

theorem read_rot {t : K} {s : Hy ℝ} (hs : Reads t s) :
    Reads (rot t) (Recipe.rot s) := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact hs.cos
  · exact hs.sin.neg
  · exact hs.sin
  · exact hs.cos

theorem Condition.read_root (c : Condition h G) (hg : Reads G U) :
    Reads (root G) (Recipe.root U) := by
  intro i j
  have p := (hg.entry 0 0).sqrt
  have q := hg.det.sqrt
  fin_cases i <;> fin_cases j
  · exact p.inv c.p.ne_zero
  · exact (hg.entry 0 1).neg.div (p.mul q) (mul_ne_zero c.p.ne_zero c.q.ne_zero)
  · exact .zero
  · exact p.div q c.q.ne_zero

theorem Condition.read_omega (c : Condition h G) (hg : Reads G U) (hh : Reads H W) :
    Reads (omega G H) (Recipe.omega U W) :=
  ((hh.entry 0 1).sub (((hh.entry 0 0).div (hg.entry 0 0) c.diag_pos.ne').mul (hg.entry 0 1))).div
    ((Reads.ofNat 2).mul hg.det.sqrt) (mul_ne_zero two_ne_zero c.q.ne_zero)

end

structure View (h : ℝ) (r : Gear) (g : Shot K) (F : Hy (Shot ℝ)) : Prop where
  solo : Solo h r g
  showData : Renders h g F

omit [ArcTheory] [Finite ρ] in
theorem Quality.pitch_high (q : Quality h r f) : 10^50*h < r.pitch :=
  lt_of_le_of_lt q.room (by rarith [q.b0, q.valid.lt_pitch])

namespace View

variable [TransferTheory] [FilterTheory] {F : Hy (Shot ℝ)} {A : Hy (Coord ℝ)} {z : Hy ℝ}

omit [ArcTheory] in
private theorem dif {P Q R S : Type}
    [AddCommGroup P] [Prices P] [Module K P] [Arcs P] [Cart P]
    [AddCommGroup Q] [Prices Q] [Module K Q] [Arcs Q] [Cart Q]
    [AddCommGroup R] [AddCommGroup S] [Module ℝ R] [Module ℝ S]
    [Reps P R] [Reps Q S] [RepsCart P R] [RepsCart Q S]
    {i : P → Q} {j : Hy (R → S)}
    {b d : P} {c e : Hy R}
    (v : View h r g F) (hi : Hol i (disc (10^50*h) b))
    (hj : ModelsOn i j (disc (10^50*h) b))
    (hc : Reads b c) (he : Reads d e) :
    Reads (difZ i b d) (Render.difZ F.tau j c e) :=
  hj.render_difZ hi v.showData.tau (v.solo.meets 0).tau
    (by rarith [v.solo.nonneg, v.solo.pitch_high]) v.solo.pitch_high.le hc he

theorem core (v : View h r g F) (s : Spot h r g a) (ha : Reads a A) :
    Reads (g.core a) (Recipe.core F A) :=
  fun i j => (v.dif (s.pos_inc.hol.mono (disc_anti (by rarith [s.nonneg])))
    (v.showData.chart.pos.restrict _) ha (read_unit j)).apply i

theorem leaf (v : View h r g F) (s : Spot h r g a) (ha : Reads a A) (j) :
    Reads (g.leaf a j) (Recipe.leaf F A j) :=
  (v.dif (s.tile_inc.hol.mono (disc_anti (by rarith [s.nonneg])))
    (v.showData.tile.restrict _) ha.fst (read_unit j).fst).pair (read_unit j)

theorem jac (v : View h r g F) (c : Halo h r g μ a)
    (ha : Reads a A) (hz : Reads μ z) :
    Reads (g.jac μ a) (Recipe.jac F z A) := by
  have hsub : disc (10^50*h) (μ, a) ⊆ disc h ((0:K), a) :=
    (disc_anti (by rarith [c.nonneg] : h ≤ 10^50*h)).trans
      (disc_subset (Near.pair (.zero c.small) .self))
  intro i j
  exact (v.dif (c.spot.hit_inc.hol.mono hsub)
    (v.showData.hit.mono (fun _ hy =>
      ⟨(Near.fst (hsub hy)).high, (c.spot.shift (Near.snd (hsub hy))).ink⟩))
    (hz.pair ha) (v.leaf c.spot ha j)).apply i

theorem opt (v : View h r g F) (c : Halo h r g μ a)
    (ha : Reads a A) (hz : Reads μ z) :
    Reads (g.opt μ a) (Recipe.opt F z A) := by
  have hsub : disc (10^50*h) (μ, a.1) ⊆ disc h ((0:K), a.1) :=
    (disc_anti (by rarith [c.nonneg] : h ≤ 10^50*h)).trans
      (disc_subset (Near.pair (.zero c.small) .self))
  intro i
  have he : g.opt μ a i = difZ (Function.uncurry g.u) (μ, a.1)
      ((g.leaf a i).1, (g.leaf a i).2.1) :=
    difZ_congr_line (Filter.Eventually.of_forall fun _ => rfl)
  rw [he]
  have l := v.leaf c.spot ha i
  exact v.dif (c.spot.u_inc.hol.mono hsub)
    (v.showData.u.mono (fun _ hy => (Near.fst (hsub hy)).high))
    (hz.pair ha.fst) (l.fst.pair l.snd.fst)

private theorem adapt (v : View h r g F) (c : Halo h r g μ a)
    (ha : Reads a A) (hz : Reads μ z) :
    Reads (g.adapt μ a) (Recipe.adapt F z A) := by
  intro i j
  simp only [Shot.adapt, Recipe.adapt, Matrix.of_apply]
  split
  · exact (v.opt c ha hz).apply j
  split
  · exact .one
  · exact .zero

theorem screen (v : View h r g F) (c : Halo h r g μ a)
    (ha : Reads a A) (hz : Reads μ z) :
    Reads (g.screen μ a) (Recipe.screen F z A) := by
  have f := (v.jac c ha hz).matMul
    ((v.adapt c ha hz).inv_mat (adapt_unit c.opt.ne_zero).ne_zero)
  have g := v.showData.g.reads trivial
    (v.showData.hit.reads (a := (μ, a)) ⟨c.small, c.spot.ink⟩ (hz.pair ha))
  intro i j
  exact (((read_transpose f).matMul g).matMul f).entry (ys i) (ys j)

theorem inv (v : View h r g F) (c : Halo h r g μ a)
    (ha : Reads a A) (hz : Reads μ z) :
    Reads (g.screen μ a)⁻¹ (Recipe.screen F z A)⁻¹ :=
  (v.screen c ha hz).inv_mat c.det_pos.ne'

theorem charge (v : View h r g F) (s : Spot h r g a) (ha : Reads a A) :
    Reads (g.charge a) (Recipe.charge F A) :=
  (read_pair (v.inv s.halo ha .zero) (v.showData.q.reads trivial ha.fst)).div
    (.ofNat 2) two_ne_zero

theorem tilt (v : View h r g F) (s : Spot h r g a) (ha : Reads a A) :
    Reads (g.tilt a) (Recipe.tilt F A) :=
  let i := v.inv s.halo ha .zero
  (read_pair i (v.showData.p.reads trivial ha.fst)).div
    (read_pair i (v.showData.q.reads trivial ha.fst)) s.pair_low.ne_zero

theorem rate (v : View h r g F) (s : Spot h r g a) (ha : Reads a A) :
    Reads (g.rate a) (Recipe.rate F A) :=
  v.dif ((slice s.tilt).hol.mono (disc_anti (by rarith [s.nonneg])))
    (j := Recipe.tilt F)
    (fun _ hy _ => v.tilt (s.shift (disc_anti (by rarith [s.nonneg]) hy))) ha (.pair .zero .one)

theorem spin (v : View h r g F) (c : Halo h r g μ a)
    (ha : Reads a A) (hz : Reads μ z) :
    Reads (g.spin μ a) (Recipe.spin F z A) :=
  c.condition.read_omega (v.screen c ha hz)
    (v.dif ((slice ((dropV c.spot.screen).center (c.near (by rarith [c.nonneg])))).hol.mono
      (disc_anti (by rarith [c.nonneg])))
      (j := Recipe.screen F z)
      (fun _ hy _ hh =>
        v.screen ⟨c.spot.shift (disc_anti (by rarith [c.nonneg]) hy), c.high⟩ hh hz)
      ha (.pair .zero .one))

theorem angle [RenderIntegrationTheory] (v : View h r g F) (c : Halo h r g μ a)
    (ha : Reads a A) (hz : Reads μ z) :
    Reads (g.angle μ a) (Recipe.angle F z A) :=
  render_boxZ_k .zero ha.snd (fun _ ht _ hs =>
    v.spin (c.before (by rwa [boxZ_set_k] at ht)) (ha.fst.pair hs) hz)

end View

/-! ## Integrating along rulings -/

section
variable [IntegrationTheory]

/-- Integrand of the plane primitive. -/
def planeD (g : Shot K) (μ : K) (a : Coord K) : M2 :=
  (1/2:K) • (g.screen μ a)⁻¹

/-- Plane primitive (before final extinction cutoff in ink). -/
def plane (g : Shot K) (μ : K) (a : Coord K) : M2 :=
  ∫ᶻ t in 0..a.2, g.planeD μ (a.1, t)

/-- Transported polarization (before a final cutoff). -/
def dyad (g : Shot K) (μ : K) (a : Coord K) : M2 :=
  root (g.screen μ a) * rot (-g.angle μ a)

namespace Recipe

def plane (G : Shot ℝ) (z : ℝ) (a : Coord ℝ) : Sq 2 :=
  Render.intervalIntegral 0 a.2 (fun t => (1/2:ℝ) • (screen G z (a.1, t))⁻¹)

def dyad (G : Shot ℝ) (z : ℝ) (a : Coord ℝ) : Sq 2 :=
  root (screen G z a) * rot (-angle G z a)

end Recipe

section

omit [ArcTheory] [IntegrationTheory] in
private theorem boxMap (s j : K) : Cart.boxMap 0 s j = s*j := by
  change 0 + (s-0)*j = _
  simp

variable {A R : Type} [AddCommGroup A] [Prices A] [Module K A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

/-- Liftability with displacement fixed. -/
def Stored (h : ℝ) (r : Gear) (g : Shot K) (w : K → Coord K → A) :=
  ∀ μ, LiftsOn (w μ) {a | Halo h r g μ a}

namespace Stored

variable {w : K → Coord K → A}

omit [ArcTheory] [IntegrationTheory] [AddCommGroup A] [Prices A] [Module K A]
  [Arcs A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem line (l : Stored h r g w) (μ b) :
    LiftsOn (fun t => w μ (b, t)) {t | Halo h r g μ (b, t)} :=
  (l μ).comp ((LiftsOn.const _).pair .id) (fun _ ht => ht)

omit [ArcTheory] [IntegrationTheory] [AddCommGroup A] [Prices A] [Module K A]
  [Arcs A] [Cart A] [AddCommGroup R] [Module ℝ R] [RepsCart A R] in
theorem segment (l : Stored h r g w) (c : Halo h r g μ a) :
    LiftsOn (fun t => w μ (a.1, t)) (boxZ 0 a.2).set :=
  (l.line μ _).mono (by rw [boxZ_set_k]; exact fun _ => c.before)

theorem derivative (l : Stored h r g w) (c : Halo h r g μ a) :
    HasDifZ (fun x : Coord K => ∫ᶻ t in 0..x.2, w μ (x.1, t))
      a (0, 1) (w μ a) := by
  refine (hasDifZ_primitive (l.line μ a.1) (fun _ => c.before)
    ⟨h, fun _ ht => ⟨c.spot.shift (.pair .self ht), c.high⟩⟩).congr_line ?_
  filter_upwards with t
  simp

end Stored

private theorem sweep [GenericTheory] (s : Site h r f x) (w : V → K → Coord K → A)
    (hl : ∀ v, Stored h r (f v) (w v))
    (hw : ∀ {y : B}, Site h r f y →
      FairZ (10^4*h) ((0:K), y) (fun z => w z.2.1 z.1 z.2.2)) :
    FairZ (10^5*h) ((0:K), x)
      (fun z => ∫ᶻ t in 0..z.2.2.2, w z.2.1 z.1 (z.2.2.1, t)) := by
  have n := s.nonneg
  have le : 10^4*h ≤ 10^5*h := by rarith [n]
  have sp (y : D) (hy : Near (10^5*h) (0, x) y) : Site h r f y.2 :=
    s.near (hy.snd.weaken (by rarith [n]))
  have hc (y : D) (hy : Near (10^5*h) (0, x) y) :
      Halo h r (f y.2.1) y.1 y.2.2 :=
    ⟨⟨s.good.snapshot _, (sp y hy).ink⟩, hy.fst.high.mono le⟩
  refine ⟨by rarith [n], ?_, fun y hy => ?_⟩
  · -- Disc holomorphicity by mapping through box parameters.
    rw [Hol]
    intro a ha hm
    refine arc_boxZ (.const 0) ha.snd.snd.snd
      (fun _ ht => (hl _).segment (hc _ (hm ht))) (fun j hj => ?_)
    have hv := Cart.mapsTo_boxMap 0 x.2.2 hj
    rw [boxZ_set_k, boxMap] at hv
    rw [unitZ_set_k] at hj
    simp only [boxMap]
    refine (hw (s.before hv)).hol.arc
      (ha.fst.pair (ha.snd.fst.pair
        (ha.snd.snd.fst.pair (ha.snd.snd.snd.mul (.const j))))) ?_
    intro t ht
    have hd := Near.weaken (hm ht) le
    refine Near.pair hd.fst (.pair hd.snd.fst (.pair hd.snd.snd.fst (mem_disc.mpr ?_)))
    rw [← sub_mul]
    exact (hd.snd.snd.snd.hi.mul_price (price01 hj)).mono (by rarith)
  · refine (price_integralZ_finite (p := -h) (q := -(10^4*h)) ?_
      ((hl _).segment (hc y hy)) ?_).mono (by rarith [n])
    · rw [boxZ_mass_k, sub_zero]
      exact (sp y hy).extent
    · rw [boxZ_set_k]
      intro t ht
      exact (hw ((sp y hy).before ht)).bound _
        (Near.pair ((Near.fst hy).weaken le) .self)

end

end

omit [ArcTheory] in
private theorem read_half : Reads (1/2:K) (fun [UIdx] => (1/2:ℝ)) :=
  Reads.one.div (.ofNat 2) two_ne_zero

theorem Site.planeD (s : Site h r f x) :
    FairZ (10^4*h) ((0:K), x) (fun z => (f z.2.1).planeD z.1 z.2.2) :=
  ((FairZ.const₀ (by zprice [] : Price 0 (1/2:K))).smul s.inv).mono
    (by rarith [s.nonneg])

variable [TransferTheory] [FilterTheory]

theorem Solo.store_spin (q : Solo h r g) : Stored h r g g.spin := by
  obtain ⟨F, hF⟩ := q.render
  exact fun μ => ⟨Recipe.spin F (rep μ), fun _ c _ ha =>
    View.spin ⟨q, hF⟩ c ha (.rep _)⟩

theorem Solo.store_planeD (q : Solo h r g) : Stored h r g g.planeD := by
  obtain ⟨F, hF⟩ := q.render
  exact fun μ => ⟨fun a => (1/2:ℝ) • (Recipe.screen F (rep μ) a)⁻¹, fun _ c _ ha =>
    read_half.smul (View.inv ⟨q, hF⟩ c ha (.rep _))⟩

section
variable [RenderIntegrationTheory] {F : Hy (Shot ℝ)} {A : Hy (Coord ℝ)} {z : Hy ℝ}

theorem View.plane (v : View h r g F) (c : Halo h r g μ a)
    (ha : Reads a A) (hz : Reads μ z) :
    Reads (g.plane μ a) (Recipe.plane F z A) :=
  render_boxZ_k .zero ha.snd (fun _ ht _ hs =>
    read_half.smul (v.inv (c.before (by rwa [boxZ_set_k] at ht)) (ha.fst.pair hs) hz))

theorem View.dyad (v : View h r g F) (c : Halo h r g μ a)
    (ha : Reads a A) (hz : Reads μ z) :
    Reads (g.dyad μ a) (Recipe.dyad F z A) :=
  (c.condition.read_root (v.screen c ha hz)).matMul (read_rot (v.angle c ha hz).neg)

end

variable [IntegrationTheory]

theorem Halo.d_angle (c : Halo h r g μ a) :
    HasDifZ (g.angle μ) a (0, 1) (g.spin μ a) :=
  (Solo.store_spin c.spot.good).derivative c

theorem Halo.d_plane (c : Halo h r g μ a) :
    HasDifZ (g.plane μ) a (0, 1) (g.planeD μ a) :=
  (Solo.store_planeD c.spot.good).derivative c

variable [GenericTheory]

theorem Site.plane (s : Site h r f x) :
    FairZ (10^5*h) ((0:K), x) (fun z => (f z.2.1).plane z.1 z.2.2) :=
  sweep s (fun v => (f v).planeD) (fun v => (s.good.snapshot v).store_planeD)
    (fun t => t.planeD)

variable [ElemTheory]

theorem Site.angle (s : Site h r f x) :
    FairZ (10^5*h) ((0:K), x) (fun z => (f z.2.1).angle z.1 z.2.2) :=
  sweep s (fun v => (f v).spin) (fun v => (s.good.snapshot v).store_spin) (fun t => t.spin)

theorem Site.dyad (s : Site h r f x) :
    FairZ (10^6*h) ((0:K), x) (fun z => (f z.2.1).dyad z.1 z.2.2) := by
  have hf := s.angle.neg
  have hr : FairZ (2*(10^5*h)) ((0:K), x) (fun z => rot (-(f z.2.1).angle z.1 z.2.2)) := by
    refine .matrix hf.cos.nonneg (fun i j => ?_)
    fin_cases i <;> fin_cases j
    · exact hf.cos
    · exact hf.sin.neg
    · exact hf.sin
    · exact hf.cos
  exact (s.root.matMul hr).mono (by rarith [s.nonneg])

theorem Site.charges (s : Site h r f x) : Charges h f x.1 x.2 where
  core := s.core.mono (by rarith [s.nonneg])
  ratio := s.ratio.mono (by rarith [s.nonneg])
  correction := s.correction.mono (by rarith [s.nonneg])
  mismatch := s.mismatch.mono (by rarith [s.nonneg])
  charge := s.charge.mono (by rarith [s.nonneg])
  rate := s.rate.mono (by rarith [s.nonneg])
  tilt := s.tilt.mono (by rarith [s.nonneg])
  gain := s.gain.mono (by rarith [s.nonneg])
  separation := s.separation.mono (by rarith [s.nonneg])
  jac := s.jac.mono (by rarith [s.nonneg])
  head := s.head.mono (by rarith [s.nonneg])
  opt := s.opt.mono (by rarith [s.nonneg])
  frame := s.frame.mono (by rarith [s.nonneg])
  screen := s.screen.mono (by rarith [s.nonneg])
  inv := s.inv.mono (by rarith [s.nonneg])
  root := s.root.mono (by rarith [s.nonneg])
  spin := s.spin.mono (by rarith [s.nonneg])
  angle := s.angle.mono (by rarith [s.nonneg])
  core_low := s.center.core_low.mono (by rarith [s.nonneg])
  jac_low := s.jac_low.mono (by rarith [s.nonneg])
  screen_low := s.condition.det.mono (by rarith [s.nonneg])
  diag_low := s.condition.diag.mono (by rarith [s.nonneg])
  ratio_low := s.ratio_low.mono (by rarith [s.nonneg])
  root_det_low := s.condition.root_det.mono (by rarith [s.nonneg])

end Shot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens
