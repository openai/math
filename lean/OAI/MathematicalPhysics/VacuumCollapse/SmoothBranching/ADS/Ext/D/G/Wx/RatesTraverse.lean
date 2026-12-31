module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesNormal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesLedger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Motion within a chord

For the two-endpoint rates argument in ADS `dann` (cf. F.C). We
prove motion equivalences. Recall the `Sample` definition: motion
within some sector, tested in **pocket coordinates**, with
extra precision for depth at very shallow depths.

* `Lens` equivalence: ignoring that extra precision, translate
  to affine and label motion. We can go on to slope motion.
* In the presence of good endpoints (`Crown`), `Sample` means
  that those coarser conditions hold and in addition **mark motion**
  has extra precision. Mark is a slope coordinate straightening the
  endpoints. The exact depth factorization from the preceding module
  makes this equivalence quite short.
* Also: taxi toward the hinge, enter from other lifts.
* Native to ordinary widths.
* Signature analyticity even across dark regions.
* Trace and proof of `Travel`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.KRing RealLinear

open ZoomCalc Geo DSL T.Glide Geo.Knot
open scoped ZoomCalc.Fast

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Paying chords -/

abbrev margin (c : Coil) (g : Gauge) := g.ang - c.fee

/-- At least a certain amount of margin. -/
structure Paid (y : Slip) (c : Coil) (g : Gauge) : Prop where
  lower : extra y ≤ g.time
  width : g.time + extra y ≤ g.ang
  upper : c.fee + extra y ≤ g.ang

variable {y : Slip} {c : Coil} {i : Band y.page} {g : Gauge}

namespace Traction
variable (h : Traction y c i)
include h

theorem fee_eq : c.fee = Wx.fee y i := h.fee

theorem valid : c.toPattern.Valid := h.tuned.pattern

theorem buffer : c.buffer = overhead y := by
  rw [← (toll y).1]
  have e := h.valid.χ
  rw [h.dial] at e
  exact e.uniq (ExactPrice.mon y.nextDialPrices.χ)

theorem budget :
    0 < c.cost ∧ c.cost ≤ c.buffer ∧ c.buffer ≤ c.broad ∧
    10^9 * c.broad < extra y ∧ 0 < extra y ∧
    10^8 * extra y < c.fee ∧ c.fee + 10^9 * extra y < capRate y := by
  unfold Pattern.broad
  rlinear [h.valid.cost_pos, h.valid.buffer_ge, h.buffer, toll y, fee_bounds y i, h.fee_eq]

theorem climate : Climate y c.b := ⟨_, show c.cost ≤ overhead y by
  rlinear [h.budget,h.buffer], h.valid.regular⟩

theorem drum {z} (e : c.Center z) : Drum c z := ⟨h.tuned,e⟩

theorem pocket : c.pocket = c.spindle.play := by
  funext a
  rw [Coil.pocket, Coil.place, h.rev, ite_eq_right (by decide)]

theorem angle (a) : c.pocket a 3 = c.Y a := by rw [h.pocket]; rfl

theorem level {a} (ha : c.Wavy a) : c.b.level (c.cart a) = c.depth a := by
  rw [← (h.tuned.place_at ha).pos]
  exact h.tuned.level ha

theorem depth_price {a} (ha : c.Wavy a) : Price (2 * c.fee) (c.depth a) :=
  (Site.at_center h.tuned ha).short.1

theorem le_depth {a} (ha : c.Wavy a) : 2 * c.fee ≤ kappa y (c.depth a) :=
  (le_kappa y).mpr ⟨show _ ≤ 2 * capRate y by rlinear [h.budget], h.depth_price ha⟩

theorem paid_of_legit {a} (ha : c.Wavy a) (e : Legit y g (c.depth a)) :
    Paid y c g :=
  ⟨by rlinear [e.bounds,spacing y], e.width, by rlinear [e.bounds,h.le_depth ha]⟩

end Traction

theorem Paid.bounds (p : Paid y c g) :
    0 < extra y ∧ extra y ≤ g.time ∧
    g.time + extra y ≤ g.ang ∧ c.fee + extra y ≤ g.ang ∧
    margin c g = g.ang - c.fee ∧ extra y ≤ margin c g :=
  ⟨extra_pos _,p.lower,p.width,p.upper,rfl, by unfold margin; rlinear [p.upper]⟩

theorem Paid.margin_pos (p : Paid y c g) : 0 < margin c g := by rlinear [p.bounds]

/-! ## Pocket and sector coarse boxes -/

abbrev rough (c : Coil) (g : Gauge) : Fin 4 → ℝ :=
  ![g.time, g.time, c.fee + g.ang, g.ang]

variable {z : K}

namespace Traction

variable (h : Traction y c i) (p : Paid y c g)
include h p

theorem rough_lower : ∀ j, g.time ≤ rough c g j :=
  le_four.mpr (by rlinear [p.bounds,h.budget])

omit h p in
theorem rough_width (x : K) (e : 2*c.fee ≤ kappa y x) :
    ∀ j, rough c g j ≤ widths y g x j := by
  intro j
  fin_cases j
  · exact le_rfl
  · exact le_rfl
  · change c.fee+g.ang ≤ g.ang+_
    rlinear [e]
  · exact le_rfl

variable {a b : Coord K}

theorem min_coord (m : b.1 ∈ box (labelWidths c g) a.1) (s : High g.ang (b.2 - a.2)) :
    High g.time (b - a) := by
  refine high_prod_iff.mpr ⟨high_pi_iff.mpr (fun j => ?_), s.mono (by rlinear [p.bounds])⟩
  fin_cases j
  · exact m 0
  · exact m 1
  · exact (mem_box_three.mp m).2.2.mono (by rlinear [p.bounds,h.budget])

omit p in
theorem stroke (s : Site c z a) (t : Site c z b) (m : c.pocket b ∈ box (rough c g) (c.pocket a)) :
    Stroke c z a b (margin c g) := by
  obtain ⟨_,_,x,v⟩ := mem_box_four.mp m
  rw [c.pocket_depth, c.pocket_depth] at x
  rw [h.angle, h.angle] at v
  unfold margin
  exact ⟨s, t, x.mono (by rlinear), v.mono (by rlinear)⟩

open Drum in
theorem rough_iff [ArcTheory] (s : Site c z a) (t : Site c z b) :
    c.pocket b ∈ box (rough c g) (c.pocket a) ↔
      b.1 ∈ box (labelWidths c g) a.1 ∧ High g.ang (b.2 - a.2) := by
  have d := h.drum s.center
  have bnd : c.broad ≤ g.time := by rlinear [p.bounds,h.budget]
  constructor
  · intro m
    have sb := h.stroke s t m
    have v := (seconds ..).high sb
    have third : ShortScale c z (2*c.fee) (fun a => a.1 2 - z) :=
      ⟨(Hol.id.fst.apply 2).sub (.const _), fun w => w.1⟩
    have u := third.high sb
    simp only [sub_sub_sub_cancel_right] at u
    rw [h.pocket] at m
    have r := d.high_back (d.valid.region s.short) bnd (box_disc (h.rough_lower p) m)
    rw [s.read,t.read] at r
    exact ⟨mem_box_three.mpr ⟨r.fst.apply 0, r.fst.apply 1, u.mono (by rlinear [p.bounds])⟩,
      v.mono (by rlinear [p.bounds])⟩
  · rintro ⟨m,v⟩
    have dl : High (2 * c.fee + margin c g) (b.1 2 - a.1 2) :=
      (mem_box_three.mp m).2.2.mono (by rlinear [p.bounds])
    have du : High (margin c g) (normAff c b - normAff c a) := by
      rw [normAff,normAff, ← sub_div]
      exact v.div d.length.low
    have x := d.X_reel.move rack_elastic s.wavy.1 (d.aff_price s.wavy) p.margin_pos.le dl du
    have y' := d.Z_reel.move rack_elastic s.wavy.1 (d.aff_price s.wavy) p.margin_pos.le dl du
    rw [X, X, d.at_norm, d.at_norm, ← sub_div] at x
    rw [Z, Z, d.at_norm, d.at_norm, ← sub_div, sub_sub_sub_cancel_right] at y'
    have r : High g.time (c.pocket b - c.pocket a) := by
      rw [h.pocket]
      exact d.high_play s.wavy t.wavy bnd (h.min_coord p m v)
    refine mem_box_four.mpr ⟨r.apply 0, r.apply 1, ?_, ?_⟩
    · rw [c.pocket_depth,c.pocket_depth]
      unfold margin at x
      zprice [x,d.diam]
    · rw [h.angle,h.angle]
      unfold margin at y'
      zprice [y',d.length]

end Traction

/-! ## A run in a fixed sector -/

structure Run (y : Slip) (c : Coil) (z : K) (g : Gauge)
    (a : K → Coord K) : Prop extends Paid y c g where
  site {t} : t ∈ delta → Site c z (a t)
  arc : Arc a
  line : Set.MapsTo (Prod.fst ∘ a) delta (box (labelWidths c g) (a 0).1)
  aff : Drift g.ang (Prod.snd ∘ a)

variable {a : K → Coord K}
variable {A : K → KV 3}

/-- Extra motion for depth. -/
def FineStep (y : Slip) (c : Coil) (g : Gauge) (a : K → Coord K) : Prop :=
  ∀ t ∈ delta, High (g.ang + kappa y (c.depth (a 0)) / 2)
    (c.depth (a t) - c.depth (a 0))

theorem Lens.run (l : Lens y c g a) (k : c.Tuned) : ∃ z, Run y c z g a :=
  let ⟨_, e, s⟩ := l.sector
  ⟨_, ⟨l.lower,l.width,l.upper⟩, fun ht => ⟨⟨k,e⟩, s _ ht⟩, l.arc,l.line,l.slide⟩

namespace Run
variable (r : Run y c z g a)
include r

theorem start : Site c z (a 0) := r.site zero_mem_delta
theorem drum : Drum c z := r.start.toSector

theorem lens : Lens y c g a :=
  ⟨r.arc, ⟨z, r.start.center, fun _ ht => (r.site ht).wavy⟩,
    r.lower,r.width,r.upper,r.line,r.aff⟩

variable (h : Traction y c i)
include h

theorem pocket : Arc (c.pocket ∘ a) := by
  rw [h.pocket]
  exact r.drum.play r.arc (fun _ ht => (r.site ht).wavy)

theorem le_depth : 2 * c.fee ≤ kappa y (c.depth (a 0)) := h.le_depth r.start.wave

theorem box [ArcTheory] :
    Set.MapsTo (c.pocket ∘ a) delta (box (rough c g) (c.pocket (a 0))) :=
  fun _ ht => (h.rough_iff r.toPaid r.start (r.site ht)).mpr ⟨r.line ht,r.aff.delta ht⟩

theorem sample [ArcTheory] (f : Fair c.b g A) (e : Legit y g (c.depth (a 0)))
    (d : FineStep y c g a) :
    Sample y c g A a where
  arc := r.arc
  sector := ⟨z, r.start.center, fun _ ht => (r.site ht).wavy⟩
  legit := e
  probe := by
    refine ⟨f,r.pocket h,trivial, ?_⟩
    intro t ht
    obtain ⟨m,n,_,v⟩ := mem_box_four.mp (r.box h ht)
    refine mem_box_four.mpr ⟨m,n,?_,v⟩
    change High (g.ang + kappa y (c.pocket (a 0) 2)/2) (c.pocket (a t) 2 - c.pocket (a 0) 2)
    rw [c.pocket_depth,c.pocket_depth]
    exact d t ht

end Run

theorem Run.of_box [ArcTheory] (h : Traction y c i) (p : Paid y c g)
    (s : ∀ t ∈ delta, Site c z (a t)) (w : Arc a)
    (m : Set.MapsTo (c.pocket ∘ a) delta (ZoomCalc.box (rough c g) (c.pocket (a 0)))) :
    Run y c z g a :=
  have e := fun t ht => (h.rough_iff p (s 0 zero_mem_delta) (s t ht)).mp (m ht)
  ⟨p, fun ht => s _ ht, w, fun _ ht => (e _ ht).1, w.snd, fun ht => (e _ ht).2⟩

namespace Sample

variable (s : Sample y c g A a)
include s

theorem fine : FineStep y c g a := by
  intro t ht
  have m : High (g.ang + kappa y (c.pocket (a 0) 2)/2) (c.pocket (a t) 2 - c.pocket (a 0) 2) :=
    s.probe.move ht 2
  rwa [c.pocket_depth,c.pocket_depth] at m

theorem level {t} (ht : t ∈ delta) :
    kappa y (c.depth (a t)) = kappa y (c.depth (a 0)) :=
  kappa_move s.legit (s.fine t ht)

theorem run [ArcTheory] (h : Traction y c i) : ∃ z, Run y c z g a := by
  obtain ⟨z,e,w⟩ := s.sector
  have start : c.Wavy (a 0) := ⟨_,e,w zero_mem_delta⟩
  refine ⟨z, Run.of_box h (h.paid_of_legit start s.legit)
    (fun _ ht => ⟨h.drum e,w ht⟩) s.arc ?_⟩
  have l : 2*c.fee ≤ kappa y (c.pocket (a 0) 2) := by
    rw [c.pocket_depth]
    exact h.le_depth start
  exact fun _ ht => box_anti (Traction.rough_width (g := g) _ l) (s.probe.move ht)

end Sample

/-! ## Tracks -/

open Drum

variable {l : K → Launch K}

section
omit [Request] [Design] [Forecast]

theorem Slipstream.edge (s : Slipstream c g A l) {t} (ht : t ∈ delta) :
    High (2*c.fee + margin c g) (l t 2 - l 0 2) :=
  (mem_box_three.mp (s.move ht)).2.2.mono (by unfold margin; rlinear)

theorem tracks {S} {p} (e : Elastic c S) (hp : 0 ≤ p) (w : Arc l) (m : l 0 ∈ S)
    (d : ∀ t ∈ delta, High (2*c.fee + p) (l t 2 - l 0 2)) :
    Tracks c S p l :=
  ⟨e,hp,w, fun ht => e m ((d _ ht).mono (by rlinear [hp])), fun ht => d _ ht⟩

theorem Tracks.top [ArcTheory] {p} (s : Tracks c (rack c z) p l)
    (d : Drum c z) (k : Crown c 4 (l 0)) : Tracks c (topRack c z) p l :=
  tracks (topRack_elastic d.tuned) s.nonneg s.arc ⟨s.mem zero_mem_delta, k⟩
    (fun _ ht => s.delta ht)

theorem Slipstream.tracks (s : Slipstream c g A l)
    (m : l 0 ∈ rack c z) (p : 0 ≤ margin c g) : Tracks c (rack c z) (margin c g) l :=
  Wx.tracks rack_elastic p s.arc m (fun _ ht => s.edge ht)

theorem Slipstream.crown [ArcTheory] (s : Slipstream c g A l)
    (h : c.Tuned) (p : c.fee < g.ang) {t r} (ht : t ∈ delta) :
    Crown c r (l t) ↔ Crown c r (l 0) :=
  have e : High (2*c.fee) (l t 2 - l 0 2) :=
    (s.edge ht).mono (by unfold margin; rlinear [p])
  ⟨fun k => k.slide h e.sub_symm, fun k => k.slide h e⟩

theorem Slipstream.endpoints [ArcTheory] [ElemTheory] [Jump]
    (s : Slipstream c g A l) (h : c.Tuned) (k : Crown c 4 (l 0)) (p : c.fee < g.ang) :
    Drift (margin c g) (lo c ∘ l) ∧ Drift (margin c g) (hi c ∘ l) := by
  obtain ⟨z,e,t⟩ := k.pure
  have d : Drum c z := ⟨h,e⟩
  have r := (s.tracks t (sub_nonneg.mpr p.le)).top d k
  exact ⟨(r.reel d.braid.left (.const .zero)).toDrift, (r.reel d.braid.right (.const .zero)).toDrift⟩

end

namespace Run
variable (r : Run y c z g a)
include r

theorem tracks : Tracks c (rack c z) (margin c g) (Prod.fst ∘ a) :=
  ⟨rack_elastic,r.margin_pos.le,r.arc.fst,fun ht => (r.site ht).wavy.1,
    fun ht => (mem_box_three.mp (r.line ht)).2.2.mono (by unfold margin; rlinear)⟩

theorem flutter : Flutter (margin c g) (normAff c ∘ a) where
  arc := by
    change Arc (fun t => (a t).2 / c.ℓ)
    simp only [div_eq_mul_inv]
    exact r.arc.snd.mul (.const _)
  delta {t} ht := by
    change High _ ((a t).2 / c.ℓ - (a 0).2 / c.ℓ)
    rw [← sub_div]
    exact (r.aff.delta ht).div r.drum.length.low
  price ht := r.drum.aff_price (r.site ht).wavy

theorem slope [ArcTheory] :
    Flutter (margin c g) (c.wing.warp.slope ∘ a) :=
  (r.tracks.reel r.drum.slope_reel r.flutter).congr fun _ _ =>
    congrArg _ (r.drum.at_norm _)

theorem mark [ArcTheory] [ElemTheory] [Jump] (k : Crown c 4 (a 0).1) :
    Flutter (margin c g) (mark c ∘ a) :=
  (r.tracks.top r.drum k).reel r.drum.braid.reel_fraction r.slope

end Run

theorem run_aff (d : Drum c z) (p : Paid y c g)
    (k : Tracks c (rack c z) (margin c g) l)
    (m : Set.MapsTo l delta (box (labelWidths c g) (l 0)))
    {u : K → K} (f : Flutter (margin c g) u) :
    Run y c z g (fun t => at_u c (l t) (u t)) :=
  have s := (f.toDrift.scale d.length.price).mono (q := g.ang) (by unfold margin; rlinear)
  ⟨p,fun ht => d.site (k.mem ht) (f.price ht),k.arc.pair s.arc,m,s⟩

theorem run_slope [ArcTheory] (d : Drum c z) (p : Paid y c g)
    (k : Tracks c (rack c z) (margin c g) l)
    (m : Set.MapsTo l delta (box (labelWidths c g) (l 0)))
    {v : K → K} (f : Flutter (margin c g) v) :
    Run y c z g (fun t => here c (l t) (v t)) := by
  simp_rw [← d.at_un]
  exact run_aff d p k m (k.reel d.un_reel f)

/-! ## The stronger motion equivalence -/

section
omit [Request] [Design] [Forecast]

/-- For depth motion finer than the coarse chord widths, we are
near one or the other endpoint; there the depth polynomial is
invertible. -/
private theorem poly_iff {p q r : ℝ} {w v U V : K}
    (hp : 0 ≤ p) (hr : r ≤ q + p)
    (hw : Price 0 w) (dv : High p (v - w))
    (k : Price q (w * (1-w))) (vUnit : ExactPrice 0 V)
    (d : High p (V - U)) :
    High r (V * (v * (1-v)) - U * (w * (1-w))) ↔ High r (v - w) := by
  have e : High r ((V - U) * (w * (1-w))) :=
    (d.mul_price k).mono (by rlinear [hr])
  let C := (1-v) - w
  have pc : Price 0 C := by unfold C; zprice [hw,dv,hp]
  have a : V * (v * (1-v)) - U * (w * (1-w)) =
      V * (v - w) * C + (V - U) * (w * (1-w)) := by unfold C; kring
  rw [a]
  constructor
  · intro h
    have b : High r (V * (v - w) * C) := by
      simpa only [add_sub_cancel_right] using h.sub e
    by_cases b' : r ≤ p
    · exact dv.mono b'
    have k' := k.high (show 0 < q by rlinear [hr,b'])
    have lc : Low 0 C := by
      have f : (C+(v-w))^2 + 4*(w*(1-w)) = 1 := by unfold C; kring
      zprice [f, k', dv.mono hp]
    zprice [b,vUnit,lc]
  · intro h
    exact High.add (by zprice [h,pc,vUnit]) e

end

theorem Traction.rates (h : Traction y c i) {v : Coord K} (t : c.Wavy v) (g : Gauge) :
    let x := c.depth v
    let r := rate y c g x
    let d := depthPrice y c x
    0 ≤ d ∧ d = kappa y x - 2*c.fee ∧ margin c g ≤ r ∧ r ≤ d + margin c g ∧
      g.ang + kappa y x / 2 = 2*c.fee + r := by
  dsimp only [rate,depthPrice,margin]
  rlinear [h.le_depth t]

variable [ArcTheory]

section
open scoped KArith
variable [ElemTheory] [Jump]

theorem Run.fine_iff (r : Run y c z g a) (h : Traction y c i) (k : Crown c 4 (a 0).1) :
    FineStep y c g a ↔ Drift (rate y c g (c.depth (a 0))) (Wx.mark c ∘ a) := by
  let w := Wx.mark c ∘ a
  have f : Flutter (margin c g) w := r.mark k
  have l := r.tracks.top r.drum k
  obtain ⟨U, hU, eq⟩ := r.drum.braid.poly
  let u t := U (a t).1 (w t)
  have d : Flutter (margin c g) u := l.reel hU f
  have aux : ∀ t ∈ delta, Gold (u t) ∧
      c.depth (a t) = c.diam * (u t * (w t * (1-w t))) := by
    intro t ht
    obtain ⟨g', e⟩ := eq _ _ (l.mem ht) (f.price ht)
    refine ⟨g', ?_⟩
    have s : step c (a t).1 (w t) = c.wing.warp.slope (a t) :=
      r.drum.braid.step_fraction (l.mem ht) _
    have x : here c (a t).1 (c.wing.warp.slope (a t)) = a t :=
      Prod.ext rfl (h.tuned.warp_legal.aff_slope (a t).1 (a t).2)
    simp only [Function.comp_apply] at e
    rw [s, depth, x, mul_assoc] at e
    exact e
  obtain ⟨u0, e0⟩ := aux _ zero_mem_delta
  have k0 : Price (depthPrice y c (c.depth (a 0))) (w 0 * (1-w 0)) := by
    have p0 := price_kappa y (c.depth (a 0))
    nth_rw 2 [e0] at p0
    unfold depthPrice
    zprice [p0,u0.exact,r.drum.diam]
  obtain ⟨_,_,_,hr,e⟩ := h.rates r.start.wave g
  have iff' : ∀ t ∈ delta,
      High (g.ang + kappa y (c.depth (a 0)) / 2) (c.depth (a t) - c.depth (a 0)) ↔
        High (rate y c g (c.depth (a 0))) (w t - w 0) := by
    intro t ht
    obtain ⟨ut, et⟩ := aux _ ht
    rw [← poly_iff r.margin_pos.le hr (f.price zero_mem_delta) (f.delta ht)
      k0 ut.exact (d.delta ht), e, et]
    nth_rw 2 [e0]
    rw [← mul_sub]
    zprice [r.drum.diam]
  exact ⟨fun m => ⟨f.arc, fun ht => (iff' _ ht).mp (m _ ht)⟩,
    fun m _ ht => (iff' _ ht).mpr (m.delta ht)⟩

theorem Sample.marks (s : Sample y c g A a) (h : Traction y c i) (k : Crown c 4 (a 0).1) :
    Drift (rate y c g (c.depth (a 0))) (mark c ∘ a) :=
  let ⟨_, r⟩ := s.run h
  (r.fine_iff h k).mp s.fine

theorem Slipstream.via (s : Slipstream c g A l) (h : Traction y c i) (k : Crown c 4 (l 0))
    (v : K → K) (hv : Price 0 (v 0)) :
    let a := fun t => here c (l t) (v t)
    Legit y g (c.depth (a 0)) →
    Drift (rate y c g (c.depth (a 0))) (fun t => fraction c (l t) (v t)) →
    Sample y c g A a := by
  intro a legit dr
  obtain ⟨z,e,m⟩ := k.pure
  have d := h.drum e
  have wa : c.Wavy (a 0) := (d.here_site m hv).wave
  have p := h.paid_of_legit wa legit
  have t := s.tracks m p.margin_pos.le
  have n := t.top d k
  have f := (dr.mono (h.rates wa g).2.2.1).flutter p.margin_pos.le
    (d.braid.reel_fraction.price ⟨m,k⟩ hv)
  have vf : Flutter (margin c g) v :=
    (n.reel d.braid.reel_step f).congr fun _ ht => d.braid.step_fraction (n.mem ht) _
  have r : Run y c z g a := run_slope d p t s.move vf
  refine r.sample h s.fair legit ((r.fine_iff h k).mpr (dr.congr ?_))
  intro t _
  exact (congrArg (fraction c (l t)) (h.tuned.warp_legal.slope_aff (l t) (v t))).symm

theorem Slipstream.step (s : Slipstream c g A l) (h : Traction y c i) (k : Crown c 4 (l 0))
    (w : K → K) (hw : Price 0 (w 0)) :
    let a := fun t => here c (l t) (Wx.step c (l t) (w t))
    Legit y g (c.depth (a 0)) →
    Drift (rate y c g (c.depth (a 0))) w →
    Sample y c g A a := by
  intro a legit dr
  obtain ⟨z,e,m⟩ := k.pure
  have d := h.drum e
  have v := d.braid.reel_step.price ⟨m,k⟩ hw
  have wa : c.Wavy (a 0) := (d.here_site m v).wave
  have n := (s.tracks m (h.paid_of_legit wa legit).margin_pos.le).top d k
  exact s.via h k (fun t => Wx.step c (l t) (w t)) v legit (dr.congr
    fun _ ht => (d.braid.fraction_step (n.mem ht) _).symm)

/-! ## Toward the hinge -/

omit [ElemTheory]
omit [Jump] in
theorem Run.flat (r : Run y c z g a) (h : Traction y c i)
    (sh : Low (2*c.fee) (c.depth (a 0))) :
    FineStep y c g a := by
  intro t ht
  have le := (price_kappa y _).le sh
  have x := (mem_box_four.mp (r.box h ht)).2.2.1
  simpa only [Function.comp_apply,c.pocket_depth] using x.mono
    (show g.ang + kappa y (c.depth (a 0))/2 ≤ _ by rlinear [le])

theorem Slipstream.edge_sample (s : Slipstream c g A l) (h : Traction y c i)
    (k : Crown c 4 (l 0)) (e : K) (he : High c.fee e)
    (legit : Legit y g (c.depth (l 0, e))) : Sample y c g A (fun t => (l t, e)) := by
  obtain ⟨z,z0,m⟩ := k.pure
  have d := h.drum z0
  have wa : c.Wavy (l 0, e) := ⟨_, z0, m, he.price⟩
  have p := h.paid_of_legit wa legit
  have r : Run y c z g (fun t => (l t, e)) :=
    ⟨p, fun ht => ⟨d, (s.tracks m p.margin_pos.le).mem ht, he.price⟩,
      s.arc.pair (.const _), s.move, .const _⟩
  refine r.sample h s.fair legit (r.flat h ?_)
  have u : High 0 (normAff c (l 0,e)) := (he.div d.length.low).mono (by rlinear)
  have x := (d.edge_gold ⟨m,k⟩ u).low
  rw [X, d.at_norm (l 0,e)] at x
  change Low _ (c.depth (l 0,e))
  zprice [x, d.diam]

omit [Jump] [ArcTheory] in
theorem Run.steer (r : Run y c z g a) {e s} (he : Price c.fee e) (ps : Price 0 s) :
    Run y c z g (taxi e s ∘ a) where
  toPaid := r.toPaid
  site ht := by
    refine ⟨r.drum, (r.site ht).wavy.1, ?_⟩
    change Price _ ((1-s) * (a _).2 + s*e)
    zprice [ps, he, (r.site ht).wavy.2]
  arc := r.arc.fst.pair (((Arc.const _).mul r.arc.snd).add (.const _))
  line := r.line
  aff := by
    refine ⟨((Arc.const _).mul r.arc.snd).add (.const _), fun {t} ht => ?_⟩
    change High _ ((1-s) * (a t).2 + _ - ((1-s) * (a 0).2 + _))
    rw [add_sub_add_right_eq_sub, ← mul_sub]
    have m : High g.ang ((a t).2 - (a 0).2) := r.aff.delta ht
    zprice [ps,m]

omit [Jump] [ArcTheory] [Request] [Design] [Forecast] in
private theorem mix {x y s : K} (f : Fuzzy x y) (m : s ∈ Set.Icc (0 : K) 1) :
    Fuzzy x ((1-s)*x + s*y) := by
  rcases le_total x y with e|e
  · exact .of_le (by karith [m.1 * e])
  · exact f.trans_right (by karith [(sub_nonneg.mpr m.2) * e])

theorem Sample.toward_hinge (sa : Sample y c g A a) (h : Traction y c i)
    (k : Crown c 4 (a 0).1) (hp : 0 < c.depth (a 0))
    {e} (he : High c.fee e) {s} (hs : s ∈ Set.Icc (0 : K) 1) :
    Sample y c g A (taxi e s ∘ a) ∧ Fuzzy (c.depth (a 0)) (c.depth (taxi e s (a 0))) := by
  obtain ⟨z,r⟩ := sa.run h
  have d := r.drum
  let b := taxi e s ∘ a
  have ps := Knot.price01 hs
  have rb : Run y c z g b := r.steer he.price ps
  obtain ⟨W,hW,eq⟩ := d.steer ((he.div d.length.low).mono (by rlinear)) hs
  let w t := W (a t).1 (normAff c (a t))
  have aux : ∀ t ∈ delta,
      Gold (w t) ∧ Fuzzy (c.depth (a t) / c.diam) (w t) ∧
        c.depth (b t) = (1-s) * c.depth (a t) + s * c.diam * w t := by
    intro t ht
    have m : (a t).1 ∈ topRack c z := (r.tracks.top d k).mem ht
    have n : Price 0 (normAff c (a t)) := r.flutter.price ht
    have g' := eq _ _ m n
    have e' : (1-s) * normAff c (a t) + s * (e / c.ℓ) = normAff c (b t) := by
      unfold normAff
      change _ = ((1-s) * (a t).2 + s*e)/_
      kring
    have n' : at_u c (a t).1 (normAff c (b t)) = b t := d.at_norm (b t)
    rw [e', X, X, d.at_norm, n'] at g'
    refine ⟨g'.1, g'.2.1, ?_⟩
    dsimp only [w]
    kring [g'.2.2,d.diam.low.ne_zero]
  obtain ⟨gw,f,e0⟩ := aux _ zero_mem_delta
  have db : Fuzzy (c.depth (a 0)) (c.depth (b 0)) := by
    have f' := f.mul_left d.valid.diam_pos.le
    rw [mul_div_cancel₀ _ d.diam.low.ne_zero] at f'
    rw [e0,mul_assoc s]
    exact mix f' hs
  let q := kappa y (c.depth (b 0))
  have pb : Price q (c.depth (b 0)) := price_kappa ..
  have pa := db.price hp.le pb
  have qb : q ≤ kappa y (c.depth (a 0)) := (le_kappa y).mpr ⟨kappa_le .., pa⟩
  have m : Price q (s*c.diam) := by
    rw [e0] at pb
    zprice [pb,pa,ps,gw.exact]
  refine ⟨rb.sample h sa.probe.fair (sa.legit.less qb) ?_, db⟩
  intro t ht
  change High (g.ang + q / 2) _
  rw [(aux t ht).2.2,e0,add_sub_add_comm, ← mul_sub, ← mul_sub]
  refine High.add (by zprice [ps,qb,sa.fine t ht]) ?_
  have v : High (g.ang-c.fee) (w t - w 0) := (r.tracks.reel hW r.flutter).delta ht
  have w' : 2*c.fee ≤ q := rb.le_depth h
  zprice [w',v,m]

/-! ## Other lifts -/

end

section
omit [Request] [Design] [Forecast] [ArcTheory]

theorem relay_chart {b : Ann K} {w} (h : b.Regular w)
    {u v u' v'} (hu : u ∈ b.pocketBand) (hv : v ∈ b.pocketBand)
    (e : b.pocketChart u = b.pocketChart v)
    (h' : u' ∈ b.pocketBand)
    (d : u' - v' = u - v) :
    v' ∈ b.pocketBand ∧ b.pocketChart u' = b.pocketChart v' := by
  have k (i) : u' i - v' i = u i - v i := congrFun d i
  have m : v' ∈ b.pocketBand := by
    have z : u' 2 = v' 2 := sub_eq_zero.mp (by rw [k,(Peer.of_chart h hu hv e).depth,sub_self])
    change b.Wide (b.atDepth (v' 2))
    rw [←z]
    exact h'
  have d' : b.pocket u' - b.pocket v' = b.pocket u - b.pocket v := by
    funext i
    fin_cases i <;> simp [Ann.pocket, Ann.atDepth, ←sub_div, ←sub_mul,k]
  refine ⟨m,(h.chart_eq (q := b.pocket u') (r := b.pocket v') h' m).mpr ?_⟩
  rw [d']
  exact (h.chart_eq hu hv).mp e

theorem relay_box {n : ℕ} {w : Fin n → ℝ} {x y : KV n} (m : y ∈ box w x)
    (d : KV n) :
    d+y ∈ box w (d+x) := fun j => by
  change High _ (d j + y j - (d j + x j))
  rw [add_sub_add_left_eq_sub]; exact m j

end

namespace Traction

variable (h : Traction y c i) {p : K → K4} {q : Coord K} {τ : K}
include h

theorem reboard
    (w : Arc p) (t0 : τ ∈ delta) (v0 : p τ ∈ c.b.pocketBand)
    (wq : c.Wavy q) (e : c.cart q = c.b.pocketChart (p τ))
    (b : Paid y c g)
    (m : Set.MapsTo p delta (box (rough c g) (p 0))) :
    ∃ z a, Run y c z g a ∧ a τ = q ∧
      (∀ t ∈ delta, c.cart (a t) = c.b.pocketChart (p t)) ∧
      (∀ t ∈ delta, c.depth (a t) = p t 2) := by
  have vq := h.tuned.band wq
  obtain ⟨z,y0,w0⟩ := wq
  have d := h.drum y0
  have s : Site c z q := ⟨d,w0⟩
  let u t := (c.pocket q - p τ) + p t
  have m' : Set.MapsTo u delta (box (rough c g) (u 0)) :=
    fun _ ht => relay_box (m ht) _
  have mτ : u τ = c.spindle.play q := by unfold u; rw [sub_add_cancel,h.pocket]
  have sh : ∀ t ∈ delta, c.short z (u t) := by
    intro t ht
    have mu : u t ∈ box (rough c g) (c.spindle.play q) := by
      rw [← mτ, box_eq (m' t0)]
      exact m' ht
    obtain ⟨_,_,x,v⟩ := mem_box_four.mp mu
    exact s.near (x.mono (by rlinear [b.bounds])) (v.mono (by rlinear [b.bounds]))
  let a t := (c.chord z).back (u t)
  have sit : ∀ t ∈ delta, Site c z (a t) := fun t ht => d.back (sh t ht)
  have ep : ∀ t ∈ delta, c.pocket (a t) = u t := by
    rw [h.pocket]; exact fun t ht => Sector.play d (sh t ht)
  have ar : Arc a := d.hol_back ((Arc.const _).add w) (fun _ ht => d.valid.region (sh _ ht))
  have r : Run y c z g a := by
    refine Run.of_box h b sit ar (fun t ht => ?_)
    rw [Function.comp_apply, ep t ht, ep 0 zero_mem_delta]
    exact m' ht
  have vk : ∀ t ∈ delta, c.pocket (a t) ∈ c.b.pocketBand :=
    fun _ ht => h.tuned.band (sit _ ht).wave
  have em : ∀ t ∈ delta, (p t ∈ c.b.pocketBand) ∧ c.cart (a t) = c.b.pocketChart (p t) :=
    fun t ht => relay_chart h.valid.regular vq v0 e (vk t ht) (ep t ht ▸ add_sub_cancel_right ..)
  refine ⟨_,_,r, by unfold a; rw [mτ,s.read], fun _ ht => (em _ ht).2, fun t ht => ?_⟩
  rw [← c.pocket_depth]
  exact (Peer.of_chart h.valid.regular (vk t ht) (em t ht).1 (em t ht).2).depth

theorem enter
    (w : Probe c.b (scope y g Set.univ) A p)
    (t0 : τ ∈ delta) (v0 : p τ ∈ c.b.pocketBand)
    (wq : c.Wavy q) (e : c.cart q = c.b.pocketChart (p τ))
    (k : Legit y g (p τ 2)) :
    ∃ a, Sample y c g A a ∧ a τ = q ∧
      ∀ t ∈ delta, c.cart (a t) = c.b.pocketChart (p t) := by
  have dq : c.depth q = p τ 2 := by
    rw [← c.pocket_depth]
    exact (Peer.of_chart h.valid.regular (h.tuned.band wq) v0 e).depth
  have eq : kappa y (p τ 2) = kappa y (p 0 2) := kappa_move' k (w.move t0 2)
  have kd : 2 * c.fee ≤ kappa y (p 0 2) := by rw [← eq, ← dq]; exact h.le_depth wq
  obtain ⟨_,a,r,e0,ec,ed⟩ := h.reboard w.arc t0 v0 wq e (h.paid_of_legit wq (dq.symm ▸ k))
    (fun _ ht => box_anti (rough_width (g := g) _ kd) (w.move ht))
  refine ⟨a,r.sample h w.fair (by rw [ed 0 zero_mem_delta]; exact k.less eq.ge) ?_, e0, ec⟩
  intro t ht
  rw [ed t ht, ed 0 zero_mem_delta]
  exact w.move ht 2

end Traction

/-! ## Native widths

Along a native trajectory with tight label and slope motion, the
normalized depth itself has tight motion. Through a point of the
support this suffices for fine motion.
-/

omit [ArcTheory] in
theorem Bed.rate {x v r} (b : Bed y c i r x v) :
    kappa y (depth c x v) ≤ 2 * scopeFee y i := by
  unfold scopeFee
  rw [← mul_assoc]
  exact (price_kappa ..).le b.low

omit [ArcTheory] in
theorem Bed.leg {x v r} (b : Bed y c i r x v) :
    Legit y (activeGauge y i) (depth c x v) :=
  legit_active _ _ b.rate

namespace Traction

variable (h : Traction y c i)
include h

omit [ArcTheory] in
theorem headroom :
    let g := activeGauge y i
    let p := 4 * feeGap y i
    Paid y c g ∧
    margin c g ≤ p ∧
    g.ang + scopeFee y i ≤ 2 * c.fee + p ∧
    2 * c.fee + p ≤ 2.01 * capRate y := by
  dsimp only [margin]
  have a := amounts y
  have b := fees y i
  have t := (active_times y i).1
  have u := active_ang y i
  have v := h.fee_eq
  refine ⟨⟨?_, (modest_active y i).2.2.2.1, ?_⟩, ?_⟩ <;> rlinear [a,b,t,u,v]

variable {v : K → K}

/-- Sampling along the tightly moving slope. -/
theorem tight {r τ}
    (s : Slipstream c (activeGauge y i) A l)
    (w : ∀ t ∈ delta, High (2 * c.fee + 4 * feeGap y i) (l t 2 - l 0 2))
    (dr : Drift (4 * feeGap y i) v)
    (tm : τ ∈ delta) (b : Bed y c i r (l τ) (v τ)) :
    Sample y c (activeGauge y i) A (fun t => here c (l t) (v t)) := by
  obtain ⟨p,lw,fine,_⟩ := h.headroom
  have pos := p.margin_pos.le.trans lw
  obtain ⟨z,z0,m⟩ := b.pure
  have d := h.drum z0
  have m0 : l 0 ∈ rack c z := rack_elastic m ((w _ tm).sub_symm.mono (by rlinear [pos]))
  have t := tracks rack_elastic pos s.arc m0 w
  have vf := dr.flutter pos (by zprice [b.slope,(dr.delta tm).mono pos])
  have x := (t.reel d.X_reel (t.reel d.un_reel vf)).toDrift.scale d.diam.price
  have x' : Drift ((activeGauge y i).ang + kappa y (depth c (l τ) (v τ))/2)
      (fun t => depth c (l t) (v t)) :=
    (x.mono (by rlinear [b.rate,fine])).congr fun _ _ => by
      dsimp only
      rw [X,d.at_un,mul_div_cancel₀ _ d.diam.low.ne_zero]; rfl
  have e := kappa_move b.leg (x'.delta tm).sub_symm
  have g := run_slope d p (s.tracks m0 p.margin_pos.le) s.move
    ⟨dr.mono lw, vf.price⟩
  refine g.sample h s.fair (b.leg.less e.le) ?_
  intro t ht
  exact (x'.delta ht).mono (by rw [←e]; exact le_rfl)

theorem air {r f}
    (n : Native y c i r f)
    (s : Slipstream c (activeGauge y i) A l)
    (w : ∀ t ∈ delta, High (2 * c.fee + 4 * feeGap y i) (l t 2 - l 0 2))
    (dr : Drift (4 * feeGap y i) v) :
    Arc (fun t => f (A t) (l t) (v t)) := by
  by_cases e : ∀ t ∈ delta, f (A t) (l t) (v t) = 0
  · exact (Arc.const 0).congr fun _ ht => (e _ ht).symm
  push Not at e
  obtain ⟨_,tm,u⟩ := e
  exact (n.path (h.tight s w dr tm (n.support u))).congr fun _ _ =>
    congrArg _ (h.tuned.warp_legal.slope_aff ..)

end Traction

omit [Request] [Design] [Forecast] [ArcTheory] in
theorem Slipstream.widen (s : Slipstream c g A l) {g'} (w : Wider g' g) :
    Slipstream c g' A l :=
  ⟨s.fair.mono w,s.arc, fun _ ht =>
    let ⟨x,y,z⟩ := mem_box_three.mp (s.move ht)
    mem_box_three.mpr ⟨x.mono w.time, y.mono w.time, z.mono (by rlinear [w.ang])⟩⟩

omit [Request] [Design] [Forecast] [ArcTheory] in
theorem high_delta {E : Type} [Prices E] [AddCommGroup E] [PriceGroup E]
    {f : K → E} {p x} (m : Set.MapsTo f delta (disc p x)) {t} (ht : t ∈ delta) :
    High p (f t - f 0) :=
  High.sub_trans (m ht) (High.sub_symm (m zero_mem_delta))

namespace Traction
variable (h : Traction y c i)
include h

omit [ArcTheory] in
theorem tiny (u : Arc A) (w : Arc l)
    (e : ∀ t ∈ delta, High (2.1 * capRate y) (A t - A 0))
    (m : ∀ t ∈ delta, High (2.1 * capRate y) (l t - l 0)) :
    Slipstream c (activeGauge y i) A l ∧
    (∀ t ∈ delta, High (2 * c.fee + 4 * feeGap y i) (l t 2 - l 0 2)) ∧
    4 * feeGap y i ≤ 2.1 * capRate y := by
  let g := activeGauge y i
  have m0 := modest_active y i
  have cap :
      capRate y ≤ 2.1 * capRate y ∧
      g.time ≤ 2.1 * capRate y ∧ c.fee + g.ang ≤ 2.1 * capRate y ∧
      2 * c.fee + 4 * feeGap y i ≤ 2.1 * capRate y ∧
      4 * feeGap y i ≤ 2.1 * capRate y := by
    dsimp only [g]; rlinear [m0.bounds,h.budget,h.headroom.2.2.2]
  obtain ⟨a,b,j,k,n⟩ := cap
  refine ⟨⟨h.climate.fair_tiny m0 u (fun _ ht => (e _ ht).mono a),w,?_⟩,
    fun _ ht => ((m _ ht).apply 2).mono k, n⟩
  intro t ht
  have d := m _ ht
  exact mem_box_three.mpr ⟨(d.apply 0).mono b, (d.apply 1).mono b, (d.apply 2).mono j⟩

theorem dropoff : Handoff y c i where
  air n _ := h.air n
  native n _ := by
    refine ⟨n.lifts, ?_⟩
    intro x p ap m
    obtain ⟨s,w,d⟩ := h.tiny ap.fst ap.snd.fst (fun _ ht => (high_delta m ht).fst)
      (fun _ ht => (high_delta m ht).snd.fst)
    exact h.air n s w ⟨ap.snd.snd,fun ht => (high_delta m ht).snd.snd.mono d⟩
  stamp n :=
    ⟨n.lifts, fun _ _ ap m => n.path (h.tiny ap.fst ap.snd
      (fun _ ht => (high_delta m ht).fst) (fun _ ht => (high_delta m ht).snd)).1⟩
  day_native d := fun n _ s _ dr => h.air n (s.widen (d.wider i)) (fun _ ht =>
    (s.edge ht).mono (by
      unfold margin
      rlinear [d.room i,h.headroom.1.bounds,h.headroom.2.1])) dr
  day_stamp d := fun n s => n.path (s.widen (d.wider i))
  leg := Bed.leg

end Traction

/-! ## The signature on the normalized windows

The setup gives calibration on these windows even without brightness.
For prices, it's important that we don't even pay buffer. Along fixed
labels the given bounds on the slope derivatives give the prices
we want. Joint analyticity (even when some labels roam arbitrarily)
comes instead from calibration, without integrating.
-/

section
omit [Request] [Design] [Forecast]

theorem has_row {p} {f : Coord K → K} (h : UniformZ p f) (l : Launch K) (x : K) :
    HasDifZ (fun y => f (l,y)) x 1 (difZ f (l,x) (0,1)) := by
  have a : HolAt f (l,x) := ⟨_,h.hol _⟩
  intro q
  obtain ⟨r,e⟩ := a.hasDifZ (0,1) q
  refine ⟨r,fun t ht ne => ?_⟩
  have v := e t ht ne
  have d : (l,x) + t • ((0,1) : Coord K) = (l,x+t • (1:K)) :=
    Prod.ext (by simp) rfl
  rwa [d] at v

omit [ArcTheory] in
private theorem price_row [IntegrationTheory] {f f' : K → K} (h : Lifts f)
    (d : ∀ x, HasDifZ f x 1 (f' x))
    (k : ∀ x, Price 0 x → Price 0 (f' x))
    {x} (px : Price 0 x) (e : f x = 0) : ∀ y, Price 0 y → Price 0 (f y) := by
  have aux (a b : K) (pa : Price 0 a) (pb : Price 0 b) (lt : a < b) :
      Price 0 (f b - f a) := by
    obtain ⟨z,hz,bill⟩ := mean_valueZ (f' := f') lt (h.mono (Set.subset_univ _)) (fun z _ => d z)
    have p : Price 0 z := sub_add_cancel z a ▸ ((pb.sub pa).of_le (sub_nonneg.mpr hz.1.le)
      (by gcongr; exact hz.2.le)).add pa
    rw [bill]
    exact ((k z p).mul (pb.sub pa)).mono (by rlinear)
  intro y py
  rw [← sub_zero (f y), ← e]
  rcases lt_trichotomy x y with l|rfl|l
  · exact aux x y px py l
  · rw [sub_self]; exact .zero
  · exact (aux y x py px l).sub_symm

omit [ArcTheory] in
private theorem pair {f : K → Wing.M2} (h : Arc f) (g : Wing.M2) :
    Arc (fun t => Wing.pair (f t) g) :=
  Arc.sum fun i _ => Arc.sum fun j _ => (h.entry i j).mul (.const _)

namespace Drum
variable (d : Drum c z)
include d

omit [ArcTheory] in
theorem hol_w : Hol (c.wing.w 0) {a | c.wavy z a} :=
  ((Hol.const _).smul (d.w.short d).hol).congr fun _ ha => ((d.tuned.place d.center ha).w _).symm

omit [ArcTheory] in
theorem hol_pol : Hol (c.wing.pol 0) {a | c.wavy z a} :=
  ((Hol.const _).smul (d.pol.short d).hol).congr fun _ ha =>
    ((d.tuned.place d.center ha).pol _).symm

theorem hol_signature :
    Hol c.wing.warp.g (rack c z ×ˢ unitDisc) ∧
    Hol c.wing.leg (rack c z ×ˢ unitDisc) := by
  let U := rack c z ×ˢ unitDisc
  let b := Function.uncurry (here c)
  have sit : ∀ a ∈ U, Site c z (b a) := fun _ ha => d.here_site ha.1 ha.2
  have sl (a) : c.wing.warp.slope (b a) = a.2 := d.tuned.warp_legal.slope_aff ..
  have ben (a) : c.wing.warp.bend (b a) = a := Prod.ext rfl (sl a)
  have w (v) : Hol (fun a => Wing.pair (c.wing.w 0 (b a)) v) U :=
    fun _ ha m => pair (d.hol_w (d.hol_here ha m) (fun _ ht => (sit _ (m ht)).wavy)) v
  have h : Hol c.wing.warp.g U := (w _).congr fun a ha => by
    have e := (d.tuned.signature (sit a ha).wave).wq
    rwa [ben,d.tuned.q] at e
  exact ⟨h, ((Hol.id.snd.mul h).sub (w _)).congr fun a ha =>
    sub_eq_iff_eq_add'.mpr (eq_add_of_sub_eq (by
      have e := (d.tuned.signature (sit a ha).wave).wp
      rw [ben,sl,d.tuned.p] at e
      exact e.symm))⟩

omit [ArcTheory] in
theorem pin {l} (m : l ∈ rack c z) :
    ∃ v, Price 0 v ∧ c.wing.warp.g (l,v) = 0 ∧ c.wing.leg (l,v) = 0 := by
  have s : Knot.Site c z (l,0) := ⟨d,m,.zero⟩
  have w : c.wing.w 0 (l,0) = 0 := by
    rw [s.place.w,d.safe.w_zero s.window.1,smul_zero]
  obtain ⟨e,f⟩ := d.tuned.signature s.wave
  have g : c.wing.warp.g (c.wing.warp.bend (l,0)) = 0 := by
    rw [← e,w]; simp [Wing.pair]
  refine ⟨_,d.slope_price s.wavy,g,?_⟩
  rw [g,w] at f
  simpa [Wing.pair,Warp.bend] using f.symm

variable [IntegrationTheory]

theorem g_reel : ReelFn (rack c z) 0 (fun l v => c.wing.warp.g (l,v)) :=
  ⟨d.hol_signature.1, fun {l _} m =>
    let ⟨_,p,e,_⟩ := d.pin m
    price_row (d.tuned.fine.crisp l).1.lifts (has_row d.tuned.fine.joint.1 _)
      (fun _ _ => (d.tuned.fine.sensitive _).2.price) p e _⟩

theorem leg_reel : ReelFn (rack c z) 0 (fun l v => c.wing.leg (l,v)) :=
  ⟨d.hol_signature.2, fun {l _} m =>
    let ⟨_,p,_,e⟩ := d.pin m
    let ⟨_,gear⟩ := d.tuned.gear_exists
    price_row (d.tuned.fine.crisp l).2.lifts (has_row d.tuned.fine.joint.2 _)
      (fun _ px => by
        rw [(d.tuned.legal gear (fun _ _ => rfl)).dif_leg]
        exact d.g_reel.price m px) p e _⟩

theorem dg_reel : ReelFn (rack c z) 0 (fun l v => difZ c.wing.warp.g (l,v) (0,1)) :=
  (d.g_reel.slope .var .var).congr fun _ _ _ _ => by
    rw [ReelFn.sec,sub_self,slopeZ_zero]
    exact (has_row d.tuned.fine.joint.1 _ _).difZ

end Drum
end

/-! ## Trace: costs along a run -/

omit [ArcTheory] in
theorem Climate.sweep {b} (h : Climate y b) {u : K → K4} (m : Arc u)
    (w : Set.MapsTo u delta b.pocketBand) {p q} (hp : 0 ≤ p)
    (hq : 10 * overhead y + p ≤ q) (e : Set.MapsTo u delta (disc q (u 0))) :
    Sweep b (overhead y) p u where
  regular := h.regular
  wage := hp
  arc := m
  band := w
  depth _ t := (High.apply (e t) 2).mono hq
  angle _ t := (High.apply (e t) 3).mono hq
  longitude t ht := by
    obtain ⟨r,hw,bill⟩ := h.unit
    rw [← sub_div, ← sub_mul]
    have n : p ≤ q+r := by rlinear [hw,hq]
    have k : High q (u t 1 - u 0 1) := High.apply (e ht) 1
    zprice [n,k,bill]

namespace Run
variable (r : Run y c z g a)
include r

omit [ArcTheory] in
theorem ribbon : Knot.Line c z a :=
  have m := r.drum.play r.arc (fun _ ht => (r.site ht).wavy)
  ⟨fun _ => r.site,m.apply 2,m.apply 3⟩

variable (h : Traction y c i)
include h

theorem stroke {t} (ht : t ∈ delta) : Stroke c z (a 0) (a t) (margin c g) :=
  h.stroke r.start (r.site ht) (r.box h ht)

theorem taut : Taut c z a :=
  ⟨r.ribbon, fun _ ht => (r.stroke h ht).mono (by rlinear [h.budget,r.bounds])⟩

theorem sweep : Sweep c.b (overhead y) (0.9 * extra y) (c.pocket ∘ a) :=
  h.climate.sweep (r.pocket h) (fun _ ht => h.tuned.band (r.site ht).wave)
    (by rlinear [extra_pos y]) (by rlinear [spacing y,r.bounds])
    (fun _ ht => box_disc (h.rough_lower r.toPaid) (r.box h ht))

variable [StaffTheory]
variable [ElemTheory]

theorem jac :
    Arc (chartJac c ∘ a) ∧
    (∀ t ∈ delta, High (extra y / 2) (chartJac c (a t) - chartJac c (a 0))) := by
  let n := Mer.N c.b ∘ (c.pocket ∘ a)
  let j := (c.chord z).jac ∘ a
  have s := r.sweep h
  have w := r.drum.jac
  have eq : ∀ t ∈ delta, c.b.pocketUnit • (n t * j t) = chartJac c (a t) := by
    intro t ht
    have v := r.site ht
    ext k l
    symm
    rw [chartJac,Matrix.of_apply,difZ_pos h.tuned (held _) v.center v.wavy
      (h.tuned.band v.wave) v.place.pos, Coil.place,h.rev,ite_eq_right (by decide)]
    rfl
  refine ⟨((Arc.const _).smul (s.N_arc.mul (w.arc r.ribbon))).congr
    (fun _ ht => eq _ ht), ?_⟩
  intro t ht
  have hd : High (overhead y) ((c.pocket ∘ a) 0 2) := by
    rw [Function.comp_apply,c.pocket_depth]
    exact (h.depth_price r.start.wave).high (by rlinear [h.budget,spacing y])
  have dn : High (0.9 * extra y) (n t - n 0) := s.N_high hd ht
  have pn : Price 0 (n t) := ((StaffTheory.line s.regular).bars (s.band ht)).price
  have dj : High (0.9 * extra y) (j t - j 0) :=
    ((w.short r.drum).high (r.stroke h ht)).mono (by rlinear [r.bounds])
  have pj : Price 0 (j 0) := w.price r.start.window
  have d : High (0.9 * extra y) (n t * j t - n 0 * j 0) := by
    refine High.sub_trans (b := n t * j 0) ?_ ?_
    · rw [← mul_sub]
      exact (pn.mul_high dj).mono (by rlinear)
    · rw [← sub_mul]
      exact (dn.mul_price pj).mono (by rlinear)
  obtain ⟨p,k,e⟩ := h.climate.unit
  rw [← eq _ ht, ← eq _ zero_mem_delta, ← smul_sub]
  exact (e.price.smul_high d).mono (by rlinear [k,spacing y])

end Run

omit [ArcTheory] in
theorem Run.nudge (r : Run y c z g a)
    {b : K → Coord K} (ar : Arc b)
    (e : ∀ t ∈ delta, High (10 * g.ang) (b t - a t)) : Run y c z g b := by
  have da : g.time ≤ 10*g.ang ∧ c.fee+g.ang ≤ 10*g.ang ∧ g.ang ≤ 10*g.ang := by
    rlinear [r.bounds]
  have near : ∀ t ∈ delta, (b t).1 ∈ ZoomCalc.box (labelWidths c g) (a t).1 := by
    intro t ht
    have v := (e t ht).fst
    exact mem_box_three.mpr ⟨(v.apply 0).mono da.1, (v.apply 1).mono da.1, (v.apply 2).mono da.2.1⟩
  have aff : ∀ t ∈ delta, High g.ang ((b t).2 - (a t).2) := fun t ht =>
    (e t ht).snd.mono da.2.2
  refine ⟨r.toPaid,?_, ar, ?_, ar.snd, fun ht =>
    (aff _ ht).sub_trans ((r.aff.delta ht).sub_trans (aff _ zero_mem_delta).sub_symm)⟩
  · intro t ht
    have dl := (mem_box_three.mp (near t ht)).2.2
    have w := (r.site ht).wavy
    refine ⟨r.drum,rack_elastic w.1 (dl.mono (by rlinear [r.bounds])),?_⟩
    rw [← sub_add_cancel (b t).2 (a t).2]
    exact ((aff t ht).price.mono (by rlinear [r.bounds])).add w.2
  · intro t ht
    rw [box_eq (near _ zero_mem_delta), ← box_eq (r.line ht)]
    exact near t ht

omit [Request] [Design] [Forecast] in
theorem drift01 {f : K → K} (h : Arc f) (e : ∀ t, f t ∈ Set.Icc 0 1) : Drift 0 f :=
  ⟨h,fun ht => h.high_sub (fun _ _ => price01 (e _)) ht zero_mem_delta⟩

omit [ArcTheory] in
theorem Traction.crown (h : Traction y c i) {x} (p : c.Pure x)
    (e : c.crest x ∈ Set.Icc (0.5 * Signals.C c.roof) 3) :
    Crown c 4 x :=
  ⟨p,.of_le (le_trans (by rw [h.roof]; norm_num [Signals.C]) e.1),
    .of_le (e.2.trans (by norm_num))⟩

variable [ElemTheory] [IntegrationTheory] [StaffTheory] [Jump]

theorem Run.trace (r : Run y c z g a) (h : Traction y c i) : Trace y c g a :=
  have t := r.taut h
  have s := t.normal h.gap
  let ⟨_,gear⟩ := h.tuned.gear_exists
  have p := (h.tuned.legal gear (fun _ _ => rfl)).aperture
  let ⟨j,m⟩ := r.jac h
  { lens := r.lens
    pocket := r.pocket h
    box := r.box h
    fee := r.le_depth h
    level := fun ht => h.level (r.site ht).wave
    cart := (r.sweep h).chart_arc
    aff := r.aff
    crest := ⟨r.ribbon.crest,fun ht => (r.stroke h ht).crest⟩
    slope := r.slope.toDrift
    light := drift01 s.light (fun _ => h.tuned.chart_legal.light _)
    shine := drift01 t.shine (fun _ => p.shine _)
    canvas := drift01 s.canvas (fun _ => p.canvas _)
    hinge := drift01 t.hinge (fun _ => p.hinge _)
    plus := drift01 t.plus (fun _ => h.tuned.warp_legal.plus _)
    minus := drift01 t.minus (fun _ => h.tuned.warp_legal.minus _)
    g_bend := (r.tracks.reel r.drum.g_reel r.slope).toDrift
    leg_bend := (r.tracks.reel r.drum.leg_reel r.slope).toDrift
    w := r.drum.hol_w r.arc (fun _ ht => (r.site ht).wavy)
    jac := j
    jac_high := m
    gSlope := (r.tracks.reel r.drum.dg_reel r.slope).toDrift
    pol := r.drum.hol_pol r.arc (fun _ ht => (r.site ht).wavy)
    nudge := fun w k => (r.nudge w k).lens }

/-! ## Travel -/

theorem getRoute (h : Traction y c i) : Route y c where
  view s :=
    let ⟨_,r⟩ := s.run h
    ⟨r.trace h,⟨s.probe.fair,r.arc.fst,r.line⟩,s.level,
      fun k p _ v _ u => s.toward_hinge h k p v u⟩
  shine e := by
    have p := h.tuned.lit.pure e
    rw [h.tuned.lit.beam p] at e
    exact h.crown p (Signals.heights_of_beam e)
  light e := by
    have w := h.tuned.lit.wavy e
    rw [h.tuned.lit.light w] at e
    exact ⟨w,h.crown w.isPure (Signals.heights_of_light h.tuned.taper e)⟩
  enter := h.enter
  inspect w t v q e lo width hi m :=
    let ⟨_,_,r,s,eq,_⟩ := h.reboard w t v q e ⟨lo,width,hi⟩ m
    ⟨_,r.lens,s,eq⟩
  see l :=
    let ⟨_,r⟩ := l.run h.tuned
    r.trace h
  ends k :=
    let ⟨_,e,m⟩ := k.pure
    have d := h.drum e
    d.braid.ends d ⟨m,k⟩
  collision w :=
    have s := Knot.Site.at_center h.tuned w
    have d := h.drum s.center
    have v := d.slope_price s.wavy
    ⟨h.depth_price w,h.tuned.band w,h.level w,v,
      d.g_reel.price s.wavy.1 v,d.leg_reel.price s.wavy.1 v,s.place.pos⟩
  here := (spin h.tuned).wavy
  crown s p := s.crown h.tuned p
  mark s := s.marks h
  endpoints s := s.endpoints h.tuned
  step s := s.step h
  via_slope s := s.via h
  via_edge s := s.edge_sample h
  signature p _ m u w _ pv dr :=
    let ⟨_,e,k⟩ := u
    have d := h.drum e
    have pos := (extra_pos y).le.trans p
    have t := tracks rack_elastic pos m k w
    have f := dr.flutter pos pv
    ⟨(t.reel d.g_reel f).toDrift,(t.reel d.leg_reel f).toDrift⟩

omit [Request] [Design] [Forecast] [Zoom] in
theorem travel : Travel where
  spin h := spin h
  route h := getRoute h
  handoff h := h.dropoff

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Wx.travel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx
