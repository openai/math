module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesStations
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.RatesAgenda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ChargeAPI

/-!
# Activating the pump

For ADS `dann`, cf. F.C. The weather rates now give a ticket for
the unary insertion procedure, including even chirp payment to
native markers.

The chosen fleet of tests will only have one interesting kind of
route: scan a slope line, with stations (the allowed zone slots)
and motion of launch and spectator within the scope widths. The
cold grammar uses probes at those widths. We'll see that the scans
can feed from the cold grammar **and** suffice to return results to
the cold grammar.

There are two additional features of the route choice:

* There are always glacial tests: no straightening (just narrow uniform
  widths).
* Because we'll be using this mechanism through a succession
  of stages we install, already, all the routes for all the later stages.
  This gives the grammar monotonicity in `Agenda`.

For both kinds of routes we check not only slope motion and
the child law, but the specific warp conditions needed by
the cancellation argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc DSL D.Geo DSL.Geo Lyre Head Unary Flight T.Glide
open scoped ZoomCalc.Fast

variable [Zoom]

section
variable {α : Type} {ι : α → Type}

abbrev Bench (ι : α → Type) := Tent ι (Fin 3)

def sky (x : Bench ι) := x.2.1
def label (x : Bench ι) := x.2.2.2

end

variable [Request] [Design] [Forecast] [Camera]

structure Boiler where
  y : Slip
  p : Concert y.page
  a : ∀ i, (p.picture i).Album
  h : Hue y.page
  k : Festival y p a
  σ : Type
  box : Set (MI σ)
  down : MI.Down box
  β : Type
  α : Type
  ι : α → Type
  order : LinearOrder α
  fin : Finite α
  fin' : ∀ i, Finite (ι i)
  wage : ℝ

namespace Boiler
open scoped RealLinear

attribute [local instance] order fin fin'

variable (b : Boiler)

abbrev i := b.h.band
abbrev c := chord b.y b.p b.a b.h
abbrev wing := b.c.wing
abbrev X := Bench b.ι

abbrev scopes := period b.y b.a

def later (r : ℝ) : Set Scope := {s | ∃ u, Stage u ∧ r ≤ u ∧ s ∈ b.scopes u}

/-- A route before any time change or perturbation. -/
structure TestRun where
  s : Scope
  path : K → b.X
  l : Launch K
  scan : Scan b.y b.c b.i s (sky ∘ path) (label ∘ path) l

def TestRun.route {b : Boiler} (z : b.TestRun) : Flight.Route b.X where
  T := trunk b.y b.c z.s.toGauge
  eta := sliver b.y
  path := z.path
  alpha := stretch b.c z.l ∘ (label ∘ z.path)
  off := slide b.c z.l ∘ (label ∘ z.path)
  zone := {v | Stop b.y b.c z.s z.l v}
  depth := grade b.y b.c z.s.toGauge z.l

abbrev toll := extra b.y
abbrev gap := feeGap b.y b.i
abbrev split := (32 * b.gap - b.toll) / 2
abbrev vertical := 33 * b.gap
abbrev mist := sliver b.y
abbrev frost := 2*b.c.fee + b.mist

def fleet (r : ℝ) : Fleet b.β b.X where
  slack := b.toll
  b := b.split
  W := b.vertical
  mist := b.mist
  frost := b.frost
  routes _ := TestRun.route '' {z | z.s ∈ b.later r}

def fuel (r : ℝ) : Fuel b.σ b.β b.ι (Fin 3) where
  box := b.box
  T _ := Coupon b.p.A (b.scopes r) b.wage
  Ret _ := (b.fleet r).Weather
  Program _ := (b.fleet r).Signal

theorem traction : Traction b.y b.c b.i := b.k.traction b.h

theorem amounts :
    0 < b.toll ∧ b.toll ≤ b.gap ∧
    0 < b.c.fee ∧ b.c.fee < capRate b.y ∧
    b.vertical = 33*b.gap ∧ 100*b.gap < capRate b.y ∧
    2*b.split+b.toll = 32*b.gap ∧
    90*capRate b.y ≤ b.mist ∧ b.mist ≤ b.frost := by
  unfold frost mist sliver vertical split toll gap
  rlinear [b.traction.budget,fees b.y b.i,Wx.amounts b.y]

variable {r : ℝ} {s : Scope}

theorem scopes_zero : b.scopes 0 = warm b.y := ite_eq_left rfl

theorem scopes_on (k : Range r) :
    b.scopes r = active b.y (Wx.down b.y b.a r) := ite_eq_right ((lt_of_lt_of_le zero_lt_one k.1).ne')

theorem allowed [Fares] (k : Stage r) (e : s ∈ b.scopes r) :
    Authorized b.y b.c b.i s := by
  rcases k with rfl|k
  · rw [b.scopes_zero] at e; exact b.k.auth_warm _ e
  · rw [b.scopes_on k] at e; exact b.k.auth_active _ k e

theorem covers [Fares] {r'} (k : Stage r) (k' : Stage r') (w : r ≤ r') :
    Covers (b.scopes r) (b.scopes r') := by
  rcases w.eq_or_lt with rfl|lt
  · exact fun s e _ h => ⟨s,e,h,⟨le_rfl,le_rfl,le_rfl,id⟩,rfl⟩
  rcases k' with rfl|k'
  · exact (lt.not_ge (k.elim (fun e => e.ge) (fun g => zero_le_one.trans g.1))).elim
  rw [b.scopes_on k']
  rcases k with rfl|k
  · rw [b.scopes_zero]; exact (b.k.outfit.fly.ladder k').from_warm
  · rw [b.scopes_on k]; exact b.k.outfit.fly.nested w

theorem subset_tests {r'} (e : r ≤ r') (i) :
    (b.fleet r').tests i ⊆ (b.fleet r).tests i := by
  rintro _ (⟨z,⟨u,h,w,k⟩,rfl⟩|m)
  · exact .inl ⟨z,⟨u,h,e.trans w,k⟩,rfl⟩
  · exact .inr m

theorem feed [Fares] {r'} (k : Stage r) (k' : Stage r') (e : r ≤ r') :
    (b.fuel r).Feed (b.fuel r') where
  same := rfl
  cold _ h i :=
    let ⟨_,g,m,t⟩ := h i
    ⟨_,g,m.mono (b.covers k k' e),t⟩
  ret _ h := ⟨h.lifts,fun m w => h.air (b.subset_tests e _ m) ⟨w.launch,w.zone,w.arc,w.width⟩⟩
  program _ h := ⟨h.lifts,fun m => h.air (b.subset_tests e _ m),h.vertical⟩

/-! ## Ordinary routes -/

variable {b}
variable {τ : K → K} {x : K → b.X} {t v : K} {V : K → K}

namespace TestRun

variable (z : b.TestRun)

abbrev margin := Wx.margin b.c z.s.toGauge
abbrev cuff := Wx.cuff b.y b.c z.s z.l
abbrev stop := Stop b.y b.c z.s z.l

theorem base : (b.fleet r).slack + z.route.T = z.margin :=
  add_sub_cancel ..

theorem rate (v) : (b.fleet r).slack + z.route.toll v = z.cuff v := by
  rw [Flight.Route.toll,← add_assoc,z.base]
  rfl

theorem land (t v) : z.route.land t v = step b.c (label (z.path t)) (fraction b.c z.l v) :=
  stretch_eq ..

theorem track [Travel] : (b.fleet r).Track z.route :=
  have p := z.scan.budgeted
  let ⟨a,d,e,f⟩ := z.scan.shape
  { fee := p.trunk_bounds.1
    depth := p.grade_bounds _
    lip := p.lip z.scan.ends_anchor
    zone := z.scan.price
    alpha := a
    off := d
    slope := by rw [z.base]; exact e
    shift := by rw [z.base]; exact f }

variable [ArcTheory]

theorem read (k : z.route.Launch τ x) :
    Scan b.y b.c b.i z.s (sky ∘ x) (label ∘ x) z.l :=
  z.scan.polish k.arcTime k.time k.arc.snd.fst k.arc.snd.snd.snd
    (fun _ ht => (k.near _ ht).snd.fst) (fun _ ht => (k.near _ ht).snd.snd.snd)

variable [Travel]

/-- Landing near straightened slope implies fraction motion, also
under perturbation of the route. In each application the target
rate will be at most 10 times the depth cap.
-/
theorem fraction_move (k : z.route.Launch τ x) (ht : t ∈ delta)
    (p : Price 0 v) {w g} (d : High g (w-z.route.land (τ t) v))
    (m : g ≤ 10 * capRate b.y) :
    High g (fraction b.c (label (x t)) w - fraction b.c z.l v) := by
  rw [z.land] at d
  have a : Ends b.c (label (x t)) := (z.read k).ends_at ht
  rw [← a.fraction_step (fraction _ z.l v),a.fraction_high]
  exact d.sub_trans ((z.scan.step_polish (z.scan.top_at (k.time ht))
    (k.near _ ht).snd.snd.snd (z.scan.ends_anchor.fraction_price.mpr p)).mono m).sub_symm

theorem align (k : z.route.Launch τ x) (a : Arc V) (p : Price 0 v)
    (d : ∀ t ∈ delta, High ((b.fleet r).slack + z.route.toll v)
      (V t - z.route.land (τ t) v)) :
    Aligned b.y b.c z.s (label ∘ x) z.l V v := by
  rw [z.rate] at d
  exact ⟨a,fun ht => z.fraction_move k ht p (d _ ht) (z.scan.cuff_bounds v).2.2⟩

theorem aligned (k : (b.fleet r).Ride z.route τ x v V) :
    Aligned b.y b.c z.s (label ∘ x) z.l V v :=
  z.align k.launch k.arc (z.scan.price k.zone) k.width

theorem return_to_anchor (k : z.route.Launch τ x) (ht : t ∈ delta)
    {w} (m : Stop b.y b.c z.s (label (x t)) w)
    (d : High (Wx.cuff b.y b.c z.s (label (x t)) w) (w - z.route.land (τ t) v)) :
    v ∈ z.route.zone ∧ z.route.depth v = grade b.y b.c z.s.toGauge (label (x t)) w := by
  have a := z.read k
  have e : label (x t) ∈ ZoomCalc.box (labelWidths _ _) z.l := a.near ht
  have sc : Scan _ _ _ _ (sky ∘ x) (label ∘ x) (label (x t)) :=
    {a with anchor := ⟨_,m⟩,near := fun hu => by rw [box_eq e]; exact a.near hu }
  obtain ⟨lo,hi⟩ := (sc.cuff_bounds w).2
  have p := (a.price m).sub (d.price.mono lo)
  rw [sub_sub_cancel, z.land] at p
  have endpt : Ends b.c (label (z.path (τ t))) := z.scan.ends_at (k.time ht)
  have f := endpt.fraction_price.mpr p
  rw [endpt.fraction_step] at f
  exact a.shift m (by rw [box_eq e]; exact mem_box_self)
    (z.fraction_move k ht (z.scan.ends_anchor.fraction_price.mp f) d hi).sub_symm

theorem onward [Jump] (k : (b.fleet r).Ride z.route τ x v V)
    (ht : t ∈ delta) (w : K)
    (lit : 0 < b.wing.chart.light (here b.c (label (x t)) w))
    (side : w ≤ V t ∧ 0 < b.wing.warp.minus (label (x t),w) ∨
      V t ≤ w ∧ 0 < b.wing.warp.plus (label (x t),w))
    {g} (gap : ExactPrice g (w - V t)) :
    let d := min (z.route.depth v) (max g 0)
    ∀ u, High ((b.fleet r).slack + (z.route.T + d/2)) (w - z.route.land (τ t) u) →
      u ∈ z.route.zone ∧ z.route.depth u = d := by
  have n := z.read k.launch
  have a := z.aligned k
  obtain ⟨m,e⟩ := n.child (n.now a k.zone ht) lit side gap
  rw [n.grade_eq a ht,Function.comp_apply] at e
  intro d u h
  rw [← add_assoc,z.base] at h
  obtain ⟨p,q⟩ := z.return_to_anchor k.launch ht m (v := u) (by rw [Wx.cuff,e]; exact h)
  exact ⟨p,q.trans e⟩

end TestRun

/-! ## Glacial rides -/

abbrev point (b : Boiler) (x : b.X) (v : K) := here b.c (label x) v

abbrev light (b : Boiler) (x : b.X) (v : K) := b.wing.chart.light (b.point x v)

theorem chirp : (b.fleet r).chirp = 32*b.gap :=
  show 2*b.split + b.toll = _ from by rlinear [b.amounts]

section

variable {u : b.X}
local notation "ice" => Fleet.glacial (fleet b r) u

theorem ice_rate : (b.fleet r).slack + (ice).T = b.mist := add_sub_cancel ..

theorem ice_drifts (k : (b.fleet r).Ride ice τ x v V) :
    Drift b.mist V :=
  have d t ht : High b.mist (V t - v) := by
    have h := k.width t ht
    rw [Flight.Route.toll,← add_assoc,ice_rate] at h
    change High (b.mist + 0/2) (V t - (1*v+0)) at h
    simpa using h
  ⟨k.arc, fun ht => (d _ ht).sub_trans (d _ zero_mem_delta).sub_symm⟩

theorem ice_moves (k : (ice).Launch τ x) (ht : t ∈ delta) :
    High b.frost (x t - x 0) :=
  (k.near t ht).sub_trans (k.near _ zero_mem_delta).sub_symm

theorem ice_quiet (k : (ice).Launch τ x) :
    Quiet b.c ((b.fleet r).slack + (ice).T) (label ∘ x) := by
  rw [ice_rate]
  exact ⟨by rlinear [b.amounts],_,k.arc.snd.snd.snd,
    fun _ ht => (ice_moves k ht).snd.snd.snd,fun _ _ _ => ⟨rfl,rfl⟩⟩

theorem bend (b : Boiler) (u v) :
    b.wing.warp.bend (b.point u v) = (label u,v) :=
  Prod.ext rfl (b.traction.tuned.warp_legal.slope_aff _ _)

theorem lit_price [Travel] (lit : 0 < b.light u v) : Price 0 v :=
  b.traction.tuned.warp_legal.slope_aff (label u) v ▸
    (b.traction.route.collision (b.traction.route.light lit).1).slope

variable [ArcTheory] [Travel]

abbrev frozen (b : Boiler) : Gauge := ⟨3*capRate b.y,0,4*capRate b.y,False⟩

theorem ice_lane (k : (b.fleet r).Ride ice τ x v V)
    (ht : t ∈ delta) (lit : 0 < b.light (x t) (V t)) :
    ∃ z, Run b.y b.c z b.frozen (fun t => b.point (x t) (V t)) := by
  obtain ⟨z,e,m⟩ := (b.traction.route.light lit).2.pure
  have p : Paid b.y b.c b.frozen := by
    constructor <;> dsimp only [frozen] <;> rlinear [b.traction.budget]
  have j u hu : High b.frost (label (x u) - label (x 0)) := (ice_moves k.launch hu).snd.snd.snd
  refine ⟨_,run_slope (l := label ∘ x) (b.traction.drum e) p ?_ ?_ ?_⟩
  · apply tracks rack_elastic p.margin_pos.le k.launch.arc.snd.snd.snd
    · exact rack_elastic m (((j t ht).apply 2).sub_symm.mono (by rlinear [b.amounts]))
    · exact fun _ hu => ((j _ hu).apply 2).mono (by dsimp only [margin,frozen]; rlinear [b.amounts])
  · exact fun _ hu => label_polish
      (by dsimp only [frozen,sliver]; rlinear [b.amounts])
      (by dsimp only [frozen,sliver]; rlinear [b.amounts])
      ((j _ hu).mono (show b.mist ≤ _ by rlinear [b.amounts]))
  · have d : Drift (margin b.c b.frozen) V :=
      (ice_drifts k).mono (by dsimp only [margin,frozen]; rlinear [b.amounts])
    apply d.flutter p.margin_pos.le
    simpa only [sub_sub_cancel] using (lit_price lit).sub ((d.delta ht).price.mono p.margin_pos.le)

variable [Fares]

omit [Fares] [Travel] [ArcTheory] in
theorem final_width (stage : Stage r) :
    windy b.y ∈ b.later r := by
  have a : r ≤ 1.2 := stage.elim (by rintro rfl; norm_num) (fun g => g.2)
  have e : Range 1.2 := ⟨by norm_num,le_rfl⟩
  refine ⟨_,.inr e,a,?_⟩
  rw [b.scopes_on e]
  exact ⟨_,(windy_eq ..).symm⟩

theorem ice_trip (stage : Stage r)
    (k : (b.fleet r).Ride ice τ x v V) (ht : t ∈ delta) (lit : 0 < b.light (x t) (V t)) :
    Sample b.y b.c (windy b.y).toGauge (sky ∘ x) (fun t => b.point (x t) (V t)) ∧
    Probe b.c.b (windy b.y) (sky ∘ x) (fun t => b.c.pocket (b.point (x t) (V t))) := by
  obtain ⟨_,g,_,m⟩ := final_width (b := b) stage
  have n := b.allowed g m
  obtain ⟨z,h⟩ := ice_lane k ht lit
  have d := h.box b.traction
  let q := fun t => b.c.pocket (b.point (x t) (V t))
  have prob : Probe b.c.b (windy b.y) (sky ∘ x) q := by
    refine ⟨n.climate.fair_tiny n.modest k.launch.arc.snd.fst
      (fun _ hu => (ice_moves k.launch hu).snd.fst.mono (by rlinear [b.amounts])),
      h.pocket b.traction,?_,?_⟩
    · have i : q t 2 ∈ field b.y := by
        dsimp only [q]
        rw [n.pocket]
        change b.c.depth _ ∈ _
        rw [← n.tuned.level (h.site ht).wave]
        exact hall_field (b.k.lamp b.h ⟨_,lit,rfl⟩)
      exact field_wide i ((mem_box_four.mp (d ht)).2.2.1.sub_symm.mono (by
        dsimp only [frozen]
        rlinear [b.amounts,spacing b.y]))
    · intro u hu
      refine box_anti ?_ (d hu)
      rw [Scope.width,n.plan.radial]
      have l : kappa b.y (q 0 2) ≤ 2*capRate b.y := kappa_le ..
      refine le_trans (b := fun _ => 3*capRate b.y) (four_le.mpr ?_) (le_four.mpr ?_)
      · dsimp only
        rlinear [l,n.modest.bounds,b.amounts]
      dsimp only [frozen]
      rlinear [l,n.modest.bounds,b.amounts]
  refine ⟨⟨h.arc,⟨_,h.start.center,fun _ hu => (h.site hu).wavy⟩,?_,
    prob.mono ⟨le_rfl,le_rfl,le_rfl,id⟩ rfl trivial⟩,prob⟩
  have e := n.plan.legit prob.zone
  dsimp only [q] at e
  rw [n.pocket] at e
  exact e

end

theorem observe [ArcTheory] [Travel] [Fares]
    (stage : Stage r) {i e} (m : e ∈ (b.fleet r).tests i)
    (k : (b.fleet r).Ride e τ x v V)
    (ht : t ∈ delta) (lit : 0 < b.light (x t) (V t)) :
    ∃ s ∈ b.later r,
      Sample b.y b.c s.toGauge (sky ∘ x) (fun t => b.point (x t) (V t)) ∧
      Probe b.c.b s (sky ∘ x) (fun t => b.c.pocket (b.point (x t) (V t))) := by
  rcases m with ⟨z,d,rfl⟩|⟨_,rfl⟩
  · exact ⟨_,d,(z.read k.launch).trip (z.aligned k) k.zone⟩
  · exact ⟨_,final_width stage,ice_trip stage k ht lit⟩

theorem quiet [ArcTheory] [Travel]
    {i e} (m : e ∈ (b.fleet r).tests i) (k : e.Launch τ x) :
    Quiet b.c ((b.fleet r).slack+e.T) (label ∘ x) := by
  rcases m with ⟨z,_,rfl⟩|⟨_,rfl⟩
  · rw [z.base]; exact (z.read k).quiet
  · exact ice_quiet k

/-! ## Marker inputs -/

section
omit [Request] [Design] [Forecast] [Camera]

theorem see {f : K → KC}
    (h : ∀ t ∈ delta, f t ≠ 0 → Arc f) :
    Arc f := by
  by_cases z : ∀ t ∈ delta, f t = 0
  · exact (Arc.const 0).congr fun _ ht => (z _ ht).symm
  · push Not at z
    obtain ⟨_,p,q⟩ := z
    exact h _ p q

private theorem star_arc {f : K → KC} (h : Arc f) :
    Arc (fun t => star (f t)) := by
  change Arc (fun t => starRingEnd KC (f t))
  simpa only [arc_kc_iff,KC.conj_re,KC.conj_im] using And.intro h.re h.im.neg

end

theorem star_weather {f} (h : (b.fleet r).Weather f) :
    (b.fleet r).Weather (star f) :=
  ⟨fun i => (h.lifts i).conj,fun m k => star_arc (h.air m k)⟩

theorem star_signal {f} (h : (b.fleet r).Signal f) :
    (b.fleet r).Signal (star f) :=
  ⟨fun i => (h.lifts i).conj,fun m k a d => star_arc (h.air m k a d),
    fun i x v p _ a d => star_arc (h.vertical i x v p a d)⟩

abbrev nativeGauge (b : Boiler) := activeGauge b.y b.i

section
variable [ArcTheory] [Fares]

theorem width {l} {A L} (n : Scan b.y b.c b.i s A L l)
    (h : Range r) (m : s ∈ b.later r)
    (ht : t ∈ delta) (k : Crown b.c (K.real r) (L t)) :
    Wider b.nativeGauge s.toGauge := by
  obtain ⟨u,g,d,e⟩ := m
  have g := g.resolve_left ((lt_of_lt_of_le zero_lt_one h.1).trans_le d).ne'
  rw [b.scopes_on g] at e
  have f := (k.slide n.tuned
    ((mem_box_three.mp (n.near ht)).2.2.sub_symm.mono (by rlinear [n.budgeted.lt]))).upper
  exact n.anchor.elim fun _ a => b.k.fits _ g e a (f.trans_right (K.real_strictMono.monotone d))

omit [Fares] [ArcTheory] in
theorem glacial_band {u} (k : ((b.fleet r).glacial u).Launch τ x) :
    Slipstream b.c b.nativeGauge (sky ∘ x) (label ∘ x) ∧
    ∀ t ∈ delta, High (2*b.c.fee + 4*b.gap) (label (x t) 2 - label (x 0) 2) :=
  have w := b.traction.tiny k.arc.snd.fst k.arc.snd.snd.snd
    (fun _ ht => (ice_moves k ht).snd.fst.mono (by rlinear [b.amounts]))
    (fun _ ht => (ice_moves k ht).snd.snd.snd.mono (by rlinear [b.amounts]))
  ⟨w.1,w.2.1⟩

theorem stamp {f : b.β → KV 3 → Launch K → KC} (h : Range r) (n : ∀ i, Stamp b.y b.c b.i (K.real r) (f i)) :
    (b.fleet r).Weather (fun i => slipInk (stampInk (f i))) where
  lifts i := (n i).lifts.comp
    (LiftsOn.id.fst.snd.fst.pair LiftsOn.id.fst.snd.snd.snd)
    (Set.mapsTo_univ ..)
  air := by
    intro i e τ x v V m k
    change Arc (fun t => f i (sky (x t)) (label (x t)))
    rcases m with ⟨z,m,rfl⟩|⟨_,rfl⟩
    · apply see
      intro t ht d
      have s := z.read k.launch
      exact (n i).path (s.slip.widen (width s h m ht ((n i).support d)))
    · exact (n i).path (glacial_band k.launch).1

variable {f : Ink (Fin 3)} (n : Native b.y b.c b.i (K.real r) f)
include n

/-- The marker test in dummy position. -/
theorem dummy [Travel] (h : Range r) {i e} (m : e ∈ (b.fleet r).tests i) (k : e.Launch τ x)
    (a : Arc V) (d : (b.fleet r).dummy e τ v V) :
    Arc (fun t => f (sky (x t)) (label (x t)) (V t)) := by
  classical
  apply see
  intro t ht ne
  have bed := n.support ne
  unfold Fleet.dummy at d
  rcases m with ⟨z,m,rfl⟩|⟨_,rfl⟩
  · have s := z.read k
    have w := width s h m ht bed.toCrown
    split at d
    · have p : Price 0 v := by
        by_contra p
        have q := d t ht
        rw [ite_eq_right p,z.rate] at q
        exact p (by simpa using bed.slope.sub (q.price.mono (s.cuff_bounds v).2.1))
      simp only [ite_eq_left p] at d
      have g := s.encounter (z.align k a p d) w ht bed
      exact (n.path g).congr fun _ _ => congrArg _ (s.tuned.warp_legal.slope_aff ..)
    · rename_i large
      have l : 4*b.gap ≤ z.margin := by
        have e := z.base (r := r)
        change ¬ _ ≤ b.split at large
        change b.toll + _ = _ at e
        rlinear [large,e,b.amounts]
      rw [z.base] at d
      exact s.air n (s.slip.widen w)
        (fun _ ht => (s.slip.edge ht).mono (add_le_add le_rfl l))
        ⟨a,fun ht => (high_delta (fun _ => d _) ht).mono l⟩
  · rw [ite_eq_right,ice_rate] at d
    · obtain ⟨c,e⟩ := glacial_band k
      exact b.traction.air n c e
        ⟨a,fun ht => (high_delta (fun _ => d _) ht).mono
          (show 4*b.gap ≤ _ by rlinear [b.amounts])⟩
    · change ¬ 2*(b.mist - b.toll) ≤ b.split; rlinear [b.amounts]

omit n

theorem signal [Travel] {u : b.β → Ink (Fin 3)} (h : Range r)
    (n : ∀ i, Native b.y b.c b.i (K.real r) (u i)) :
    (b.fleet r).Signal (fun i => slipInk (u i)) where
  lifts i := (n i).lifts.comp
    (LiftsOn.id.fst.snd.fst.pair (LiftsOn.id.fst.snd.snd.snd.pair LiftsOn.id.snd))
    (Set.mapsTo_univ ..)
  air m := dummy (n _) h m
  vertical i x v _ V a d := b.traction.air (n i)
    (A := fun _ => sky x) (l := fun _ => label x)
    ⟨.const _,.const _,fun _ _ => mem_box_self⟩
    (fun _ _ => by simp) ⟨a,fun ht => (high_delta d ht).mono
      (show 4*b.gap ≤ b.vertical by rlinear [b.amounts])⟩

end

/-! ## The particular pairing request

We unfold the request in terms of the wing. Later we'll identify
this wing in the actual pump.
-/

open ChirpPair

abbrev axle (b : Boiler) := Axle b.ι (Fin 3)

theorem lifts_coord (b : Boiler) :
    Lifts (axleCoord : b.axle → Coord K) :=
  LiftsOn.id.fst.snd.snd.snd.pair LiftsOn.id.snd

def screen (b : Boiler) (w : Wing K) (s : Side) (n : ℕ) : FieldOn b.β b.axle :=
  fun _ z => (⟨w.chart,w.warp⟩ : Ruling).weight s n n (axleCoord z)

def ticket (b : Boiler) (r U : ℝ) (B : K) (w : Wing K) : ChirpPair.Request b.σ b.β b.X where
  D := b.box
  U := U
  B := B
  g _ z := w.warp.g (axleCoord z)
  L _ z := w.leg (axleCoord z)
  dirs := Palette.dirs
  Guard s f := ∃ n, f = b.screen w s n
  pay := True
  Ret := (b.fuel r).Ret
  Program := (b.fuel r).Program

theorem ticket_eq (b : Boiler) (r : ℝ) (p : Pump b.y.page) :
    p.req (b.fuel r) = b.ticket r p.band p.chirp p.wing := rfl

theorem fine (b : Boiler) : b.c.Fine := b.traction.tuned.fine

/-! ### Warp -/

abbrev ray (b : Boiler) (l : Launch K) (v : K) := b.wing.warp.g (l,v)

section
variable [ArcTheory]

theorem slope (b : Boiler) (l v) :
    HasDifZ (b.ray l) v 1 (difZ b.wing.warp.g (l,v) (0,1)) :=
  has_row b.fine.joint.1 _ _

theorem sec [IntegrationTheory] (b : Boiler) (l) {v w} (ne : v ≠ w) :
    ExactPrice 0 ((b.ray l v - b.ray l w) / (v-w)) := by
  wlog lt : w < v generalizing v w
  · rw [← neg_div_neg_eq,neg_sub,neg_sub]
    exact this (Ne.symm ne) (lt_of_le_of_ne (not_lt.mp lt) ne)
  obtain ⟨x,_,e⟩ := IntegrationTheory.mean_valueZ lt
    ((b.fine.crisp l).1.lifts.mono (Set.subset_univ _)) (fun t _ => b.slope l t)
  rw [e,mul_div_cancel_right₀ _ (sub_ne_zero.mpr ne)]
  exact (b.fine.sensitive _).2

theorem crisp_change (b : Boiler) {p} (hp : 0 ≤ p) {l l' v v'}
    (d : High (2*b.c.fee+p) (l-l')) (e : High p (v-v')) :
    High p (b.ray l v - b.ray l' v') ∧
    High p (difZ (b.ray l) v 1 - difZ (b.ray l') v' 1) := by
  rw [(b.slope l _).difZ,(b.slope l' _).difZ]
  exact b.fine.g_sec hp d e

theorem silence (b : Boiler) {p L} (h : Quiet b.c p L) (v) :
    (Arc (fun t => b.ray (L t) v) ∧ Arc (fun t => b.wing.leg (L t,v))) ∧
    ∀ t ∈ delta,
      High p (b.ray (L t) v - b.ray (L 0) v) ∧
      High p (difZ (b.ray (L t)) v 1 - difZ (b.ray (L 0)) v 1) := by
  obtain ⟨hp,M,a,d,e⟩ := h
  have m : Set.MapsTo (fun t => (M t,v)) delta (disc (2*b.c.fee) (M 0,v)) :=
    fun _ ht => High.pair ((d _ ht).mono (by rlinear [hp]))
      (show High _ (v-v) by simp)
  refine ⟨⟨(b.fine.joint.1.hol _ (a.pair (.const _)) m).congr (fun _ ht => (e _ ht _).1),
    (b.fine.joint.2.hol _ (a.pair (.const _)) m).congr (fun _ ht => (e _ ht _).2)⟩,?_⟩
  have q t (ht : t ∈ delta) : b.ray (L t) = b.ray (M t) :=
    funext fun _ => (e t ht _).1.symm
  intro t ht
  rw [q t ht,q _ zero_mem_delta]
  exact b.crisp_change hp (d _ ht) (by simp)

theorem warp [IntegrationTheory] [Travel] (b : Boiler) (r U B) :
    (b.fleet r).Warp (b.ticket r U B b.wing) where
  g _ := b.fine.joint.1.lifts.comp b.lifts_coord (Set.mapsTo_univ ..)
  leg _ := b.fine.joint.2.lifts.comp b.lifts_coord (Set.mapsTo_univ ..)
  ray _ x :=
    let f := (b.fine.crisp (label x)).1
    ⟨f.lifts, fun _ => (f.hol _).mono (disc_anti (show 0 ≤ b.toll by rlinear [b.amounts]))⟩
  legendre _ x v := by
    obtain ⟨_,fit⟩ := b.traction.tuned.gear_exists
    have d := has_row b.fine.joint.2 (label x) v
    rw [(b.traction.tuned.legal fit (fun _ _ => rfl)).dif_leg] at d
    exact d
  sec _ x _ _ := b.sec (label x)
  price _ x _ h := by
    rw [chirp]
    apply (b.fine.g_price (label x) h).mono
    change _ - b.vertical ≤ -(1e8 * b.c.buffer)
    have l : b.toll = extra b.y := rfl
    rlinear [l,b.amounts,b.traction.budget]
  lip _ x _ _ {_} hp d := (b.crisp_change (l := label x) (l' := label x) hp (by simp) d).2
  arc m k v := (b.silence (quiet m k) v).1
  motion m k v := (b.silence (quiet m k) v).2

end

/-! ### Illuminate, haul and guard -/

theorem lifted (b : Boiler) :
    Lifts (fun z : b.axle => b.light z.1 z.2) ∧
    Lifts (fun z : b.axle => b.wing.chart.pos (b.point z.1 z.2)) ∧
    ∀ s, Lifts (fun z : b.axle => b.wing.warp.limit s (axleCoord z)) := by
  obtain ⟨_,g⟩ := b.traction.tuned.gear_exists
  have q := b.traction.tuned.quality g Unit
  have m := (LiftsOn.const (0 : Unit → K)).pair b.lifts_coord
  have a := (LiftsOn.const (0 : Unit → K)).pair (b.lifts_coord.fst.pair
    (q.warp.aff.lifts.comp m (Set.mapsTo_univ ..)))
  refine ⟨q.chart.light.lifts.comp a (Set.mapsTo_univ ..),
    q.chart.pos.lifts.comp a (Set.mapsTo_univ ..),?_⟩
  rintro (_|_)
  · exact q.warp.plus.lifts.comp m (Set.mapsTo_univ ..)
  · exact q.warp.minus.lifts.comp m (Set.mapsTo_univ ..)

section
variable [ChartTheory]

omit [Request] [Design] [Forecast] [Camera] in
theorem flashing {f} (n) (d : Drift 0 f) :
    Arc (fun t => flare n (f t)) :=
  (flare_uniform n).hol _ d.arc (fun _ ht => d.delta ht)

variable [Travel] [ArcTheory] [Fares]

theorem illuminate (stage : Stage r) (f : FieldOn b.β b.axle)
    (lift : ∀ i, Lifts (f i))
    (obs : ∀ i s, s ∈ b.later r → ∀ x (V : K → K),
      Sample b.y b.c s.toGauge (sky ∘ x) (fun t => b.point (x t) (V t)) →
      Probe b.c.b s (sky ∘ x) (fun t => b.c.pocket (b.point (x t) (V t))) →
      Arc (fun t => f i (x t,V t))) (n) :
    (b.fleet r).Weather (fun i z => flare n (b.light z.1 z.2) * f i z) where
  lifts i := ((flare_uniform n).lifts.comp b.lifted.1 (Set.mapsTo_univ ..)).mul (lift i)
  air m k := see fun _ ht ne =>
    have l := Visible.pos ⟨_,left_ne_zero_of_mul ne⟩
    let ⟨_,e,h,d⟩ := observe stage m k ht l
    (flashing n (b.traction.route.view h).light).mul (obs _ _ e _ _ h d)

theorem guard (stage : Stage r) (s n) :
    (b.fleet r).Weather (b.screen b.wing s n) := by
  apply illuminate stage (fun _ z => flare n (b.wing.warp.limit s (axleCoord z)))
    (fun _ => (flare_uniform n).lifts.comp (b.lifted.2.2 s) (Set.mapsTo_univ ..))
  intro _ g _ x V h _
  have w := b.traction.route.view h
  apply flashing
  refine Drift.congr (u := fun t =>
    b.wing.warp.limit s (b.wing.warp.bend (b.point (x t) (V t)))) ?_
    (fun _ _ => congrArg _ (b.bend _ _))
  cases s
  · exact w.plus
  · exact w.minus

end

abbrev profile (b : Boiler) := Sheet b.β b.ι (Fin 3)

/-- The gated pullback for return and haul. -/
def load (b : Boiler) (w : Wing K) (n : ℕ) (f : b.profile) : FieldOn b.β b.axle :=
  fun i z =>
    let q := w.warp.unbend (axleCoord z)
    flare n (w.chart.light q) * f i (z.1.1, sky z.1, w.chart.pos q)

theorem haul [ChartTheory] [Travel] [ArcTheory] [Fares]
    (stage : Stage r) {f : b.profile}
    (h : Coupon b.p.A (b.scopes r) b.wage f) (n) :
    (b.fleet r).Weather (b.load b.wing n f) := by
  apply illuminate stage (fun i z =>
    f i (z.1.1, sky z.1, b.wing.chart.pos (b.point z.1 z.2)))
  · intro i
    obtain ⟨_,u,_,e⟩ := h i
    rw [e]
    exact u.lifts.comp (LiftsOn.id.fst.snd.fst.pair b.lifted.2.1) (Set.mapsTo_univ ..)
  · rintro i s ⟨_,k,d,t⟩ x V a p
    obtain ⟨g,_,m,e⟩ := h i
    obtain ⟨_,z,w⟩ := a.sector
    dsimp only
    rw [e]
    exact (m.mono (b.covers stage k d) t p).congr fun _ ht =>
      congrArg (fun y => g (_,y)) (b.traction.tuned.place z (w ht)).pos.symm

/-! ### The charge theorem applies -/

variable [ChartTheory]

theorem opens {s n i} {z : b.axle} (h : b.screen b.wing s n i z ≠ 0) :
    0 < b.light z.1 z.2 ∧ 0 < b.wing.warp.limit s (axleCoord z) := by
  change flare n (b.light _ _) * flare n (b.wing.warp.limit _ _) ≠ 0 at h
  exact ⟨Visible.pos ⟨_,left_ne_zero_of_mul h⟩,Visible.pos ⟨_,right_ne_zero_of_mul h⟩⟩

variable [Travel] [ArcTheory] [Fares]

theorem armed [IntegrationTheory] [Jump]
    (stage : Stage r) {U B} (h : 0 ≤ U) (k : U ≤ b.toll)
    (price : ExactPrice (-(32*b.gap)) B) :
    (b.fleet r).Armed (b.ticket r U B b.wing) where
  down := b.down
  edge := h
  slack := k
  near := show 0 < b.split by rlinear [b.amounts]
  chirp := by rw [chirp]; exact price
  width := by rw [chirp]; change _ ≤ b.vertical; rlinear [b.amounts]
  mist := by rw [chirp]; change _ ≤ b.mist; rlinear [b.amounts]
  frost := show b.mist ≤ b.frost by rlinear [b.amounts]
  track := by rintro _ _ ⟨z,_,rfl⟩; exact z.track
  ret _ := .rfl
  guard := by rintro _ _ ⟨_,rfl⟩; exact guard stage _ _
  support := by rintro _ _ ⟨_,rfl⟩ _ _ h; exact lit_price (opens h).1
  child := by
    rintro i e τ x v V s f ⟨z,_,rfl⟩ ride ⟨_,rfl⟩ t ht w _ h sign ex
    obtain ⟨l,d⟩ := opens h
    refine z.onward ride ht w l ?_ ex
    cases s
    · rw [Side.sign_plus,one_mul] at sign
      exact .inr ⟨(sub_pos.mp sign).le,d⟩
    · rw [Side.sign_minus,neg_one_mul,neg_sub] at sign
      exact .inl ⟨(sub_pos.mp sign).le,d⟩
  program _ _ h := h
  warp := b.warp r U B

/-! ## Return

Whenever a guest contributes from inside the aperture, we can
read its probe from a ride.
-/

omit [Fares] [ArcTheory] in
theorem read_guest {A x L W} (n : Exposes b.y b.c b.i s A x L W)
    (m : s ∈ b.later r)
    {f} (h : (b.fleet r).Weather (b.load b.wing 3 f)) (i : b.β) :
    Arc (fun t => f i (0,A t,x t)) := by
  let z : b.TestRun := ⟨s,fun t => (0,A t,0,L t),L 0,n.scan⟩
  have p : Arc z.path := (.pair (.const _) (n.scan.fair.arc.pair
    ((Arc.const _).pair n.scan.label)))
  have k : (b.fleet r).Ride z.route id z.path (W 0) W := by
    refine ⟨⟨Arc.id,fun _ => id,p,fun t _ => ?_⟩,n.stop,n.aligned.arc,?_⟩
    · exact show High _ (z.path t - z.path t) by rw [sub_self]; exact .zero
    · intro t ht
      have e := n.scan.ends_at ht
      rw [z.rate,z.land]
      apply (e.fraction_high ..).mp
      change High _ (fraction _ _ _ - fraction _ _ (step b.c (L t) _))
      rw [e.fraction_step]
      exact n.aligned.move ht
  refine (h.air (i := i) (.inl ⟨z,m,rfl⟩) k).congr (fun t ht => ?_)
  have e := n.scan.lit (n.scan.now n.aligned n.stop ht)
  change flare 3 (b.c.wing.chart.light (here b.c (L t) (W t))) *
    f i (0,A t,b.c.wing.chart.pos (here b.c (L t) (W t))) = _
  rw [e,n.reaches _ ht,flare_one (by norm_num),one_mul]

variable [Flute] [Pen.Press] [Heads]

omit [ArcTheory] in
theorem returned (stage : Stage r) {j : Skin b.y.page} (m : Shelter b.y b.p j)
    {f : b.profile} (post : ∀ i, Clocks.Free Set.univ (f i))
    (w : ∀ i, UniformZ b.wage (f i))
    (supp : ∀ i x, f i x ≠ 0 → x.2.2 ∈ aperture j b.h)
    (h : (b.fleet r).Weather (b.load b.wing 3 f)) :
    Coupon b.p.A (b.scopes r) b.wage f := by
  intro i
  refine ⟨fun z => f i (0,z), ⟨?_,?_⟩,test_iff_trip.mpr ?_,((post i).inert_freeze 0).symm⟩
  · exact (w i).lifts.comp ((LiftsOn.const 0).pair LiftsOn.id) (Set.mapsTo_univ ..)
  · exact fun z _ a d => (w i).hol (0,z) ((Arc.const 0).pair a)
      (fun _ ht => High.pair (by simp) (d ht))
  · intro s hs A x g
    apply see
    intro t ht e
    have k : Seat b.y b.p b.a (yard j) b.h := ⟨b.k,m⟩
    obtain ⟨_,_,n⟩ := k.expose (b.allowed stage hs) g ht (supp i _ e)
    exact read_guest n ⟨_,stage,le_rfl,hs⟩ h i

/-! ## Pumping -/

variable [IntegrationTheory] [Jump] [Charge]

theorem run (stage : Stage r)
    {j : Skin b.y.page} (m : Shelter b.y b.p j)
    {U : ℝ} (h : 0 ≤ U) (k : U ≤ b.toll) :
    let p := pump j b.h U
    p.Engine (b.fuel r) ∧ p.Return (b.fuel r) (aperture j b.h) Set.univ b.wage := by
  intro p
  have wing : p.wing = b.wing := by
    change j.b.wing b.h = _
    rw [m.roll]
    exact b.k.wing _
  have gap : p.gap = b.gap := by
    change j.f * b.h.band.gap = _
    rw [m.fee]
  have price : ExactPrice (-(32*b.gap)) p.chirp := by
    change ExactPrice _ (j.b.chirp b.h)
    rw [m.roll,b.k.ready.receipt.well.register.chirp,b.k.price,Band.chirp,mul_left_comm b.y.f]
    exact ExactPrice.mon _
  have a : (b.fleet r).Armed (p.req (b.fuel r)) := by
    rw [b.ticket_eq,wing]
    exact armed stage h k price
  have loadEq n (f : b.profile) : p.haul n f = b.load b.wing n f := by
    rw [← wing]
    rfl
  have c := Charge.clear a
  constructor
  · refine ⟨c.toAlg,fun d f _ => c.dif _ d f,a.guard,c.edge,
      ⟨b.vertical,?_,?_,c.works⟩,?_⟩
    · exact le_trans k (by rlinear [b.amounts])
    · rlinear [gap,b.amounts]
    · intro _ _ _ g n
      rw [loadEq]
      exact haul stage g n
  · intro _ _ _ u e l h
    rw [loadEq] at h
    exact returned stage m u e l h

theorem grant (b : Boiler) :
    Agenda b.y b.p b.a b.h b.box b.wage b.fuel where
  box _ := rfl
  cold _ _ := rfl
  runs g _ m _ := run g m
  mono := b.feed
  native h _ _ n :=
    have k := signal h n
    ⟨k,star_signal k⟩
  stamp h _ _ n :=
    have k := stamp h n
    ⟨k,star_weather k⟩

end Boiler

omit [Zoom] in
theorem rates [Flute] [Pen.Press] [Heads] [ArcTheory] [IntegrationTheory] [ChartTheory]
    [Jump] [Fares] [Travel] [Charge] :
    Rates where
  agenda := by
    intro inst y p a k σ α β ι _ _ _ h D d w
    let b : Boiler :=
      ⟨y,p,a,h,k,σ,D,d,β,α,ι,inferInstance,inferInstance,inferInstance,w⟩
    exact ⟨b.fuel,b.grant⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Wx.rates

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx
