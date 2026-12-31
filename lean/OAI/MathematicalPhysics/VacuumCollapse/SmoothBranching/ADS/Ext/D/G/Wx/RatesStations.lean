module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesPavilion
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore

/-!
# Stations for activation

For ADS `dann` (cf. F.C). The geometry behind the chirp payment
calculus. In a given scope, we may need the calculus at a certain
set of observation points. Which points? We specify them here:
see `Station`. Then we have to be sure we're safe:

* depth price must be stable through certain motions;
* while moving at the rates in question we must remain in
  the station set;
* in a retarded kernel read, the child read must be included
  and at a certain depth price.

We verify this here, together with the rates arithmetic
for including marker inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Geo.Shore ZoomCalc.KRing RealLinear
open ZoomCalc Geo T.Glide DSL Head Lyre
open scoped ZoomCalc.Fast

variable [Zoom] {c : Coil} {l l' : Launch K} {v v' : K}

/-! ## Fraction coordinates -/

abbrev span (c : Coil) (l : Launch K) := hi c l - lo c l

namespace Ends
variable (k : Ends c l)
include k

theorem span : ExactPrice 0 (span c l) :=
  ⟨k.price_hi.price.sub k.price_lo.price,
    k.price_hi.low.of_abs_le (by unfold Wx.span; kshore [k.left,k.right])⟩

theorem step_fraction (v) : step c l (fraction c l v) = v := by
  rw [step,fraction,mul_div_cancel₀ _ k.span.ne_zero,add_sub_cancel]

theorem fraction_step (v) : fraction c l (step c l v) = v := by
  rw [fraction,step,add_sub_cancel_left,mul_div_cancel_left₀ _ k.span.ne_zero]

theorem fraction_high (p) (v w) :
    High p (fraction c l v - fraction c l w) ↔ High p (v-w) := by
  rw [fraction,fraction,← sub_div,sub_sub_sub_cancel_right]
  constructor
  · intro h
    have m := h.mul_price k.span.price
    rwa [add_zero,Wx.span,div_mul_cancel₀ _ k.span.ne_zero] at m
  · intro h; simpa only [sub_zero] using h.div k.span.low

theorem step_price (p : Price 0 v) : Price 0 (step c l v) :=
  k.price_lo.price.add (by simpa only [add_zero] using k.span.price.mul p)

theorem fraction_price : Price 0 (fraction c l v) ↔ Price 0 v :=
  ⟨fun h => k.step_fraction v ▸ k.step_price h,
    fun p => by simpa only [sub_zero] using! (p.sub k.price_lo.price).div k.span.low⟩

theorem depth_factor (p : Price 0 v) : ∃ u, ExactPrice (2*c.fee) u ∧
    depth c l v = u * (fraction c l v * (1 - fraction c l v)) := by
  obtain ⟨z,_,pz,e⟩ := k.factor p
  refine ⟨_,by simpa only [add_zero] using (pz.mul k.span).mul k.span,?_⟩
  rw [e]
  generalize hw : fraction c l v = w
  rw [← (congrArg _ hw.symm).trans (k.step_fraction v),step,Wx.span]
  kring

end Ends

/-! ## Depth clipping for all slopes

In fraction variables this is just pricing w(1-w), with clipping.
Only the unit disc matters; we extend by price zero.
-/

variable [Request] [Design] [Forecast] {y : Slip} {g : Gauge}

abbrev trunk (y : Slip) (c : Coil) (g : Gauge) := margin c g - extra y

open Classical in
def clipping (y : Slip) (t : ℝ) (x : K) : ℝ :=
  if Price 0 x then min (2*t) (kappa y (x * (1-x))) else 0

abbrev grade (y : Slip) (c : Coil) (g : Gauge) (l : Launch K) (v : K) :=
  clipping y (trunk y c g) (fraction c l v)

namespace Paid
variable (m : Paid y c g)
include m

theorem trunk_bounds :
    0 ≤ trunk y c g ∧ margin c g = extra y + trunk y c g ∧ 0 < extra y := by
  unfold trunk; rlinear [m.bounds]

theorem clipping_bounds (x) :
    0 ≤ clipping y (trunk y c g) x ∧ clipping y (trunk y c g) x ≤ 2 * trunk y c g := by
  have p : 0 ≤ 2 * trunk y c g := by rlinear [m.trunk_bounds]
  unfold clipping
  split
  next n =>
    refine ⟨le_min p ((le_kappa y).mpr ⟨?_,?_⟩),min_le_left ..⟩
    · change _ ≤ 2 * capRate y; rlinear [cap_pos y]
    · simpa using n.mul (Price.one.sub n)
  · exact ⟨le_rfl,p⟩

theorem grade_bounds (l v) :
    0 ≤ grade y c g l v ∧ grade y c g l v ≤ 2 * trunk y c g :=
  m.clipping_bounds _

theorem clipping_eq {x x'}
    (d : High (clipping y (trunk y c g) x) (x'-x)) :
    clipping y (trunk y c g) x' = clipping y (trunk y c g) x := by
  have p := d.price.mono (m.clipping_bounds x).1
  by_cases h : Price 0 x
  · have h' : Price 0 x' := sub_add_cancel x' x ▸ p.add h
    have e : High (clipping y (trunk y c g) x) (x'*(1-x')-x*(1-x)) := by
      rw [show x'*(1-x')-x*(1-x)=(x'-x)*(1-(x+x')) by kring]
      simpa using d.mul_price (Price.one.sub (h.add h'))
    simp only [clipping,ite_eq_left h',ite_eq_left h]
    rw [clipping,ite_eq_left h] at e
    rcases le_total (kappa y (x*(1-x))) (2 * trunk y c g) with a | a
    · rw [min_eq_right a] at e
      rw [kappa_congr y e]
    · rw [min_eq_left a] at e ⊢
      obtain ⟨a₁,a₂⟩ := (le_kappa y).mp a
      exact min_eq_left ((le_kappa y).mpr ⟨a₁,sub_add_cancel (x'*(1-x')) (x*(1-x)) ▸ e.price.add a₂⟩)
  · have h' : ¬ Price 0 x' := fun z => h (sub_sub_cancel x' x ▸ z.sub p)
    simp only [clipping,ite_eq_right h',ite_eq_right h]

theorem lip (k : Ends c l) (d : grade y c g l v < grade y c g l v') :
    Low (grade y c g l v) (v-v') :=
  fun z => d.ne' (m.clipping_eq ((k.fraction_high ..).mpr z.sub_symm))

end Paid

theorem exact_kappa {x} (d : Low (2 * capRate y) x) :
    ExactPrice (kappa y x) x :=
  ⟨price_kappa y _,(kappa_le y x).eq_or_lt.elim (fun e => e.symm ▸ d) (low_kappa y)⟩

theorem Ends.grade_eq (k : Ends c l) (f : 0 ≤ c.fee) (p : Price 0 v)
    (d : Low (2 * capRate y) (depth c l v)) (a : kappa y (depth c l v)/2+extra y ≤ g.ang) :
    grade y c g l v = depthPrice y c (depth c l v) := by
  obtain ⟨z,q,e⟩ := k.depth_factor p
  have m := (exact_kappa d).div q
  rw [show depth c l v / z = _ from (congrArg (· / z) e).trans (mul_div_cancel_left₀ _ q.ne_zero)] at m
  rw [grade,clipping,ite_eq_left (k.fraction_price.mpr p),kappa_exact y m,min_eq_right,min_eq_right]
  · rfl
  · rlinear [f,kappa_le y (depth c l v)]
  · apply le_trans (min_le_right ..)
    unfold trunk margin; rlinear [a]

/-! ## Estimates just between a pair of points -/

variable {i : Band y.page}

section
omit [Request] [Design] [Forecast]

private theorem line {p : ℝ} {x z : K} (d : High p (z-x)) :
    ∃ a > (0 : ℝ), ∀ b ≤ a,
      ∃ u, u 0 = x ∧ u (mon b) = z ∧ Drift p u := by
  obtain ⟨q,l,k⟩ := d
  refine ⟨q-p,sub_pos.mpr l,fun b m =>
    ⟨fun t => x + t*((z-x)/mon b),by simp only [zero_mul,add_zero],?_,
      Arc.const x |>.add (.mul .id (.const _)), ?_⟩⟩
  · dsimp only
    rw [mul_div_cancel₀ _ (ExactPrice.mon b).ne_zero,add_sub_cancel]
  · intro t ht
    rw [add_sub_add_left_eq_sub,zero_mul,sub_zero]
    exact (High.mul_price ht (k.div (ExactPrice.mon b).low)).mono (by rlinear [m])

theorem lines (d : l' ∈ box (labelWidths c g) l) {p : ℝ} {x z : K} (k : High p (z-x)) :
    ∃ t ∈ delta, ∃ L : K → Launch K, L 0 = l ∧ L t = l' ∧ Slipstream c g 0 L ∧
    ∃ u, u 0 = x ∧ u t = z ∧ Drift p u := by
  choose a ha lines using fun j => line (d j)
  obtain ⟨i,m⟩ := Finite.exists_min a
  obtain ⟨b,hb,s⟩ := line k
  choose u top endpt dr using fun j => lines j (min (a i) b) (min_le_of_left_le (m j))
  exact ⟨_,(ExactPrice.mon _).price.high (lt_min (ha i) hb),fun t j => u j t,
    funext top,funext endpt,
    ⟨.const _,arc_pi_iff.mpr fun j => (dr j).arc,fun _ ht j => (dr j).delta ht⟩,
    s _ (min_le_right ..)⟩

end

theorem Paid.lt (h : Paid y c g) : c.fee < g.ang := by rlinear [h.bounds]

namespace Traction
variable [Travel] (n : Traction y c i)
include n

theorem ends_shift (d : l' ∈ box (labelWidths c g) l)
    (cl : Crown c 4 l) (gt : c.fee < g.ang) :
    Crown c 4 l' ∧ High (margin c g) (lo c l'-lo c l) ∧ High (margin c g) (Wx.hi c l'-Wx.hi c l) := by
  obtain ⟨t,ht,L,rfl,rfl,s,_⟩ := lines d (show High 0 ((0:K)-0) by simp)
  obtain ⟨h,k⟩ := n.route.endpoints s cl gt
  exact ⟨(n.route.crown s gt ht).mpr cl,h.delta ht,k.delta ht⟩

theorem bridge (cl : Crown c 4 l) (p : Price 0 v)
    (a : Legit y g (depth c l v))
    (d : l' ∈ box (labelWidths c g) l)
    (e : High (rate y c g (depth c l v)) (fraction c l' v' - fraction c l v)) :
    ∃ t ∈ delta, ∃ q, Sample y c g 0 q ∧ q 0 = here c l v ∧ q t = here c l' v' := by
  obtain ⟨t,ht,L,rfl,rfl,s,u,b,b',k⟩ := lines d e
  have m := n.paid_of_legit (n.route.here cl.pure p) a
  have cr := (n.route.crown s m.lt ht).mpr cl
  have r : step c (L 0) (u 0) = v := by rw [b, (n.route.ends cl).step_fraction]
  have r' : step c (L t) (u t) = v' := by rw [b', (n.route.ends cr).step_fraction]
  have pu : Price 0 (u 0) := b.symm ▸ (n.route.ends cl).fraction_price.mpr p
  subst v; subst v'
  exact ⟨t,ht,_,n.route.step s cl u pu a k,rfl,rfl⟩

end Traction

/-! ## Stations -/

/-- A station in a particular coil and scope. Positive depth,
not infinitesimally close to depth zero (relative to the cap
on depth price), in the zone of the scope; also sufficiently lit
for attachment. -/
structure Station (y : Slip) (c : Coil) (s : Scope) (a : Coord K) : Prop where
  attached : Attached c.wing a
  pos : 0 < c.depth a
  low : Low (2 * capRate y) (c.depth a)
  zone : c.pocket a ∈ s.zone

abbrev Stop (y : Slip) (c : Coil) (s : Scope) (l : Launch K) (v : K) :=
  Station y c s (here c l v)

/-- Our checklist for a scope. -/
structure Authorized (y : Slip) (c : Coil) (i : Band y.page) (s : Scope)
    : Prop extends Traction y c i where
  modest : Modest y s.toGauge
  plan : Plan y c.b s
  carry {x z} : Swoop c.wing z x → x ∈ patch c.b s → 0 < c.b.level x →
    Fuzzy (c.b.level x) (c.b.level z) ∧ z ∈ patch c.b s

namespace Authorized

variable {s : Scope} {a : Coord K} (n : Authorized y c i s)
include n

theorem lit (m : Station y c s a) :
    c.wing.chart.light a = 1 := n.full m.attached

theorem bright (m : Station y c s a) :
    0 < c.wing.chart.light a := zero_lt_one.trans_eq (n.lit m).symm

theorem wave (m : Station y c s a) : c.Wavy a := n.attached_wave m.attached

theorem cart (m : Station y c s a) :
    c.wing.chart.pos a = c.cart a := (n.tuned.place_at (n.wave m)).pos

theorem legit (m : Station y c s a) :
    Legit y s.toGauge (c.depth a) := by
  have e := n.plan.legit m.zone
  rw [n.pocket] at e
  exact e

theorem paid (m : Station y c s a) :
    Paid y c s.toGauge := n.paid_of_legit (n.wave m) (n.legit m)

variable [Travel]

theorem crown (m : Station y c s a) :
    Crown c 4 a.1 := (n.route.light (n.bright m)).2

theorem ends (m : Station y c s a) :
    Ends c a.1 := n.route.ends (n.crown m)

theorem price (m : Stop y c s l v) : Price 0 v :=
  n.tuned.warp_legal.slope_aff l v ▸ (n.route.collision (n.wave m)).slope

theorem depth_grade (m : Stop y c s l v) :
    grade y c s.toGauge l v = depthPrice y c (depth c l v) :=
  (n.ends m).grade_eq (by rlinear [n.budget]) (n.price m) m.low (n.legit m).kappa

theorem rate_grade (m : Stop y c s l v) :
    rate y c s.toGauge (depth c l v) = margin c s.toGauge + grade y c s.toGauge l v / 2 := by
  rw [n.depth_grade m]; rfl

variable {A : K → KV 3} {q : K → Coord K}

omit [Travel] in
theorem probe (h : Sample y c s.toGauge A q) (m : Station y c s (q 0)) :
    Probe c.b s A (c.pocket ∘ q) :=
  h.probe.mono ⟨le_rfl,le_rfl,le_rfl,id⟩ n.plan.radial m.zone

theorem move (h : Sample y c s.toGauge A q) (m : Station y c s (q 0))
    {t} (ht : t ∈ delta) : Station y c s (q t) := by
  have r := n.route.view h
  have d : High (kappa y (c.depth (q 0))) (c.depth (q t) - c.depth (q 0)) :=
    (h.fine _ ht).mono (by rlinear [h.legit.kappa,extra_pos y])
  have f : Fuzzy (c.depth (q 0)) (c.depth (q t)) := by
    exact (Fuzzy.of_le le_rfl).perturb_right (exact_kappa m.low).low d
  exact ⟨attached_move m.attached (r.shine.delta ht) (r.canvas.delta ht),
    f.pos m.pos,f.low m.pos.le m.low,n.plan.zone (n.probe h m) ht⟩

theorem shift (m : Stop y c s l v)
    (d : l' ∈ box (labelWidths c s.toGauge) l)
    (e : High (margin c s.toGauge + grade y c s.toGauge l v / 2)
      (fraction c l' v'-fraction c l v)) :
    Stop y c s l' v' ∧ grade y c s.toGauge l' v' = grade y c s.toGauge l v := by
  have p := n.paid m
  refine ⟨?_,p.clipping_eq (e.mono
    (show grade y c s.toGauge l v ≤ _ by rlinear [p.grade_bounds l v,p.trunk_bounds]))⟩
  rw [← n.rate_grade m] at e
  obtain ⟨t,ht,_,h,a,b⟩ := n.bridge (n.crown m) (n.price m) (n.legit m) d e
  unfold Stop
  rw [← b]; exact n.move h (a.symm ▸ m) ht

/-! ## One retarded step at a station -/

variable [Jump]

omit [Travel] in
theorem gap_high {a' : Coord K} (m : Station y c s a) (w : 0 < c.wing.chart.light a')
    (lab : a'.1 = a.1) (e : Signals.sends c.toPattern (c.switch a'.1) a'.2 a.2)
    {x : ℝ} (u : 0 ≤ x) (z : High (2*c.fee+x) (c.depth a')) :
    High x (c.wing.warp.slope a' - c.wing.warp.slope a) := by
  have f : c.depth a' ≤ c.floor := by
    have h := lap_zero (z.mono (show 2*c.fee ≤ _ by rlinear [u])) n.valid.diam.low
    rw [Coil.floor,n.roof,Signals.cut]
    change c.depth a' ≤ 0.2 * 1e-4 * _
    kshore [h,n.valid.diam_pos]
  have gap := (Jump.coil n.tuned).gap w (n.bright m) lab e (.inl f)
  have t : 0.97 * |a'.2-a.2| ≤ |c.Y a - c.Y a'| := by
    rcases le_total a'.2 a.2 with l|l
    · kshore [l,(Jump.coil n.tuned).slope w (n.bright m) lab l]
    · kshore [l,(Jump.coil n.tuned).slope (n.bright m) w lab.symm l]
  have hz : High (c.fee+x) (1e5 * (c.depth a' / c.ℓ)) := by
    ezprice [z,n.valid.length]
  have h : High (c.fee+x) (a'.2 - a.2) := hz.of_abs_le (by
    kshore (units := [n.valid.ℓ_pos]) [gap,t,m.pos])
  exact (n.tuned.fine.slope_sec u (by rw [lab,sub_self]; exact .zero) h).1

omit [Travel] in
theorem carry_step {a'} (m : Station y c s a) (w : 0 < c.wing.chart.light a')
    (lab : a'.1 = a.1)
    (e : Swoop c.wing (c.wing.chart.pos a') (c.wing.chart.pos a)) :
    Station y c s a' ∧ kappa y (c.depth a') ≤ kappa y (c.depth a) := by
  have h := n.tuned.lit.wavy w
  rw [(n.tuned.place_at h).pos,n.cart m] at e
  obtain ⟨f,p⟩ := n.carry e ⟨_,m.zone,rfl⟩ (by rw [n.level (n.wave m)]; exact m.pos)
  rw [n.level (n.wave m),n.level h] at f
  have sh : Glow 0.75 (c.wing.shine a'.1) := lab.symm ▸ m.attached.1
  have pos := f.pos m.pos
  have g := (Jump.coil n.tuned).full (sh.pos (by norm_num)) h (n.hi.trans pos.le)
  have att : Attached c.wing a' :=
    ⟨sh,fun t lt => g.symm ▸ (map_one K.real) ▸ K.real_strictMono.monotone (by rlinear [lt])⟩
  exact ⟨⟨att,pos,f.low m.pos.le m.low,(n.plan.patch (n.tuned.band h)).mp p⟩,
    (le_kappa y).mpr ⟨kappa_le .., f.price m.pos.le (price_kappa ..)⟩⟩

theorem child (m : Stop y c s l v) (w : 0 < c.wing.chart.light (here c l v'))
    (o : v' ≤ v ∧ 0 < c.wing.warp.minus (l,v') ∨ v ≤ v' ∧ 0 < c.wing.warp.plus (l,v'))
    {x} (ex : ExactPrice x (v'-v)) :
    Stop y c s l v' ∧
    grade y c s.toGauge l v' = min (grade y c s.toGauge l v) (max x 0) := by
  have b : c.wing.warp.bend (here c l v') = (l,v') :=
    Prod.ext rfl (n.tuned.warp_legal.slope_aff _ _)
  have d : ∀ {u t}, u ≤ t → (here c l u).2 ≤ (here c l t).2 :=
    fun h => (n.tuned.warp_legal.strictMono_slope l).le_iff_le.mp (by
      dsimp [here,Warp.unbend]; rwa [n.tuned.warp_legal.slope_aff,n.tuned.warp_legal.slope_aff])
  rw [← b] at o
  have pure := (n.crown m).pure
  obtain ⟨m',k⟩ := n.carry_step m w rfl ⟨_,_,_,w,n.bright m,rfl,rfl,
    o.imp (fun e => ⟨d e.1,e.2⟩) (fun e => ⟨d e.1,e.2⟩)⟩
  have p := n.paid m
  have a := n.depth_grade m
  have a' := n.depth_grade m'
  have z := ex.price_iff.mp ((n.price m').sub (n.price m))
  rw [max_eq_left z]
  unfold depthPrice depth at a a'
  refine ⟨m',le_antisymm (le_min (by rlinear [a,a',k]) ?_) ?_⟩
  · by_contra! gt
    have g := n.gap_high m w rfl
      (o.imp (fun e => ⟨(Jump.coil n.tuned).minus pure e.2,d e.1⟩)
        (fun e => ⟨(Jump.coil n.tuned).plus pure e.2,d e.1⟩))
      z ((price_kappa y _).high (by rlinear [a',gt]))
    dsimp [here,Warp.unbend] at g
    rw [n.tuned.warp_legal.slope_aff,n.tuned.warp_legal.slope_aff] at g
    exact ex.low g
  · by_contra! lt
    obtain ⟨h,j⟩ := lt_min_iff.mp lt
    exact p.lip (n.ends m) h (ex.price.high j)

end Authorized

/-! ## Actual scopes -/

theorem Journey.warm {b : Ann K} {x z} (h : Journey y b x z)
    (c : Climate y b) {s} (hs : s ∈ warm y)
    (m : x ∈ patch b s) (pos : 0 < b.level x) : z ∈ patch b s := by
  obtain ⟨_,_,rfl⟩ := hs
  obtain ⟨q,n,rfl⟩ := m
  obtain ⟨u,k,rfl⟩ := Door.exists_pocket c.regular (c.tube h.child)
  have d := h.child
  have j : kappa y (b.level (b.pocketChart u)) ≤ kappa y (b.level (b.pocketChart q)) :=
    (le_kappa y).mpr ⟨kappa_le ..,h.fuzzy.price pos.le (price_kappa ..)⟩
  rw [Door.level_chart c.regular k] at d j
  rw [Door.level_chart c.regular (c.band n.1.1)] at j
  exact ⟨_,⟨⟨d,trivial⟩,(max_le_max le_rfl (by rlinear [j])).trans n.2⟩,rfl⟩

theorem wider_band (y) {i j} (e : i ≤ j) : Wider (activeGauge y i) (activeGauge y j) :=
  ⟨le_rfl,le_rfl, by rw [active_ang,active_ang]; exact add_le_add ((scope_strict y).monotone e) le_rfl,id⟩

omit [Request] [Design] [Forecast] in
private theorem lap_of_fuzzy {x : K} {r : ℝ} (e : Range r) (k : Fuzzy x (K.real r)) :
    Lap 1 x (K.real r) := by
  have g : Lap (K.real r) x (K.real r) := k
  have l := K.real_strictMono.monotone e.1
  have u := K.real_strictMono.monotone (e.2.trans (by norm_num : _ ≤ (2:ℝ)))
  rw [map_one] at l; rw [map_ofNat] at u
  kshore [l,u,g]

namespace Festival

variable [Camera] [Fares] {p : Concert y.page} {a : ∀ i, (p.picture i).Album}
variable (k : Festival y p a) (h : Hue y.page) {s : Scope} {r : ℝ}
include k

theorem auth_warm (hs : s ∈ warm y) :
    Authorized y (chord y p a h) h.band s where
  toTraction := k.traction h
  modest := by obtain ⟨_,m,rfl⟩ := hs; exact modest_warm y m
  plan := k.climate.plan_warm hs
  carry e m g :=
    have j := ((k.outfit.fly.ladder (show Range 1 from ⟨le_rfl,by norm_num⟩)).swoop e).toJourney
    ⟨j.fuzzy,j.warm k.climate hs m g⟩

theorem auth_active (u : Range r) (hs : s ∈ active y (down y a r)) :
    Authorized y (chord y p a h) h.band s where
  toTraction := k.traction h
  modest := by obtain ⟨i,rfl⟩ := hs; exact modest_active y i
  plan := (k.outfit.fly.ladder u).plan hs
  carry e m _ := by
    obtain ⟨i,rfl⟩ := hs
    have g := (k.outfit.fly.ladder u).swoop e
    exact ⟨g.fuzzy,g.pass i m⟩

/-- If the station occurs at all, with this crest, the tested width
is no wider than the native width for the chord. -/
theorem fits (u : Range r) (hs : s ∈ active y (down y a r))
    {q} (m : Station y (chord y p a h) s q)
    (f : Fuzzy ((chord y p a h).crest q.1) (K.real r)) :
    Wider (activeGauge y h.band) s.toGauge := by
  have n := k.auth_active h u hs
  have b := n.plan.band m.zone
  have w : (chord y p a h).wing.chart.pos q = p.A.pocketChart ((chord y p a h).pocket q) := n.cart m
  have t := Sight.of_pocket k.climate.regular b
  rw [← w] at t
  have e := ((k.valid h.band).propels h.seat).apex (n.bright m)
    t (lap_of_fuzzy u f)
  rw [w,k.outfit.ann,Door.level_chart k.climate.regular b] at e
  obtain ⟨i,rfl⟩ := hs
  refine wider_band y (le_of_not_gt fun lt => ?_)
  obtain (⟨j,_,z⟩|⟨rfl,_⟩) := i.next_band
  · have l : j ≤ h.band := Band.scale_strict.le_iff_le.mp (z.trans_le (Band.scope_le lt))
    exact m.zone.2 j z ((k.outfit.fly.ladder u).nested l e)
  · exact lt.not_ge (Fin.le_last _)

end Festival

/-! ## Scanning a slope line -/

structure Scan (y : Slip) (c : Coil) (i : Band y.page) (s : Scope)
    (A : K → KV 3) (L : K → Launch K) (l : Launch K) : Prop extends Authorized y c i s where
  anchor : ∃ v, Stop y c s l v
  fair : Fair c.b s.toGauge A
  label : Arc L
  near {t} : t ∈ delta → L t ∈ box (labelWidths c s.toGauge) l

abbrev cuff (y : Slip) (c : Coil) (s : Scope) (l : Launch K) (v : K) :=
  margin c s.toGauge + grade y c s.toGauge l v / 2

/-- Alignment of moving slope V with anchor slope v. -/
structure Aligned (y : Slip) (c : Coil) (s : Scope)
    (L : K → Launch K) (l : Launch K)
    (V : K → K) (v : K) : Prop where
  arc : Arc V
  move {t} : t ∈ delta →
    High (cuff y c s l v) (fraction c (L t) (V t) - fraction c l v)

variable {s : Scope} {A : K → KV 3} {L : K → Launch K} {V : K → K} {t : K}

namespace Scan
variable (n : Scan y c i s A L l)
include n

theorem budgeted : Paid y c s.toGauge := n.anchor.elim fun _ => n.paid

theorem slip : Slipstream c s.toGauge A L :=
  ⟨n.fair,n.label,fun _ ht => box_eq (n.near zero_mem_delta) ▸ n.near ht⟩

theorem cuff_bounds (v) :
    grade y c s.toGauge l v ≤ cuff y c s l v ∧
    0 ≤ cuff y c s l v ∧ cuff y c s l v ≤ 10*capRate y := by
  unfold cuff
  have p := n.budgeted
  rlinear [p.grade_bounds l v,p.trunk_bounds,p.bounds,n.modest.bounds,n.budget]

variable [Travel]

theorem top : Crown c 4 l := n.anchor.elim fun _ => n.crown

theorem top_at (ht : t ∈ delta) : Crown c 4 (L t) :=
  (n.ends_shift (n.near ht) n.top n.budgeted.lt).1

theorem ends_at (ht : t ∈ delta) : Ends c (L t) :=
  n.route.ends (n.top_at ht)

theorem ends_anchor : Ends c l := n.route.ends n.top

theorem edges :
    Drift (margin c s.toGauge) (lo c ∘ L) ∧ Drift (margin c s.toGauge) (hi c ∘ L) :=
  n.route.endpoints n.slip (n.top_at zero_mem_delta) n.budgeted.lt

variable (k : Aligned y c s L l V v)
include k

omit [Travel] in
theorem grade_eq (ht : t ∈ delta) :
    grade y c s.toGauge (L t) (V t) = grade y c s.toGauge l v :=
  n.budgeted.clipping_eq ((k.move ht).mono (n.cuff_bounds v).1)

theorem drift [ArcTheory] :
    Drift (cuff y c s l v) (fun t => fraction c (L t) (V t)) :=
  ⟨(k.arc.sub n.edges.1.arc).div (n.edges.2.arc.sub n.edges.1.arc)
    (fun _ ht => (n.ends_at ht).span.price) (n.ends_at zero_mem_delta).span.low,
   fun ht => (k.move ht).sub_trans (k.move zero_mem_delta).sub_symm⟩

theorem now (m : Stop y c s l v) (ht : t ∈ delta) :
    Stop y c s (L t) (V t) :=
  (n.shift m (n.near ht) (k.move ht)).1

theorem trip [ArcTheory] (m : Stop y c s l v) :
    Sample y c s.toGauge A (fun t => here c (L t) (V t)) ∧
    Probe c.b s A (fun t => c.pocket (here c (L t) (V t))) := by
  have h := n.now k m zero_mem_delta
  have d := n.route.via_slope n.slip (n.crown h) V (n.price h) (n.legit h)
    ((n.drift k).mono (show rate y c s.toGauge (depth c (L 0) (V 0)) ≤ _ by
      rw [n.rate_grade h,n.grade_eq k zero_mem_delta]))
  exact ⟨d,n.probe d h⟩

/-- Even alignment through a point of a native marker support gives a
native-width sample — provided we're testing this scope or a narrower one. -/
theorem encounter [ArcTheory]
    (w : Wider (activeGauge y i) s.toGauge)
    (ht : t ∈ delta) {r} (b : Bed y c i r (L t) (V t)) :
    Sample y c (activeGauge y i) A (fun t => here c (L t) (V t)) := by
  have e := b.leg
  have d : Low (2 * capRate y) (depth c (L t) (V t)) := by
    have f := b.low
    rw [mul_assoc] at f
    exact f.mono (show 2 * scopeFee y i ≤ _ by rlinear [fees y i])
  have m : rate y c (activeGauge y i) (depth c (L t) (V t)) ≤ cuff y c s l v := by
    have a := (n.ends_at ht).grade_eq (by rlinear [n.budget]) b.slope d (e.kappa.trans w.ang)
    rw [cuff,← n.grade_eq k ht,a]
    unfold rate margin; rlinear [w.ang]
  have p := n.slip.widen w
  have g := n.drift k
  obtain ⟨_,hu,_,z,z₀,z₁⟩ := n.bridge (n.top_at ht) b.slope e
    (by rw [box_eq (p.move ht)]; exact mem_box_self)
    ((g.delta ht).sub_symm.mono m)
  have j := z.level hu
  rw [z₀,z₁] at j
  obtain ⟨_,zcent,wave⟩ := z.sector
  have pv : Price 0 (V 0) := by
    have h := (n.route.collision ⟨_,zcent,wave hu⟩).slope
    rwa [z₁,here,Warp.unbend,n.tuned.warp_legal.slope_aff] at h
  exact n.route.via_slope p (n.top_at zero_mem_delta) V pv (e.less j.le)
    (g.mono (by rw [rate,depthPrice,j]; exact m))

end Scan

/-! ## Even at remote slopes

On a crown we may be moving very far in some launch directions.
But the signature on a whole slope line agrees with that at a more
tightly moving label.
-/

section
omit [Request] [Design] [Forecast]

theorem even_signature (h : c.Tuned) (p : c.Pure l) :
    let m : Launch K := ![0,0,l 2]
    ∀ v, c.wing.warp.g (m,v) = c.wing.warp.g (l,v) ∧
      c.wing.leg (m,v) = c.wing.leg (l,v) := by
  intro m v
  obtain ⟨z,k,d⟩ := p
  let j := c.chord z
  let B := -l 1 / j.bz
  let D := -l 0 - j.q * B
  have pos : 0 < j.bz := lt_of_lt_of_le (by norm_num) (h.safe k).bz.1
  have e : j.slide D B (l,v) = (m,v) := by
    refine Prod.ext ?_ rfl
    funext i
    fin_cases i
    · change l 0 + (-l 0 - j.q * B + j.q * B) = 0
      rw [sub_add_cancel,add_neg_cancel]
    · change l 1 + j.bz * (-l 1 / j.bz) = 0
      rw [mul_div_cancel₀ _ pos.ne',add_neg_cancel]
    · exact add_zero _
  rw [← e]
  exact ⟨(h.coherent k).g d _ _, (h.coherent k).leg d _ _⟩

end

def Quiet (c : Coil) (p : ℝ) (L : K → Launch K) : Prop :=
  0 ≤ p ∧ ∃ M, Arc M ∧ (∀ t ∈ delta, High (2*c.fee+p) (M t - M 0)) ∧
    ∀ t ∈ delta, ∀ v, c.wing.warp.g (M t,v) = c.wing.warp.g (L t,v) ∧
      c.wing.leg (M t,v) = c.wing.leg (L t,v)

theorem Scan.quiet [Travel] (n : Scan y c i s A L l) :
    Quiet c (margin c s.toGauge) L := by
  refine ⟨n.budgeted.margin_pos.le,fun t => ![0,0,L t 2],
    arc_pi_iff.mpr ?_,?_,fun _ ht => even_signature n.tuned (n.top_at ht).pure⟩
  · intro i; fin_cases i
    · exact Arc.const _
    · exact Arc.const _
    · exact n.label.apply _
  · intro t ht
    refine high_pi_iff.mpr ?_
    intro i; fin_cases i
    · change High _ ((0:K)-0); simp
    · change High _ ((0:K)-0); simp
    · exact n.slip.edge ht

/-! ## Stability for narrow perturbations and time substitutions -/

theorem Climate.fair_time [ArcTheory] {b} (m : Climate y b)
    (h : Fair b g A) {τ} (k : Arc τ) (e : Set.MapsTo τ delta delta) :
    Fair b g (A ∘ τ) :=
  let ⟨_,_,p⟩ := m.unit
  let ⟨a,t,o,q⟩ := (m.fair_expanded p).mp h
  (m.fair_expanded p).mpr ⟨a.comp k e,
    fun _ ht => (t _ (e ht)).sub_trans (t _ (e zero_mem_delta)).sub_symm,
    fun _ ht g => (o _ (e ht) g).sub_trans (o _ (e zero_mem_delta) g).sub_symm,
    fun _ ht => (q _ (e ht)).sub_trans (q _ (e zero_mem_delta)).sub_symm⟩

abbrev sliver (y : Slip) := 100 * capRate y

theorem label_polish (m : g.time ≤ sliver y) (w : c.fee+g.ang ≤ sliver y)
    (e : High (sliver y) (l'-l)) :
    l' ∈ box (labelWidths c g) l :=
  mem_box_three.mpr ⟨(e.apply 0).mono m,(e.apply 1).mono m,(e.apply 2).mono w⟩

theorem Scan.polish [ArcTheory] (n : Scan y c i s A L l)
    {τ} (k : Arc τ) (e : Set.MapsTo τ delta delta)
    {B M} (a : Arc B) (b : Arc M)
    (d : ∀ t ∈ delta, High (sliver y) (B t - A (τ t)))
    (m : ∀ t ∈ delta, High (sliver y) (M t - L (τ t))) :
    Scan y c i s B M l where
  toAuthorized := n.toAuthorized
  anchor := n.anchor
  label := b
  fair := n.climate.fair_nudge n.modest (n.climate.fair_time n.fair k e) a
    (fun _ ht => (d _ ht).mono (by unfold sliver; rlinear [cap_pos y]))
  near ht := by
    rw [← box_eq (n.near (e ht))]
    refine label_polish ?_ ?_ (m _ ht) <;>
      unfold sliver <;> rlinear [n.modest.bounds,n.budget]

theorem Traction.step_polish [Travel] (n : Traction y c i)
    (k : Crown c 4 l) (d : High (sliver y) (l'-l)) (p : Price 0 v) :
    High (10*capRate y) (step c l' v - step c l v) := by
  let g : Gauge := ⟨0,0,c.fee+10*capRate y,False⟩
  have e : l' ∈ box (labelWidths c g) l :=
    label_polish (show 0 ≤ 100*capRate y by rlinear [cap_pos y])
      (show c.fee+(c.fee+10*capRate y) ≤ 100 * capRate y by rlinear [n.budget]) d
  obtain ⟨_,a,b⟩ := n.ends_shift e k
    (show c.fee < c.fee + 10*capRate y by rlinear [cap_pos y])
  rw [step,step,add_sub_add_comm,← sub_mul,sub_sub_sub_comm]
  have z : margin c g = 10*capRate y := add_sub_cancel_left ..
  rw [← z]
  exact a.add (by simpa using (b.sub a).mul_price p)

/-! ## Straightener -/

section
omit [Request] [Design] [Forecast]

def stretch (c : Coil) (l l' : Launch K) := span c l' / span c l
def slide (c : Coil) (l l' : Launch K) := lo c l' - stretch c l l' * lo c l

theorem stretch_eq (c l l' v) :
    stretch c l l' * v + slide c l l' = step c l' (fraction c l v) := by
  unfold slide stretch span step fraction; kring

end

theorem Scan.shape [Travel] (n : Scan y c i s A L l) :
    Arc (stretch c l ∘ L) ∧ Arc (slide c l ∘ L) ∧
    (∀ t ∈ delta, High (margin c s.toGauge) (stretch c l (L t) - 1)) ∧
    (∀ t ∈ delta, High (margin c s.toGauge) (slide c l (L t))) := by
  have a := n.edges.1.arc
  have b : Arc (stretch c l ∘ L) := by
    simp only [Function.comp_def,stretch,div_eq_mul_inv]
    exact (n.edges.2.arc.sub a).mul (.const _)
  refine ⟨b,a.sub (b.mul (.const _)),?_⟩
  rw [← forall_and]; intro t
  rw [← forall_and]; intro ht
  obtain ⟨_,d,e⟩ := n.ends_shift (n.near ht) n.top n.budgeted.lt
  have h : High (margin c s.toGauge) (stretch c l (L t)-1) := by
    rw [stretch,div_sub_one n.ends_anchor.span.ne_zero]
    unfold span; rw [sub_sub_sub_comm]
    simpa using! (e.sub d).div n.ends_anchor.span.low
  refine ⟨h,?_⟩
  rw [slide,← sub_sub_sub_cancel_right _ _ (lo c l),← sub_one_mul]
  exact d.sub (by simpa using h.mul_price n.ends_anchor.price_lo.price)

/-! ## Guest returning via a station -/

section

structure Exposes (y : Slip) (c : Coil) (i : Band y.page) (s : Scope)
    (A : K → KV 3) (x : K → K4) (L : K → Launch K) (V : K → K) : Prop where
  scan : Scan y c i s A L (L 0)
  aligned : Aligned y c s L (L 0) V (V 0)
  stop : Stop y c s (L 0) (V 0)
  reaches : ∀ t ∈ delta, c.wing.chart.pos (here c (L t) (V t)) = x t

variable [Travel] {x : K → K4}

theorem Authorized.expose (n : Authorized y c i s)
    {q} (h : Sample y c s.toGauge A q) (m : Station y c s (q 0))
    (e : ∀ t ∈ delta, c.wing.chart.pos (q t) = x t) :
    ∃ L V, Exposes y c i s A x L V := by
  let L := Prod.fst ∘ q
  let V := c.wing.warp.slope ∘ q
  have j t : here c (L t) (V t) = q t := Prod.ext rfl (n.tuned.warp_legal.aff_slope _ _)
  have a : Stop y c s (L 0) (V 0) := by unfold Stop; rwa [j]
  have d := n.route.view h
  refine ⟨L,V,⟨n,⟨_,a⟩,d.slip.fair,d.slip.arc,fun ht => d.slip.move ht⟩,
    ⟨d.slope.arc,?_⟩,a,fun _ ht => by rw [j,e _ ht]⟩
  intro t ht
  rw [cuff,← n.rate_grade a,depth,j]
  exact (n.route.mark h (n.crown m)).delta ht

variable [Camera] [Flute] [Pen.Press] [Heads]
variable {p : Concert y.page} {a : ∀ i, (p.picture i).Album}
variable {ρ : Type} {j : Yard y.page ρ} {h : Hue y.page}

theorem Seat.expose (k : Seat y p a j h) (n : Authorized y (chord y p a h) h.band s)
    (w : Trip p.A s A x) (ht : t ∈ delta) (m : x t ∈ j.patch h) :
    ∃ L V, Exposes y (chord y p a h) h.band s A x L V := by
  have g := k.shows n.plan w
  have m₀ := (g.patch ht).mp m
  obtain ⟨_,i⟩ := m₀.2.2
  obtain ⟨q,rfl,wit,d⟩ := g.sample zero_mem_delta m₀ i
  obtain ⟨z,b⟩ := k.cart i
  obtain ⟨_,r,l,f⟩ := k.hood.floor
  have t₀ := (f _ m₀.1 _ m₀.2.2).mp m₀.2.1
  have v := (n.plan.visits w).patch zero_mem_delta
  rw [← b] at t₀ v
  change Fuzzy _ (((chord y p a h).b).level _) at t₀
  rw [n.level z] at t₀
  exact n.expose d ⟨(k.witness.mp i).1,t₀.pos r,t₀.low r.le l,
    (n.plan.patch (n.tuned.band z)).mp v⟩
    (fun _ ht => (k.witness.mp (wit _ ht)).2)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx
