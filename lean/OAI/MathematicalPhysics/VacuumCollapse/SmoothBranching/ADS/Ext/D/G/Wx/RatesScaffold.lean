module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesReceipts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesCrown
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore

/-!
# Ladder of roofs

ADS `dann` (cf. F.C). Our variable-width scopes are of course to
be used across bands. Once activation starts we ask these scopes
to negotiate the scalloped roofs. This applies not only to the
queries inside one scalloped chord calculation but to the
coupled action through all the neighboring chords and earlier
short chords.

Here we do that part of `Fares`. The roofs behave well relative
to probe widths (at any eligible widths), and the shadow of any
one of the roofs can be transmitted by any of the chords: in
a move from the child to the observation, it's impossible
to pass from under the roof to out of its shadow.

The actual zones for the activation scopes are, recall, defined
by *avoiding* shadows (so one can query at the child).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc Geo T.Glide Campaign
open scoped ZoomCalc.Fast

variable [Request] [Design] [Forecast] [Zoom] [Camera]
variable {y : Slip} {b : Ann K} {p : Band y.page → Picture} {a : ∀ i, (p i).Album}
variable {i j : Band y.page}

namespace Outfit
open scoped Geo.Shore RealLinear
variable (h : Outfit y b p a)
include h

theorem traction (i j) : Traction y ((a i).coil j) i := by
  have m := h.ready i
  refine ⟨(h.valid i).tuned j,h.dial i,h.fee i,rfl,rfl,?_,?_,?_⟩
  · change -0.1 * (p i).diam ≤ 0
    kshore [m.diam_pos]
  · change Low (2 * (p i).fee) (-0.1 * (p i).diam - -0.2 * (p i).diam)
    exact low_guard m.diam.low (by kshore [m.diam_pos])
  · intro Y _
    change ((a i).ribbon j).side Y = _
    simp [Ribbon.side,(h.valid i).east j,(h.valid i).west j]

theorem climate : Climate y b := by
  rw [← h.ann 0]
  exact (h.traction 0 0).climate

theorem length_exact (i) : ExactPrice (Wx.fee y i) (p i).ℓ := by
  rw [Wx.fee,← h.fee]; exact (h.ready i).length

theorem diam_exact (i) : ExactPrice (2 * Wx.fee y i) (p i).diam := by
  rw [Wx.fee,← h.fee]; exact (h.ready i).diam

theorem zero_diam : (p 0).diam = y.nextDial.W := by
  change _ = mon (baseRate y)
  rw [Pattern.diam,h.length,sq,←mon_add]
  congr 1
  change Wx.fee y 0 + Wx.fee y 0 = _
  rlinear [zero_fee y]

omit h [Request] [Design] [Forecast] [Camera] in
private theorem much {x z : K} {w} (d : High w x) (l : Low w z) (k : 0 < z) :
    10^15 * x < z := by
  kshore [lap_zero d l,k]

theorem smaller (lt : i < j) :
    10^15 * (p j).diam < (p i).diam :=
  much ((h.diam_exact j).price.high (by rlinear [fee_strict y lt]))
    (h.diam_exact i).low (h.ready i).diam_pos

theorem short (i) :
    10^15 * (p i).diam < y.nextDial.Hdiam := by
  rcases (Fin.zero_le i).eq_or_lt with rfl|lt
  · rw [h.zero_diam]; exact H_large y
  · have big := H_large y
    rw [← h.zero_diam] at big
    kshore [h.smaller lt,big,(h.ready 0).diam_pos]

theorem balcony (i j) : Balcony y b ((a i).coil j) :=
  ⟨h.climate,(h.traction i j).tuned,h.ann i,
   show (p i).diam ≤ _ by kshore [h.short i,H_pos y],
   (fees y i).1.trans_eq (h.fee i).symm,(h.traction i j).side⟩

/-! ## Roof arithmetic -/

variable {x z Y Z : K} {X U : K4} {r : ℝ}

theorem thru (s : Sight b X Y) :
    below y b a r i X ↔ down y a r i Y (b.level X) := by
  refine ⟨?_,fun d => ⟨_,s,d⟩⟩
  rintro ⟨_,t,d⟩
  obtain ⟨u,hu,eu,rfl⟩ := s.via_pocket h.climate.regular
  obtain ⟨v,hv,ev,rfl⟩ := t.via_pocket h.climate.regular
  have k := (Peer.of_chart h.climate.regular hu hv (eu.trans ev.symm)).turn
  have f := ((h.valid i).roof.turn _ _ _ k).mpr d
  rw [h.ann,mul_div_cancel₀ _ h.climate.regular.a.pos.ne',add_sub_cancel] at f
  exact f

theorem thru_chart (m : X ∈ b.pocketBand) :
    below y b a r i (b.pocketChart X) ↔ down y a r i (X 3) (X 2) := by
  rw [h.thru (Sight.of_pocket h.climate.regular m),Door.level_chart h.climate.regular m]

variable (k : Range r)
include k

omit h [Request] [Design] [Forecast] [Camera] in
private theorem threshold : K.real r ∈ Set.Icc 1 1.2 := by
  have j := K.real_strictMono.monotone
  refine ⟨by simpa using j k.1, (j k.2).trans_eq ?_⟩
  rw [show (1.2:ℝ) = 6/5 by norm_num,map_div₀,map_ofNat,map_ofNat]; kshore

theorem lower (m : x ≤ 0.99 * (p i).diam) :
    down y a r i Y x := by
  apply Lap.of_le
  kshore (units := [(h.ready i).diam_pos])
    [m,(h.valid i).roof.nick_range Y,threshold k]

theorem upper (m : down y a r i Y x) : x ≤ 1.21 * (p i).diam := by
  unfold down Picture.Album.Under Canopy.Under at m
  kshore (units := [(h.ready i).diam_pos])
    [m,(h.valid i).roof.nick_range Y,threshold k]

theorem nested (l : i ≤ j) (m : down y a r j Y x) : down y a r i Y x :=
  l.eq_or_lt.elim (fun e => e.symm ▸ m) fun lt =>
    h.lower k (by kshore [h.upper k m,h.smaller lt,(h.ready i).diam_pos])

theorem out_kappa (d : ¬ down y a r i Y x) : kappa y x ≤ 2 * Wx.fee y i :=
  le_of_not_gt fun lt => d (h.lower k (by
    kshore [lap_zero ((price_kappa y x).high lt) (h.diam_exact i).low,
      (h.ready i).diam_pos]))

omit k in
theorem nudge
    (d : High (2 * Wx.fee y i) (z-x)) (e : High (Wx.fee y i) (Z-Y))
    (m : down y a r i Y x) : down y a r i Z z :=
  (h.valid i).roof.nudge m
    (by kshore (units := [(h.ready i).ℓ_pos,(p i).sq_ℓ])
      [LapEq.of_high d (h.diam_exact i).low,LapEq.of_high e (h.length_exact i).low])

theorem shaft (m : down y a r i Y x)
    (d : High (Wx.kappa y x) (z-x)) (e : High (Wx.kappa y x / 2) (Z-Y)) :
    down y a r i Z z := by
  rcases lt_or_ge (Wx.kappa y x) (2 * Wx.fee y i) with lt|ge
  · have l := low_kappa y (x := x) (show _ < 2 * capRate y by rlinear [lt,fee_bounds y i])
    apply h.lower k
    kshore [h.upper k m,LapEq.of_high d l,
      lap_zero ((h.diam_exact i).price.high lt) l,(h.ready i).diam_pos]
  · exact h.nudge (d.mono ge) (e.mono (by rlinear [ge])) m

theorem shaft_iff
    (d : High (Wx.kappa y x) (z-x)) (e : High (Wx.kappa y x / 2) (Z-Y)) :
    down y a r i Z z ↔ down y a r i Y x := by
  refine ⟨fun m => h.shaft k m ?_ ?_,fun m => h.shaft k m d e⟩
  · rw [kappa_congr y d]; exact d.sub_symm
  · rw [kappa_congr y d]; exact e.sub_symm

theorem shaft_box {g} (l : Legit y g (X 2)) (m : U ∈ box (widths y g (X 2)) X) :
    down y a r i (U 3) (U 2) ↔ down y a r i (X 3) (X 2) :=
  let ⟨_,_,d,e⟩ := mem_box_four.mp m
  h.shaft_iff k (d.mono (by rlinear [l.bounds,extra_pos y]))
    (e.mono (by rlinear [l.bounds,extra_pos y]))

theorem trip {s A P} (g : Plan y b s) (w : Trip b s A P)
    (i) {t} (ht : t ∈ delta) :
    below y b a r i (P t) ↔ below y b a r i (P 0) := by
  obtain ⟨_,w,e⟩ := w
  rw [e ht,e zero_mem_delta,Function.comp_apply,Function.comp_apply,
      h.thru_chart (g.band (g.license.zone w ht)), h.thru_chart (g.band w.zone)]
  exact h.shaft_box k (g.legit w.zone) (g.license.box w ht)

theorem wide [ArcTheory] (f : b.level X ∈ field y) (d : U ∈ disc (tiny y) X) :
    below y b a r i U ↔ below y b a r i X := by
  have m := h.climate
  obtain ⟨q,n,rfl⟩ := Door.exists_pocket m.regular (m.tube f)
  rw [Door.level_chart m.regular n] at f
  have t := tiny_bounds y
  obtain ⟨n',e,g⟩ := Spring.patch_lifts m.regular
    (u := q) ((field_price f).high (by rlinear [spacing y])) d (by rlinear [t])
  rw [add_sub_cancel] at e
  have l : kappa y (q 2) ≤ 2 * capRate y := kappa_le ..
  rw [← e,h.thru_chart n',h.thru_chart n]
  exact h.shaft_iff k ((g.apply 2).mono (by rlinear [t,l]))
    ((g.apply 3).mono (by rlinear [t,l]))

/-! ## Zones and gates -/

omit k in
theorem patch_iff :
    X ∈ patch b (activeScope y (down y a r) i) ↔
    b.level X ∈ field y ∧ ∀ j : Band y.page, j.scale = i.scope → ¬below y b a r j X := by
  have m := h.climate
  constructor
  · rintro ⟨_,n,rfl⟩
    rw [Door.level_chart m.regular (m.band n.1)]
    exact ⟨n.1,fun j e g => n.2 j e ((h.thru_chart (m.band n.1)).mp g)⟩
  · rintro ⟨f,v⟩
    obtain ⟨q,n,rfl⟩ := Door.exists_pocket m.regular (m.tube f)
    rw [Door.level_chart m.regular n] at f
    exact ⟨q,⟨f,fun j e g => v j e ((h.thru_chart n).mpr g)⟩,rfl⟩

omit k in
theorem zone (n : X ∈ b.pocketBand)
    (s : b.pocketChart X ∈ patch b (activeScope y (down y a r) i)) :
    X ∈ (activeScope y (down y a r) i).zone := by
  rw [h.patch_iff,Door.level_chart h.climate.regular n] at s
  exact ⟨s.1,fun j e g => s.2 j e ((h.thru_chart n).mpr g)⟩

theorem max_kappa (m : X ∈ (activeScope y (down y a r) i).zone) :
    kappa y (X 2) ≤ 2 * scopeFee y i := by
  rcases i.next_band with ⟨j,_,e⟩|⟨rfl,_⟩
  · unfold scopeFee; rw [← e]; exact h.out_kappa k (m.2 j e)
  · rw [last_scope]; exact kappa_le ..

omit k in
theorem gates (j : Journey y b X U)
    (post : ∀ i, below y b a r i U → below y b a r i X) :
    Gates y b a r X U where
  toJourney := j
  post := post
  pass _ n := h.patch_iff.mpr
    ⟨j.child,fun i e g => (h.patch_iff.mp n).2 i e (post i g)⟩

/-! ## Post through lit moves

The canopies are set up so a lit move of its own band preserves
being under the roof.

For any pair of different bands the chords are very different
in scale. The same holds across one earlier and one activation
chord (including the long ones: in this case the price is the
same but we still have a very large standard factor).

If the mover's diameter is tiny in comparison, there's no
problem. In the opposite case, note that being under the roof
at the child means the child is shallow indeed, even if this
only means negative depth. Either way, when moving to the
observation point, there's an exact gap for depth gained, in
terms of meridian motion, more than paying for the bend of
this roof.
-/

section
variable [Jump] [Locate]

theorem unequal {c : Coil} (m : Balcony y b c) (s : Swoop c.wing U X)
    (scale : 10^15 * (p i).diam < c.diam ∨ 10^15 * c.diam < (p i).diam)
    (d : below y b a r i U) : below y b a r i X := by
  obtain ⟨Y,Z,t⟩ := m.crossing s
  rw [h.thru t.there] at d
  rw [h.thru t.here]
  rcases scale with e|e
  · have g := t.gap (by kshore [h.upper k d,e,(h.ready i).diam_pos])
    have l : 10 * (p i).ℓ ≤ 1e-4 * c.ℓ := by
      rw [Pattern.sq_ℓ,Pattern.sq_ℓ] at e
      by_contra! gt
      kshore [e,gt * m.tuned.pattern.ℓ_pos,gt * (h.ready i).ℓ_pos,sq_nonneg (p i).ℓ]
    exact (h.valid i).roof.nudge d
      (Lap.of_le (by kshore [g,l * abs_nonneg (Y-Z)]))
  · exact h.lower k (by kshore [m.short s.lamp_stop,e,(h.ready i).diam_pos])

theorem prior {c} (n : Earlier b y c) (f : follows c X U) :
    Gates y b a r X U := by
  have m := Prior.balcony n
  have s := f.swoop n.spun
  refine h.gates (m.journey s) (fun i => h.unequal k m s ?_)
  rcases Prior.sizes n with l|d
  · exact Or.inr (much (m.tuned.pattern.diam.price.high (by rlinear [l,fee_bounds y i]))
      (h.diam_exact i).low (h.ready i).diam_pos)
  · exact Or.inl ((h.short i).trans_eq d.1.symm)

theorem carrier {l} (s : Swoop ((a i).coil l).wing U X) :
    Gates y b a r X U := by
  have m := h.balcony i l
  refine h.gates (m.journey s) ?_
  intro j d
  rcases lt_trichotomy i j with e|rfl|e
  · exact h.unequal k m s (.inl (h.smaller e)) d
  · cases h.ann i
    obtain ⟨_,_,t⟩ := m.crossing s
    exact (h.thru t.here).mpr (((h.valid i).propels l).carry s t.there t.here
      ((h.thru t.there).mp d))
  · exact h.unequal k m s (.inr (h.smaller e)) d

end

/-! ## Plans -/

theorem permit [Jump] [Locate] :
    Permit y b (activeScope y (down y a r) i) where
  climate := h.climate
  modest := modest_active y i
  radial := rfl
  legit n := legit_active y i (h.max_kappa k n)
  field n := n.1
  stay n _ d :=
    let l := legit_active y i (h.max_kappa k n)
    ⟨field_move n.1 l (d 2),fun j e g => n.2 j e ((h.shaft_box k l d).mp g)⟩
  deck n g e := h.zone g ⟨_,n,e⟩
  leg n g v := by
    cases n.ann
    exact h.zone g.inner ((h.prior k n ⟨_,_,g,rfl,rfl⟩).pass i ⟨_,v,rfl⟩)

theorem prepared : Covers (warm y) (active y (down y a r)) := by
  rintro _ ⟨i,rfl⟩ q n
  exact ⟨_,warmRate_mem y Set.univ (q 2), ⟨⟨n.1,trivial⟩,le_rfl⟩,
    wider_active y i (h.max_kappa k n),rfl⟩

omit k in
theorem nested_scopes {r'} (e : r ≤ r') :
    Covers (active y (down y a r)) (active y (down y a r')) := by
  rintro _ ⟨i,rfl⟩ q n
  exact ⟨_,⟨i,rfl⟩,⟨n.1,fun j k g => n.2 j k ((h.valid j).roof.mono e g)⟩,
    ⟨le_rfl,le_rfl,le_rfl,id⟩,rfl⟩

variable [ArcTheory] [ElemTheory] [Jump] [Locate]

theorem ladder : Ladder y b a r where
  kappa n := (h.max_kappa k n).trans_eq (mul_assoc _ _ _).symm
  lower := h.lower k
  upper := h.upper k
  nested := h.nested k
  below_iff n _ := h.thru_chart n
  patch _ _ := h.patch_iff
  wide n _ := h.wide k n
  trip g w i _ := h.trip k g w i
  plan := by rintro _ ⟨_,rfl⟩; exact (h.permit k).plan
  from_warm := h.prepared k
  earlier := h.prior k
  swoop := h.carrier k

omit k in
theorem flight : Flightplan y b a :=
  ⟨h.climate,h.traction,fun k => h.ladder k,h.nested_scopes⟩

end Outfit

omit [Request] [Design] [Forecast] [Zoom] [Camera] in
theorem fares [ArcTheory] [ElemTheory] [Jump] [Locate] [Echo.FlowTheory] [Echo] :
    Fares where
  hops h := Prior.hops h
  width n _ _ e := Edge.width e n
  warm_plan m _ ok _ n := (warm_permit m ok n).plan
  safe_floor y := safeFloor y
  day_plan m _ _ d := (day_permit m d).plan
  fly h := h.flight

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Wx.fares

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx
