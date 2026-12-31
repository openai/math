module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GRatesRaised
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Knot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Echo.Ride
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast

/-!
# Effective edges and ordinary widths

For passing the annulus chamber in ADS `dann`. Here we use `Echo`
on a short chord, without yet specifying the band. We get dependency
statements (how much of the input determines the output at a point),
and a width-transport lemma in ordinary Cartesian coordinates at
sufficiently narrow widths. Later files will handle broader and
especially anisotropic widths in the variable-width game.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped RealLinear

open ZoomCalc Geo Geo.Knot Geo.Echo T.Glide
open scoped ZoomCalc.Fast

variable [Zoom]

/-- Point touched by some translate. -/
def Bruise (c : Skein) (x : K4) : Prop :=
  ∃ w, c.Holds w ∧ 0 < w.chart.pad x

variable {c : Skein}

theorem spun_budget (h : c.Spun) :
    0 < c.cost ∧ 10^8 * c.cost ≤ c.ζ ∧
    c.ζ ≤ c.pitch ∧ 10 * c.pitch ≤ c.fee ∧ 2 * c.fee ≤ c.cut := by
  rlinear [h.pattern.cost_pos,h.pattern.buffer_ge,h.pattern.fee_ge,h.ζ_lo,h.ζ_hi,h.cut_ge]

theorem from_pad (h : c.Spun) {w} (hw : c.Holds w) {x} (p : 0 < w.chart.pad x) :
    ∃ a, w.chart.pos a = x ∧ 0 < w.chart.light a := by
  obtain ⟨t,z,rfl⟩ := hw
  let i := Rotate.Iso.az t z
  change 0 < c.wing.chart.pad (i.pos x) at p
  have l := h.chart_legal
  have pos : ∃ j, 0 < c.wing.chart.share j (i.pos x) := by
    by_contra! no
    have e := Finset.sum_nonpos (s := Finset.univ) (fun j _ => no j)
    rw [l.sum_share p] at e
    exact not_le_of_gt zero_lt_one e
  obtain ⟨j,e⟩ := pos
  refine ⟨_,?_, p.trans_eq (l.light_back p e).symm⟩
  exact (congrArg i.symm.pos (l.pos_back p e)).trans (i.pos_symm_pos _)

theorem Bruise.seed (h : c.Spun) {x} (b : Bruise c x) :
    ∃ u ∈ c.b.pocketBand, c.b.pocketChart u = x ∧ Price (2 * c.fee) (u 2) := by
  obtain ⟨_,hw,p⟩ := b
  obtain ⟨_,rfl,z⟩ := from_pad h hw p
  have s := wavy h.toTuned hw z
  obtain ⟨u,m,e⟩ := reach h.toTuned hw s
  refine ⟨_,m,e.symm,?_⟩
  rw [(peer h.toTuned hw s m e).depth, Coil.pocket_depth]
  exact (Knot.Site.at_center h.toTuned s).short.1

theorem Bruise.depth (h : c.Spun) {u} (m : u ∈ c.b.pocketBand)
    (b : Bruise c (c.b.pocketChart u)) :
    Price (2 * c.fee) (u 2) :=
  let ⟨_,n,e,p⟩ := b.seed h
  (Peer.of_chart h.pattern.regular n m e).depth ▸ p

/-! ## Edge data -/

variable {B : Type}

/-- Where we use the short representation. -/
structure Stand (c : Skein) (p : Stool) : Prop where
  plausible : c.Plausible p
  band : p.rows ⊆ c.b.pocketBand

abbrev Tight (c : Skein) (E : Move B) (H : ℝ) (p : Stool) (m : Ping) :=
  m.Short c.b.pocketChart p c.ζ H c.fee c.diam c.Leg c.Tangent E

structure Tender (c : Skein) (E : Move B) (H : ℝ) : Prop where
  spun : c.Spun
  bruise {a f x} : E a f x ≠ 0 → Bruise c x
  ping {p} : Stand c p → ∃ m, Tight c E H p m

variable {E : Move B}

open Silo.Tabs in
theorem tender [Echo] (hc : c.Spun)
    {w : B → Wing K} (hw : ∀ i, c.Holds (w i)) (made : ∀ i, Made (ruling (w i)))
    {m : DSL.Move} {band} (leg : m.Legal band) (band0 : 0 ≤ band) (bh : band ≤ c.ζ / 10) :
    Tender c (rideOp (fun i => ruling (w i)) m) (gapCost c.fee m) where
  spun := hc
  bruise {a f x} h := by
    refine ⟨_,hw a,lt_of_not_ge (fun k => h ?_)⟩
    have pad := le_antisymm k ((made a).chart.pad x).1
    unfold rideOp DSL.Move.op DSL.Chart.push
    apply mul_eq_zero_of_left
    change DSL.flare _ ((w a).chart.pad x) = 0
    rw [pad, DSL.flare, mul_zero, K.smoothTransition.zero_of_nonpos (by norm_num)]
    simp
  ping g := hc.short hw made g.plausible g.band leg band0 bh

theorem Edge.tender [Echo] (e : Edge c E) (h : c.Spun) : ∃ H, Tender c E H := by
  obtain ⟨_,_,_,rfl,l,z,b,hw,m⟩ := e
  exact ⟨_,Wx.tender h hw m l z b⟩

/-! ## Choosing a stand -/

variable {p : Stool}

theorem Stand.rates (s : Stand c p) (h : c.Spun) : Rates p c.ζ c.fee :=
  Tether.rates h s.plausible

theorem stand (h : c.Spun) (pl : c.Plausible p) (d : Price (2 * c.fee) p.x) :
    Stand c p := by
  have b := spun_budget h
  refine ⟨pl, fun u m => Cove.band h.pattern.regular ?_⟩
  rw [← sub_add_cancel (u 2) p.x]
  exact (m.1.mono (by rlinear [pl.depth,b])).add (d.high (by rlinear [b]))

def tollgate (c : Skein) (u : K4) : Stool :=
  ⟨u 2, u 3, c.cut + c.ζ, c.cut + c.ζ, c.cut + c.ζ⟩

theorem tollgate_spec (h : c.Spun) {u : K4} (d : Price (2 * c.fee) (u 2)) :
    Stand c (tollgate c u) ∧ disc (c.cut + c.ζ) u ⊆ (tollgate c u).rows := by
  refine ⟨stand h ⟨?_,?_,Or.inl le_rfl⟩ d, fun _ m => ⟨High.apply m 2,High.apply m 3⟩⟩ <;>
    dsimp only [tollgate] <;> rlinear [spun_budget h]

/-! ## Congruences -/

variable [ArcTheory] {H : ℝ}

theorem follows_move {m : Ping} (h : c.Spun) (s : Stand c p) (e : Tight c E H p m)
    {u} (r : u ∈ p.rows) {k} (w : m.weight u k ≠ 0) :
    let x := c.b.pocketChart u
    let z := c.b.pocketChart (m.child u k)
    follows c x z ∧ Price (H - 3 * c.cost) (z - x) :=
  have d := (e.ride (Ping.awake r w)).drift ((s.rates h).wide r)
    e.le_gap (e.exact_price r w).price
  ⟨⟨_,_,e.legal r w,rfl,rfl⟩,(Spring.chart h.pattern.regular).price_diff (s.band r) d
    (by rlinear [spun_budget h,e.le_gap])⟩

theorem Tender.congr (t : Tender c E H)
    (a b : B) {f g} (hf : Lifts f) (hg : Lifts g) {x}
    (h : ∀ z, follows c x z → Price (H - 3 * c.cost) (z - x) → f z = g z) :
    E a f x = E b g x := by
  by_cases p : Bruise c x
  · obtain ⟨u,_,rfl,d⟩ := p.seed t.spun
    obtain ⟨s,n⟩ := tollgate_spec t.spun d
    obtain ⟨m,e⟩ := t.ping s
    have r := n mem_disc_self
    exact e.toSpec.congr a b r hf hg fun _ w =>
      let ⟨l,k⟩ := follows_move t.spun s e r w
      h _ l k
  · exact (not_ne_iff.mp (mt t.bruise p)).trans (not_ne_iff.mp (mt t.bruise p)).symm

omit [ArcTheory] in
theorem gap_lower (L : ℝ) {m : DSL.Move} {b p : ℝ} (leg : m.Legal b)
    (ms : Price p m.scale) :
    L + p ≤ gapCost L m := by
  have h := exists_exact leg.scale.ne'
  rw [gapCost,dite_eq_left h]
  exact le_trans (by gcongr; exact ms.le h.choose_spec.low) (le_max_right ..)

omit [Zoom] in
theorem restricted [Echo] : Restricted where
  congr := by
    intro _ _ c hc _ hw made _ _ leg z bh _ ms a b _ _ hf hg _ h
    exact (tender hc hw made leg z bh).congr a b hf hg fun x l k =>
      h x l (k.mono (by rlinear [spun_budget hc,gap_lower c.fee leg ms]))

omit [ArcTheory] in
theorem Tender.or_dark (t : Tender c E H) {x : K → K4}
    (a : K → B) (v : K → KC) (f : K → K4 → KC)
    (h : (∃ τ ∈ delta, Bruise c (x τ)) →
      Arc (fun τ => v τ * E (a τ) (f τ) (x τ))) :
    Arc (fun τ => v τ * E (a τ) (f τ) (x τ)) := by
  by_cases e : ∀ τ ∈ delta, E (a τ) (f τ) (x τ) = 0
  · exact (Arc.const 0).congr fun _ ht => (mul_eq_zero_of_right _ (e _ ht)).symm
  · push Not at e
    obtain ⟨_,ht,b⟩ := e
    exact h ⟨_,ht,t.bruise b⟩

/-! ## Uniform Cartesian width

When a Ping child is consulted with a fixed gap, it acts on a
Cartesian path just by adding the displacement. We use that this
**displacement** is tiny (pays the length price, up to ordinary
costs) and that it's analytic even on a very broad box -- *much*
broader than we could use to study the weight. This gets us a
uniform-width statement with **no** width overhead.
-/

variable {r : ℝ} {x : K → K4} {u : K4}

theorem cart_lift (h : c.Spun) (d : Price (2 * c.fee) (u 2))
    (lo : 2 * c.cut ≤ r)
    (a : Arc x) (b : Set.MapsTo x delta (disc r (c.b.pocketChart u))) :
    ∃ v : K → K4, Arc v ∧ Set.MapsTo v delta (disc (r - 3 * c.cost) u) ∧
      Set.EqOn (c.b.pocketChart ∘ v) x delta := by
  let y := c.b.pocketChart u
  have k := h.pattern.regular
  have l := spun_budget h
  have z : High c.cost (u 2) := d.high (by rlinear [l])
  have m := fun τ ht => Spring.patch_lifts k z (show High r (x τ - y) from b ht)
    (by rlinear [l,lo])
  refine ⟨fun τ => Spring.patch c.b (u, x τ - y), ?_, fun _ ht => (m _ ht).2.2,
    fun _ ht => (m _ ht).2.1.trans (add_sub_cancel ..)⟩
  apply (Spring.patch_rate k).hol (u, 0) ⟨Cove.band k z, rfl⟩
    ((Arc.const _).pair (a.sub (.const y)))
  intro τ ht
  apply High.pair
  · exact mem_disc_self
  · rw [sub_zero]; exact disc_anti (by rlinear [l,lo]) (b ht)

theorem broad_displacement (h : c.Spun) (m : Ping)
    (fl : Flight m.child p c.ζ c.fee)
    (u0 : u ∈ p.rows) (shallow : High c.cost (u 2))
    {k} (g : Price c.fee k) :
    let D v := c.b.pocketChart (m.child v k) - c.b.pocketChart v
    Hol D (disc c.ζ u) ∧ ∀ v ∈ disc c.ζ u, Price (c.fee - 3 * c.cost) (D v) := by
  have l := spun_budget h
  have sub : disc c.ζ u ⊆ (p.dress c.ζ c.ζ).rows := fun _ hv =>
    Stool.keep (fl.wide u0) (High.apply hv 2) (High.apply hv 3)
  have chart := Spring.chart h.pattern.regular
  have cst : 3 * c.cost ≤ c.ζ := by rlinear [l]
  have drift := fun v hv => fl.drift (a := v) (sub hv) le_rfl g
  have kid : Set.MapsTo (fun v => m.child v k) (disc c.ζ u) (disc (3*c.cost) u) :=
    fun _ hv => ((drift _ hv).high (cst.trans_lt fl.lt)).sub_trans (disc_anti cst hv)
  have band := Cove.band h.pattern.regular shallow
  constructor
  · exact ((chart.hol u band).comp ((fl.hol_rows g).mono sub) kid).sub
      ((chart.hol u band).mono (disc_anti cst))
  · intro v hv
    refine chart.price_diff (Cove.band h.pattern.regular ?_) (drift v hv) (cst.trans_lt fl.lt)
    rw [← sub_add_cancel (v 2) (u 2)]
    exact ((High.apply hv 2).mono (by rlinear [cst,l])).add shallow

theorem Tender.width [FlowTheory] (t : Tender c E H) : EchoWidth c E where
  arc_mul {r x} a b {f} lo ar move hf test := by
    apply t.or_dark
    rintro ⟨τ,hτ,k⟩
    have h := t.spun
    have l := spun_budget h
    obtain ⟨u,_,e,d⟩ := k.seed h
    obtain ⟨v,av,n,eq⟩ := cart_lift h d lo ar (by rw [e,disc_eq (move hτ)]; exact move)
    obtain ⟨s,sub⟩ := tollgate_spec h d
    have vu : Set.MapsTo v delta (tollgate c u).rows :=
      fun _ ht => sub (disc_anti (by rlinear [l,lo]) (n ht))
    have vb : Set.MapsTo v delta (disc c.ζ u) :=
      fun _ ht => disc_anti (by rlinear [l,lo]) (n ht)
    obtain ⟨m,g⟩ := t.ping s
    refine ((FlowTheory.mobile g.toSpec).arc_mul a b av vu hf ?_).congr ?_
    · intro k w
      let z t := c.b.pocketChart (m.child (v t) k)
      obtain ⟨t,ht,w⟩ := w
      have leg : follows c (x t) (z t) := ⟨_,_,g.legal (vu ht) w,(eq ht).symm,rfl⟩
      have r0 := vu ht
      have fl := (g.ride (Ping.awake r0 w)).flight (s.rates h)
      obtain ⟨hd,p⟩ := broad_displacement h m fl (sub mem_disc_self) (d.high (by rlinear [l]))
        ((g.exact_price r0 w).price.mono g.le_gap)
      let D v := c.b.pocketChart (m.child v k) - c.b.pocketChart v
      have dec : ∀ t ∈ delta, z t = D (v t) + x t := by
        intro t ht
        rw [← eq ht]; exact (sub_add_cancel ..).symm
      refine test z (((hd av vb).add ar).congr (fun _ ht => (dec _ ht).symm)) ?_ ⟨_,ht,leg⟩
      intro t ht
      rw [dec _ ht, dec _ zero_mem_delta, mem_disc, add_sub_add_comm]
      have dv := High.sub_trans (n ht) (High.sub_symm (n zero_mem_delta))
      exact ((hd.high_sub_disc p (vb ht) (vb zero_mem_delta) dv).mono
        (by rlinear [l])).add (move ht)
    · intro t ht
      exact congrArg (fun x => b t * E (a t) (f t) x) (eq ht)

theorem Edge.width [Echo] [FlowTheory] (e : Edge c E) (h : c.Spun) : EchoWidth c E :=
  let ⟨_,t⟩ := e.tender h
  t.width

end

section

open ZoomCalc Geo Geo.Knot Geo.Signals DSL T.Glide
open scoped ZoomCalc.Fast

/-! ## Actual motion and effective legs

Finally we record a converse of the geometric property of legs.
A lit swoop is of course permitted to stay put. But if not, it
makes a leg. We pay attention to the strict inequality needed at
shallow endpoints, and include shifted placements.
-/

variable [Zoom] {c : Skein}

/-- Slide a step even if the pocket coordinates are reversed. -/
theorem step_slide (h : c.Spun) {u v} (s : c.Step u v) (t z : K) :
    c.Step (slide t z u) (slide t z v) := by
  obtain ⟨l,a,b,x,y,rfl,rfl,r⟩ := s
  have w := h.lit.wavy x
  obtain ⟨e,p,q⟩ := h.toTuned.waves_together w (h.lit.wavy y) rfl
  let Y := c.spindle.center l
  let T := if c.rev then -t else t
  let Z := if c.rev then -z else z
  let L := l + (c.chord Y).shift T Z
  have two : L 2 = l 2 := add_zero _
  have m : c.pure Y L := by
    unfold Pattern.pure; rw [two]; exact p.1
  have pure : c.Pure L := ⟨_,e,m⟩
  have crest : c.crest L = c.crest l := by
    unfold Coil.crest
    rw [(h.labels e m).crest,(h.labels e p.1).crest]
    simp only [Chord.crest,two]
  have sw : c.switch L = c.switch l := by
    unfold Coil.switch
    rw [(h.labels e m).center,crest]
  have move (a) (p : c.wavy Y (l,a)) :
      c.pocket (L,a) = slide t z (c.pocket (l,a)) ∧
      c.wing.chart.light (L,a) = c.wing.chart.light (l,a) := by
    have q : c.wavy Y (L,a) := ⟨m,p.2⟩
    have play : c.spindle.play (L,a) = slide T Z (c.spindle.play (l,a)) := by
      rw [(h.place e q).play,(h.place e p).play]
      exact (h.safe e).pos_slide (h.pattern.window p) T Z
    constructor
    · rw [Coil.pocket, Coil.pocket,play]
      unfold Coil.place T Z
      split
      · funext i; fin_cases i <;> simp [Ext.T.Glide.flip, slide, add_comm]
      · rfl
    · rw [h.lit.light ⟨_,e,q⟩,h.lit.light ⟨_,e,p⟩]
      simp [Coil.depth, crest, play, slide]
  refine ⟨L,a,b, by rwa [(move _ p).2], by rwa [(move _ q).2],
    (move _ p).1, (move _ q).1, ?_⟩
  rw [h.lit.minus w.isPure,h.lit.plus w.isPure] at r
  rw [h.lit.minus (a := (L,a)) pure, h.lit.plus (a := (L,a)) pure]
  simpa only [Coil.offset,sw] using r

variable [Jump]

theorem stepped (h : c.Spun) {u v} (s : c.Step u v) (ne : u ≠ v) :
    c.Leg v u := by
  have steps : ∀ t z, c.Step (slide t z u) (slide t z v) := step_slide h s
  obtain ⟨l,a,b,x,y,rfl,rfl,e⟩ := s
  have w := h.lit.wavy x
  have k := Jump.coil h.toTuned
  refine ⟨h.toTuned.band (h.lit.wavy y),h.toTuned.band w, ?_,
    0, by rw [zero_div]; exact Spring.turn_zero, steps⟩
  rw [Coil.pocket_depth,Coil.pocket_depth]
  intro d
  have send : sends c.toPattern (c.switch l) a b :=
    e.imp (fun m => ⟨k.minus w.isPure m.2,m.1⟩) (fun m => ⟨k.plus w.isPure m.2,m.1⟩)
  have le : 2e-7 * c.diam ≤ c.toCoil.floor :=
    mul_le_mul_of_nonneg_right (cut_range c.roof).1 h.pattern.diam_pos.le
  have g := k.gap x y rfl send (min_le_iff.mp (d.trans le)).symm
  have ang : c.Y (l,a) ≠ c.Y (l,b) := by
    rcases lt_trichotomy a b with t|rfl|t
    · exact (sub_pos.mp ((mul_pos (by norm_num) (sub_pos.mpr t)).trans_le
        (k.slope x y rfl t.le).1)).ne
    · exact (ne rfl).elim
    · exact (sub_pos.mp ((mul_pos (by norm_num) (sub_pos.mpr t)).trans_le
        (k.slope y x rfl t.le).1)).ne'
  exact g.trans_lt (sub_lt_self _ (mul_pos (mul_pos (by norm_num) h.pattern.ℓ_pos)
    (abs_pos.mpr (sub_ne_zero.mpr ang.symm))))

theorem swoop_follows (h : c.Spun) {w} (hw : c.Holds w) {x y}
    (s : Swoop w x y) : x = y ∨ follows c y x := by
  obtain ⟨t,z,rfl⟩ := as_knot h.toTuned hw
  obtain ⟨l,a,b,u,v,rfl,rfl,k⟩ := s
  have step : c.Step (c.pocket (l,a)) (c.pocket (l,b)) := ⟨_,_,_,u,v,rfl,rfl,k⟩
  rw [Knot.pos h.toTuned t z (h.lit.wavy u), Knot.pos h.toTuned t z (h.lit.wavy v)]
  by_cases e : slide (-t) (-z) (c.pocket (l,a)) = slide (-t) (-z) (c.pocket (l,b))
  · exact Or.inl (congrArg _ e)
  · exact Or.inr ⟨_,_,stepped h (step_slide h step ..) e,rfl,rfl⟩

omit [Zoom] in
theorem raised : Raised where
  rise h p s := swoop_follows h.spun p s

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Wx.restricted SmoothBranching.ADS.Ext.D.G.Wx.raised

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx
