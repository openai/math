module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch.Records

/-!
# Paired transfers

ADS hstable. The small-mixer term with a frequency bump; and
control of all remaining terms.

* `song` and `noteLight` (exact small-mixer term).
* `refrain`: the analytic interpolation. Mode coefficient,
  averaged in the second center angle. One can vary the additive
  bump `b` independently for the transverse envelopes.
* `Spool.marked_dark`: cost to pass from `noteLight` to `score`.
* `Pure`: factoring weights and transverse rows (in ideal dyads
  the dilation does not slip).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

variable [Zoom] {r m : ℝ} {ℓ : K}

open Sideband Edge

section

/-! ## Song -/

def song (p q : Pair) (b : K) (X : Desk) : Song :=
  ⟨⟨p.a,p.u,X.1+b⟩,
    ⟨q.a,q.u,X.2⟩,
    ⟨p.a,p.v,X.1⟩,
    ⟨q.a,q.v,X.2+b⟩⟩

variable {p q : Pair} {b k : K} {X : Desk}

theorem song_couple : Couple (song p q b X) := ⟨rfl,rfl⟩

theorem song_tied (h : p.a.L = q.a.L) : Tied (song p q b X) :=
  ⟨song_couple,h,show X.1+b+X.2 = X.1+(X.2+b) by abel⟩

theorem song_tune : Tune ℓ k (song p q (bump ℓ k) X) :=
  ⟨add_sub_cancel_left ..,add_sub_cancel_left ..⟩

theorem song_unpaired (h : p.a.hel ≠ q.a.hel) : Unpaired (song p q b X).rev := .inr h

namespace Duet

variable (h : Duet p q)
include h

theorem sounds (hx : X ∈ zone p q) (hb : High 0 b) :
    Sounds (song p q b X) :=
  ⟨⟨hx.1.add hb,h.pu⟩,⟨hx.2,h.qu⟩,⟨hx.1,h.pv⟩,⟨hx.2.add hb,h.qv⟩⟩

theorem natural (hx : X ∈ actual ℓ p q) (hb : Step ℓ b) :
    Natural ℓ (song p q b X) :=
  ⟨⟨hb.add hx.1,h.pu⟩,⟨hx.2,h.qu⟩,⟨hx.1,h.pv⟩,⟨hb.add hx.2,h.qv⟩⟩

theorem walks [Rack] [QuadTheory] {c : ℝ} (hc : 0 ≤ c) (hb : High 0 b)
    (hx : X ∈ zone p q) (A : Axis) :
    Walks c (fun t => song p q b (A.move (mon c*t) X)) := by
  obtain ⟨dx,dy⟩ := Dither.axes c A X
  have m t ht := h.sounds (factor_mem A spread_zone hc hx (t := t) ht) hb
  have aux {v : K → K} (d : Dither c v) {a : Key} {u : State}
      (clear : ∀ t ∈ delta, Clear a (v t)) (hu : Sideband.Fit u) :
      Chroma c (fun t => Note.straight ⟨a,u,v t⟩) :=
    chroma d ⟨clear,d.arc⟩ hu 0
  exact ⟨aux (dx.add (.const _ b)) (fun _ ht => (m _ ht).x.clear) h.pu,
    aux dy (fun _ ht => (m _ ht).y.clear) h.qu,
    aux dx (fun _ ht => (m _ ht).z.clear) h.pv,
    aux (dy.add (.const _ b)) (fun _ ht => (m _ ht).w.clear) h.qv⟩

end Duet

def noteLight (r m : ℝ) (ℓ k : K) (p q : Pair) : Paper :=
  fun X => light r m ℓ (song p q (bump ℓ k) X)

abbrev scoreCard (ℓ k : K) (p q : Pair) : Paper :=
  Function.uncurry (score ℓ k p q)

open Classical in
theorem score_eq (ℓ k : K) (p q : Pair) (X : Desk) :
    scoreCard ℓ k p q X = play ℓ (song p q (bump ℓ k) X) +
      if p.a.L = q.a.L ∧ p.a.hel ≠ q.a.hel then play ℓ (song p q (bump ℓ k) X).rev else 0 :=
  rfl

/-! ## Passing through marks -/

structure Stencil where
  t : K
  a : Axis
  b : Axis
  i : Mark
  j : Mark
  x : Desk

namespace Stencil

variable (s : Stencil)

def wear := wears s.i s.j

def cost (c : ℝ) := s.wear * c

def atMark (F : Paper) := printMark s.t s.a s.b s.i s.j F s.x

theorem add (F G : Paper) : s.atMark (F+G) = s.atMark F + s.atMark G := by
  simp only [atMark,print_add,Pi.add_apply]

theorem sub (F G : Paper) : s.atMark (F-G) = s.atMark F - s.atMark G := by
  simp only [atMark,print_sub,Pi.sub_apply]

theorem zero : s.atMark 0 = 0 :=
  (add_right_inj (s.atMark 0)).mp (by rw [← s.add,zero_add,add_zero])

theorem cost_two {c : ℝ} (hc : 0 ≤ c) : s.cost c ≤ 2*c :=
  mul_le_mul_of_nonneg_right (wears_le ..) hc

theorem cost_one {c : ℝ} (hc : 0 ≤ c) (h : s.i ≠ .rise ∨ s.j ≠ .rise) :
    s.cost c ≤ c :=
  (mul_le_mul_of_nonneg_right (wears_one _ _ h) hc).trans_eq (one_mul _)

theorem cost_zero (c : ℝ) (hi : s.i ≠ .rise) (hj : s.j ≠ .rise) :
    s.cost c = 0 := by rw [cost,wear,wears_zero _ _ hi hj,zero_mul]

theorem cost_add (c d : ℝ) : s.cost (c+d) = s.cost c + s.cost d := mul_add ..

end Stencil

/-- On the actual lattice. -/
structure SetMark (ℓ : K) (p q : Pair) (s : Stencil) : Prop where
  step : Step ℓ s.t
  point : s.x ∈ actual ℓ p q

variable {s : Stencil}

namespace SetMark

variable (w : SetMark ℓ p q s) {F G : Paper} {c d : ℝ}
include w

theorem congr (e : Set.EqOn F G (actual ℓ p q)) : s.atMark F = s.atMark G :=
  print_congr _ _ _ _ w.step.stable e w.point

theorem zero (e : Set.EqOn F 0 (actual ℓ p q)) : s.atMark F = 0 :=
  (w.congr e).trans s.zero

theorem crude (he : ExactPrice r ℓ) (h : Fixed (actual ℓ p q) d F) :
    Price (d-s.cost (2*r)) (s.atMark F) :=
  h.crude _ _ _ _ w.step.stable (w.step.inv he) _ w.point

theorem pay [ArcTheory] (hc : 0 ≤ c) (h : SmoothPrice (zone p q) c d F) :
    Price (d-s.cost c) (s.atMark F) :=
  h.pay _ _ _ _ spread_zone hc w.step.high _ (actual_zone w.point)

end SetMark

/-! ## The dark part -/

def darkCard (r m : ℝ) (ℓ k : K) (p q : Pair) : Paper :=
  scoreCard ℓ k p q - noteLight r m ℓ k p q

/-- Marked rate on the large-mixer part. -/
def largeFee (r m : ℝ) (s : Stencil) := 3*r - tax m - s.cost (r+tax m)

namespace Spool

variable (l : Spool r m ℓ)
include l

theorem tax_nonneg : 0 ≤ tax m := by price [l.active]

theorem large_nonneg : 0 ≤ r+tax m := by price [l.active,l.room]

theorem large_min (s : Stencil) : r - tick m 61 ≤ largeFee r m s := by
  unfold largeFee
  price [l.active,s.cost_two l.large_nonneg]

theorem large_crude (s : Stencil) : largeFee r m s ≤ 7*r - s.cost (2*r) := by
  have hc : 0 ≤ r-tax m := by price [l.active,l.room]
  rw [largeFee, show 2*r = (r+tax m)+(r-tax m) by ring, s.cost_add (r+tax m)]
  price [l.active,l.room,s.cost_two hc]

section

variable [Rack] [QuadTheory] [RibbonTheory] (w : SetMark ℓ p q s)
include w

private theorem marked_large {a : Desk → Song} (g : ∀ X, Tied (a X))
    (h : ∀ X ∈ zone p q, Sounds (a X)) (n : ∀ X ∈ actual ℓ p q, Natural ℓ (a X))
    (d : ∀ X ∈ zone p q, ∀ A : Axis, Walks (r+tax m)
      (fun t => a (A.move (mon (r+tax m)*t) X))) :
    Price (largeFee r m s) (s.atMark (fun X => heavy r m ℓ (a X))) := by
  have e : Set.EqOn (fun X => heavy r m ℓ (a X)) (fun X => pressing r m ℓ (a X))
      (actual ℓ p q) :=
    fun _ hx => l.heavy_eq (n _ hx) (g _)
  rw [w.congr e]
  refine w.pay l.large_nonneg ⟨?_,fun _ hx => l.pressing_price (h _ hx) (g _)⟩
  intro A X hx
  exact l.pressing_arc (fun _ ht => h _ (factor_mem A spread_zone l.large_nonneg hx ht))
    (fun _ _ => g _) (d X hx A)

variable [EdgeTheory]

private theorem marked_rev (h : Duet p q) (hb : Step ℓ b)
    (e : p.a.L = q.a.L ∧ p.a.hel ≠ q.a.hel) :
    Price (largeFee r m s) (s.atMark (fun X => play ℓ (song p q b X).rev)) := by
  let a (X : Desk) := (song p q b X).rev
  have g X : Tied (a X) := (song_tied e.1).rev
  have n X (hx : X ∈ actual ℓ p q) : Natural ℓ (a X) := (h.natural hx hb).rev
  have f : (fun X => play ℓ (a X)) =
      (fun X => light r m ℓ (a X)) + (fun X => heavy r m ℓ (a X)) :=
    funext fun _ => play_eq ..
  change Price _ (s.atMark (fun X => play ℓ (a X)))
  rw [f,s.add]
  exact ((w.crude l.price (fun X hx =>
    l.light_unpaired (n _ hx) (g X).toCouple (song_unpaired e.2))).mono
    (l.large_crude s)).add
      (l.marked_large w g (fun _ hx => (h.sounds hx hb.high).rev) n
        (fun _ hx A => (h.walks l.large_nonneg hb.high hx A).rev))

end

variable [Rack] [QuadTheory] (h : Duet p q)
include h

theorem score_ne (hb : Step ℓ (bump ℓ k)) (hne : p.a.L ≠ q.a.L) :
    Set.EqOn (scoreCard ℓ k p q) (noteLight r m ℓ k p q) (actual ℓ p q) := by
  intro X hx
  rw [score_eq,ite_eq_right (fun e => hne e.1),add_zero,play_eq r m,
    l.heavy_void (h.natural hx hb) song_couple (h.geometry (actual_zone hx)) hne,add_zero]
  rfl

theorem marked_dark [RibbonTheory] [EdgeTheory] (hb : Step ℓ (bump ℓ k))
    (w : SetMark ℓ p q s) :
    Price (largeFee r m s) (s.atMark (darkCard r m ℓ k p q)) := by
  classical
  by_cases e : p.a.L = q.a.L
  · let a := song p q (bump ℓ k)
    have f : darkCard r m ℓ k p q = (fun X => heavy r m ℓ (a X)) +
        (if p.a.L = q.a.L ∧ p.a.hel ≠ q.a.hel then (fun X => play ℓ (a X).rev) else 0) := by
      funext X
      rw [darkCard,Pi.sub_apply,score_eq,play_eq r m,add_assoc,noteLight,
        add_sub_cancel_left,Pi.add_apply]
      split <;> rfl
    rw [f,s.add]
    refine (l.marked_large w (a := a) (fun _ => song_tied e)
      (fun _ hx => h.sounds hx hb.high) (fun _ hx => h.natural hx hb)
      (fun _ hx => h.walks l.large_nonneg hb.high hx)).add ?_
    split
    · exact l.marked_rev w h hb ‹_›
    · rw [s.zero]; zprice []
  · rw [darkCard,s.sub,w.congr (l.score_ne h hb e),sub_self]
    zprice []

theorem light_far (hb : Step ℓ (bump ℓ k)) (ne : ¬ Price (closeW r m) (bump ℓ k)) :
    Set.EqOn (noteLight r m ℓ k p q) 0 (actual ℓ p q) := by
  intro X hx
  by_contra hn
  apply ne
  have d : Price (closeW r m) (X.1 + bump ℓ k - X.1) :=
    (l.light_gap (h.natural hx hb) song_couple hn).1
  rwa [add_sub_cancel_left] at d

end Spool

theorem score_split (s : Stencil) (r m : ℝ) (ℓ k : K) (p q : Pair) :
    s.atMark (scoreCard ℓ k p q) =
      s.atMark (darkCard r m ℓ k p q) + s.atMark (noteLight r m ℓ k p q) := by
  rw [darkCard,s.sub,sub_add_cancel]

/-! ## Analytic interpolation -/

/-- The singing term, tilting two slots. `b` is the additive frequency
bump inside the envelope dilation only. -/
def arrange (p q : Pair) (ξ b : K) (X : Desk) : SetUp :=
  let a := song p q b X
  ⟨⟨a.x,X.1,ξ⟩,a.y.straight,a.z.straight,⟨a.w,X.2,ξ⟩⟩

def refrain (r m : ℝ) (ℓ k : K) (p q : Pair) (b : K) : Paper :=
  fun X => singing r m ℓ k (arrange p q (ℓ*k) b X)

variable {ξ : K}

theorem arrange_song : notes (arrange p q ξ b X) = song p q b X := rfl

theorem joined : Joined (arrange p q ξ b X) := ⟨fun _ => rfl,fun _ => rfl⟩

theorem matched (α β : K) : (joinChord m (arrange p q ξ b X) α β).Matched := ⟨rfl,rfl⟩

structure Close (r : ℝ) (k : K) : Prop where
  int : IntK k
  price : Price (-r) k

namespace Spool

variable (l : Spool r m ℓ)
include l

theorem tilt (c : Close r k) : Price (-(bigW m)) (ℓ*k) := by
  zprice [l.active,l.price,c.price]

theorem bump_price (c : Close r k) : Price r (bump ℓ k) := by
  unfold bump
  zprice [l.price,c.price]

theorem positive : 0 < r := by price [l.active,l.room]

theorem bump_high (c : Close r k) : High 0 (bump ℓ k) :=
  (l.bump_price c).high l.positive

theorem bump_step (c : Close r k) : Step ℓ (bump ℓ k) :=
  range_step l.price l.positive ⟨c.int,c.price.mono (by price [l.positive])⟩

variable (h : Duet p q)
include h

theorem arranged (c : Close r k) (hb : High 0 b) (hx : X ∈ zone p q) :
    Proper m (arrange p q (ℓ*k) b X) :=
  have n := h.sounds hx hb
  ⟨⟨hx.1,n.x,l.tilt c⟩,n.y.straight,n.z.straight,⟨hx.2,n.w,l.tilt c⟩⟩

theorem realized (c : Close r k) (hx : X ∈ actual ℓ p q) :
    Realizes m ℓ (arrange p q (ℓ*k) (bump ℓ k) X) :=
  have d := l.arranged h c (l.bump_high c) (actual_zone hx)
  have n := h.natural hx (l.bump_step c)
  have e (x : K) : x+ℓ*(ℓ*k) = x+bump ℓ k := by rw [bump,sq,mul_assoc]
  ⟨⟨d.x,n.x,e _⟩, n.y.straight,n.z.straight,⟨d.w,n.w,e _⟩⟩

variable [Rack] [QuadTheory]

theorem light_eq [RibbonTheory] (c : Close r k) :
    Set.EqOn (noteLight r m ℓ k p q) (refrain r m ℓ k p q (bump ℓ k)) (actual ℓ p q) := by
  intro X hx
  have e := l.singing_eq (l.realized h c hx) joined song_tune
  rw [arrange_song] at e
  exact e

variable [EdgeTheory] (c : Close r k)
include c

theorem refrain_price (hb : High 0 b) (hx : X ∈ zone p q) :
    Price (-(toll m)) (refrain r m ℓ k p q b X) :=
  l.singing_price (l.arranged h c hb hx) joined k

theorem refrain_arc {v : K → Desk} (hv : ∀ t ∈ delta, v t ∈ zone p q)
    (dx : Dither (toll m) (fun t => (v t).1)) (dy : Dither (toll m) (fun t => (v t).2))
    {f : K → K} (hf : Arc f) (hb : ∀ t ∈ delta, High 0 (f t)) :
    Arc (fun t => refrain r m ℓ k p q (f t) (v t)) :=
  l.singing_arc _ (fun t ht => l.arranged h c (hb t ht) (hv t ht)) (fun _ _ => joined)
    ⟨chroma dx ⟨fun t ht => (hv t ht).1.add (hb t ht),dx.arc.add hf⟩ h.pu _,
     chroma dy ⟨fun t ht => (hv t ht).2,dy.arc⟩ h.qu _,
     chroma dx ⟨fun t ht => (hv t ht).1,dx.arc⟩ h.pv _,
     chroma dy ⟨fun t ht => (hv t ht).2.add (hb t ht),dy.arc.add hf⟩ h.qv _,
     fun _ _ _ => rfl⟩

omit h [Rack] [QuadTheory] [EdgeTheory] c in
theorem toll_nonneg : 0 ≤ toll m := by price [l.active]

theorem refrain_smooth (hb : High 0 b) :
    Smooth (zone p q) (toll m) (refrain r m ℓ k p q b) := by
  intro A X hx
  obtain ⟨dx,dy⟩ := Dither.axes (toll m) A X
  exact l.refrain_arc h c (fun _ ht => factor_mem A spread_zone l.toll_nonneg hx ht)
    dx dy (.const _) (fun _ _ => hb)

theorem refrain_ideal_smooth : Smooth (zone p q) (toll m) (refrain r m ℓ k p q 0) :=
  l.refrain_smooth h c (by zprice [])

theorem refrain_actual_smooth : Smooth (zone p q) (toll m) (refrain r m ℓ k p q (bump ℓ k)) :=
  l.refrain_smooth h c (l.bump_high c)

/-- Comparison along the purely dilational bump parameter.
Use this with the strongest available prices on the mode. -/
theorem refrain_dilate {d e : ℝ} (hx : X ∈ zone p q)
    (hp : ∀ b, High 0 b → Price d (refrain r m ℓ k p q b X))
    (he : Price e (bump ℓ k)) :
    Price (d+e) (refrain r m ℓ k p q (bump ℓ k) X - refrain r m ℓ k p q 0 X) :=
  have ha := l.refrain_arc h c (fun _ _ => hx) (.const ..) (.const ..) .id (fun _ ht => ht)
  ha.price_sub hp (l.bump_high c) zero_mem_delta (by rwa [sub_zero])

end Spool

end

/-! ## Factoring patch masses -/

variable {x y f η : K} {s t : Spot}

/-! Collapse of the broad against the narrow window, tested at
matching (or near-matching) frequency. -/
namespace Blend

theorem product [Rack] (hm : 0 < m) (z : K) (s t : Spot) :
    s.weight thread z * conj (t.weight (wide m) z) =
      thread z * KC.phase (z*(s.ξ-t.ξ)) := by
  simp only [Spot.weight,map_mul,mode,KC.conj_phase]
  by_cases h : thread z = 0
  · simp only [h,mul_zero,zero_mul]
  rw [wide,tent_one (by price [hm]) ((thread_support h).high (by price [hm])),
    map_one,mul_one,mul_comm _ (thread z),mul_assoc,← KC.phase_add,mul_sub,sub_eq_add_neg]

theorem test [Rack] (hm : 0 < m) (h : High 0 (f+(s.ξ-t.ξ))) (c : KC) :
    (∫ᶻ z, KC.phase (f*z) * (s.weight thread z * conj (t.weight (wide m) z) * c)) = c := by
  have e z : KC.phase (f*z) * (s.weight thread z * conj (t.weight (wide m) z) * c) =
      thread z * KC.phase ((f+(s.ξ-t.ξ))*z) * c := by
    rw [product hm, ← mul_assoc, mul_left_comm (KC.phase _) (thread z), ← KC.phase_add,
      add_mul, mul_comm (s.ξ-t.ξ)]
  simp only [e,integralZ_mul_const_c,thread_test h,one_mul]

theorem flat [Rack] (hm : 0 < m) (h : High 0 (s.ξ-t.ξ)) (c : KC) :
    (∫ᶻ z, s.weight thread z * conj (t.weight (wide m) z) * c) = c := by
  simpa only [zero_mul,KC.phase_zero,one_mul] using test (s := s) (t := t) (f := 0) hm (by rwa [zero_add]) c

theorem trace [Rack] (hm : 0 < m) (h : High 0 (f+(s.ξ-t.ξ))) (α a b : K) :
    (twoSpots m s t α).traceDensity a b f = qDens a b s.n.env t.n.env := by
  funext z
  simp only [Dyad.traceDensity,twoSpots,Spot.row,qDens_smul_left]
  simp only [qDens_smul_right,Pi.smul_apply,
    smul_eq_mul,← mul_assoc (s.weight thread _)]
  exact test hm h _

theorem mass [Rack] (hm : 0 < m) (h : High 0 (s.ξ-t.ξ)) {α : K}
    (g : Fit m (twoSpots m s t α)) :
    (twoSpots m s t α).mass = kip2 t.n.env s.n.env := by
  rw [Dyad.mass,kip2,volumeZ_prod]
  · change (∫ᶻ z, kip2 (fun y => t.tile _ (z,y)) (fun y => s.tile _ (z,y))) = _
    simp only [Spot.row,kip2_smul_right]
    simp only [kip2_smul_left,
      ← mul_assoc (s.weight thread _)]
    exact flat hm h _
  · exact (g.band_v.bilinear g.band_u kipLinear).softZ.integrableZ

end Blend

/-! ## Ideal dyads -/

namespace Pure

def spot (a : Key) (x : K) (u : State) (ξ : K) : Spot := ⟨⟨a,u,x⟩,x,ξ⟩
def top (p : Pair) (x ξ : K) := spot p.a x p.u ξ
def bot (p : Pair) (x η : K) := spot p.a x p.v η

def leg (m : ℝ) (p : Pair) (x ξ η α : K) : Dyad :=
  twoSpots m (top p x ξ) (bot p x η) α

def chord (m : ℝ) (p q : Pair) (X : Desk) (ξ α β : K) : Chord :=
  ⟨leg m p X.1 ξ 0 α, leg m q X.2 0 ξ β⟩

theorem chord_eq (m : ℝ) (p q : Pair) (ξ : K) (X : Desk) (α β : K) :
    joinChord m (arrange p q ξ 0 X) α β = chord m p q X ξ α β := by
  simp only [arrange,song,add_zero]; rfl

variable {p : Pair} {ξ : K}

def boost (f : K) (w : KC) : KC := KC.ofK (K.sqrt f) * w

def cw (p : Pair) (x ξ : K) (t : K) := boost (p.a.f x) ((top p x ξ).weight thread t)
def bw (m : ℝ) (p : Pair) (x η : K) (t : K) := boost (p.a.f x) ((bot p x η).weight (wide m) t)
def beat (m : ℝ) (p : Pair) (x ξ η : K) (t : K) := cw p x ξ t * conj (bw m p x η t)

theorem beat_mass [Rack] (hm : 0 < m) (hx : Clear p.a x) (h : High 0 (ξ-η)) (c : KC) :
    (∫ᶻ z, beat m p x ξ η z * c) = p.a.f x • c := by
  have e z : beat m p x ξ η z * c =
      (top p x ξ).weight thread z * conj ((bot p x η).weight (wide m) z) * (p.a.f x • c) := by
    rw [beat,cw,bw,boost,boost,map_mul,KC.conj_ofK,mul_mul_mul_comm,← KC.ofK_mul,← sq,
      K.sq_sqrt hx.pos.le,KC.smul_def,mul_comm (KC.ofK _),mul_assoc]
  simp only [e]
  exact Blend.flat hm h _

theorem dilation {a : Key} (hx : Clear a x) (u : State) (k : Taper) (ξ t : K) :
    K.sqrt (a.f x) • qDil (scala a x) (fun y => (spot a x u ξ).tile k (t,y)) =
    boost (a.f x) ((spot a x u ξ).weight k t) • u := by
  rw [Spot.row,qDil_smul]
  have e : qDil (scala a x) (spot a x u ξ).n.env = u := by
    show qDil _ (qDil (scala a x)⁻¹ u) = u
    rw [← qDil_mul, mul_inv_cancel₀ hx.d_pos.ne',qDil_one]
  rw [e]
  funext y
  simp only [Pi.smul_apply,smul_eq_mul,KC.smul_def,boost,mul_assoc]

theorem std_top (hx : Clear p.a x) (m : ℝ) (ξ η α t : K) :
    (leg m p x ξ η α).std (leg m p x ξ η α).u t = cw p x ξ t • p.u :=
  dilation hx p.u thread ξ t

theorem std_bot (hx : Clear p.a x) (m : ℝ) (ξ η α t : K) :
    (leg m p x ξ η α).std (leg m p x ξ η α).v t = bw m p x η t • p.v :=
  dilation hx p.v (wide m) η t

variable [Rack] (hm : 0 < m) (hx : Clear p.a x) (h : High 0 (ξ-η))
include hm hx h

theorem std_mass (α : K) :
    (leg m p x ξ η α).stdMass = p.a.f x • kip2 p.v p.u := by
  rw [← beat_mass hm hx h]
  refine integralZ_congr' (fun t _ => ?_)
  rw [std_top hx,std_bot hx,kip2_smul_right,kip2_smul_left,beat,mul_assoc]

theorem mass [QuadTheory] (hu : Sideband.Fit p.u) (hv : Sideband.Fit p.v)
    {α : K} (g : Fit m (leg m p x ξ η α)) :
    (leg m p x ξ η α).mass = kip2 p.v p.u :=
  (Blend.mass hm h g).trans (kip2_qDil hv.band.softZ hu.band.softZ hx.d_inv.ne_zero)

end Pure

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stitch
