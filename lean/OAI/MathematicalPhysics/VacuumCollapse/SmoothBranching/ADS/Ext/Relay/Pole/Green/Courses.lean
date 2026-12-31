module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Green.Contacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Label
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetAlchemy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Tariff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Pier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetFerrule
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeRates

/-!
# Pole walks

Making walks from painting (the acquisition checks for actual pencils).
Then making walks by hand for recovery: this lets us check
matching tests with different nominations (cf. `Silvering`).

In particular, a recovery walk ending in the zone stays in the zone.
And if it has to interrogate wall data at launch, a whole lane outwards
stays in the zone too. So we get matching by nominal agreement on the zone
and local recovery.

Cf. ADS mixed/aperture protection for P layers.

# From coverage to through-rulings

For paths in overlaps (ADS R paths):
positive acquisition, not retired, guarantees
a through-ruling from an actual aperture on our cap.
We verify the tests for overlaps.
This takes a little speed control; we also use the
directional estimates to check radius behavior near
the end of a chord.

We also check the layout for footprint purposes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Green

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.Brace

section
open Ultra ZoomCalc Stage Silo
open Room (Pin)
open Zinc (ep p gamma)
open scoped ZoomCalc.Fast

open Zinc
open DSL (Coord Launch)

variable [Zoom]

/-! ## Strides -/

theorem last_hol (l : Launch K) (t) : HolAt (withLast l) t :=
  ((Tip.const l).last (Tip.id t 0)).hol

theorem last_lifts (l : Launch K) (U) : LiftsOn (withLast l) U := by
  refine .pi fun i => ?_
  fin_cases i
  · exact LiftsOn.const (l 0)
  · exact LiftsOn.const (l 1)
  · exact LiftsOn.const (l 2)
  · exact LiftsOn.id

open Filter in
theorem last_safe [Grain] [ArcTheory] {r : K → K} {u} (hr : HolAt r u) (h : |r u| ≤ 0.665) :
    ∀ᶠ u in nhdsZ u, |r u| ≤ 0.8 := by
  obtain ⟨q,hq⟩ := hr.contAtZ 0
  filter_upwards [eventually_high_nhdsZ q] with u' hu'
  have t := mem_disc.mp (hq (mem_disc.mpr hu'))
  brace [h,t.abs_lt p_exact.low] p_seed

section

def stride (s t u : K) := if s < t then s + u else s - u

def walkSpan (s t : K) : Set K := Set.Icc 0 |t-s|

variable {s t : K}

theorem stride_hol (s t d u : K) :
    HolAt (fun v => stride s t v / d) u := by
  by_cases h : s < t
  · simp only [stride,ite_eq_left h]
    exact (((Tip.const s).add (Tip.id u 0)).divConst _).hol
  simp only [stride,ite_eq_right h]
  exact (((Tip.const s).sub (Tip.id u 0)).divConst _).hol

theorem stride_lifts (s t : K) (U) {d : K} (hd : 0 < d) :
    LiftsOn (fun v => stride s t v / d) U := by
  refine LiftsOn.div ?_ (.const _) (fun _ _ => hd.ne')
  unfold stride
  split_ifs
  · exact (LiftsOn.const s).add .id
  exact (LiftsOn.const s).sub .id

theorem stride_abs {u} (hu : u ∈ walkSpan s t) :
    |stride s t u| ≤ |s| ∨ |stride s t u| ≤ |t| := by
  rw [← le_max_iff,abs_le,stride]
  have p : -max |s| |t| ≤ s ∧ s ≤ max |s| |t| := abs_le.mp (le_max_left ..)
  have q := abs_le.mp (le_max_right |s| |t|)
  obtain ⟨a,b⟩ := hu
  split_ifs with h
  · rw [abs_of_pos (sub_pos.mpr h)] at b
    exact ⟨p.1.trans (le_add_of_nonneg_right a), (le_sub_iff_add_le'.mp b).trans q.2⟩
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt h)),neg_sub] at b
  exact ⟨q.1.trans (le_sub_comm.mp b), (sub_le_self _ a).trans p.2⟩

end

variable [Request] [Design] [Forecast]

theorem stride_allowed {k : Kit K} (shape : PulseShape k.pulse) {l : Launch K} {s t d : K}
    (hd : 0 < d) (go : (s < t ∧ 0 < k.pulse (withLast l (s/d))) ∨
      (t < s ∧ k.pulse (withLast l (s/d)) < 1))
    {u v} (hu : 0 ≤ u) (h : u ≤ v) :
    heads k l (stride s t u / d) (stride s t v / d) := by
  rcases go with ⟨a,b⟩|⟨a,b⟩
  · rw [stride,stride,ite_eq_left a,ite_eq_left a]
    have e : s/d ≤ (s+u)/d := (div_le_div_iff_of_pos_right hd).mpr (le_add_of_nonneg_right hu)
    exact .inl ⟨(div_le_div_iff_of_pos_right hd).mpr (by gcongr), .inl (b.trans_le (shape.mono l e))⟩
  rw [stride,stride,ite_eq_right a.not_gt,ite_eq_right a.not_gt]
  have e : (s-u)/d ≤ s/d := (div_le_div_iff_of_pos_right hd).mpr (sub_le_self _ hu)
  exact .inr ⟨(div_le_div_iff_of_pos_right hd).mpr (by gcongr), .inl ((shape.mono l e).trans_lt b)⟩

variable [Block] [Grain]

theorem stride_band {y : Brochure} {n : K} {l : Launch K} {s t d : K}
    (h : Band y n (withLast l (s/d))) (h' : Band y n (withLast l (t/d))) {u} (hu : u ∈ walkSpan s t) :
    Band y n (withLast l (stride s t u / d)) := by
  rcases stride_abs hu with a|a
  · apply h.shorter; simp only [abs_div]; gcongr
  · apply h'.shorter; simp only [abs_div]; gcongr

variable [Yard] [PiecerAll]

variable {y : Brochure} {dw : ℝ} {b : Bool} {v : K}
variable {f : Half K} {c : V4 K}

namespace Book
variable (g : Book y dw)
include g

open Filter in
/-- Easy way of making tours, running at a regular parameter rate. -/
theorem tour [ArcTheory] {w : Walk} {l : Launch K} {r : K → K}
    (h : LiftsOn r w.span) (j : ∀ t ∈ w.span, HolAt r t)
    (path : ∀ t ∈ w.span, ∀ᶠ u in nhdsZ t,
      pos y b w.v (withLast l (r u)) = w.run u)
    (k : ∀ t ∈ w.span, Band y 30 (withLast l (r t)))
    (a : w.swing → ∀ t ∈ w.span, Band y 42 (withLast l (r t)))
    (d : ∀ s ∈ w.span, ∀ t ∈ w.span, s ≤ t →
      heads (kit y b w.v) l (r s) (r t)) :
    Tour y b w l r := by
  have e : Set.EqOn (fun t => pos y b w.v (withLast l (r t))) w.run w.span :=
    fun _ ht => mem_of_mem_nhdsZ
      (S := {u | pos y b w.v (withLast l (r u)) = w.run u}) (path _ ht)
  have p t ht := g.berth (k t ht) (by brace)
  exact {
    lifts :=
      ((g.jump_lifts b w.v).comp ((last_lifts l _).comp h (Set.mapsTo_univ ..))
        (fun t ht => p t ht)).congr e
    hol := fun ht => ((g.jump_hol b w.v (p _ ht)).comp (f := fun t => withLast l (r t))
      ((last_hol l _).comp (j _ ht))).congr (path _ ht)
    path := fun ht => e ht
    band := k _
    higher := fun s => a s _
    direction := fun hs ht => d _ hs _ ht }

end Book

/-! ## Reading paint in normalized coordinates -/

/-- Actual to normalized. -/
def norm (y : Brochure) (b : Bool) : Coord K → V4 K :=
  (cape y.hall b).normCoord gloss

def param (y : Brochure) (b : Bool) : V4 K → Coord K :=
  (cape y.hall b).param gloss

section
omit [Block] [Yard] [PiecerAll]

theorem norm₁ (y : Brochure) (b l s) :
    norm y b (l,s) 1 = (cape y.hall b).normLabel l 1 := rfl

theorem norm₂ (y : Brochure) (b l s) :
    norm y b (l,s) 2 = (cape y.hall b).normLabel l 2 := rfl

end

namespace Book
variable (g : Book y dw)
include g

theorem param_norm (b u) : param y b (norm y b u) = u :=
  (g.positive b).param_normCoord _

theorem norm_param (b c) : norm y b (param y b c) = c :=
  (g.positive b).normCoord_param _

theorem pos_eq (b v c) :
    pos y b v c = (kit y b v).fan.guide.Z (param y b c) := by
  unfold pos Kit.jump param
  simp only [g.coord]

variable (paint : (kit y b v).Painted f)
include paint

theorem paints (c) : (kit y b v).PaintAt f c (param y b c) := by
  rw [param, ← g.coord b v]
  exact paint.atCoord _

theorem paints_norm (a) : (kit y b v).PaintAt f (norm y b a) a := by
  have h := g.paints paint (norm y b a)
  rwa [g.param_norm] at h

theorem paint_pos (h₁ : |c 1| ≤ 0.6) (h₂ : |c 2| ≤ 0.8) (h₃ : |c 3| ≤ 0.8) :
    pos y b v c = f.win.pos (param y b c) := by
  rw [g.pos_eq,(g.paints paint c).pos h₁ h₂ h₃]

theorem band_pos {n} (h : Band y n c) (hn : 0 ≤ n) :
    pos y b v c = f.win.pos (param y b c) :=
  g.paint_pos paint ((g.one h hn).trans (by brace))
    (h.two.trans (by brace)) (h.three.trans (by brace))

variable {a : Coord K}

theorem norm_pos (h : Band y 42 (norm y b a)) :
    pos y b v (norm y b a) = f.win.pos a := by
  rw [g.band_pos paint h (by brace),g.param_norm]

theorem edge (h : 0 < f.light a ∨ 0 < f.flag a ∨
      (∃ i, 0 < f.haze i a) ∨ ∃ i, 0 < f.mark i a) :
    Band y 42 (norm y b a) :=
  let ⟨d,t,r⟩ := (g.paints_norm paint a).edge h
  ⟨(g.deep_iff b v).mp d,t,r⟩

theorem fly (h : 0 < f.light a ∨ 0 < f.flag a ∨
      (∃ i, 0 < f.haze i a) ∨ ∃ i, 0 < f.mark i a) :
    flying y b (v,f.win.pos a) :=
  ⟨_, g.edge paint h, g.norm_pos paint (g.edge paint h)⟩

/-- Marching from end to end. Light at the endpoints
and the plus/minus condition suffice: we stay in the chord
and continue moving in an allowed direction. -/
theorem march [ArcTheory] (i) {l : Launch K} {s t}
    (L : 0 < f.light (l,s)) (R : 0 < f.light (l,t))
    (go : (s < t ∧ 0 < f.minus (l,s)) ∨ (t < s ∧ 0 < f.plus (l,s))) :
    ∃ m r, Tour y b (marching i v f.win.pos l s t) m r := by
  let m := (cape y.hall b).normLabel l
  let d := (cape y.hall b).unit gloss
  have hd : 0 < d := (g.positive b).unit
  have L' : Band y 42 (withLast m (s/d)) := g.edge paint (.inl L)
  have R' : Band y 42 (withLast m (t/d)) := g.edge paint (.inl R)
  let r u := stride s t u / d
  refine ⟨m,r, g.tour (stride_lifts _ _ _ hd) (fun u _ => stride_hol s t d u) ?_
    (fun _ h => g.less (stride_band L' R' h) (by brace)) (fun _ _ => stride_band L' R') ?_⟩
  · intro u hu
    have k : |r u| ≤ 0.665 := (stride_band L' R' hu).three
    filter_upwards [last_safe (stride_hol s t d u) k] with u h
    change pos y b v (norm y b (l,stride s t u)) = _
    rw [g.paint_pos paint _ _ h,g.param_norm]
    · rfl
    · rw [norm₁,← norm₁ y b l s]
      exact (g.one L' (by brace)).trans (by brace)
    · rw [norm₂,← norm₂ y b l s]
      exact L'.two.trans (by brace)
  · intro u hu _ _ h
    refine stride_allowed (g.shape b v) hd ?_ hu.1 h
    exact go.imp (And.imp_right (g.paints_norm paint (l,s)).minus)
      (And.imp_right (g.paints_norm paint (l,s)).plus)

theorem end_cone [AxK.Theory] (h : 0 < f.light a) (s : 0 < f.shine a.1)
    (t : f.canvas a < 1) :
    Pool y.hall b (f.win.pos a) ∧ 0.66 ≤ sine (f.win.pos a) := by
  have z := g.edge paint (.inl h)
  obtain ⟨p,_,e⟩ := g.band (v,f.win.pos a) z (g.norm_pos paint z) (by brace)
  have r := g.reach (v,f.win.pos a) p.view
  rw [e] at r
  have k : 0.661^2 < Kit.reach (norm y b a) :=
    lt_of_not_ge fun e => t.ne ((g.paints_norm paint a).taper s e)
  exact ⟨p, (sq_le_sq₀ (by brace) (sine_nonneg (f.win.pos a))).mp (by brace [k,r])⟩

end Book

variable {m : Coupon}

/-! ## Acquisition checks against the pencil -/

namespace Report
variable [Iron] [Turned] [Peaks] [Intake] [ArcTheory] [AxK.Theory]
variable (g : Report m) (k : Moats m)
include g k

theorem hop (d) (paint : (kit (m.day d) b v).Painted f) : Hop m (coin b) d v f where
  valid := g.first.valid b
  flag h := flag_iff.mpr ((g.day d).fly paint
    (h.imp_right (Or.imp_right Or.inl)))
  walk l r go := foot_iff.mpr ((g.day d).march paint d l r go)
  snag {a} h s _ t _ w := by
    obtain ⟨p,r⟩ := (g.day d).end_cone paint h s (t.trans_lt (by brace))
    rw [g.hall] at p
    have u : 0.27 ≤ Pole.a (lens m.y.hall b (f.win.pos a)) := by
      brace [r,g.first.cone p.view]
    obtain ⟨Y,yr,n,z⟩ := g.buried k (v,f.win.pos a) (g.first.port p) u false w
    exact ⟨Y,n,by rw [Token.rank,yr]; exact show (8:ℤ) < 9 by decide, z⟩

theorem hops (deck : ∀ d, OnDeck (m.day d)) : Hops m .pole := by
  intro i hi d v crop b
  rw [g.first.colors,Finset.mem_singleton] at hi
  subst i
  rw [g.first.token]
  exact g.hop k d ((deck d).painted v b crop)

end Report

/-! ## Recovery walks -/

def stroll (m : Coupon) (d b : Bool) (v : K) (c : V4 K) : Walk where
  run t := pos (m.day d) b v (withLast (fireLabel c) (t * c 3))
  length := 1
  day := d
  v := v
  swing := false

/-- A label for which recovery is possible. -/
structure Recovery (y : Brochure) (c : V4 K) : Prop extends Band y 30 c where
  arm : 0.47 ≤ |c 1|

variable {d : Bool}

theorem Report.stroll [Iron] [Turned] [ArcTheory] (g : Report m)
    (h : Recovery (m.day d) c) (b v) :
    Step m (coin b) (stroll m d b v c) := by
  refine ⟨g.first.valid b,one_pos,foot_iff.mpr
    ⟨fireLabel c,(· * c 3), (g.day d).tour (.mul .id (.const _)) (fun _ _ => .mul .id (.const _))
      (fun _ _ => Filter.Eventually.of_forall (fun _ => rfl)) ?_ (fun e => by cases e) ?_⟩⟩
  · intro t ht
    have a : Band (m.day d) 30 (withLast (fireLabel c) (c 3)) := by rw [withLast_fire]; exact h.toBand
    apply a.shorter
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  · intro s hs t _ st
    rcases le_total 0 (c 3) with u|u
    · exact .inl ⟨mul_le_mul_of_nonneg_right st u,.inr ⟨mul_nonneg hs.1 u,h.arm⟩⟩
    exact .inr ⟨mul_le_mul_of_nonpos_right st u,.inr ⟨mul_nonpos_of_nonneg_of_nonpos hs.1 u,h.arm⟩⟩

section

omit [Request] [Design] [Forecast] [Block] [Grain] [Yard] [PiecerAll] in
theorem signed_gap {X X' Z Z' : K} (sec : |Z' - Z - (X' - X)| ≤ 0.002 * |X' - X|)
    {i} (hx : aim i X ≤ aim i X') : 0.99 * (aim i X' - aim i X) ≤ aim i Z' - aim i Z := by
  cases i
  · rw [abs_of_nonpos (sub_nonpos.mpr (neg_le_neg_iff.mp hx)),abs_le] at sec
    change -X ≤ -X' at hx
    change 0.99 * (-X' - -X) ≤ -Z' - -Z
    linarith only [hx,sec.2]
  · change X ≤ X' at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx),abs_le] at sec
    change 0.99 * (X' - X) ≤ Z' - Z
    linarith only [hx,sec.1]

/-- Steep moves outwards. -/
theorem Book.steep_move (g : Book y dw) {x x'} (v) (h : View y.hall b x) (h' : View y.hall b x')
    (d : steep (lens y.hall b x' - lens y.hall b x)) {i}
    (hx : aim i (X y.hall x) ≤ aim i (X y.hall x')) :
    0.99 * (aim i (X y.hall x') - aim i (X y.hall x)) ≤
      aim i (z y b (v,x')) - aim i (z y b (v,x)) := by
  refine signed_gap ?_ hx
  rw [← g.first h, ← g.first h']
  refine (g.sec v h' h).trans ((mul_le_mul_of_nonneg_left d (by brace)).trans ?_)
  rw [← mul_assoc,show (0.001:K)*2 = 0.002 by norm_num]; exact le_rfl

theorem Book.side [AxK.Theory] [Peaks] (g : Book y dw) {x} (h : View y.hall b x)
    (hu : sine x ≤ 0.39) {i} (hx : 0.33 ≤ aim i (X y.hall x)) (P) :
    Zinc.side y.hall P x ↔ P.top = i := by
  rw [Zinc.side, cut_flat (g.floor h) hu, R_eq,
    sub_eq_add_neg, ← neg_mul, mul_comm (-0.32),
    add_le_add_iff_left, add_le_add_iff_left,
    mul_le_mul_iff_right₀ ep_pos,mul_le_mul_iff_right₀ ep_pos]
  cases i
  · change 0.33 ≤ -X y.hall x at hx
    have a : X y.hall x < -0.32 := by brace [hx]
    simp only [a.le,a.not_ge]
    cases P <;> decide
  · change 0.33 ≤ X y.hall x at hx
    have a : -0.32 < X y.hall x := by brace [hx]
    simp only [a.le,a.not_ge]
    cases P <;> decide

end

/-! ## Staying in the zone -/

open Room.Zones (capped)
open Wallet (mask Silvering)

variable [Peaks] [Iron] [Loom] [Intake]

/-- What we need in order to recover a label on the zone being matched. -/
structure Search (m : Coupon) (v : K) (P : Panel) (t : ℝ) : Prop extends Report m where
  exchange : Exchange m
  moats : Moats m
  level : t ∈ Set.Icc (-9) 9
  glaze : Glaze m v P t
  erosion : Erodes m

variable {P : Panel} {t : ℝ}

namespace Search
variable (g : Search m v P t)
include g

theorem fee : t ∈ fees :=
  ⟨le_trans (by norm_num) g.level.1, g.level.2.trans (by norm_num)⟩

theorem mem (x) : x ∈ mask m.y v P t ↔ far m.y.hall x ∧ side m.y.hall P x ∧
    ∀ Y : Token, Y.Valid → capped (Zinc.value m Y false false (v,x)) t := by
  rw [g.glaze.mem,capped_cost g.fee]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨(fun h Y hx => h Y hx Y.rank_mem.2), fun h Y hx _ => h Y hx⟩

variable {x x' : V4 K}

theorem low (h : x ∈ mask m.y v P t) (b) : capped (val m.y b false (v,x)) t := by
  have e := ((g.mem x).mp h).2.2 (coin b) (g.first.valid b)
  rwa [g.value] at e

theorem cone (h : x ∈ mask m.y v P t) (hp : Pool m.y.hall b x) : sine x ≤ 0.271 := by
  by_contra! hu
  have ha : 0.27 ≤ a (lens m.y.hall b x) := by brace [hu,g.first.cone hp.view]
  obtain ⟨Y,_,n,r⟩ := g.buried g.moats (v,x) (g.first.port hp) ha false false
  exact (not_le.mpr (by brace : (18:K) < 19))
    (r.trans (capped_fee g.fee (((g.mem x).mp h).2.2 Y n)))

variable [AxK.Theory]

theorem arm (h : x ∈ mask m.y v P t) (hp : Pool m.y.hall b x) : 0.49 ≤ |X m.y.hall x| := by
  by_contra! hx
  have k := g.first.rich false (v,x) hp.axis hx.le ((g.cone h hp).trans (by brace))
  exact not_le.mpr (by brace : (18:K) < 30) (k.trans (capped_fee g.fee (g.low h b)))

theorem recover (h : x ∈ mask m.y v P t) (e : pos (m.day d) b v c = x)
    (r : Band (m.day d) 30 c) : Recovery (m.day d) c := by
  obtain ⟨p,_,hc⟩ := (g.day d).band (v,x) r e (by brace)
  have z := (g.day d).slab (v,x) p.view
  rw [Green.z, hc] at z
  rw [g.hall] at p z
  exact ⟨r,by brace [g.arm h p,(abs_abs_sub_abs_le_abs_sub ..).trans z]⟩

/-- Recovery applies even from a score test. -/
theorem from_val (h : x ∈ mask m.y v P t) (k : -12 ≤ val (m.day d) b false (v,x)) :
    ∃ c, pos (m.day d) b v c = x ∧ Recovery (m.day d) c := by
  obtain ⟨p,_⟩ := (g.day d).has_val ((by brace : (-70:K) < -12).trans_le k)
  have a := (g.day d).loc (v,x) p.view
  have r := (g.day d).reach (v,x) p.view
  rw [g.hall] at p
  have w : Kit.reach (lab (m.day d) b (v,x)) ≤ 0.422^2 := by
    brace [r,g.cone h p,sine_nonneg x]
  exact ⟨_, a, g.recover h a
    ⟨(g.day d).less_deep ((g.day d).deep_of k (by brace)) (by brace),
      reach_two w (by brace), w.trans (by brace)⟩⟩

/-!
The outward lane remains in the zone.
There's a little room: the mask test goes only down to −9,
so for other slot scores we needn't check below −12.
The only others that can matter are the wall,
and reproducibility of its score is the point of this lane.
-/

theorem outward (h : x ∈ mask m.y v P t)
    (p : Port m.y.hall b x) (p' : Port m.y.hall b x')
    {i} (hx : aim i (X m.y.hall x) ∈ Set.Icc 0.47 0.5)
    (delta : aim i (X m.y.hall x) ≤ aim i (X m.y.hall x'))
    (move : steep (lens m.y.hall b x' - lens m.y.hall b x))
    (a : a (lens m.y.hall b x) ∈ Set.Icc 0.2 0.31)
    (a' : Pole.a (lens m.y.hall b x') ∈ Set.Icc 0.2 0.31)
    (era : Blur (wallScore m.y v b (lens m.y.hall b x')) (wallScore m.y v b (lens m.y.hall b x))) :
    x' ∈ mask m.y v P t := by
  have r : 0.33 ≤ aim i (X m.y.hall x) := by brace [hx]
  have u : sine x ≤ 0.39 := by brace [a,g.first.cone p.toView]
  have u' : sine x' ≤ 0.39 := by brace [a',g.first.cone p'.toView]
  obtain ⟨_,s,k⟩ := (g.mem x).mp h
  apply (g.mem x').mpr
  refine ⟨g.first.small.far p'.toView.span_one,
    (g.first.side p'.toView u' (r.trans delta) P).mpr
      ((g.first.side p.toView u r P).mp s), ?_⟩
  intro Y n
  rcases le_total (-12) (Zinc.value m Y false false (v,x')) with l|l
  · rcases g.score_exchange g.exchange (v,x') p'.toView n l with rfl | wall
    · have c := g.first.clear p.toView (by brace [hx,aim_abs i (X m.y.hall x)]) (u.trans (by brace))
      have z : -0.49 ≤ aim i (z m.y b (v,x)) := by brace [hx,g.first.arm_slab (v,x) p.toView i]
      have hz := g.first.steep_move v p.toView p'.toView move delta
      rw [g.value]
      refine cap_le ?_ (g.low h b)
      exact g.first.bounds.outward false c z (sub_nonneg.mp
        ((mul_nonneg (by brace) (sub_nonneg.mpr delta)).trans hz))
    · obtain ⟨Z,⟨_,nz⟩,e⟩ := (g.best g.moats (v,x) p a).1
      exact cap_le ((g.best g.moats (v,x') p' a').2 ⟨Y,⟨wall,n⟩,rfl⟩)
        (cap_raise (cap_le e.ge (k Z nz)) (cap_high era))
  · intro z hz
    have hz' : -12 ≤ z := le_trans (by norm_num) (g.level.1.trans hz.le)
    exact l.trans (by simpa only [map_neg,map_ofNat] using K.real_strictMono.monotone hz')

variable [ArcTheory] [Turned]

omit [AxK.Theory] in
theorem back (r : Recovery (m.day d) c) (h : pos (m.day d) b v c ∈ mask m.y v P t)
    {s} (hs : s ∈ Set.uIcc 0 (c 3)) :
    pos (m.day d) b v (withLast (fireLabel c) s) ∈ mask m.y v P t := by
  obtain ⟨u,hu,rfl⟩ : ∃ u ∈ Set.Icc (0:K) 1, s = u * c 3 := by
    rcases eq_or_ne (c 3) 0 with k|k
    · simp only [k,Set.uIcc_self,Set.mem_singleton_iff] at hs
      exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [zero_mul,hs]⟩
    refine ⟨s / c 3, ?_, (div_mul_cancel₀ _ k).symm⟩
    rcases Set.mem_uIcc.mp hs with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨div_nonneg a (a.trans b),(div_le_one (lt_of_le_of_ne (a.trans b) k.symm)).mpr b⟩
    · exact ⟨div_nonneg_of_nonpos b (a.trans b),
        (div_le_one_of_neg (lt_of_le_of_ne (a.trans b) k)).mpr a⟩
  refine g.glaze.back (g.stroll r b v) rfl ?_ u hu
  change pos _ _ _ (withLast _ (1 * c 3)) ∈ _
  rwa [one_mul,withLast_fire]

theorem along (r : Recovery (m.day d) c) (h : pos (m.day d) b v c ∈ mask m.y v P t)
    {i} (j : fireLabel c ∈ due i)
    {x'} (l : x' ∈ lane (supply (m.day d) b v) i (foot gloss (fireLabel c))) :
    pierPos m b x' ∈ mask m.y v P t := by
  let x := foot gloss (fireLabel c)
  have u : a x ∈ Set.Icc 0.2 0.31 := by
    rw [show a x = _ from a_foot _]
    exact ⟨le_trans (by brace) j.2.1,j.2.2.trans (by brace)⟩
  have f := (g.day d).one r.toBand (by brace)
  have hx : x ∈ quay := ⟨f.trans (by brace),u.2.trans (by brace)⟩

  have a := g.back r h Set.left_mem_uIcc
  rw [(g.day d).start b v _ (berth_cabin ((g.day d).berth r.toBand (by brace))).1, g.hall] at a
  obtain ⟨p,e⟩ : View m.y.hall b (pierPos m b x) ∧ lens m.y.hall b (pierPos m b x) = x :=
    g.first.from_quay b hx
  obtain ⟨p',e'⟩ : View m.y.hall b (pierPos m b x') ∧ lens m.y.hall b (pierPos m b x') = x' :=
    g.first.from_quay b l.1
  have e0 : aim i (c 1) = |c 1| := by
    have t : -aim i (c 1) ≤ -0.21 := by rw [← bit_mul]; exact j.1
    exact (abs_of_nonneg (by brace [t])).symm.trans (aim_abs i (c 1))
  refine g.outward (x := pierPos m b x) (i := i) a
    ⟨p, by rw [e]; exact hx⟩ ⟨p', by rw [e']; exact l.1⟩ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← g.first.first p,e]
    change aim i (c 1) ∈ _
    rw [e0]; exact ⟨r.arm,f⟩
  · rw [← g.first.first p, ← g.first.first p', e,e',← neg_le_neg_iff,← bit_mul,← bit_mul]
    exact l.2.2.1
  · rw [e,e']; exact l.2.2.2.1
  · rw [e]; exact u
  · rw [e']; exact l.2.1
  · rw [e,e']; exact (g.erosion d b v).lane ⟨r.arm,f.trans (by brace)⟩ i j x' l

end Search

/-! ## Matching tests -/

omit [Block] [Grain] [Yard] [PiecerAll] [Peaks] [Iron] [Loom] [Intake] in
/-- Twin launch data from the table fields and paint. -/
theorem twin {k k' : Kit K} {f f'}
    (h : k.Painted f) (h' : k'.Painted f') (s : k.SamePaint k' f f')
    (bay : k.fan.bay = k'.fan.bay)
    {l : Launch K} (t : k.fan.table l = k'.fan.table l) :
    f.bare.Twin f'.bare (k.fan.bay.label l) := by
  dsimp only [Fan.table] at t
  rw [← bay] at t
  rcases Prod.mk.inj t with ⟨e,t⟩
  obtain ⟨u,v⟩ := Prod.mk.inj t
  constructor
  all_goals simp only [Half.bare,h.guide,h'.guide,h.fringe,h'.fringe,
    Fan.guide,Fan.guideAt,Fan.fringe,←bay,e,u,v,h.q,h'.q,h.p,h'.p,s.knit,s.fine]

omit [Peaks] [Iron] [Loom] [Intake] in
theorem Book.band_val (g : Book y dw) {x} (r : Band y 30 c) (e : pos y b v c = x) (i) :
    val y b i (v,x) =
      min (Green.clip (10000 * (stamp y.hall b x).margin)) ((rate y).score i (c 1)) := by
  rw [← (g.band (v,x) r e (by brace)).2.2]
  rfl

/-- Resources for the tests. -/
structure Match (m n : Coupon) (v w : K) (P : Panel) (t : ℝ) : Prop extends Search m v P t where
  mirror : Silvering m n v w P t
  also : Report n
  read (d b : Bool) : Arm (m.day d) (n.day d) b v w
  deck (d : Bool) : OnDeck (m.day d)
  deck' (d : Bool) : OnDeck (n.day d)
  pair (d : Bool) : OnDeckPair (m.day d) (n.day d)

open Filter

namespace Match
variable {n : Coupon} {w : K} {x : V4 K}
variable (g : Match m n v w P t)
include g

theorem rates (d) : rate (m.day d) = rate (n.day d) := by
  rw [rate,rate,g.mirror.ticket]

theorem flip {a} (h : Band (m.day d) a c) : Band (n.day d) a c :=
  ⟨fun i => by rw [← g.rates]; exact h.deep i,h.two,h.reach⟩

variable [AxK.Theory] [ArcTheory] [Turned]

theorem twins (r : Recovery (m.day d) c)
    (h : pos (m.day d) b v c ∈ mask m.y v P t) :
    (kit (m.day d) b v).Match (kit (n.day d) b w) c := by
  have f := (g.day d).one r.toBand (by brace)
  refine g.read d b c ((g.day d).berth r.toBand (by brace)) ⟨r.arm,f.trans (by brace)⟩ ?_ ?_
  · rintro t ⟨t₀,t₁⟩
    apply g.glaze.nom g.mirror
    refine g.back r h (s := c 3 * t) ?_
    apply Set.mem_uIcc.mpr
    rcases le_total 0 (c 3) with h|h
    · exact .inl ⟨mul_nonneg h t₀, mul_le_of_le_one_right h t₁⟩
    exact .inr ⟨(mul_one _).symm.le.trans (mul_le_mul_of_nonpos_left t₁ h), mul_nonpos_of_nonpos_of_nonneg h t₀⟩
  · rw [g.hall]; exact fun _ j _ l => g.glaze.nom g.mirror d (g.along r h j l)

theorem slot (h : x ∈ mask m.y v P t) (k : -12 ≤ Zinc.value m (coin b) d false (v,x)) :
    Zinc.value m (coin b) d false (v,x) = Zinc.value n (coin b) d false (w,x) := by
  rw [g.value] at k
  obtain ⟨c,rfl,r⟩ := g.from_val h k
  have e : pos (m.day d) b v c = pos (n.day d) b w c := (g.twins r h).jump
  rw [g.value,g.also.value,(g.day d).band_val r.toBand rfl,
    (g.also.day d).band_val (g.flip r.toBand) e.symm,g.rates,g.mirror.ticket]

theorem tip {f'} (L : (kit (m.day d) b v).Painted f)
    (R : (kit (n.day d) b w).Painted f')
    (S : (kit (m.day d) b v).SamePaint (kit (n.day d) b w) f f')
    {u} (k : f.Shows u) (h : f.win.pos u ∈ mask m.y v P t) :
    f.Tip f' u := by
  let c := norm (m.day d) b u
  have j : Band (m.day d) 42 c := (g.day d).edge L (k.imp_right Or.inl)
  have e := (g.day d).norm_pos L j
  rw [← e] at h
  have r := g.recover h rfl ((g.day d).less j (by brace))
  have a := g.twins r h
  let B := cape (m.day d).hall b
  have bay := (g.day d).bay b v
  have bay' : (kit (m.day d) b v).fan.bay = (kit (n.day d) b w).fan.bay := by
    rw [bay,(g.also.day d).bay,g.mirror.ticket]
  have w₁ : (kit (m.day d) b v).coord c = u := by
    rw [(g.day d).coord]
    exact (g.day d).param_norm _ _
  constructor
  · rw [S.light]
  · rw [S.flag]
  · rw [S.shine]
  · rw [S.canvas]
  · rw [← w₁]; exact S.hinge a.pulse
  · have T := twin L R S bay' a.table
    have k' := congrArg Prod.fst w₁
    exact k' ▸ T
  · intro s hs
    have t : s / B.unit gloss ∈ Set.uIcc 0 (c 3) := by
      have t : 0 ≤ B.unit gloss := ((g.day d).positive b).unit.le
      rcases Set.mem_uIcc.mp hs with ⟨l,u⟩|⟨l,u⟩
      · exact Set.mem_uIcc.mpr (.inl ⟨div_nonneg l t,div_le_div_of_nonneg_right u t⟩)
      exact Set.mem_uIcc.mpr (.inr
        ⟨div_le_div_of_nonneg_right l t,div_nonpos_of_nonpos_of_nonneg u t⟩)
    have uc : withLast (fireLabel c) (s/B.unit gloss) = norm (m.day d) b (u.1,s) := by
      simp only [c,norm,Bay.normCoord,fire_withLast]
      rfl
    have a : pos (m.day d) b v (withLast (fireLabel c) (s/B.unit gloss)) ∈ _ := g.back r h t
    rw [uc,(g.day d).pos_eq,(g.day d).param_norm] at a
    obtain ⟨_,_,j⟩ := (g.day d).board b
    obtain ⟨_,_,j'⟩ := (g.also.day d).board b
    rw [L.guide,R.guide]
    change (kit (m.day d) b v).fan.g =ᶠ[_] (kit (n.day d) b w).fan.g
    rw [(j.pack v).g,(j'.pack w).g]
    exact g.glaze.nom g.mirror d a

theorem test : Test m n v w P t .pole where
  slot _ r u h k := by
    obtain ⟨b,rfl⟩ := g.first.coin_exists r u
    rw [g.slot h k]
  tip d {A B} r s ha hb a x h := by
    have e : A.color = color := by rwa [Take.plays,r,g.first.colors,Finset.mem_singleton] at a
    unfold Take.Tip Take.half Take.band
    rw [← s.role,← s.color,r,e,ha,hb]
    intro b u l p
    subst x
    refine ⟨g.tip ((g.deck d).painted v b A.crop) ((g.deck' d).painted w b B.crop)
      (g.pair d v w b _ _) l h, ?_⟩
    exact (congrFun ((g.deck d).band v A.crop) _).trans (congrFun ((g.deck' d).band w B.crop) _).symm

end Match

end

/-! ## From coverage to through-rulings -/

open scoped VBrace
open Ultra ZoomCalc Stage Silo
open Room (Pin)
open Zinc (ep p gamma)
open scoped ZoomCalc.Fast

open Jetty Zinc
open DSL (Launch)
open D.Geo (AtLeast)
open ZoomCalc.Cart (size)
open AxK (shiftT)
open Set

variable [Zoom]

theorem Blur.at_least {x y : K} (e : Blur x y) {a} (h : AtLeast x a) : AtLeast y a := by
  intro r hr
  obtain ⟨t,r',t'⟩ := exists_between hr
  have u := cap_high e (t-r) (sub_pos.mpr r')
  rw [map_sub] at u
  linarith only [h t t',u]

theorem durable_one (R a) : Durable R a (fun _ => 1) where
  lifts := LiftsOn.const _
  fixed _ := rfl
  stable _ _ := id

variable [Request] [Design] [Forecast] [Block] [Grain] [Yard] [PiecerAll]

abbrev tick (y : Brochure) (x z : Pin) : Prop :=
  ∃ t, shiftT t x.2 = z.2 ∧ Wallet.Tick y x.1 z.1 t

variable {y : Brochure} {dw : ℝ}

theorem Book.durable [AxK.Theory] [GenericTheory] (g : Book y dw) (b) :
    Durable (tick y) (y.slip.x * c 100) (val y b false) where
  lifts := g.val_lifts b false
  fixed := by
    rintro ⟨v,x⟩ ⟨w,z⟩ ⟨t,h,a⟩
    change shiftT t x = z at h
    subst z; exact g.val_echo b false (in_time a) x
  stable _ d := by
    have a : wage y ≤ y.slip.x * c 100 := by unfold wage; eprice [y.slip.pos]
    exact (g.val_movement b false (g.high_pole ((mem_disc.mp d).price.mono a)).symm).at_least

variable [Loom]

def retire (y : Brochure) (v : K) : Set (V4 K) :=
  {x | Gulf.Salvage y 8 10 v x}

def script (y : Brochure) (v : K) (b : Bool) : Half K :=
  (deckOf y v).half .full b

/-- Directional speed bound. -/
def Speed (y : Brochure) : Prop :=
  ∀ b v l s t, Band y 42 (withLast l s) → Band y 42 (withLast l t) →
    size (pos y b v (withLast l s) - pos y b v (withLast l t)) ≤ 1000 * |s-t|

/-- Conditions for overlaps. -/
structure Permit (y : Brochure) (dw : ℝ) : Prop extends Book y dw where
  inner {v b x} : Pool y.hall b x → x ∉ retire y v → sine x ≤ 0.271
  deck : OnDeck y
  canvas {v b a} : 0 < (script y v b).canvas a → (script y v b).light a = 1
  cold {b x} : Pool y.hall b x → ¬ Canals.Hot y.hall.h x
  speed : Speed y

variable {b : Bool} {v : K} {x c : V4 K}
variable [AxK.Theory]

namespace Permit
variable (g : Permit y dw)
include g

/-- Through the active chord the value is sustained until retirement. -/
theorem through (h : Band y 42 c) (e : pos y b v c = x) (a : x ∉ retire y v) :
    val y b false (v,x) = (rate y).score false (c 1) ∧ |c 3| ≤ 0.28 := by
  obtain ⟨p,u,f⟩ := g.band (v,x) h e (by brace)
  have i := g.inner p a
  have r := g.reach (v,x) p.view
  rw [f] at r
  have r : Kit.reach c ≤ 0.28^2 := by brace [r,i,sine_nonneg x]
  have z := g.clear p.view (u.trans (by brace)) (i.trans (by brace))
  exact ⟨by rw [core z,Green.z,f], reach_three r (by brace)⟩

/-- Application for a visa. -/
theorem embark (a : x ∉ retire y v) (h : 0 ≤ val y b false (v,x)) :
    ∃ c, pos y b v c = x ∧ (kit y b v).bright c ∧
      Band y 42 c ∧ |c 2| ≤ 0.28 := by
  have p := (g.has_val ((by brace : (-70:K) < 0).trans_le h)).1
  have r : Kit.reach (lab y b (v,x)) ≤ 0.28^2 := by
    brace [g.reach (v,x) p.view,g.inner p a,sine_nonneg x]
  have d := g.deep_of h (by brace)
  have t := reach_two r (by brace)
  exact ⟨_, g.loc (v,x) p.view,
    ⟨(g.deep_iff b v).mpr (g.less_deep d (by brace)), t.trans (by brace), r.trans (by brace)⟩,
    ⟨g.less_deep d (by brace), t.trans (by brace), r.trans (by brace)⟩, t⟩

theorem span (a : x ∉ retire y v) (h : 0 ≤ val y b false (v,x)) :
    Jetty.Span (script y v b).wing
      {z | z ∉ retire y v → min 2 (val y b false (v,x)) ≤ val y b false (v,z)} x := by
  obtain ⟨c,e,L,k,_⟩ := g.embark a h
  have p : (kit y b v).Painted (script y v b) := g.deck.painted ..
  let u := param y b c
  obtain ⟨_,s,t,_⟩ := (g.paints p c).fill L
  refine ⟨u, (g.band_pos p k (by brace)).symm.trans e,
    (by brace : (0.98:K) ≤ 1).trans s.ge, (by brace : (0.9:K) ≤ 1).trans t.ge, ?_⟩
  intro t ht r
  have h : 0 < (script y v b).light (u.1,t) :=
    one_pos.trans_eq (g.canvas ((by brace : (0:K) < 0.05).trans_le ht)).symm
  have j := g.edge p (.inl h)
  have w := (g.through j (g.norm_pos p j) r).1
  have r : norm y b (u.1,t) 1 = c 1 := by
    rw [norm₁,← norm₁ y b _ u.2]
    exact congrFun (g.norm_param b c) 1
  rw [r,← (g.through k e a).1] at w
  exact (min_le_right ..).trans w.ge

theorem orbit (a : x ∉ retire y v) (h : 0 ≤ val y b false (v,x)) :
    ∃ (f : K → V4 K) (s : K), s ∈ Icc (-0.4) 0.4 ∧ f s = x ∧ Cruise y.hall.h f (-0.4) 0.4 ∧
      f (-0.4) ∈ retire y v ∧ f 0.4 ∈ retire y v ∧
      ∀ t ∈ Icc (-0.4) 0.4, f t ∉ retire y v →
        val y b false (v,f t) = val y b false (v,x) := by
  obtain ⟨c,e,_,k,n⟩ := g.embark a h
  obtain ⟨w,s⟩ := g.through k e a
  let f t := pos y b v (withLast (fireLabel c) t)
  have j {t} (ht : t ∈ Icc (-0.4) 0.4) : Band y 42 (withLast (fireLabel c) t) :=
    ⟨k.deep,k.two,show (c 2)^2 + t^2 ≤ _ by brace [n,ht]⟩
  have u {t} (ht : t ∈ Icc (-0.4) 0.4) (at' : f t ∉ retire y v) :
      val y b false (v,f t) = val y b false (v,x) ∧ |t| ≤ 0.28 :=
    by rw [w]; exact g.through (j ht) rfl at'
  refine ⟨f,c 3, by brace [s], by unfold f; rwa [withLast_fire], ?_,?_,?_,fun _ ht a => (u ht a).1⟩
  · exact ⟨(g.jump_lifts b v).comp (last_lifts _ _) (fun _ ht => g.berth (j ht) (by brace)),
      1000,by brace,by brace,fun _ hs _ ht => g.speed b v _ _ _ (j hs) (j ht),
      0,fun _ ht _ _ _ _ hot => (g.cold (g.pop b v (j ht) (by brace)).1 hot).elim⟩
  · by_contra k
    exact (not_le.mpr (by brace : (0.28:K) < |-0.4|)) (u (by brace) k).2
  · by_contra k
    exact (not_le.mpr (by brace : (0.28:K) < |0.4|)) (u (by brace) k).2

theorem unique {b'} (h : 0 ≤ val y b false (v,x)) (h' : 0 ≤ val y b' false (v,x)) :
    b = b' := by
  have l : (-70:K) < 0 := by brace
  exact axial_uni (by brace [g.axis (g.has_val (l.trans_le h)).1.view])
    (g.has_val (l.trans_le h')).1.axis

omit [AxK.Theory] in
theorem jacket (v b) :
    (Piecer.piece .pole).sleeveK y.print (y.ledger v) (slot b) = copy y b v :=
  congrFun (g.toBook.silk b) v

theorem pass [GenericTheory] : Jetty.pass y .pole := by
  refine ⟨?_,fun _ _ => 1,fun _ _ => durable_one _ _,?_⟩
  · intro i hi
    obtain ⟨b,rfl⟩ := g.slot_exists hi
    simp only [g.jacket]
    exact g.durable b
  intro v
  dsimp only
  constructor
  · intro i x hi _ _
    obtain ⟨b,rfl⟩ := g.slot_exists hi
    refine ⟨_,hi,?_⟩
    rw [g.jacket]
    exact min_le_right ..
  · intro i x hi _ _
    obtain ⟨b,rfl⟩ := g.slot_exists hi
    refine ⟨(color,b), ⟨?_,?_⟩,le_rfl⟩
    · rw [adm,g.colors,Finset.mem_singleton]
    · rw [g.addresses]
  · intro i x p _ use
    obtain ⟨c,b⟩ := p
    obtain ⟨a,j⟩ := use
    have e : c = color := by rwa [adm,g.colors,Finset.mem_singleton] at a
    subst c
    have e : slot b = i := by rwa [g.addresses] at j
    rw [← e,g.jacket]
    intro a h _
    exact g.span (b := b) a h
  · intro i x hi
    obtain ⟨b,rfl⟩ := g.slot_exists hi
    rw [g.jacket]
    intro a h
    obtain ⟨f,s,st,start,r,e,l,k⟩ := g.orbit (b := b) a h
    refine ⟨f,_,_,s,st,start,r,e,l,?_,?_⟩
    · exact fun t ht a => ⟨(min_le_right ..).trans (k t ht a).ge,
        fun _ _ _ => min_le_left ..⟩
    · intro _ _ j hj lt
      obtain ⟨b',rfl⟩ := g.slot_exists hj
      rw [g.jacket]
      intro u
      have ub : b = b' := g.unique (v := v) (x := x) h (h.trans u.le)
      exact (lt.ne (congrArg slot ub)).elim

end Permit

namespace Report
variable [Iron] [Intake] [Peaks]
variable {m : Coupon}
variable (g : Report m)
include g

omit [AxK.Theory] in
theorem inner_salvage (k : Moats m) (gold : Gold m)
    (p : Pool m.y.hall b x) (a : x ∉ retire m.y v) :
    sine x ≤ 0.271 := by
  by_contra! h
  have u : 0.27 ≤ Pole.a (lens m.y.hall b x) := by brace [g.first.cone p.view,h]
  obtain ⟨Y,r,n,h⟩ := g.buried k (v,x) (g.first.port p) u false false
  apply a
  refine Or.inl (AtLeast.of_le ?_)
  change K.real 10 ≤ (page (m.day false) (v,x).1).through 8 (v,x).2
  rw [gold.through,map_ofNat]
  by_contra! k
  have low := value_le_cost (k.le.trans (by brace)) n (by rw [Token.rank,r]; exact le_rfl)
  exact (not_le.mpr (by brace : (10:K) < 19)) ((h.trans low).trans k.le)

theorem permit (k : Moats m) (gold : Gold m)
    (hh : K.sqrt m.y.hall.h ≤ 1)
    (deck : OnDeck m.y)
    (light : ∀ {v b a}, 0 < (script m.y v b).canvas a → (script m.y v b).light a = 1)
    (speed : Speed m.y) :
    Permit m.y m.dw where
  toBook := g.first
  inner := g.inner_salvage k gold
  deck := deck
  canvas := light
  speed := speed
  cold {b x} p := by
    rw [Canals.Hot,← axial_abs b,not_le]
    brace [hh,g.first.axis p.view]

end Report

/-! ## Sailing near the ends

Quantitative behavior as we go down the chord,
in particular controlling distance to the axis.
-/

section
omit [Request] [Design] [Forecast] [Block] [Grain] [Yard] [PiecerAll] [Loom] [AxK.Theory]

/-- Back to physical coordinates along a chord. -/
theorem cart_gap {B : Bay K} {δ} (D : Brace.Initial 0 δ)
    (s : |B.s| ≤ 0.01) (p : |B.p| ≤ 0.01) (e : |B.e| ≤ 0.01)
    {x x'} (hx : x ∈ quay) (hx' : x' ∈ quay) (h : size (x'-x) ≤ 10*δ) :
    size (B.cart gloss x' - B.cart gloss x) ≤ 100*δ := by
  vbrace expanding [Bay.cart,Bay.cartesian]
    [Sizes.sign B.south,s,p,e,hx.1,hx.2,hx'.1,hx'.2,h] D

theorem line_last (l : Launch K) (s : K) :
    line (withLast l s) =
      put (l 0) (l 1) (l 2 • J (omega gloss (l 1)) + s • omega gloss (l 1)) := rfl

theorem area_last (l : Launch K) (s : K) :
    a (line (withLast l s))^2 = (l 2)^2 + s^2 := by rw [a_line]; rfl

theorem area_error (x y : V4 K) :
    a x ^ 2 - a y ^ 2 = Pole.y (x-y) ⬝ᵥ (Pole.y x + Pole.y y) := by
  rw [a,a,norm_sq,norm_sq,
    show Pole.y (x-y) = Pole.y x - Pole.y y from funext fun i => by fin_cases i <;> rfl,
    sub_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm (Pole.y y) (Pole.y x)]
  ring

/-- The error in the squared angular radius is Lipschitz-small. -/
theorem area_gap {F : Fan K} (h : Chamber F) {c c'} (hc : c ∈ cabin) (hc' : c' ∈ cabin)
    {δ} (D : Brace.Initial 0 δ)
    (L : size (line c' - line c) ≤ 3*δ)
    (r : size ((F.Z c' - line c') - (F.Z c - line c)) ≤ 1e-12 * δ) :
    size (F.Z c' - F.Z c) ≤ 10*δ ∧
    |((a (F.Z c') ^ 2) - a (line c') ^ 2) - ((a (F.Z c) ^ 2) - a (line c) ^ 2)| ≤ 0.01 * δ := by
  have u : size (F.Z c' - F.Z c) ≤ 10*δ := by
    rw [show F.Z c' - F.Z c = ((F.Z c' - line c') - (F.Z c - line c)) + (line c' - line c)
      from by abel]
    vbrace [r,L] D
  refine ⟨u,?_⟩
  rw [area_error,area_error]
  vbrace [h.err hc,h.err hc',line_pos hc,line_pos hc',r,L,u] D

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem chord {F : Fan K} (h : Chamber F) {l : Launch K} {s t}
    (hc : withLast l s ∈ cabin) (hc' : withLast l t ∈ cabin)
    {δ} (D : Brace.Initial 0 δ) (e : |t-s| ≤ 2*δ) :
    let x := F.Z (withLast l s)
    let x' := F.Z (withLast l t)
    size (x' - x) ≤ 10*δ ∧
      t^2 - s^2 - 0.01 * δ ≤ a x' ^ 2 - a x ^ 2 := by
  have L : size (line (withLast l t) - line (withLast l s)) ≤ 3*δ := by
    rw [line_last,line_last]
    vbrace [omega_size (l 1),e] D
  obtain ⟨u,v⟩ := area_gap h hc hc' D L
    ((h.fault_lip _ hc' _ hc).trans (by vbrace expanding [withLast] [e] D))
  rw [area_last,area_last] at v
  dsimp only
  exact ⟨u, by linarith only [(abs_le.mp v).1]⟩

end

namespace Book
omit [Loom]
open AxK (srad)

variable (g : Book y dw)
include g

theorem sine_rule (hx : View y.hall b x) :
    (p * sine x)^2 = 1 - 1/(1 + p^2 * a (lens y.hall b x)^2) := by
  let B := cape y.hall b
  have e : B.orient x 3 = srad x / gloss.secant (p • Pole.y (lens y.hall b x)) := by
    have k := (cape y.hall b).orient_cart_third (lens y.hall b x)
    have r : gloss.radius x = srad x := by
      rw [Tools.radius,srad,Sizes.dot3,sq,sq,sq]; rfl
    rwa [g.cart hx,lens,(g.positive b).r_cap,r] at k
  have j : x 3 ^ 2 = (B.orient x 3)^2 := by
    rw [Bay.orient]
    split
    · exact (neg_sq _).symm
    · rfl
  rw [← lat_identity (g.floor hx)]
  change 1 - (x 3 / max 2 (srad x))^2 = _
  rw [max_eq_right (g.floor hx),div_pow,j,e,div_pow,
    div_right_comm,div_self (pow_ne_zero _ (by brace [g.floor hx])),
    secant_sq,a,norm_sq,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,sq,mul_assoc]

theorem sine_le {x'} (hx : View y.hall b x) (hx' : View y.hall b x')
    (h : a (lens y.hall b x)^2 ≤ a (lens y.hall b x')^2) : sine x ≤ sine x' := by
  rw [← mul_le_mul_iff_right₀ p_pos,
    ← sq_le_sq₀ (mul_nonneg p_pos.le (sine_nonneg x)) (mul_nonneg p_pos.le (sine_nonneg x')),
    g.sine_rule hx,g.sine_rule hx']
  gcongr

omit [AxK.Theory] in
theorem cart_lip {x' δ} (D : Brace.Initial 0 δ)
    (hx : Port y.hall b x) (hx' : Port y.hall b x')
    (h : size (lens y.hall b x' - lens y.hall b x) ≤ 10*δ) : size (x'-x) ≤ 100*δ := by
  rw [← g.cart hx.toView,← g.cart hx'.toView]
  refine cart_gap D ?_ ?_ ?_ hx.quay hx'.quay h
  · change |y.hall.s| ≤ _
    brace [g.small.spin.2,g.small.coins.s.pos,g.small.minuscule]
  · change |p| ≤ _
    brace p_seed
  · change |K.real (Real.sqrt Grain.p)| ≤ _
    rw [← K.sqrt_real]
    change |p.sqrt| ≤ _
    brace [p_pos,p_tiny]

variable {l : Launch K} {s t : K}

omit [AxK.Theory] in
theorem cabin (h : Band y 30 c) : c ∈ cabin :=
  ⟨⟨(g.one h (by brace)).trans (by brace),h.two.trans (by brace)⟩, h.three.trans (by brace)⟩

section
omit [AxK.Theory]
variable (b v) [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

theorem gap (hs : Band y 30 (withLast l s)) (ht : Band y 30 (withLast l t)) :
    let x := pos y b v (withLast l s)
    let x' := pos y b v (withLast l t)
    size (x'-x) ≤ 1000 * |t-s| ∧
      t^2 - s^2 - 0.01 * (|t-s|/2) ≤ a (lens y.hall b x')^2 - a (lens y.hall b x)^2 := by
  dsimp only
  rcases eq_or_ne t s with rfl|e
  · rw [sub_self,sub_self,sub_self,sub_self]; vbrace
  have D : Brace.Initial 0 (|t-s|/2) :=
    ⟨div_pos (abs_pos.mpr (sub_ne_zero.mpr e)) (by brace),by
      brace [show |s| ≤ _ from hs.three,show |t| ≤ _ from ht.three]⟩
  obtain ⟨_,_,p⟩ := g.board b
  have k := chord (p.pack v).chamber (g.cabin hs) (g.cabin ht) D (by linarith)
  dsimp only at k
  rw [← g.fan_Z,← g.fan_Z] at k
  have L := g.cart_lip D (g.port (g.pop b v hs (by brace)).1)
    (g.port (g.pop b v ht (by brace)).1) k.1
  exact ⟨L.trans (by linarith only [abs_nonneg (t-s)]), k.2⟩

theorem speed : Speed y :=
  fun b v _ _ _ hs ht => (g.gap b v (g.less ht (by brace)) (g.less hs (by brace))).1

end

omit [AxK.Theory] in
theorem forward (k : heads (kit y b v) l s t) (h : 0.3 ≤ |s|) :
    0 ≤ t^2 - s^2 - 0.01 * (|t-s|/2) := by
  rw [sq_sub_sq]
  rcases k with ⟨a,k⟩|⟨a,k⟩
  · have f : 0.3 ≤ s := by
      rcases le_total 0 s with f|f
      · rwa [abs_of_nonneg f] at h
      rw [abs_of_nonpos f] at h
      rcases k with k|⟨j,_⟩
      · rw [(g.shape b v).lower (by rw [last_withLast]; brace [h])] at k
        exact (lt_irrefl _ k).elim
      · linarith only [h,j]
    rw [abs_of_nonneg (sub_nonneg.mpr a)]
    linarith only [mul_le_mul_of_nonneg_right (by linarith : 0.005 ≤ t+s) (sub_nonneg.mpr a)]
  · have f : 0.3 ≤ -s := by
      rcases le_total s 0 with f|f
      · rwa [abs_of_nonpos f] at h
      rw [abs_of_nonneg f] at h
      rcases k with k|⟨j,_⟩
      · rw [(g.shape b v).upper (by rw [last_withLast]; brace [h])] at k
        exact (lt_irrefl _ k).elim
      · linarith only [h,j]
    rw [abs_of_nonpos (sub_nonpos.mpr a)]
    linarith only [mul_le_mul_of_nonpos_right (by linarith : t+s ≤ -0.005) (sub_nonpos.mpr a)]

/-- Radius lock. If already far out on a chord,
the allowed movement only increases the angular radius. -/
theorem lock [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    (k : heads (kit y b v) l s t)
    (hs : Band y 30 (withLast l s)) (ht : Band y 30 (withLast l t)) :
    let x := pos y b v (withLast l s)
    let x' := pos y b v (withLast l t)
    0.6 ≤ sine x → sine x ≤ sine x' := by
  obtain ⟨p,_,e⟩ := g.pop b v hs (by brace)
  have r := g.reach (v,pos y b v (withLast l s)) p.view
  rw [e, Kit.reach,last_withLast] at r
  dsimp only
  intro h
  apply g.sine_le p.view (g.pop b v ht (by brace)).1.view
  refine sub_nonneg.mp ((g.forward k ?_).trans (g.gap b v hs ht).2)
  by_contra! j
  have a : (0.6:K)^2 ≤ (withLast l s 2)^2 + s^2 + 1e-6 :=
    by linarith only [pow_le_pow_left₀ (by brace) h 2,(abs_le.mp r).1]
  exact (not_le.mpr (by brace [j,hs.two])) a

end Book

omit [Loom]

namespace Report

variable [Iron] [Turned] {m : Coupon}
variable (g : Report m)
include g

/-- Angular lock on a walk. -/
theorem caplock [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    {w} (S : Step m (coin b) w) {t} (ht : t ∈ w.span)
    {a : ℝ} (ha : 0.6 ≤ a)
    (k : Room.Zones.capped (u (w.run t)) a) :
    Room.Zones.capped (u (w.run 0)) a := by
  have hz : 0 ∈ w.span := ⟨le_rfl, ht.1.trans ht.2⟩
  have f {s} (hs : s ∈ w.span) :=
    sine_eq (g.first.floor (g.step_pool S hs).view)
  rw [← f ht] at k
  rw [← f hz]
  intro r hr
  obtain ⟨_,_,T⟩ := foot_iff.mp S.onFoot
  have h := (g.day _).lock (T.direction hz ht ht.1) (T.band hz) (T.band ht)
  rw [T.path hz, T.path ht] at h
  have e : K.real 0.6 = 0.6 := (Reads.real _).uniq (read_sci ..)
  rcases le_total 0.6 (sine (w.run 0)) with t|t
  · exact (h t).trans (k _ hr)
  · exact t.trans (e.ge.trans (K.real_strictMono (ha.trans_lt hr)).le)

theorem narrow {d} {x : Pin} (t : -60 ≤ Zinc.value m (coin b) d false x ∨
    (Iron.get m (coin b)).flag d x) :
    Zinc.u x.2 ≤ 0.67 ∧ |m.y.hall.R x.2 - 0.116| ≤ 0.604 * ep := by
  have a := g.settled d false x t
  rw [← sine_eq (g.first.floor a.pool.view),
    ← div_le_iff₀ ep_pos, ← abs_of_pos ep_pos, ← abs_div]
  exact ⟨a.pool.cone,a.span.trans (by brace)⟩

end Report

/-! ## Layout and blur -/

namespace Weight
omit [Yard] [PiecerAll] [AxK.Theory]

private theorem dial (g : Weight y dw) :
    y.slip.dial.a ≤ y.hall.d ^ s 603 ∧ y.slip.dial.Hdiam ≤ y.hall.d ^ s 603 := by
  have w := y.slip.refined (.inr g.tailored.rate)
  have b := g.patterns.x_base
  have i : dw * s 603 < y.slip.dialPrices.χ := by
    rcases g.patterns.d_cases with ⟨rfl,_⟩|⟨rfl,h,k⟩
    · rw [zero_mul]; exact w.χ_pos
    · rw [h,← k] at b
      eprice [b,w.floor]
  have t : dw * s 603 < y.slip.dialPrices.a ∧ dw * s 603 < y.slip.dialPrices.W := by
    eprice [i,w.χ_pos,w.χ_Δ,w.Δ_pi,w.pi_W,w.W_δ,w.δ_a]
  have p : Calendar.Stamp (dw * s 603) (y.hall.d ^ s 603) := g.small.coins.d.pow _
  have l := y.slip.scale
  exact ⟨((Calendar.Tag.of_exact l.a l.a_pos).lt p t.1).le,
    ((Calendar.Tag.of_exact l.Hdiam l.Hdiam_pos).lt p t.2).le⟩

theorem sites (g : Weight y dw) (hx : |X y.hall x| ≤ 1) (d) :
    Gulf.Sites y 9 x d := by
  obtain ⟨a,h⟩ := dial g
  obtain ⟨t,o⟩ := g.small.open_zone hx
  have p := pow_nonneg g.small.pos.le (s 603)
  constructor
  · linarith only [p,a,t]
  · apply max_le _ (o.trans (by brace))
    change |AxK.srad x - 3| * 4 - 1 ≤ 0
    brace [g.small.thin.shell hx]
  · intro _; linarith only [p,h,t]
  · intro h; cases h
  · intro _
    refine le_trans ?_ t.le
    calc
      _ ≤ 4 * y.hall.d ^ (1 + s 603) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one g.small.pos.le g.small.one (by price [])) (by brace)
      _ ≤ _ := by
        rw [pow_add,pow_one,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by brace [g.small.minuscule]) p

end Weight

namespace Report
variable {m : Coupon} (g : Report m)
include g

theorem layout [Iron] [Turned] {d} {x : Pin}
    (t : (Iron.get m (coin b)).flag d x ∨ -11 ≤ Zinc.value m (coin b) d false x)
    (i) : Gulf.Sites (m.day d) (coin b).rank x.2 i := by
  have h := g.settled d false x (t.symm.imp_left ((by brace : (-60:K) ≤ -11).trans))
  exact (g.day d).sites (by rw [g.hall]; exact h.pool.view.span_one) i

/-- Blur at even the second year with just a first-year fee. -/
theorem blur [GenericTheory] {x x' : Pin} (h : x' ∈ disc (m.y.slip.x * Design.c 100) x)
    (b d w) :
    Blur (Zinc.value m (coin b) d w x) (Zinc.value m (coin b) d w x') := by
  have t : Price (wage m.y) (x'-x) :=
    h.price.mono (by unfold wage; eprice [m.y.slip.pos])
  rw [g.value]
  exact (g.day d).val_movement b w (g.stack.high_pole t d).symm

end Report

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Green
