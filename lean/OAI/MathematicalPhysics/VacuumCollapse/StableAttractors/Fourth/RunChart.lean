module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.SectionSection
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClimate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroForecast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroClock
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunAtomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Tube
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Section
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysCoarseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Node and spot geometry

On a short slab equipped with an optical section, we can move a phase
point freely in cylinder time, or resect at a transverse crossing.
Here we work directly with whole nodes, using log-frequency coordinates in
our estimates. `Match` is a node and an optical spot on the same ray,
traced at possibly different times. In particular we allow a hit relative
to a *backward* flight.

Contents:

* Single slab and optical section: alignment (`OpenNode.follows`);
  marker geometry (`Match`), resection (`seek`).
* Installing slabs (`Cylinder`) and sections (`Eye`); marker vs.
  ruling (`Axis.cone` and `snap`).
* Host vs. coarse flights (`Cylinder.align`). Short glides,
  also for tube points (see `Run.Glide`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section
open scoped Dominance EvRW Price

section
namespace Run

open Scan Seam

/-! ## One slab

`R`: low geometry scale, `K` a chosen scale ≥ R. We get quantitative
geometry of transverse incidences there (in particular `span`:
U-difference controls flight time). We'll use this with `R` the
clock S and `K` either D or the main scale.

Many of the short-slab estimates want momenta of valuation zero;
we often normalize momenta by a common positive factor k.

### Alignment along short flights
-/

variable {R K : Scale} {a : ℝ}
variable {b : ℋ Slab} {B : ℋ Box} {s t u : ℋ ℝ}
variable {x y z : ℋ Node} {p q : ℋ Spot}

/-- Close in log-frequency coordinates. We use negative exponents. -/
abbrev Aligned (K : Scale) (a : ℝ) (x y : ℋ Node) :=
  K.Bd a (x.gap y)

theorem log_bd_iff (ha : a < 0) (h : Ev (0 < s/t)) :
    K.Bd a (Real.log s - Real.log t) ↔ K.g.Dom (s-t) (K.val ^ a * s) := by
  have n := h.mono fun h => (div_ne_zero_iff.mp h.ne')
  obtain ⟨ns, nt⟩ := Ev.and_iff.mp n
  let c : ℋ ℝ := Real.log s - Real.log t
  have e : Ev (min |(s-t)/s| |(s-t)/t| ≤ |c| ∧
      |c| ≤ max |(s-t)/s| |(s-t)/t|) := by
    evt [h, ns, nt]
    have up : c ≤ (s-t)/t := by
      rw [sub_div, div_self nt, show c = Real.log (s/t) from (Real.log_div ns nt).symm]
      exact Real.log_le_sub_one_of_pos h
    have low : (s-t)/s ≤ c := by
      change _ ≤ Real.log s - Real.log t
      rw [sub_div, div_self ns, ← neg_le_neg_iff, neg_sub, neg_sub, ← Real.log_div nt ns]
      exact Real.log_le_sub_one_of_pos (by rwa [← inv_div, inv_pos])
    price only [up, low, h]
  obtain ⟨l, u⟩ := Ev.and_iff.mp e
  change K.Bd a c ↔ _
  constructor
  · intro d
    dominance only [ns, nt, l, d, ha]
  · intro d
    dominance only [ns, nt, u, d, ha]

theorem aligned_log :
    Aligned K a x y ↔ K.Bd a (x.log - y.log) := by
  simp only [Aligned, Node.gap, dist_eq_norm]
  exact ⟨fun h => by dominance only [h], Scale.Bd.norm⟩

namespace Aligned

theorem pt (h : Aligned K a x y) : K.Bd a (x.pt - y.pt) :=
  (aligned_log.mp h).fst

theorem dir (h : Aligned K a x y) : K.Bd a (x.dir - y.dir) :=
  (aligned_log.mp h).snd.fst

theorem lf (h : Aligned K a x y) : K.Bd a (x.lf-y.lf) :=
  (aligned_log.mp h).snd.snd

theorem symm (h : Aligned K a x y) : Aligned K a y x :=
  h.congr (.all (x.gap_comm y))

theorem trans (h : Aligned K a x y) (g : Aligned K a y z) : Aligned K a x z :=
  aligned_log.mpr (by
    simpa only [sub_add_sub_cancel] using (aligned_log.mp h).add (aligned_log.mp g))

end Aligned

variable {k : ℋ ℝ}

theorem align_dil (hx : Ev x.ok) (hy : Ev y.ok) (hk : Ev (0 < k)) :
    Aligned K a (x.dil k) (y.dil k) ↔ Aligned K a x y := by
  have e : Ev ((x.dil k).gap (y.dil k) = x.gap y) := by
    evt [hx, hy, hk]
    exact Node.gap_dil hx hy hk
  exact ⟨fun h => h.congr e, fun h => h.congr (e.mono Eq.symm)⟩

theorem freq_dom (K : Scale) (x : ℋ Node) : K.g.Dom x.freq ‖x.p‖ :=
  Gauge.Dom.self_norm.len

theorem p_dom (K : Scale) (x : ℋ Node) : K.g.Dom x.p x.freq :=
  .of_len .refl

theorem freq_mag : K.Mag a x.freq ↔ K.Mag a x.p :=
  ⟨fun h => .of_len h, fun h => h.len⟩

theorem dil_mag (hk : Ev (0 < k)) :
    K.Mag a (x.dil k).p ↔ K.Mag a (k * x.freq) := by
  rw [← freq_mag]
  have e := hk.mono (Node.freq_dil x)
  constructor <;> intro h <;> dominance only [h, e]

theorem freq_lip (h : K.Bd a (x.p-y.p)) : K.Bd a (x.freq-y.freq) := by
  have e : Ev (|x.freq-y.freq| ≤ √(Fintype.card (Fin 3)) * ‖x.p-y.p‖) :=
    .all ((abs_len_sub_len_le ..).trans (len_le _))
  dominance only [h, e]

private theorem pt_bd :
    K.Bd a (x.pt-y.pt) ↔ K.Bd a (x.t-y.t) ∧ K.Bd a (x.x-y.x) := by
  simp only [Node.pt, Ray.event, ← X.cons_sub]
  constructor
  · intro h
    exact ⟨h.coord 0, by simpa only [X.tail_cons] using h.tail⟩
  · exact fun h => h.1.cons h.2

theorem dir_bd (K : Scale) (hx : Ev x.ok) : K.Bd 0 x.dir :=
  .of_le (hx.mono fun h => by rw [Real.rpow_zero, ← Node.len_dir h]; exact norm_le_len _)

/-- At unit scales in momentum, log-data alignment is just closeness in phase. -/
theorem aligned_iff (hx : Ev x.ok) (hy : Ev y.ok) (m : K.Mag 0 x.p)
    (ha : a < 0) : Aligned K a x y ↔ K.Bd a (x-y) := by
  have f := freq_mag.mpr m
  have l : K.Bd a (x.lf-y.lf) ↔ _ :=
    log_bd_iff ha ((hx.and hy).mono fun h => div_pos h.1 h.2)
  have e : Ev (x.p-y.p = x.freq • (x.dir-y.dir) + (x.freq-y.freq) • y.dir) := by
    evt [hx, hy]
    rw [smul_sub, sub_smul, Node.freq_smul_dir hx, Node.freq_smul_dir hy,
      sub_add_sub_cancel]
  constructor
  · intro h
    obtain ⟨t, u⟩ := pt_bd.mp h.pt
    have p : K.Bd a (x.p - y.p) := by
      dominance only [e, f, l.mp h.lf, h.dir, dir_bd K hy]
    exact t.prodMk (u.prodMk p)
  · intro h
    have p : K.Bd a (x.p-y.p) := h.snd.snd
    have d : K.Bd a (x.dir-y.dir) := by
      dominance only [e, p, f, freq_lip p, dir_bd K hy]
    have g := l.mpr (by dominance only [f, freq_lip p])
    exact aligned_log.mpr (.prodMk (pt_bd.mpr ⟨h.fst, h.snd.fst⟩) (d.prodMk g))

theorem aligned_dil_iff (hx : Ev x.ok) (hy : Ev y.ok) (hk : Ev (0 < k))
    (m : K.Mag 0 (x.dil k).p) (ha : a < 0) :
    Aligned K a x y ↔ K.Bd a (x.dil k-y.dil k) :=
  (align_dil hx hy hk).symm.trans (aligned_iff
    ((hx.and hk).mono fun h => Node.ok_dil h.1 h.2)
    ((hy.and hk).mono fun h => Node.ok_dil h.1 h.2) m ha)

theorem normalizable (K : Scale) (hx : Ev x.ok) :
    ∃ k : ℋ ℝ, Ev (0 < k) ∧ K.Mag 0 (x.dil k).p :=
  have p := hx.mono fun h => h.pos
  have hk := p.mono inv_pos.mpr
  ⟨_, hk, (dil_mag hk).mpr (by dominance only [p])⟩

/-- Node in the core. -/
structure OpenNode (b : ℋ Slab) (x : ℋ Node) : Prop where
  time : Ev (x.t ∈ b.I)
  near : Near b x.x
  ok : Ev x.ok

namespace OpenNode
variable (hx : OpenNode b x) (sh : Short R b)
include hx

theorem core : Core b x.pt :=
  ⟨hx.time, by simpa only [Node.pt, Ray.event, X.tail_cons] using hx.near⟩

theorem ne : Ev (x.p ≠ 0) := hx.ok.mono Node.ok_iff.mp

include sh

theorem move (ht : Ev (t ∈ b.I)) :
    OpenNode b (flow b.g t x) := by
  refine ⟨ht, ?_, (sh.flow_ne (z := x.z) hx.time ht hx.near hx.ne).mono fun h => Node.ok_iff.mpr h⟩
  simpa only [endpt, Ray.event, X.tail_cons] using!
    (sh.endpt_core (z := x.z) hx.time ht hx.near hx.ne).2

theorem flows (ht : Ev (t ∈ b.I)) : Ev (Ray.Flows b.g 0 x.t t x.z) :=
  (sh.segment (z := x.z) hx.time ht hx.near hx.ne).mono fun h => h.flows

theorem change (hs : Ev (s ∈ b.I)) (ht : Ev (t ∈ b.I)) :
    Ev (flow b.g t (flow b.g s x) = flow b.g t x) := by
  evt [hx.flows sh hs, hx.flows sh ht] with f g
  exact Prod.ext rfl (f.flow_change g)

theorem dil (ht : Ev (t ∈ b.I)) (hk : Ev (0 < k)) :
    Ev (flow b.g t (x.dil k) = (flow b.g t x).dil k) := by
  evt [hx.flows sh ht, hk] with f hk
  exact Prod.ext rfl (f.flow_dil hk)

theorem mag (le : Ev (R.val ≤ K.val)) (ht : Ev (t ∈ b.I))
    (hk : Ev (0 < k)) (m : K.Mag 0 (x.dil k).p) :
    K.Mag 0 ((flow b.g t x).dil k).p :=
  (sh.flow_mag (z := (x.dil k).z) hx.time le ht hx.near m).congr
    ((hx.dil sh ht hk).mono (congrArg Node.p))

variable (le : Ev (R.val ≤ K.val))
include le

/-- Alignment is stable through a short flight, even if its endpoints in time
are being perturbed at the same order. -/
theorem follows (ha : a < 0) (hy : OpenNode b y)
    (hs : Ev (s ∈ b.I)) (ht : Ev (t ∈ b.I))
    (xy : Aligned K a x y) (st : K.Bd a (s - t)) :
    Aligned K a (flow b.g s x) (flow b.g t y) := by
  obtain ⟨k, hk, m⟩ := normalizable K hx.ok
  refine (aligned_dil_iff (hx.move sh hs).ok (hy.move sh ht).ok hk
    (hx.mag sh le hs hk m) ha).mpr ?_
  have d := (aligned_dil_iff hx.ok hy.ok hk m ha).mp xy
  have dp : K.Bd a ((x.dil k).p - (y.dil k).p) := d.snd.snd
  have n : K.Mag 0 (y.dil k).p := by dominance only [dp, m, ha]
  have d' : K.Bd a (flow b.g s (x.dil k) - flow b.g t (y.dil k)) :=
    have input := d.fst.prodMk (st.prodMk d.snd)
    have lip := sh.flow_lip le
      (q := ((x.dil k).t, s, (x.dil k).z))
      (q' := ((y.dil k).t, t, (y.dil k).z))
      ⟨hx.time, hs, hx.near, m⟩ ⟨hy.time, ht, hy.near, n⟩
    st.prodMk (.of_dom (lip.trans input.norm.dom))
  exact d'.congr (((hx.dil sh hs hk).and (hy.dil sh ht hk)).mono fun h => congrArg₂ _ h.1 h.2)

theorem stays (ha : a < 0) (hs : Ev (s ∈ b.I))
    (hb : K.Bd a (s - x.t)) :
    Aligned K a (flow b.g s x) x := by
  have r : Aligned K a x x := by unfold Aligned; simp only [Node.gap_self]; exact .zero
  simpa only [flow_refl] using hx.follows sh le ha hx hs hx.time r hb

theorem freq (hs : Ev (s ∈ b.I)) :
    K.g.Dom (flow b.g s x).freq x.freq ∧ K.g.Dom x.freq (flow b.g s x).freq := by
  obtain ⟨k, hk, m⟩ := normalizable K hx.ok
  have n := hx.mag sh le hs hk m
  rw [dil_mag hk] at m n
  constructor <;> dominance only [m, n, hk]

end OpenNode

/-! ### Markers, sections and transversality -/

namespace Spot

def time (p : Spot) (B : Box) : ℝ := B.y p.x 0

/-- Node at the landing time. -/
def state (p : Spot) (B : Box) : Node :=
  Node.mk (B.y p.x) (B.untangent p.x p.ξ)

def observe (B : Box) (x : Node) : Spot :=
  ⟨B.inv x.pt, B.tangent (B.inv x.pt) x.p⟩

/-- Angle to the generator in momentum. -/
def gap (p : Spot) (B : Box) := B.angle p.x (p.state B).p

/-- Features for marker matching - independent of screen frequency. -/
def label (p : Spot) : X 4 × ℝ := (p.x, Real.log p.τ)

end Spot

abbrev Like (K : Scale) (a : ℝ) (p q : ℋ Spot) :=
  K.Bd a (p.label - q.label)

namespace Like

theorem pos (h : Like K a p q) : K.Bd a (p.x - q.x) :=
  h.fst

theorem symm (h : Like K a p q) : Like K a q p :=
  h.neg.congr (.all (neg_sub ..))

theorem trans {r : ℋ Spot} (h : Like K a p q) (g : Like K a q r) : Like K a p r := by
  simpa only [Like, sub_add_sub_cancel] using h.add g

theorem iff (ha : a < 0) (hp : Ev (p.τ < 0)) (hq : Ev (q.τ < 0)) :
    Like K a p q ↔ K.Bd a (p.x-q.x) ∧ K.g.Dom (p.τ-q.τ) (K.val ^ a * p.τ) := by
  rw [← log_bd_iff ha ((hp.and hq).mono fun h => div_pos_of_neg_of_neg h.1 h.2)]
  exact ⟨fun h => ⟨h.fst, h.snd⟩, fun h => h.1.prodMk h.2⟩

theorem of_close (ha : a < 0) (hp : Ev (p.τ < 0)) {ε : ℋ ℝ}
    (hε : K.Bd a ε) (h : Ev (p.Close ε q)) :
    Like K a p q := by
  simp only [Spot.Close, dist_eq_norm] at h
  obtain ⟨d, t⟩ := Ev.and_iff.mp h
  have r : Ev (|p.τ-q.τ| < |p.τ|) := by dominance only [(hp.mono LT.lt.ne), t, hε, ha]
  have qn : Ev (q.τ < 0) := by
    evt [hp, r]
    rw [abs_of_neg hp, abs_lt] at r
    linarith only [r]
  exact (iff ha hp qn).mpr ⟨by dominance only [d, hε], by dominance only [t, hε]⟩

theorem close (h : Like K a p q) (ha : a < 0) (hp : Ev (p.τ < 0))
    (hq : Ev (q.τ < 0)) {ε : ℋ ℝ}
    (pos : Ev (0 < ε)) (hε : ¬K.Bd a ε) :
    Ev (p.Close ε q) := by
  obtain ⟨d, t⟩ := (iff ha hp hq).mp h
  simp only [Spot.Close, dist_eq_norm]
  exact Ev.and (by dominance only [d, hε, pos]) (by dominance only [t, hε, pos, hp])

end Like

/-- Quantitative transversality condition. -/
abbrev Sharp (K : Scale) (p : ℋ Spot) : Prop := K.g.Dom p.ξ p.τ

/-- A spot in the core, with a qualitatively transverse momentum. -/
structure Head (b : ℋ Slab) (B : ℋ Box) (p : ℋ Spot) : Prop where
  optical : Optical b B p.x
  neg : Ev (p.τ < 0)

structure Match (b : ℋ Slab) (B : ℋ Box) (x : ℋ Node) (p : ℋ Spot) : Prop
    extends Head b B p where
  time : Ev (x.t ∈ b.I)
  trace : Ev (B.traceBack b.g x.t p.x p.ξ = x.z)

theorem tau_dom (K : Scale) (p : ℋ Spot) : K.g.Dom p.τ ‖p.ξ‖ :=
  .of_le (.all ((norm_le_pi_norm p.ξ 0).trans (le_abs_self _)))

namespace Head
variable (hp : Head b B p) (sec : Section R b B)
include hp sec

theorem tangent : Ev (B.tangent p.x (p.state B).p = p.ξ) :=
  sec.tangent_untangent hp.optical hp.neg

theorem low : R.g.Dom p.ξ (p.state B).freq :=
  ((sec.tangent_low hp.optical _).congr (hp.tangent sec)).trans
    (by dominance only [p_dom R (p.state B)])

theorem inv : Ev (B.inv (p.state B).pt = p.x) := by
  evt [sec.valid, hp.optical.dom] with v d
  rw [Spot.state, Node.pt_mk, v.inv_y d]

theorem state : OpenNode b (p.state B) := by
  have e : Ev ((p.state B).freq ≠ 0) := by
    dominance only [hp.low sec, tau_dom R p, hp.neg.mono LT.lt.ne]
  exact ⟨hp.optical.core.1, hp.optical.core.2,
    e.mono fun h => lt_of_le_of_ne (len_nonneg _) (Ne.symm h)⟩

theorem read : Ev (Spot.observe B (p.state B) = p) := by
  evt [hp.inv sec, hp.tangent sec] with i t
  rw [Spot.observe, i, t]

theorem angle :
    R.g.Dom p.ξ (p.state B).freq ∧
    R.g.Dom (p.state B).freq (‖p.ξ‖^2 / p.τ) ∧
    R.g.Dom p.τ (p.gap B ^ 2 * (p.state B).freq) ∧
    R.g.Dom (p.gap B ^ 2 * (p.state B).freq) p.τ := by
  refine ⟨hp.low sec, (freq_dom R _).trans ?_, ?_⟩
  · have h : R.g.Dom (p.state B).p (‖p.ξ‖^2 / p.τ) := sec.untangent_low hp.optical hp.neg
    dominance only [h]
  · unfold Spot.gap
    obtain ⟨_, l, r⟩ := sec.tangent_angle hp.optical (p.state B).p
    have e : Ev (B.tangent p.x (p.state B).p 0 = p.τ) :=
      (hp.tangent sec).mono fun h => congrFun h 0
    constructor <;> dominance only [l, r, e, freq_dom R (p.state B), p_dom R (p.state B)]

variable (le : Ev (R.val ≤ K.val))
include le

theorem sharp_iff : Sharp K p ↔ K.Lo 0 (p.gap B) := by
  unfold Sharp
  obtain ⟨l, u, h, t⟩ := hp.angle sec
  have j := Scale.Lift.of_le le
  constructor
  · intro sp
    dominance only [sp, j.dom u, j.dom h, hp.neg.mono LT.lt.ne]
  · intro g
    dominance only [g, j.dom l, j.dom t]

theorem sharp_ratio (sp : Sharp K p) :
    K.g.Dom p.τ (p.state B).freq ∧ K.g.Dom (p.state B).freq p.τ := by
  unfold Sharp at sp
  obtain ⟨l, u, -⟩ := hp.angle sec
  have j := Scale.Lift.of_le le
  constructor
  · dominance only [j.dom l, tau_dom K p]
  · dominance only [j.dom u, sp]

omit le in
theorem untangent (hk : Ev (0 < k)) :
    Ev (B.untangent p.x (k • p.ξ) = ((p.state B).dil k).p) := by
  have e : Ev (B.tangent p.x (k • (p.state B).p) = k • p.ξ) := by
    evt [sec.tangent_smul hp.optical (p.state B).p (hk.mono LT.lt.le), hp.tangent sec] with a t
    rw [a, t]
  have d : Ev (B.tangent p.x (k • (p.state B).p) 0 < 0) := by
    evt [e, hk, hp.neg] with e hk n
    rw [e]; exact mul_neg_of_pos_of_neg hk n
  evt [e, sec.untangent_tangent hp.optical d] with e i
  rw [← e, i]
  rfl

omit sec le in
theorem output (hk : Ev (0 < k)) (sp : Sharp K p) (m : K.Mag 0 (k*p.τ)) :
    Output K b B p.x (k • p.ξ) := by
  unfold Sharp at sp
  exact ⟨hp.optical, by dominance only [sp, m],
    (hk.and hp.neg).mono fun h => mul_neg_of_pos_of_neg h.1 h.2, m.lo⟩

/-- Lift nearby marker data to aligned nodes (unit momentum assumption not needed). -/
theorem aligned (ha : a < 0) (sp : Sharp K p) (hq : Head b B q)
    (hd : K.Bd a (p.x - q.x))
    (hd' : K.g.Dom (p.ξ - q.ξ) (K.val ^ a * p.τ)) :
    Aligned K a (p.state B) (q.state B) := by
  have d : K.g.Dom (p.τ-q.τ) (K.val ^ a * p.τ) :=
    hd'.coord 0
  have sq : Sharp K q := by
    unfold Sharp at sp ⊢
    dominance only [hd', d, sp, ha]
  obtain ⟨k, hk, m⟩ := normalizable K (hp.state sec).ok
  obtain ⟨l, r⟩ := hp.sharp_ratio sec le sp
  have mp : K.Mag 0 (k*p.τ) := by dominance only [(dil_mag hk).mp m, l, r]
  have mq : K.Mag 0 (k*q.τ) := by dominance only [d, ha, mp]
  have dk : K.Bd a (k • p.ξ - k • q.ξ) := by
    simp only [← smul_sub]
    dominance only [mp, hd']
  let op := hp.output hk sp mp
  let oq := hq.output hk sq mq
  have dp := Scale.Bd.of_dom ((sec.untangent_lip le op oq).trans (hd.prodMk dk).norm.dom)
  have dy := Scale.Bd.of_dom (((Scale.Lift.of_le le).dom
    (sec.y_lip hp.optical.dom hq.optical.dom)).trans hd.norm.dom)
  refine (aligned_dil_iff (hp.state sec).ok (hq.state sec).ok hk m ha).mpr ?_
  have py : K.Bd a ((p.state B).pt - (q.state B).pt) := by
    simpa only [Spot.state, Node.pt_mk] using dy

  obtain ⟨pt, px⟩ := pt_bd.mp py
  have d' := dp.congr (((hp.untangent sec hk).and (hq.untangent sec hk)).mono
    fun h => congrArg₂ (· - ·) h.1 h.2)
  exact pt.prodMk (px.prodMk d')

end Head

derive_ev Aligned, Like, OpenNode, Head, Match

namespace Match
variable (hp : Match b B x p) (sec : Section R b B)
include hp sec

omit sec in
theorem back : Ev (flow b.g x.t (p.state B) = x) :=
  hp.trace.mono fun h => Prod.ext rfl h

theorem node : OpenNode b x := by
  evrw [← hp.back]
  exact (hp.state sec).move sec.toShort hp.time

theorem at_spot : Ev (flow b.g (p.time B) x = p.state B) := by
  have e := (hp.state sec).change sec.toShort hp.time (hp.state sec).time
  evrw [hp.back] at e
  simpa only [flow_refl] using! e

theorem change (ht : Ev (t ∈ b.I)) :
    Match b B (flow b.g t x) p := by
  have e := (hp.state sec).change sec.toShort hp.time ht
  evrw [hp.back] at e
  exact ⟨hp.toHead, ht, e.mono fun e => congrArg Node.z e.symm⟩

variable (le : Ev (R.val ≤ K.val)) (sp : Sharp K p)
include le sp

theorem ratio : K.g.Dom p.τ x.freq ∧ K.g.Dom x.freq p.τ := by
  have f := (hp.state sec).freq sec.toShort le hp.time
  evrw [hp.back] at f
  obtain ⟨l, r⟩ := hp.sharp_ratio sec le sp
  exact ⟨l.trans f.2, f.1.trans r⟩

theorem landing {k : ℋ ℝ} (hk : Ev (0 < k)) (hm : K.Mag 0 (k * p.τ)) :
    Landing K b B x.t (Ray.dil k x.z) p.x (k • p.ξ) := by
  have l := sec.landing_back le hp.time (hp.output hk sp hm)
  evrw [sec.traceBack_smul hp.time hp.optical hp.neg hk, hp.trace] at l
  exact l

theorem normal :
    ∃ k : ℋ ℝ, Ev (0 < k) ∧ K.Mag 0 (k*p.τ) ∧ K.Mag 0 (x.dil k).p := by
  obtain ⟨k, hk, m⟩ := normalizable K (hp.node sec).ok
  obtain ⟨l, r⟩ := hp.ratio sec le sp
  exact ⟨k, hk, by dominance only [l, r, (dil_mag hk).mp m], m⟩

/-- Flight time controlled by optical label difference from marker. -/
theorem span (ht : Ev (t ∈ b.I)) :
    K.g.Dom (t - p.time B) (B.inv (flow b.g t x).pt 0 - p.x 0) := by
  obtain ⟨k, hk, n, _⟩ := hp.normal sec le sp
  have d : K.g.Dom (t-p.time B) (B.inv (flow b.g t (x.dil k)).pt 0 - p.x 0) :=
    sec.span le (hp.landing sec le sp hk n) ht
  evrw [(hp.node sec).dil sec.toShort ht hk] at d
  exact d

theorem unique (hq : Match b B x q) (e : Ev (p.x 0 = q.x 0)) :
    Ev (p = q) := by
  have d := hp.span sec le sp (t := q.time B) (hq.state sec).time
  evrw [hq.at_spot sec, hq.inv sec, e] at d
  have te : Ev (p.time B = q.time B) := by
    simp only [sub_self] at d
    evt [d 1 one_pos] with r
    symm; simpa [sub_eq_zero] using r
  evt [te, hp.at_spot sec, hq.at_spot sec, hp.read sec, hq.read sec] with te s t u v
  rw [← s, te, t, v] at u
  exact u.symm

omit hp sp in
theorem of_landing (hk : Ev (0 < k))
    (h : Landing K b B x.t (Ray.dil k x.z) p.x (k • p.ξ)) :
    Match b B x p ∧ Sharp K p := by
  have neg : Ev (k * p.τ < 0) := h.output.neg
  have lo : K.Lo 0 (k * p.τ) := h.output.lo
  have n : Ev (p.τ < 0) := by
    evt [neg, hk]
    exact neg_of_mul_neg_right neg hk.le
  refine ⟨⟨⟨h.output.toOptical, n⟩, h.time, ?_⟩, ?_⟩
  · evt [sec.back_eq le h, sec.traceBack_smul h.time h.output.toOptical n hk, hk] with e s hk
    rw [s] at e
    have e₁ := congrArg Prod.fst e
    exact Prod.ext e₁
      (smul_right_injective _ hk.ne' (congrArg Prod.snd e))
  · unfold Sharp
    dominance only [lo, h.output.bd, hk]

/-- Perturb node and optical value together; get a sharp match with
control of the new label. -/
theorem seek (hr : Room K b (p.time B))
    (ha : a < 0) (hy : Ev y.ok) (ht : Ev (x.t = y.t))
    (hd : Aligned K a x y) (hu : K.Bd a (u - p.x 0)) :
    ∃ q : ℋ Spot, Match b B y q ∧ Ev (q.x 0 = u) ∧ Like K a p q ∧ Sharp K q := by
  obtain ⟨k, hk, n, m⟩ := hp.normal sec le sp
  have l := hp.landing sec le sp hk n
  have d : K.Bd a (Ray.dil k x.z - Ray.dil k y.z) :=
    ((aligned_dil_iff (hp.node sec).ok hy hk m ha).mp hd).snd
  have d' : K.Bd a (Ray.dil k y.z - Ray.dil k x.z) := d.neg.congr (.all (neg_sub ..))
  obtain ⟨v, w, lw, eu⟩ := sec.perturb le l hr (z' := Ray.dil k y.z) (u := u)
    (by dominance only [d', ha]) (by dominance only [hu, ha])
  let q : ℋ Spot := ⟨v, k⁻¹ • w⟩
  have l' : Landing K b B x.t (Ray.dil k y.z) q.x (k • q.ξ) := by
    have e : Ev (k • q.ξ = w) := hk.mono fun h => smul_inv_smul₀ h.ne' _
    evrw [e]
    exact lw
  obtain ⟨hq, sq⟩ := of_landing (x := y) (p := q) sec le hk (by evrw [← ht]; exact l')
  have f : K.Bd a (p.x 0 - q.x 0) := hu.neg.congr (eu.mono fun e => by
    rw [← e, neg_sub])
  have pair := Scale.Bd.of_dom ((sec.lip le l l').trans (d.prodMk f).norm.dom)
  refine ⟨q, hq, eu, (Like.iff ha hp.neg hq.neg).mpr ⟨pair.fst, ?_⟩, sq⟩
  have b : K.Bd a (k*p.τ - k*q.τ) := pair.snd.coord 0
  simp only [← mul_sub] at b
  dominance only [b, n, hk]

end Match

theorem OpenNode.observe (hx : OpenNode b x) (sec : Section R b B)
    (ht : Ev (t ∈ b.I))
    (ha : Ev (B.angle (B.inv (flow b.g t x).pt) (flow b.g t x).p ≠ 0)) :
    Match b B x (Spot.observe B (flow b.g t x)) ∧
    Ev ((Spot.observe B (flow b.g t x)).time B = t) := by
  let y : ℋ Node := flow b.g t x
  let p : ℋ Spot := Spot.observe B y
  have hy : OpenNode b y := hx.move sec.toShort ht
  obtain ⟨o, e⟩ := sec.inv_optical hy.core
  obtain ⟨n, _, d⟩ := sec.tangent_angle o y.p
  change Ev (B.angle (B.inv y.pt) y.p ≠ 0) at ha
  have ne : Ev (B.tangent (B.inv y.pt) y.p 0 ≠ 0) := by
    dominance only [d, ha, hy.ne]
  have neg : Ev (p.τ < 0) := (n.and ne).mono fun h => lt_of_le_of_ne h.1 h.2
  have r : Ev (p.state B = y) := by
    evt [e, sec.untangent_tangent o (p := y.p) neg] with e m
    simp only [p, Spot.state, Spot.observe, e, m, Node.mk_pt_p]
  refine ⟨⟨⟨o, neg⟩, hx.time, ?_⟩, r.mono (congrArg Node.t)⟩
  change Ev ((flow b.g x.t (p.state B)).z = x.z)
  evrw [r]
  evt [hx.change sec.toShort ht hx.time] with h
  rw [flow_refl] at h
  exact congrArg Node.z h

theorem core_zone {v : ℋ (X 4)} (h : Short R b) (hx : Core b v) : Ev (v ∈ b.zone) := by
  obtain ⟨j, f, d⟩ := hx.2
  evt [hx.1, d, h.radius] with t d r
  exact ⟨t, d.trans (mul_le_of_le_one_left r.1.le f.le)⟩

theorem coord_dist {u v : ℋ (X 4)} (h : Section R b B) (hu : Optical b B u)
    (hv : Optical b B v) :
    R.g.Dom (u-v) ‖B.y u - B.y v‖ := by
  refine (h.inv_lip (core_zone h.toShort hu.core) (core_zone h.toShort hv.core)).congr ?_
  evt [hu.dom, hv.dom, h.valid] with a b v
  rw [v.inv_y a, v.inv_y b]

end Run
end

/-!
## Short cylinders and their optical charts

Basic geometry setup to be used whenever working on one short leg.
A `Cylinder` is a slab with healthy center, of duration comparable to d.
We record geometry of an `Eye`, a host optical box over a cylinder,
and of an `Axis`, which tracks a ruling on its optical axis.
-/

section
namespace Run

open Ep (K)
open Seam Scan

variable [Epoch]

/-- Exponent cost per unit shutter accuracy. -/
def slope : ℝ := Ep.a * Ep.dr

/-- Host slab of width d and with clearance at center. -/
structure Cylinder (R : Region) (c : Clock) (d : ℋ ℝ) (p : ℋ (X 4)) : Prop where
  good : c.Good R
  pos : Ev (0 < d)
  dur : c.D.Mag (-1) d
  safe : Ev (R.safeAt (0.4*c.δ) p)

variable {R : Region} {c : Clock} {d : ℋ ℝ}
variable {p q x : ℋ (X 4)} {t : ℋ ℝ}

namespace Cylinder
variable (h : Cylinder R c d p)
include h

theorem rich : Rich c.S K R.soft (R.slab d p) :=
  Climate.rich' h.good h.dur h.pos h.safe

theorem zone (hq : Ev (q ∈ (R.slab d p).zone)) :
    c.D.Bd (-0.5) (q - p) :=
  c.zone_bd h.dur h.pos hq

theorem within {r : ℝ} (hr : r < 10) (ht : Ev (|t - p 0| ≤ r*d)) :
    Ev (t ∈ (R.slab d p).I) := by
  evt [ht, h.pos] with ht hd
  rw [abs_le] at ht
  have lt := mul_lt_mul_of_pos_right hr hd
  change t ∈ Set.Ioo (p 0 - 10*d) (p 0 + 10*d)
  constructor <;> linarith only [ht, lt]

theorem dur_small (ht : Ev (t ∈ (R.slab d p).I)) :
    c.D.Bd (-1) (t - p 0) := by
  have a : Ev (|t-p 0| ≤ 10*d) := by
    evt [ht]
    obtain ⟨l, r⟩ : t ∈ Set.Ioo (p 0 - 10*d) (p 0 + 10*d) := ht
    rw [abs_le]
    constructor <;> linarith only [l, r]
  dominance only [a, h.dur]

theorem core (ht : Ev (q 0 ∈ (R.slab d p).I))
    (hq : c.D.Bd (-0.6) (q - p)) :
    Core (R.slab d p) q := by
  refine ⟨ht, (1/2), by norm_num, ?_⟩
  change Ev (dist (X.tail q) (X.tail p) ≤ (1/2) * √d)
  simp only [dist_eq_norm, ← X.tail_sub]
  dominance! only [hq.tail, h.dur, h.pos]

theorem center : Core (R.slab d p) p := by
  refine h.core (h.within (by norm_num : (0 : ℝ) < 10) (.all (by simp))) ?_
  simp only [sub_self]
  exact .zero

theorem healthy (hq : Ev (q ∈ (R.slab d p).zone)) : Ev (R.safeAt (0.25*c.δ) q) :=
  h.good.shift h.safe (by norm_num) (h.zone hq) (by norm_num)

theorem weather (hq : Ev (q ∈ (R.slab d p).zone)) : Weather R c.S q :=
  Forecast.weather h.good.scope q (h.healthy hq)

theorem horizon (hq : Ev (q ∈ (R.slab d p).zone)) : Horizon R q :=
  Forecast.horizon h.good.scope q (h.healthy hq)

end Cylinder
end Run
end

section
namespace Clock.Good
open Ep (K)
variable [Epoch] {R : Region} {c : Clock} (h : c.Good R)
include h

theorem report : Forecast R c.δ c.S := h.scope

theorem mono {p : ℋ (X 4)} {a b : ℝ} (hp : Ev (R.safeAt (b*c.δ) p)) (hab : a ≤ b) :
    Ev (R.safeAt (a*c.δ) p) := by
  evt [hp, h.scope.margin.pos] with hp e
  exact hp.mono (mul_le_mul_of_nonneg_right hab e.le)

variable {F : Type} [NormedAddCommGroup F] {x : ℋ F} {a : ℝ}

omit h [Epoch] in
private theorem dropScale {D K' : Scale} (h : K'.Bd 0 D.val) (hx : K'.Bd a x)
    (ha : a < 0) (r : ℝ) : D.Bd r x := by
  refine .of_le ?_
  have p : Ev (1 ≤ D.val) := .all D.one_lt.le
  dominance only [h, hx, ha, p]

theorem drop (hx : K.Bd a x) (ha : a < 0) (r : ℝ) :
    c.D.Bd r x := dropScale h.sub hx ha r

theorem s_le : Ev (c.S.val ≤ c.D.val) := by dominance only [h.domS]
theorem sk_le : Ev (c.S.val ≤ K.val) := by dominance only [h.scope.sub]

end Clock.Good
end

section
namespace Run

open Ep (K)
open Seam Scan

variable [Epoch] {R : Region} {c : Clock}
variable {x : ℋ (X 4)} {t : ℋ ℝ}

section
variable [Cur]
abbrev pole (w : Deck) := w.host.y 0
abbrev stage (R : Region) (c : Clock) (w : Deck) := R.slab c.d (pole w)
abbrev screen (x : X 4) := X.tail (X.tail x)
end

structure Eye (R : Region) (c : Clock) (free : ℋ Bool) (w : ℋ Deck) : Prop where
  good : c.Good R
  safe : Ev (R.safeAt (0.9*c.δ) (pole w))
  ready : Deck.Stage R c.δ c.S free w

variable {w : ℋ Deck} {free : ℋ Bool}

namespace Eye
variable (h : Eye R c free w)
include h

theorem cylinder : Cylinder R c c.d (pole w) :=
  ⟨h.good, c.eventual, c.mag, h.good.mono h.safe (by norm_num)⟩

theorem valid : Ev w.Valid := h.ready.valid

theorem normal :
    Ev (∀ x ∈ w.host.dom, w.host.depth x = 1 ∧ w.host.y x 0 = pole w 0 + x 1) := by
  evt [h.valid, h.ready.bounds.normal] with v n
  rw [v.same]
  exact fun x hx => ⟨(n x hx).1, (n x hx).2.2.1.trans (add_comm ..)⟩

theorem forward (hx : Ev (x ∈ w.host.dom)) : Ev (x ∈ w.dom) := by
  evt [hx, h.valid] with hx v
  rwa [← v.same]

theorem cover (hx : Ev (x ∈ (stage R c w).zone)) :
    Ev (x ∈ w.host.patch) := by
  have e : Ev (‖x-pole w‖ ≤ c.S.val⁻¹) := by
    dominance only [h.cylinder.zone hx, h.good.domS]
  evt [e, h.ready.cover] with e t
  exact (t (show x ∈ Metric.closedBall _ _ by rwa [Metric.mem_closedBall, dist_eq_norm])).1

theorem sec : Section c.S (stage R c w) w.host := by
  refine ⟨h.cylinder.rich.toShort, h.valid.mono (·.host), ?_,
    h.normal.mono (fun n x d => (n x d).1), ?_,
    h.normal.mono (fun n => ⟨_, fun x d => (n x d).2⟩),
    Ev.forall_iff.mpr (fun _ => Ev.imp_iff.mpr h.cover), ?_,
    fun hx => h.ready.easy.jac _ (h.forward hx),
    fun hx => h.ready.easy.inv _ (h.forward hx),
    fun hx => h.ready.easy.djac _ (h.forward hx)⟩
  · evt [h.valid] with v
    rw [v.same]
    exact v.convex
  · evt [h.valid] with v
    rw [v.same]
    exact v.straight
  · evt [h.ready.host] with m
    rw [m.1]; exact fun _ _ => rfl

theorem optical_zero : Optical (stage R c w) w.host 0 := by
  refine ⟨?_, h.cylinder.center⟩
  evt [h.valid, h.ready.room] with v r
  rw [v.same]
  exact r (Metric.mem_closedBall_self (inv_nonneg.mpr c.S.pos.le))

theorem time (hx : Ev (x ∈ w.host.dom)) :
    Ev (w.host.y x 0 = pole w 0 + x 1) :=
  (h.normal.and hx).mono fun y => (y.1 _ y.2).2

theorem dom (hx : c.D.Bd (-0.5) x) : Ev (x ∈ w.host.dom) := by
  have e : Ev (‖x‖ ≤ c.S.val⁻¹) := by dominance only [hx, h.good.domS]
  evt [e, h.valid, h.ready.room] with e v r
  rw [v.same]
  exact r (by simpa using e)

theorem optical (hx : c.D.Bd (-0.6) x)
    (ht : Ev (w.host.y x 0 ∈ (stage R c w).I)) :
    Optical (stage R c w) w.host x := by
  have d := h.dom (hx.mono (by norm_num))
  exact ⟨d, h.cylinder.core ht (.of_dom
    ((h.good.sd.dom (h.sec.y_lip d h.optical_zero.dom)).trans
    (by simpa only [sub_zero] using hx.norm.dom)))⟩

theorem small (hx : Optical (stage R c w) w.host x) :
    c.D.Bd (-0.5) x := by
  have d := h.good.sd.dom (coord_dist h.sec hx h.optical_zero)
  simp only [sub_zero] at d
  exact .of_dom (d.trans (h.cylinder.zone
    (core_zone h.sec.toShort hx.core)).norm.dom)

theorem gen_near (hx : Optical (stage R c w) w.host x) :
    c.D.Bd (-0.5) (w.host.genDir x - w.host.genDir 0) := by
  have d := h.good.sd.dom (h.sec.gen_lip hx h.optical_zero)
  simp only [sub_zero] at d
  exact .of_dom (d.trans (h.small hx).norm.dom)

theorem room (ht : Ev (|t - pole w 0| ≤ 8*c.d)) :
    Room K (stage R c w) t := by
  refine ⟨c.d, h.good.d_mag.lo, ?_⟩
  evt [ht, c.eventual] with ht p
  rw [abs_le] at ht
  refine ⟨p, fun u ⟨l, r⟩ => ?_⟩
  change u ∈ Set.Ioo (pole w 0 - 10*c.d) (pole w 0 + 10*c.d)
  constructor <;> linarith only [l, r, ht, p]

end Eye

/-- True deck through ruling l near time s. -/
structure Axis (R : Region) (c : Clock) (w : ℋ Deck) (l : ℋ Ruling)
    (s : ℋ ℝ) : Prop where
  eye : Eye R c false w
  rule : Ev (l ∈ R.rulings)
  covers : Ev ((stage R c w).I ⊆ l.times)
  time : Ev (pole w 0 = s)
  tracks : Opt.Tracks l s w.host

variable {l : ℋ Ruling} {s : ℋ ℝ}

theorem slope_pos : 0 < slope := toll_pos
theorem slope_mag : K.Mag (-slope) Ep.shutter := shutter_mag

private theorem base' (hw : Deck.Stage R c.δ c.S free w) (h : Opt.Tracks l s w.host) :
    K.Bd (-slope) (pole w - l.pt s) ∧
    K.Bd (-slope) (w.host.genDir 0 - l.dir s) := by
  have d : Ev (0 ∈ w.host.dom) := by
    evt [hw.valid, hw.room] with v r
    rw [v.same]
    exact r (Metric.mem_closedBall_self (inv_nonneg.mpr c.S.pos.le))
  obtain ⟨a, b⟩ := h 0 d (.all ⟨rfl, rfl⟩)
  simp only [Pi.zero_apply, zero_add] at a b
  exact ⟨.of_dom (a.trans slope_mag.bd.dom), .of_dom (b.trans slope_mag.bd.dom)⟩

theorem axis (g : c.Good R) (h : Situated R c.δ c.S l s w)
    (hl : Ev (l ∈ R.rulings)) (hp : Ev (R.safeAt (0.95*c.δ) (l.pt s))) :
    Axis R c w l s := by
  have e := g.drop (base' h.stage h.tracks).1 (neg_neg_of_pos slope_pos) (-1)
  have eye : Eye R c false w :=
    ⟨g, g.shift hp (by norm_num) e (by norm_num), h.stage⟩
  refine ⟨eye, hl, ?_, h.base, h.tracks⟩
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
  have d := eye.cylinder.dur_small ht
  have f : Ev (|t-pole w 0| ≤ c.S.val⁻¹) := by dominance only [d, g.domS]
  evt [h.around, h.base, f] with a b f
  apply a; rw [← b]; constructor <;> linarith only [abs_le.mp f]

theorem axis_at (g : c.Good R) {a : ℋ Atlas} (ha : Atlas.Good R c.δ c.S a)
    (hl : Ev (l ∈ R.rulings)) (hs : Ev (s ∈ l.times))
    (hp : Ev (R.safeAt (0.95*c.δ) (l.pt s))) :
    Axis R c (a.cross l s) l s :=
  axis g (ha.cross l s hl hs (g.mono hp (by norm_num))) hl hp

def spoke (w : Deck) (t : ℝ) : X 4 :=
  X.cons 0 (X.cons (t-w.host.y 0 0) 0)

omit [Epoch] in
theorem spoke_time (w : Deck) (t : ℝ) :
    w.host.y 0 0 + spoke w t 1 = t := by
  change w.host.y 0 0 + (t-w.host.y 0 0) = _
  exact add_sub_cancel ..

omit [Epoch] in
theorem spoke_screen (w : Deck) (t : ℝ) : screen (spoke w t) = 0 := by
  simp only [screen, spoke, X.tail_cons]

omit [Epoch] in
theorem spoke_size (w : Deck) (t : ℝ) : ‖spoke w t‖ = |t-w.host.y 0 0| := by
  simp [spoke, X.norm_cons]

omit [Epoch] in
theorem x_size (x : X 4) : ‖x‖ = max |x 0| (max |x 1| ‖screen x‖) :=
  have a := X.norm_cons (x 0) (X.tail x)
  have b := X.norm_cons (X.tail x 0) (X.tail (X.tail x))
  by
    rw [X.cons_tail] at a b
    rw [a, b]; rfl

namespace Axis
variable (h : Axis R c w l s)
include h

theorem base :
    K.Bd (-slope) (pole w - l.pt s) ∧
    K.Bd (-slope) (w.host.genDir 0 - l.dir s) :=
  base' h.eye.ready h.tracks

theorem spoke_bd (ht : Ev (t ∈ (stage R c w).I)) :
    c.D.Bd (-1) (spoke w t) := by
  intro b hb
  simpa only [spoke_size, pole, Real.norm_eq_abs] using h.eye.cylinder.dur_small ht b hb

theorem spoke_optical (ht : Ev (t ∈ (stage R c w).I)) :
    Optical (stage R c w) w.host (spoke w t) := by
  apply h.eye.optical ((h.spoke_bd ht).mono (by norm_num))
  evt [h.eye.time (h.eye.dom ((h.spoke_bd ht).mono (by norm_num))), ht] with e ht
  rw [e, spoke_time]
  exact ht

theorem spoke_gap (ht : Ev (t ∈ (stage R c w).I)) :
    K.Bd (-slope) (w.host.y (spoke w t) - l.pt t) ∧
    K.Bd (-slope) (w.host.genDir (spoke w t) - l.dir t) := by
  have d := h.tracks (spoke w t) (h.spoke_optical ht).dom (.all ⟨rfl, spoke_screen ..⟩)
  have e : Ev (spoke w t 1+s=t) := by
    evt [h.time] with a
    rw [← a, add_comm, spoke_time]
  evrw [e] at d
  exact ⟨.of_dom (d.1.trans slope_mag.bd.dom), .of_dom (d.2.trans slope_mag.bd.dom)⟩

theorem line (ht : Ev (t ∈ (stage R c w).I)) : c.D.Bd (-1) (l.pt t - pole w) := by
  have d := h.eye.good.sd.dom
    (h.eye.sec.y_lip (h.spoke_optical ht).dom h.eye.optical_zero.dom)
  simp only [sub_zero] at d
  have b : c.D.Bd (-1) (w.host.y (spoke w t) - pole w) :=
    .of_dom (d.trans (h.spoke_bd ht).norm.dom)
  simpa only [sub_sub_sub_cancel_left] using
    b.sub (h.eye.good.drop (h.spoke_gap ht).1 (neg_neg_of_pos slope_pos) _)

/-- Small optical and screen coordinates ⇒ near the ruling
in both position and generator direction. -/
theorem cone (hx : Optical (stage R c w) w.host x)
    (hu : K.Bd (-0.1*slope) (x 0)) (hy : K.Bd (-0.1*slope) (screen x)) :
    K.Bd (-0.1*slope) (w.host.y x - l.pt (w.host.y x 0)) ∧
    K.Bd (-0.1*slope) (w.host.genDir x - l.dir (w.host.y x 0)) := by
  have ht := hx.core.1
  have o := h.spoke_optical ht
  have d : K.Bd (-0.1*slope) (x-spoke w (w.host.y x 0)) := by
    intro b hb
    evt [h.eye.time hx.dom, hu b hb, hy b hb] with e u y
    rw [x_size, Pi.sub_apply, Pi.sub_apply]
    have z t : spoke w t 0 = 0 := rfl
    have r : x 1 = spoke w (w.host.y x 0) 1 :=
      add_left_cancel (e.symm.trans (spoke_time ..).symm)
    have g t : screen (x-spoke w t) = screen x := by
      simp only [screen, X.tail_sub, spoke, X.tail_cons, sub_zero]
    rw [z, sub_zero, r, sub_self, abs_zero, g]
    exact max_le u (max_le (Real.rpow_nonneg K.pos.le _) y)
  obtain ⟨p, q⟩ := h.spoke_gap ht
  have u := h.eye.good.sk.dom (h.eye.sec.y_lip hx.dom o.dom)
  have v := h.eye.good.sk.dom (h.eye.sec.gen_lip hx o)
  have le : -slope ≤ -0.1*slope := by price only [slope_pos]
  constructor
  · simpa only [sub_add_sub_cancel] using
      (Scale.Bd.of_dom (u.trans d.norm.dom)).add (p.mono le)
  · simpa only [sub_add_sub_cancel] using
      (Scale.Bd.of_dom (v.trans d.norm.dom)).add (q.mono le)

theorem at_s : Ev (s ∈ (stage R c w).I) := by
  evrw [← h.time]
  exact h.eye.cylinder.center.1

theorem unique {j : ℋ Ruling} {t : ℋ ℝ} {a : ℝ}
    (hj : Ev (j ∈ R.rulings)) (ht : Ev (t ∈ j.times))
    (d : c.D.Bd a (j.pt t - pole w)) (ha : a < 0) : Ev (l = j) := by
  by_contra n
  have b := h.line h.at_s
  have lo := h.eye.good.sd.lo (h.eye.good.report.isolated h.rule hj
    ((h.covers.and h.at_s).mono fun h => h.1 h.2) ht (Ev.not_iff.mpr n)
    (h.eye.good.shift h.eye.safe (by norm_num) b (by norm_num)))
  have e : Ev (l.pt s-j.pt t = (l.pt s-pole w) - (j.pt t-pole w)) :=
    .all (by intro; rw [sub_sub_sub_cancel_right])
  dominance only [lo, b, d, e, ha]

end Axis

theorem witness {r : ℋ ℝ} (hp : Ev (¬Away R.rulings r x)) :
    ∃ (j : ℋ Ruling) (t : ℋ ℝ), Ev (j ∈ R.rulings) ∧ Ev (t ∈ j.times) ∧
      Ev (‖x-j.pt t‖ ≤ r) := by
  have e : Ev (∃ j t, j ∈ R.rulings ∧ t ∈ j.times ∧ ‖x-j.pt t‖ ≤ r) := by
    evt [hp]
    unfold Away at hp
    push Not at hp
    obtain ⟨j, hj, t, ht, d⟩ := hp
    exact ⟨j, t, hj, ht, by simpa only [← dist_eq_norm] using d.le⟩
  simpa only [Ev.exists_iff, Ev.and_iff] using e

namespace Axis
variable (h : Axis R c w l s)
include h

/-- Near any ruling point ⇒ near the chart axis. -/
theorem snap (hx : Optical (stage R c w) w.host x)
    (ht : Ev (|w.host.y x 0 - s| ≤ 8*c.d)) {r : ℋ ℝ} (hr : c.D.Bd (-2) r)
    (hp : Ev (¬Away R.rulings r (w.host.y x))) :
    c.S.g.Dom (x 0) (|r| + √Ep.shutter) ∧
    c.S.g.Dom (screen x) (|r| + √Ep.shutter) := by
  obtain ⟨j, t, hj, hjt, d⟩ := witness hp
  have small : Ev (r ≤ c.d) := by dominance only [hr, c.mag, c.eventual]
  have bt : Ev (t ∈ (stage R c w).I) := by
    apply h.eye.cylinder.within (show (9 : ℝ) < 10 by norm_num)
    evt [ht, d, h.time, small] with ht d e small
    have u : |w.host.y x 0 - t| ≤ c.d :=
      (norm_le_pi_norm (w.host.y x-j.pt t) 0).trans (d.trans small)
    rw [e, abs_le]
    constructor <;> linarith only [abs_le.mp u, abs_le.mp ht]
  have z := h.eye.cylinder.zone (core_zone h.eye.sec.toShort hx.core)
  have b : c.D.Bd (-0.5) (w.host.y x - j.pt t) := by dominance only [d, hr]
  have eq := h.unique hj hjt
    (a := -0.5) (by simpa using z.sub b) (by norm_num)
  evrw [← eq] at d
  have e : Ev (‖w.host.y (spoke w t) - l.pt t‖ ≤ √Ep.shutter) := by
    have p : Ev (0 < Ep.shutter) := .all shutter_pos
    dominance only [p, (h.spoke_gap bt).1, slope_mag, slope_pos]
  have b : c.S.g.Dom ‖w.host.y x - w.host.y (spoke w t)‖ (|r| + √Ep.shutter) := by
    refine .of_le ?_
    evt [e, d]
    rw [norm_norm]
    rw [← sub_sub_sub_cancel_right _ _ (l.pt t)]
    exact (norm_sub_le ..).trans
      ((add_le_add (d.trans (le_abs_self _)) e).trans (le_abs_self _))
  have dx := (coord_dist h.eye.sec hx (h.spoke_optical bt)).trans b
  constructor
  · have u : c.S.g.Dom (x 0 - spoke w t 0) _ := dx.coord 0
    simpa [spoke] using u
  · simpa only [screen, X.tail_sub, spoke, X.tail_cons, sub_zero] using dx.tail.tail

end Axis

end Run
end

/-!
## Comparing short glides on the host and the coarse scene

To verify the coarse `Glide` relation for a short move,
follow the coarse ray in the short cylinder
(it stays by the regular ray bounds), comparing with the host flow.
We can normalize momenta at scale c.S by homogeneity.
At each point we have the RHS discrepancy (`delta_rhs` from the
first jet discrepancy). Pulling the coarse ray to the final time
by host flow, the derivative is the RHS discrepancy acted on by
the host flow Jacobian, so this gives the desired comparison by MVT.
-/

namespace Run
open Ep (K)
open Scan Seam

variable [Epoch] {R : Region} {c : Clock} {d : ℋ ℝ} {p : ℋ (X 4)}
  {x : ℋ Node} {t : ℋ ℝ}

section
omit [Epoch]
variable {G H : ℋ (X 4 → Mat 4)} {r : ℋ ℝ}

private theorem apply_bd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ℋ (E →L[ℝ] F)} {v : ℋ E} {a : ℝ} (l : K.Bd 0 L) (m : K.Bd a v) :
    K.Bd a (L v) := by
  have e : Ev (‖L v‖ ≤ ‖L‖ * ‖v‖) := .all (L.le_opNorm v)
  dominance! only [l, m, e]

private theorem path_bd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (ℝ → F)} {I : ℋ (Set ℝ)} {s t : ℋ ℝ} {a : ℝ}
    (c : Ev (Convex ℝ I)) (hs : Ev (s ∈ I)) (ht : Ev (t ∈ I))
    (d : Ev (|t-s| ≤ 1))
    (h : ∀ r : ℋ ℝ, Ev (r ∈ I) → Ev (DifferentiableAt ℝ f r) ∧ K.Bd a (deriv f r)) :
    K.Bd a (f t - f s) := by
  intro b hb
  have m : Ev (∀ r ∈ I, DifferentiableAt ℝ f r ∧ ‖deriv f r‖ ≤ K.val ^ b) :=
    Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => (h r hr).1.and ((h r hr).2 b hb)
  evt [m, c, hs, ht, d]
  exact (c.norm_image_sub_le_of_norm_deriv_le (fun r hr => (m r hr).1)
    (fun r hr => (m r hr).2) hs ht).trans
      (mul_le_of_le_one_right (Real.rpow_nonneg K.pos.le _) d)

private theorem split_tape (e : K.g.Dom (tape 1 G p - tape 1 H p) r) :
    K.g.Dom (G p - H p) r ∧ K.g.Dom (fderiv ℝ G p - fderiv ℝ H p) r := by
  exact ⟨e.coord ⟨[], by simp⟩, .of_columns fun i => e.coord ⟨[i], by simp⟩⟩

private theorem delta_rhs (g : Ev (Ray.Good G 0 x.t x.z))
    (h : Ev (Ray.Good H 0 x.t x.z))
    (gs : K.g.Dom (Ray.size G x.pt) 1) (hs : K.g.Dom (Ray.size H x.pt) 1)
    (e : K.g.Dom (tape 1 G x.pt - tape 1 H x.pt) r)
    (m : K.Mag 0 x.p) :
    K.g.Dom (Ray.rhs G 0 x.t x.z - Ray.rhs H 0 x.t x.z) r := by
  obtain ⟨a, b, _⟩ := Ray.dom_of_size (g.mono fun h => h.metric) gs
  obtain ⟨u, v, _⟩ := Ray.dom_of_size (h.mono fun h => h.metric) hs
  obtain ⟨d, j⟩ := split_tape e
  have bd := Scale.Bd.zero_iff.mp m.bd
  have lo : K.g.Dom (1 : ℋ ℝ) ‖x.p‖ := by dominance only [m]
  have dd : K.g.Dom (x.p - x.p) r := by simp only [sub_self]; exact .zero
  refine (Gauge.Twin.rhsJet (.pair a.bd u.bd d) a u
    (.pair bd bd dd) lo lo (.pair b v j)).diff.congr ?_
  evt [g, h]
  rw [g.rhs_eq, h.rhs_eq, fderiv_zero]
  rfl

end

namespace Cylinder

local notation "G" => R.scene.g
local notation "H" => Slab.g (R.slab d x.pt)
local notation "b" => (R.slab d x.pt)

variable (h : Cylinder R c d x.pt) (hx : Ev x.ok)
include h hx

private theorem scene_flows (t : ℋ ℝ) : Ev (Ray.Flows G 0 x.t t x.z) := by
  obtain ⟨_, g⟩ := h.good.report.regular
  evt [hx, g]
  exact flows g hx _

private theorem scene_stays (ht : Ev (t ∈ (b).I)) :
    Aligned c.D (-1) x (flow G t x) := by
  obtain ⟨C, g⟩ := h.good.report.regular
  obtain ⟨A, pos, B⟩ := flow_bound C
  have e : Ev (0 ≤ x.gap (flow G t x)) := .all Node.gap_nonneg
  have u := (g.and hx).mono fun k => B k.1 k.2 t
  have s : c.D.Bd (-1) (t-x.t) := h.dur_small ht
  unfold Aligned
  dominance only [e, u, s, pos]

private theorem scene_node (ht : Ev (t ∈ (b).I)) :
    OpenNode b (flow G t x) := by
  obtain ⟨C, g⟩ := h.good.report.regular
  have a := h.core (q := (flow G t x).pt) ht ((h.scene_stays hx ht).symm.pt.mono (by norm_num))
  exact ⟨ht, by simpa only [Node.pt, Ray.event, X.tail_cons] using a.2,
    (g.and hx).mono fun k => flow_ok k.1 k.2⟩

variable (m : c.S.Mag 0 x.p)
include m

private theorem scene_mag (ht : Ev (t ∈ (b).I)) :
    c.S.Mag 0 (flow G t x).p := by
  have s : Aligned c.S (-1) x (flow G t x) :=
    Clock.Good.dropScale h.good.domS (h.scene_stays hx ht) (by norm_num) _
  have dd : c.S.Bd (-1) (x.p-(flow G t x).p) :=
    ((aligned_iff hx (h.scene_node hx ht).ok m (by norm_num)).mp s).snd.snd
  dominance only [dd, m]

private theorem rhs (ht : Ev (t ∈ (b).I)) :
    K.Bd (-slope) (Ray.rhs G 0 t (flow G t x).z - Ray.rhs H 0 t (flow G t x).z) := by
  have n := h.scene_node hx ht
  have zone := core_zone h.rich.toShort n.core
  have s := h.good.sk.bd (h.rich.size _ zone)
  exact .of_dom (delta_rhs (x := flow G t x)
    ((h.scene_flows hx t).mono (·.good))
    ((n.flows h.rich.toShort ht).mono (·.start))
    (Ray.dom_of_regular h.good.report.regular _).2 (Scale.Bd.zero_iff.mp s)
    (h.horizon zone).shadow.dom
    (h.good.sk.mag (h.scene_mag hx m ht)))

omit m in
private theorem deriv_flight {u : ℋ ℝ} (hu : Ev (u ∈ (b).I)) (ht : Ev (t ∈ (b).I)) :
    Ev (HasDerivAt (fun r => (b).flow (r, t, (flow G r x).z))
      (fderiv ℝ (b).flow (u, t, (flow G u x).z)
        (0, 0, Ray.rhs G 0 u (flow G u x).z - Ray.rhs H 0 u (flow G u x).z)) u) := by
  have n := h.scene_node hx hu
  evt [h.scene_flows hx u, n.flows h.rich.toShort ht,
    h.rich.flow_smooth (z := (flow G u x).z) hu ht n.near n.ne] with f g s
  change Ray.Flows H 0 u t (flow G u x).z at g
  have i : HasDerivAt (fun r => (r, t, (flow G r x).z)) (1, 0, Ray.rhs G 0 u (flow G u x).z) u :=
    (hasDerivAt_id u).prodMk ((hasDerivAt_const u t).prodMk f.hasDerivAt)
  have j := HasFDerivAt.comp_hasDerivAt u
    (s.differentiableAt (by simp)).hasFDerivAt i
  unfold Slab.flow at j ⊢
  rw [g.fderiv_all, one_smul] at j
  rw [g.fderiv_all, zero_smul ℝ (Ray.rhs H 0 u _), sub_zero]
  exact j

private theorem leg {u : ℋ ℝ} (hu : Ev (u ∈ (b).I)) (ht : Ev (t ∈ (b).I)) :
    Ev (DifferentiableAt ℝ (fun r => (b).flow (r, t, (flow G r x).z)) u) ∧
    K.Bd (-slope) (deriv (fun r => (b).flow (r, t, (flow G r x).z)) u) := by
  have n := h.scene_node hx hu
  have l := h.good.sk.bd (h.rich.flow_low hu ht n.near (h.scene_mag hx m hu)).1
  have z : K.Bd (-slope) (fun [_] => (0 : ℝ)) := .zero
  have r := z.prodMk (z.prodMk (h.rhs hx m hu))
  have j := h.deriv_flight hx hu ht
  refine ⟨j.mono (·.differentiableAt), ?_⟩
  evrw [j.mono (·.deriv)]
  exact apply_bd l r

omit m in
theorem host_center : OpenNode b x :=
  ⟨h.center.1, by simpa only [Node.pt, Ray.event, X.tail_cons] using h.center.2, hx⟩

private theorem align_normal (ht : Ev (t ∈ (b).I)) :
    Aligned K (-slope) (flow G t x) (flow H t x) := by
  refine (aligned_iff (h.scene_node hx ht).ok ((h.host_center hx).move h.rich.toShort ht).ok
    (h.good.sk.mag (h.scene_mag hx m ht)) (neg_neg_of_pos slope_pos)).mpr ?_
  have d : c.D.Bd (-1) (t-x.t) := h.dur_small ht
  have d' := path_bd (f := fun r => (b).flow (r, t, (flow G r x).z))
    (s := x.t) (I := (b).I) (.all fun [_] => convex_Ioo _ _) h.center.1 ht
    (by simpa only [Real.rpow_zero, Real.norm_eq_abs] using d 0 (by norm_num))
    (fun _ hu => h.leg hx m hu ht)
  simp only [flow_refl, Slab.flow, Ray.flow_self] at d'
  exact .prodMk (show K.Bd (-slope) (t-t) by simp only [sub_self]; exact .zero) d'

omit m

theorem align (ht : Ev (t ∈ (b).I)) :
    Aligned K (-slope) (flow G t x) (flow H t x) := by
  obtain ⟨k, hk, m⟩ := normalizable c.S hx
  have e := h.host_center hx
  apply (align_dil (h.scene_node hx ht).ok (e.move h.rich.toShort ht).ok hk).mp
  have f : Ev ((flow G t x).dil k = flow G t (x.dil k)) := by
    obtain ⟨_, g⟩ := h.good.report.regular
    evt [g, hx, hk]
    exact (flow_dil g hx hk).symm
  evrw [f, ←e.dil h.rich.toShort ht hk]
  exact align_normal (x := x.dil k) h
    ((hx.and hk).mono fun h => Node.ok_dil h.1 h.2) m ht

theorem scene_zone (ht : Ev (t ∈ (b).I)) :
    Ev ((flow G t x).pt ∈ R.scene.zone) :=
  (h.horizon (core_zone h.rich.toShort (h.scene_node hx ht).core)).zone

end Cylinder

theorem fuzz_mag : K.Mag (-(0.01*slope)) fuzz := fuzz.mag

variable {ε : ℋ ℝ} (g : c.Good R)
include g

theorem glide {y : ℋ Node} (hs : Ev (R.safeAt (0.4*c.δ) x.pt))
    (hp : Ev x.ok) (hq : Ev y.ok)
    (ht : Ev (|y.t-x.t| ≤ 100*c.d))
    (hg : Aligned K (-(0.02*slope)) (flow (ER.tensor R.host) y.t x) y)
    (he : Ev (fuzz ≤ ε)) (hf : Ev (-ε ≤ y.t-x.t)) :
    Ev (Glide R.scene ε x y) := by
  have h : Cylinder R c (100*c.d) x.pt :=
    ⟨g, .all (mul_pos (by norm_num) c.pos), by dominance only [c.mag], hs⟩
  have t := h.within (by norm_num : (1 : ℝ) < 10)
    (t := y.t) (by simpa only [one_mul] using! ht)
  have e : Aligned K (-(0.02*slope)) (flow R.scene.g y.t x) y :=
    Aligned.trans ((h.align hp t).mono (by price only [slope_pos])) hg
  have zone : Ev (∀ u ∈ Set.uIcc x.t y.t, (flow R.scene.g u x).pt ∈ R.scene.zone) := by
    refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => h.scene_zone hp ?_
    evt [hu, t, h.center.1, h.rich.interval] with hu t s i
    exact i.uIcc_subset s t hu
  have short : Ev (|y.t-x.t| ≤ 1) := by dominance only [c.mag, ht]
  have far : Ev (|(flow R.scene.g y.t x).gap y| ≤ fuzz) := by
    dominance only [e, slope_pos, fuzz_mag, fuzz.pos]
  evt [hp, hq, hf, short, zone, far, he, fuzz.pos] with p q f s z d h n
  exact ⟨p, q, f, le_of_abs_le s, (le_of_abs_le d).trans h,
    fun u hu => ⟨_, z u hu, by rw [dist_self]; exact n.le.trans h⟩⟩

/-! ### Glides in a wave tube -/

variable {k : Shape} {a : ℋ (Atom R k)}
    {q : ℋ (X 4)}

abbrev posed [Cur] (a : Atom R k) (x : X 4) : Node :=
  Node.mk x (a.M • X.tail (WKB.cov a.φ x))

variable (ha : Ev (R.safeAt (0.5*c.δ) a.pt)) (hp : Ev (0 < a.M))
    (hx : Ev (q ∈ (a.lot c.d).tube))
include ha hp hx

theorem tube_start :
    ∃ z : ℋ Node, Ev (z.t = a.s) ∧
      OpenNode (R.slab c.d a.pt) z ∧
      Aligned K (-(0.02*slope)) a.node z ∧
      Ev (flow (ER.tensor R.host) (q 0) z = posed a q) := by
  obtain ⟨ht, e⟩ := Ev.and_iff.mp hx
  obtain ⟨y, e⟩ := Ev.exists_iff.mp e
  obtain ⟨hy, e⟩ := Ev.and_iff.mp e
  have l := g.lot ha hp
  let z : ℋ Node := (a.s, y, a.z.2)
  refine ⟨z, .all rfl, ⟨l.seam, l.label_near hy, hp⟩, ?_, ?_⟩
  · have r := g.scope.price
    change slope ≤ R.mesh/10000 at r
    refine Aligned.symm (Scale.Bd.mono ?_ (show -R.mesh ≤ _ by price only [r, slope_pos]))
    exact aligned_log.mpr (.prodMk (pt_bd.mpr
      ⟨Scale.Bd.zero.congr (.all (sub_self _).symm), R.box_cost hy⟩)
      (Scale.Bd.zero.congr (.all (sub_self _).symm)))
  · let v : ℋ Node := (a.s, y, a.p)
    have ov : OpenNode (a.lot c.d).b v :=
      ⟨l.seam, l.label_near hy, l.p_ne.mono fun h => Node.ok_iff.mpr h⟩
    have f := ov.dil l.toShort ht hp
    have t := l.cov_endpt (z := v.z) l.seam ht ov.near ov.ne
    evt [f, t, e, hp]
    let G := (a.lot c.d).b.g
    have eq : v.dil a.M = z :=
      Prod.ext rfl (Prod.ext rfl (smul_inv_smul₀ hp.ne' _))
    change endpt G a.s v.z (q 0) = q at e
    erw [e] at t
    rw [← eq]
    change flow (a.lot c.d).b.g _ _ = _
    rw [f]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · have u := congrArg X.tail e
      simp only [endpt, Ray.event, X.tail_cons] at u
      exact u
    · change _ = a.M • X.tail (cov (a.lot c.d).b.g (a.lot c.d).s v.z.2 q)
      rw [t, Ray.cov, X.tail_cons]
      rfl

theorem both (he : Ev (fuzz ≤ ε)) :
    (Ev (-ε ≤ q 0 - a.s) → Ev (Glide R.scene ε a.node (posed a q))) ∧
    (Ev (-ε ≤ a.s - q 0) → Ev (Glide R.scene ε (posed a q) a.node)) := by
  have l := g.lot ha hp
  obtain ⟨z, t, o, d, e⟩ := tube_start g ha hp hx
  change OpenNode (a.lot c.d).b z at o
  change Ev (flow (a.lot c.d).b.g _ _ = _) at e
  have ht := (Ev.and_iff.mp hx).1
  have oq : OpenNode (a.lot c.d).b (posed a q) := by
    evrw [←e]; exact o.move l.toShort ht
  have oa : OpenNode (a.lot c.d).b a.node :=
    ⟨l.seam, l.label_near Clock.Good.lot_center, hp⟩
  have a_safe := g.mono ha (show (0.4 : ℝ) ≤ _ by norm_num)
  have q_safe : Ev (R.safeAt (0.4*c.δ) (posed a q).pt) := by
    simp only [posed, Node.pt_mk]
    exact g.shift ha (by norm_num) (g.tube_dist ha hp hx) (by norm_num)
  have dur : Ev (|q 0 - a.s| ≤ 100*c.d) := by
    evt [ht]
    obtain ⟨u, v⟩ : q 0 ∈ Set.Ioo (a.s-10*c.d) (a.s+10*c.d) := ht
    rw [abs_le]
    constructor <;> linarith only [u, v]
  constructor
  · refine glide (x := a.node) (y := posed a q) g a_safe hp oq.ok dur ?_ he
    change Aligned K _ (flow (a.lot c.d).b.g (q 0) a.node) _
    evrw [← e]
    exact oa.follows l.toShort l.r_le_k (by price only [slope_pos]) o ht ht d
      (by simp only [sub_self]; exact .zero)
  · refine glide (x := posed a q) (y := a.node) g q_safe oq.ok hp ?_ ?_ he
    · exact dur.mono fun h => (abs_sub_comm a.s (q 0)).trans_le h
    · have eq := o.change l.toShort ht o.time
      simp only [flow_refl] at eq
      evrw [e, t] at eq
      change Aligned K _ (flow (a.lot c.d).b.g a.s _) _
      evrw [eq]
      exact d.symm

end Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
