module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.South
import Mathlib.Algebra.Order.Ring.Star
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Lace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Localization
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Microlocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPinnedPristine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Short
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak

/-!
# Sink exclusion [V M5]

Assume clean activity has already been confined to the horizon. By
contradiction, assume the sink pole accumulates activity at every time.

* In pairing ℓ against packets near the sink, we can discard away
  from the horizon (`muffle` below).
* There is a smooth torus mirror equation near the sink
  (`hangar`). Propagating for a short time with this equation
  preserves the pairing, **and** obeys the HF law of the limit,
  **and** moves limiting support along base causal curves.
* For a sufficiently long period we have both HF damping for rays
  threading the sink (`World.taut` in Lace) and arbitrarily
  small horizon caps traveling with it which after a period
  return strictly inside (`World.caps` in South).
* Thus we can stay near those caps, propagating defects for the
  whole period, with frequent cutoffs (`hop`). In particular
  we can preserve ℓ **localized by a fixed mask both at the
  beginning and at the end**, and ensure that mask is 1 near
  the sink.
* So `Shade.Valid.signal` of Lace gives a nonzero weak limit for
  normalized localized ℓ. Impossible since ℓ kills smooth packets
  near the sink (`smooth_at_zero` in Microlocal).

Here “preserve” and “kill” allow negligible errors (smaller than
all powers).

The last lemma (`exclusion`) combines all
these steps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Sink

set_option autoImplicit false

open scoped Accelerate FastAdditive

noncomputable section

open StableAttractors.Extensions

open Set _root_.Filter Topology Metric
open Focus Aug ER Cyl Ray

variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
  {p : ℋ (Play c)} {D : Shade j K p}
  {x : ℋ (State c)} {s t : ℝ} {C W : Set (X 3)}

/-- A test lights up a point in the slice. -/
def Lit (j : Job c) (t : ℝ) (x : State c) (z : X 3) :=
  z ∈ j.base.slice t ∧ x.decode.pair z ≠ 0

/-- All points limiting lit sequences satisfy P. -/
def Hits (j : Job c) (t : ℝ) (x : ℋ (State c)) (P : X 3 → Prop) :=
  ∀ {z : ℋ (X 3)} {z₀}, Cv z z₀ → Ev (Lit j t x z) → P z₀

lemma support (σ : Scrim C W) {x : State c} (hx : x.Has (workHi c)) {z}
    (hn : (σ.mask false x).decode.pair z ≠ 0) :
    z ∈ Function.support σ.χ := by
  rw [σ.read false hx] at hn
  exact left_ne_zero_of_smul hn

lemma clean_base {z} (hz : z ∈ clean j) : z ∈ j.base.D := (interior_subset hz.1).1
lemma clean_off {z} (hz : z ∈ clean j) : z ∈ j.D.punct := (interior_subset hz.1).2

variable [c.Ready]

section
variable (g : World v K p)
include g

lemma tiny {z : X 3} (hz : z ∈ j.base.slice t) : ‖z‖ < Real.pi :=
  (norm_slice g.valid.small hz).trans_lt (one_lt_two.trans_le Real.two_le_pi)

lemma hits (σ : Scrim C W) (hx : Pale (workHi c) x) :
    Hits j t (σ.mask false x) (· ∈ W) := by
  intro z z₀ hz hl
  apply σ.edge
  refine hz.mem_closed isClosed_closure ?_
  evt [hx.has, hl] with hx hl
  exact subset_closure ⟨Torus.mem_cube_of_lt (tiny g hl.1), support σ hx hl.2⟩

end

/-! ## Discarding and finding witnesses -/

variable (h : D.Valid v)
include h

/-- Can discard outside potential activity. -/
lemma muffle (σ : Scrim C W) (hx : Test K (workHi c) x) (hz : Ev (x.slots = 0))
    (keep : ∀ {z : ℋ (X 3)} {z₀}, Cv z z₀ → Ev (Lit j t x z) →
      (X.cons t z₀ ∈ j.D.punct → D.Active (X.cons t z₀)) → Ev (σ.χ z = 1)) :
    D.Echo t x t (σ.mask false x) := by
  obtain ⟨M, op⟩ := σ.op false c (workHi c)
  have hy : Test K (workHi c) (σ.mask false x) :=
    .of_bd ((K.const_bd M).modt.mul hx.norm) (hx.bd.mono op.bd)
  apply Shade.Echo.sub
  by_contra hn
  have slots : Ev ((σ.mask false x - x).slots = 0) :=
    hz.mono fun hz => sub_eq_zero.mpr hz.symm
  -- A loud difference would force a lit point of potential activity...
  obtain ⟨a, z, ht, hc, he, ha⟩ := h.localize_time (hy.sub hx) slots hn cv_const
  -- ...in precisely the region assumed untouched by this mask.
  have hi : Ev (Lit j t x z ∧ σ.χ z ≠ 1) := by
    evt [hx.has, he] with hx he
    obtain ⟨hz, he⟩ := he
    rw [State.decode_sub five_workHi (op.has hx) hx] at he
    have he : (σ.mask false x).decode.pair z ≠ x.decode.pair z :=
      sub_ne_zero.mp he
    rw [σ.read false hx] at he
    exact ⟨⟨hz, fun e => he (by rw [e, smul_zero])⟩, fun e => he (by rw [e, one_smul])⟩
  refine Ev.not_iff.mp (hi.mono (·.2)) (keep hc (hi.mono (·.1)) ?_)
  rw [← ht, X.cons_tail]
  exact fun hx => ⟨(ha hx).1, _, (ha hx).2⟩

/-- Activity accumulating to a point on the seam from earlier times gives a witness for
the pairing localized by any mask which is 1 near the point. First ride the activity
to precisely t=0. -/
lemma witness (σ : Scrim C W)
    {a : X 4} (off : a ∈ j.D.punct) (ht : a 0 = 0) (center : a.tail ∈ C)
    (freq : ∃ᶠ z in 𝓝 a, D.Active z ∧ z 0 < 0) :
    ∃ x : ℋ (State c), Test K (workHi c) x ∧ ¬ K.Negl (D.ℓ 0 (σ.mask false x)) := by
  have ext := Short.extend h off
  rw [ht] at ext
  obtain ⟨T, hT, stay⟩ := Short.briefly h.toWorld
    (P := X.tail ⁻¹' interior {z | σ.χ z = 1})
    (X.continuous_tail.continuousAt (interior_mem_nhds.mpr (σ.one _ center)))
  obtain ⟨z, ⟨az, neg⟩, stay, ext⟩ := (freq.and_eventually
    (stay.and ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually ext))).exists
  obtain ⟨y, le, time, _, x, _, hx, slots, focus, loud⟩ := ext az neg
  refine ⟨_, hx, (muffle h σ hx slots ?_).loud loud⟩
  exact fun _ hl _ => (focus _ hl).eventually
    (mem_interior_iff_mem_nhds.mp (stay _ le (by simpa [time, ht] using hT.le)))

omit h

/-! ## Hangar

A smooth comparison model around the clean pole, guaranteeing short voyages of packets.
-/

variable {γ : ℝ → X 3} {T : ℝ}

/-- Around [0,T]: smooth torus equation A with smooth limit B, matching on S. -/
structure Hangar (j : Job c) (p : ℋ (Play c)) (γ : ℝ → X 3) (T : ℝ) where
  -- comparison region S, safe launch zone V
  S : Set (X 4)
  closedS : IsClosed S
  cleanS : S ⊆ clean j
  V : Set (X 4)
  openV : IsOpen V
  orbit : ∀ t ∈ Icc 0 T, X.cons t (γ t) ∈ V
  -- model and speed limit
  A : ℋ (Wave.LinearEq IdS)
  B : Wave.LinearEq IdS
  mirror : Mirror A B
  agree : Ev (EqOn A p.alignedEqn S)
  glazed : Glazed j.base.alignedEqn B γ T
  M : ℝ
  pos : 0 < M
  range : Ev (Range A (Icc (-1) (T + 1)) M)
  -- time step τ, small enough to stay in the buffer r
  r : ℝ
  small : r ≤ 1 / 2
  buffer {x y : X 4} : x ∈ V → dist y x ≤ r → y ∈ S
  τ : ℝ
  step : 0 < τ
  short : τ ≤ j.root.L
  time : τ ≤ r
  space : M * τ ≤ r
  cause {x y : X 4} : (spacetime j.G).Le x y → y 0 - x 0 ≤ τ → dist x y ≤ r

lemma hangar (h : World v K p) (hc : Continuous γ)
    (hs : ∀ t, X.cons t (γ t) ∈ clean j) (T) : Nonempty (Hangar j p γ T) := by
  obtain ⟨L, hL, orbit, sub⟩ := exists_compact_between
    ((isCompact_Icc (a := 0) (b := T)).image (continuous_id.xcons hc))
    h.clean_open (image_subset_iff.mpr fun t _ => hs t)
  obtain ⟨e, he, cleanS⟩ := hL.exists_cthickening_subset_open h.clean_open sub
  obtain ⟨A, B, mirror, agree, agree'⟩ := h.mirror_aligned hL.cthickening cleanS
  have glaze : Glazed j.base.alignedEqn B γ T := fun t ht =>
    subset_closure (interior_mono
      (fun _ hx => agree' (self_subset_cthickening _ hx))
      (orbit ⟨_, ht, rfl⟩))
  obtain ⟨M, pos, range⟩ := mirror.range (isCompact_Icc (a := -1) (b := T + 1))
  obtain ⟨C, hC, speed⟩ := h.speed
  let r := min e (1 / 2)
  let τ := min j.root.L (min r (min (r / M) (r / C)))
  have ht : τ ≤ j.root.L ∧ τ ≤ r ∧ τ ≤ r / M ∧ τ ≤ r / C := by
    simpa only [← le_min_iff] using le_refl τ
  refine ⟨_, isClosed_cthickening, cleanS, interior L, isOpen_interior,
    fun _ ht => orbit ⟨_, ht, rfl⟩,
    A, B, mirror, agree, glaze, M, pos, range,
    r, min_le_right .., fun hx hd =>
      closedBall_subset_cthickening (interior_subset hx) _ (hd.trans (min_le_left ..)),
    τ, lt_min h.positive (by unfold r; positivity), ht.1, ht.2.1,
    (le_div_iff₀' pos).mp ht.2.2.1,
    fun le hd => (speed _ _ le).trans ((le_div_iff₀' hC).mp (hd.trans ht.2.2.2))⟩

namespace Hangar
open scoped Source.Config

variable (g : Hangar j p γ T)

omit [c.Ready] in
lemma cleanV : g.V ⊆ clean j :=
  fun _ hx => g.cleanS (g.buffer hx ((dist_self _).le.trans (g.step.le.trans g.time)))

omit [c.Ready] in
lemma safe {x y} (hx : x ∈ g.V)
    (le : (spacetime j.G).Le x y) (hd : y 0 - x 0 ≤ g.τ) :
    y ∈ clean j :=
  g.cleanS (g.buffer hx ((dist_comm ..).trans_le (g.cause le hd)))

variable (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (hd : t - s < g.τ)
include hs hst ht hd

/-- Flight of masked data solves the true equation throughout a short voyage:
the equations agree on S and, outside S, we have zero field by finite speed. -/
lemma path (hw : World v K p) (hx : Pale (workHi c) x)
    (start : Ev (∀ z ∈ Torus.cube 3, x.decode.pair z ≠ 0 → X.cons s z ∈ g.V)) :
    Ev (Relay (workHi c) g.A s x.wave ∧
      EqOn (forward p.alignedEqn (flight g.A s x.wave)) 0 (j.base.slab (Icc s t))) := by
  evt [g.mirror.closed (workHi c), g.range, g.agree, hx.has, start]
    with closed range agree hx start
  have hi := State.has_wave hx
  have relay := closed.relay (s := s) (by budget c []) hi
  refine ⟨relay, fun y hy => ?_⟩
  by_cases inside : y ∈ g.S
  · exact sub_eq_zero.mpr (by rw [relay.wave, agree inside])
  -- Show the germ around y is zero. Else we could find lit launch data
  -- and stay within the comparison region.
  apply Wave.Coeff.lhs_eq_zero
  have nb : ‖y.tail‖ < 3 / 2 :=
    ((norm_le_len _).trans (hw.valid.small hy.1)).trans_lt (by norm_num)
  have d : dist (y 0) s < g.τ :=
    (Real.dist_le_of_mem_Icc hy.2 (left_mem_Icc.mpr hst.le)).trans_lt hd
  filter_upwards [g.closedS.isOpen_compl.mem_nhds inside,
    X.continuous_tail.norm.continuousAt.eventually (gt_mem_nhds nb),
    (continuous_apply 0).continuousAt (isOpen_ball.mem_nhds (mem_ball.mpr d))]
      with y outside nb d
  have d : |y 0 - s| ≤ g.τ := (mem_ball.mp d).le
  by_contra lit
  have span : s ≤ T := hst.le.trans ht
  have time : y 0 ∈ Icc (-1) (T + 1) := by
    have := abs_le.mp ((d.trans g.time).trans g.small)
    constructor <;> linarith only [this, span, hs]
  obtain ⟨z, near, nz⟩ := range (hi.lower (by budget c []))
    ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hs, span.trans (le_add_of_nonneg_right zero_le_one)⟩
    time (fun e => lit (congrArg Prod.fst e))
  have near := near.trans ((mul_le_mul_of_nonneg_left d g.pos.le).trans g.space)
  have cube : z ∈ Torus.cube 3 := Torus.mem_cube_of_lt (by
    linarith only [nb, norm_sub_norm_le z y.tail, near, g.small, Real.two_le_pi])
  apply outside
  refine g.buffer (start _ cube nz) ?_
  conv_lhs => rw [← X.cons_tail y, dist_eq_norm, ← X.cons_sub, X.norm_cons]
  exact max_le (d.trans g.time) ((norm_sub_rev ..).trans_le near)

open Short
include h

/-- One short voyage of a defect in the hangar. -/
lemma voyage (σ : Scrim C W) (sub : ∀ z ∈ W, X.cons s z ∈ g.V)
    (hx : Pale (workHi c) x) :
    ∃ y : ℋ (State c), Pale (workHi c) y ∧ Ev (y.slots = 0) ∧
      Wave.HF g.B (workHi c) s t (σ.mask false x).wave y.wave ∧
      D.Echo s (σ.mask false x) t y ∧
      Hits j t y (fun z => X.cons t z ∈ clean j ∧
        ∃ w ∈ W, (spacetime j.G).Le (X.cons s w) (X.cons t z)) := by
  let a : ℋ (State c) := σ.mask false x
  let y : ℋ (State c) := (0, relay g.A s t a.wave)
  let u : ℋ Field := flight g.A s a.wave
  have ha := σ.pale false hx
  -- Mirror propagation gives HF.
  have hf := g.mirror.hf (by budget c []) hst ha.wave
  have hy : Pale (workHi c) y := Pale.make cv_const hf.right
  -- The propagated field also solves the true equation, so slice support
  -- knows true causal propagation (`Short.source`).
  have path := g.path hs hst ht hd h.toWorld ha (by
    evt [hx.has] with hx
    exact fun z hz he => sub _ (σ.edge (subset_closure ⟨hz, support σ hx he⟩)))
  have lap : Lap j s t s t :=
    ⟨cv_const, cv_const, Ev.all hst, Ev.all (sub_le_iff_le_add'.mp (hd.le.trans g.short))⟩
  have wave : TestWave j p s t u :=
    ⟨path.mono fun q => q.1.reg.lower (by budget c []), path.mono (·.2)⟩
  have start : Matches j u s a :=
    path.mono fun q => ⟨rfl, fun z _ => by simpa only [q.1.self] using! (q.1.value s z).symm⟩
  have stop : Matches j u t y :=
    path.mono fun q => ⟨rfl, fun z _ => (q.1.value t z).symm⟩
  have launch {z : ℋ (X 3)} {z₀} (hc : Cv z z₀)
      (hn : Ev (z ∈ j.base.slice s ∧ val u (X.cons s z) ≠ 0)) : z₀ ∈ W := by
    apply hits h.toWorld σ hx hc (t := s)
    evt [hn, start] with hn m
    exact ⟨hn.1, (m.2 hn.1).symm.trans_ne hn.2⟩
  refine ⟨y, hy, Ev.all rfl, hf, ?_, ?_⟩
  · -- In particular, it's off-axis. Thus it also matches actual propagation
    -- through the step (`Short.move`), so the echo compares true test pairings.
    obtain ⟨test, m⟩ := move h.toWorld lap wave ha.test start (by
      intro z z₀ hc hn w le ht
      have clean := g.safe (sub _ (launch hc hn)) le (by
        rw [X.cons_zero]
        linarith only [hd, ht])
      exact clean_off clean)
    refine (h.step cv_const.dom ha.test lap.window).trans (Scale.Negl.zero.congr ?_)
    evt [h.agree, (test.lower work_working.2).has,
      ((hy.test (K := K)).lower work_working.2).has, m, stop] with e h₁ h₂ m stop
    exact (sub_eq_zero.mpr (e _ _ _ h₂ h₁ (stop.symm.trans m))).symm
  · intro z z₀ hc hl
    obtain ⟨w, w₀, hw, hn, le⟩ := source h.toWorld lap wave
      ((cv_const (a := t)).xcons hc)
      (hl.mono fun h => ⟨h.1, by rw [X.cons_zero]; exact right_mem_Icc.mpr hst.le⟩) (by
        evt [stop, hl] with stop h
        exact (stop.2 h.1).trans_ne h.2)
    have hw := launch hw hn
    exact ⟨g.safe (sub _ hw) le (by simpa using hd.le), w₀, hw, le⟩

end Hangar

/-! ## The return loop -/

/-- Packet invariant. A pale wave packet, no slots, limiting slice-support in
the clean region and meeting the horizon at most in C. Thus pairing localizes to C
once clean activity is confined to the horizon. -/
structure Fit (j : Job c) (t : ℝ) (C : Set (X 3)) (x : ℋ (State c)) : Prop where
  pale : Pale (workHi c) x
  slots : Ev (x.slots = 0)
  hits : Hits j t x (fun z => X.cons t z ∈ clean j ∧
    (j.root.airGap (X.cons t z) = 0 → z ∈ C))

variable (confine : ∀ z ∈ clean j, D.Active z → j.root.airGap z = 0)
include h confine

lemma discard (σ : Scrim C W) (hx : Fit j t C x) : D.Echo t x t (σ.mask false x) := by
  apply muffle h σ hx.pale.test hx.slots
  intro z z₀ hc hl active
  obtain ⟨clean, keep⟩ := hx.hits hc hl
  exact hc.eventually (σ.one _ (keep (confine _ clean (active (clean_off clean)))))

variable {S : Orbit} {U : Set (X 4)} {δ : ℝ}

/-- Propagation with cap-slack bookkeeping: we can afford arbitrarily many
strict puffs of the cap radius over the interval. -/
def Hop (D : Shade j K p) (g : Hangar j p γ T) (f : Caps j S T U) (δ s t : ℝ) :=
  ∀ r R : ℝ, r < R → R ≤ f.hi →
  ∀ x : ℋ (State c), Fit j s (f.cap s r) x →
  ∃ y : ℋ (State c), Fit j t (f.cap t R) y ∧ D.Echo s x t y ∧
    Laced γ g.B (workHi c) δ s t x.wave y.wave

/-- Build the full-period transfer. The freedom `r < R` allows masking
**before** each short voyage; only the lit limiting packets actually reaching
the horizon will constrain the next mask. -/
lemma hop (g : Hangar j p γ T) (f : Caps j S T U)
    (hT : 0 < T) (hd : 0 < δ) (hu : IsOpen U) (sub : U ⊆ g.V)
    (close : ∀ {t z}, X.cons t z ∈ U → dist z (γ t) ≤ δ) :
    Hop D g f δ 0 T := by
  refine link hT (lt_min g.step hd) ?_ ?_
  · intro s t u hop₁ hop₂ r R hr hR x hx
    obtain ⟨_, lo, hi⟩ := exists_between hr
    obtain ⟨y, hy, e₁, l₁⟩ := hop₁ _ _ lo (hi.le.trans hR) _ hx
    obtain ⟨z, hz, e₂, l₂⟩ := hop₂ _ _ hi hR _ hy
    exact ⟨_, hz, e₁.trans e₂, l₁.trans l₂ g.mirror.limit⟩
  intro s t hs hst ht hd r R hr hR x hx
  have cap := f.stays ⟨hs, hst.le.trans ht⟩ (hr.le.trans hR)
  -- Mask in a neighborhood with horizon reach inside the puffed cap.
  obtain ⟨σ⟩ := scrim (f.compact s r)
    (fun _ hz => tiny h.toWorld (t := s)
      (clean_base (g.cleanV (sub (cap _ hz)))))
    (inter_mem
      ((hu.preimage (continuous_const.xcons continuous_id)).mem_nhdsSet.mpr
        (fun _ hz => cap _ hz))
      (f.reach hr s t))
  obtain ⟨short, mesh⟩ := lt_min_iff.mp hd
  obtain ⟨y, hy, slots, hf, echo, endpt⟩ := g.voyage h hs hst ht short σ
    (fun _ hz => sub hz.1) hx.pale
  refine ⟨_, ⟨hy, slots, ?_⟩, (discard h confine σ hx).trans echo,
    σ.lace false g.mirror.limit hst.le mesh.le hx.pale hf (fun _ hz => close hz.1)⟩
  intro z z₀ hc hl
  obtain ⟨clean, w, hw, le⟩ := endpt hc hl
  exact ⟨clean, fun he => hw.2 _ he le⟩

/-- Exclusion at the sink pole. -/
public theorem exclusion
    (poles : NorthSouth (j.root.G .inner) j.root.L (j.root.H .inner) j.root.mark.orbit S) :
    ∃ t, ∀ᶠ z in 𝓝 (south j S t), ¬ D.Active z := by
  by_contra! ha
  have cont := h.south_cont poles
  have freq : ∃ᶠ z in 𝓝 (south j S 0), D.Active z ∧ z 0 < 0 := by
    refine frequently_frequently_nhds.mp (cont.continuousAt.frequently
      ((frequently_lt_nhds 0).mono fun t ht => ?_))
    exact (ha t).and_eventually ((continuous_apply 0).continuousAt.eventually
      (gt_mem_nhds ((south_time t).trans_lt ht)))
  let γ t := (south j S t).tail
  have hc : Continuous γ := X.continuous_tail.comp cont
  have south (t) : X.cons t (γ t) = south j S t := by
    simpa only [south_time] using X.cons_tail (south j S t)
  have clean (t) : X.cons t (γ t) ∈ Pinned.clean j :=
    (south t).symm ▸ h.clean_south poles t
  -- Choose duration T, model, HF mesh.
  have taut := h.taut hc (h.south_periodic poles)
    (fun t => clean_base (clean t))
  obtain ⟨n, hn, taut, caps⟩ :=
    ((eventually_gt_atTop 0).and (taut.and (h.caps poles))).exists
  let T : ℝ := n * j.root.L
  have hT : 0 < T := mul_pos (by positivity) h.positive
  obtain ⟨g⟩ := hangar h.toWorld hc clean T
  obtain ⟨δ, hd, taut⟩ := taut g.mirror.limit g.glazed
  -- Choose cap motion inside U. Besides the launch and mesh requirements,
  -- U is small enough at t=0 to annul smooth tests.
  obtain ⟨W, hW, kill⟩ := h.smooth_at_zero (clean 0)
  obtain ⟨r, hr, rW⟩ := Metric.mem_nhds_iff.mp hW
  let U := g.V ∩ {z | dist z.tail (γ (z 0)) < min δ r}
  have hu : IsOpen U :=
    g.openV.inter (isOpen_lt
      (X.continuous_tail.dist (hc.comp (continuous_apply 0))) continuous_const)
  obtain ⟨f⟩ := caps U hu (fun t ht =>
    ⟨(south t) ▸ g.orbit t ht, by simpa [south_time, γ] using lt_min hd hr⟩)
  have close {t z} (hz : X.cons t z ∈ U) : dist z (γ t) < δ ∧ dist z (γ t) < r := by
    simpa using hz.2
  have trip := hop h confine g f hT hd hu inter_subset_left (fun hz => (close hz).1.le)
  -- Localize with a fixed seam mask.
  obtain ⟨σ⟩ := scrim (f.compact T f.hi)
    (fun _ hz => tiny h.toWorld (t := T)
      (clean_base (g.cleanV (f.stays ⟨hT.le, le_rfl⟩ le_rfl _ hz).1)))
    f.seam
  have loud := witness h σ (clean_off (h.clean_south poles 0))
    (south_time 0) f.seed freq
  obtain ⟨w⟩ := h.signal taut (σ.op false _ _) loud (by
    intro x hx
    have cut := σ.pale false hx
    have start : Fit j 0 (f.cap 0 f.lo) (σ.mask false x) := by
      refine ⟨cut, Ev.all rfl, fun hc hl => ?_⟩
      have hz := hits h.toWorld σ hx hc hl
      exact ⟨g.cleanV hz.1.1, hz.2⟩
    -- Long trip. At T the very same mask allows discarding.
    obtain ⟨y, hy, echo, lace⟩ := trip _ _ f.lt le_rfl _ start
    refine ⟨_, hy.pale, echo.trans (discard h confine σ hy),
      Laced.trans ?_ lace g.mirror.limit⟩
    exact σ.lace false g.mirror.limit le_rfl (by simpa using hd.le) hx
      (.refl (g.mirror.limit.ready _) cut.wave) (fun _ hz => (close hz.1).1.le))
  -- The signal detects a smooth test; impossible.
  obtain ⟨x, hx, hn⟩ := loud_fast w.stable w.loud
  have zero : K.Negl (D.ℓ 0 (σ.mask false x)) := by
    apply kill _ (fun k => (σ.op false c k).choose_spec.has (hx k)) rfl
    intro z hz hw
    by_contra lit
    have hz := σ.edge (subset_closure ⟨Torus.mem_cube_of_lt (tiny h.toWorld hz),
      support σ (hx _) lit⟩)
    exact hw (rW (close hz.1).2)
  exact hn (tendsto_nhds_unique (w.detect (hx _).lim_const) (w.modt.mul_negl zero).cv)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Sink
