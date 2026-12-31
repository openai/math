module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Junction
import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Layout
import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.Hop
import OAI.MathematicalPhysics.NewtonianGravity.Triple.RemoteSystem
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC
import OAI.MathematicalPhysics.NewtonianGravity.NC.Bits
import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisCore
import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Tracks.Ctrl

/-!
# Traversal theorem for a parabolic route

This file proves `BridgeTheorem` (`Junction`). Given an engine with
excursions on fixed input patches, it remains to package them as
physical middle legs (`Compact.Middle.Long`). This is needed over whole
patches: the actual matching solve using this theorem is still to
come.
Here is how we build these physical legs:

1. Prepare access to/from endpoints on epoch cuts (including
   buffers, cost estimates and NC).
2. At one scale, stitch the full path and meet the power budgets.
3. Indexing K by n, get rate bounds, aggregate moments and show NC.

## Part 1

The mixed solution on a fixed ball of parameters and ports specifies our
middle excursion. We must also be able to work in ordinary epoch coordinates,
with control in both directions paying powers. Part 1 prepares the
correspondence on a suitably restricted ball. The mixed coordinates are called
“input” even when working in reverse.

* `Budget` to do the analytic estimates, indexing both inverse radius
  and bound as powers of one budget (growing exponentially in K).
* A `Patch` has a price sheet (`Session`) at all late K. This includes
  going between input and either endpoint, bounds on step data, validity.
* Parallel prediction interface. In addition to reading out endpoints and
  intermediate marks from input, we can go from either endpoint to input.

The net result is `Route.Ready.patch`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

open Filter Metric Set Topology
open scoped FastNormed FastBox FastCoord

namespace Budget

/-- The basic cost, paying in powers. -/
def unit (K : ℕ) := 2 * (Tour.radius K)⁻¹

def cap (K p : ℕ) := unit K ^ p
def rad (K p : ℕ) := (cap K p)⁻¹

theorem rle (K : ℕ) : Tour.radius K ≤ 1 :=
  pow_le_one₀ (dy_pos K).le (dy_le_one K)

theorem two (K : ℕ) : Compact.Tracks.Big (unit K) :=
  le_mul_of_one_le_right zero_le_two (one_le_inv₀ (Tour.radius_pos K) |>.mpr (rle K))

theorem uone (K : ℕ) : 1 ≤ unit K := (two K).one

theorem one (K p : ℕ) : 1 ≤ cap K p := one_le_pow₀ (uone K)

theorem cpos (K p : ℕ) : 0 < cap K p := (two K).power p

theorem pos (K p : ℕ) : 0 < rad K p := inv_pos.mpr (cpos K p)

theorem cap_mono {K} : Monotone (cap K) :=
  fun _ _ => (two _).up

theorem anti {K} : Antitone (rad K) :=
  fun _ _ => (two _).down

theorem cunit (K : ℕ) : cap K 1 = unit K := pow_one _

theorem fits (K : ℕ) : (Tour.radius K)⁻¹ ≤ cap K 1 := by
  rw [cunit]
  exact le_mul_of_one_le_left (inv_pos.mpr (Tour.radius_pos K)).le one_le_two

theorem fits_rad (K : ℕ) : rad K 1 ≤ Tour.radius K :=
  (inv_le_comm₀ (cpos _ _) (Tour.radius_pos _)).mpr (fits K)

theorem grows : Tendsto (fun K => cap K 1) atTop atTop := by
  apply tendsto_atTop_mono fits
  simp_rw [Tour.radius_inv]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

theorem shrinks : Tendsto (fun K => rad K 1) atTop (𝓝 0) :=
  grows.inv_tendsto_atTop

theorem double (K p : ℕ) : 2 * cap K p ≤ cap K (p + 1) :=
  (two K).double _

theorem double_rad (K p : ℕ) : rad K (p + 1) + rad K (p + 1) ≤ rad K p := by
  rw [← two_mul, rad, rad, ← div_eq_mul_inv, ← one_div]
  exact (div_le_div_iff₀ (cpos _ _) (cpos _ _)).mpr
    ((double K p).trans_eq (one_mul _).symm)

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Cost at most p at a point: analytic bound at radius unit⁻ᵖ,
with size at most unitᵖ. (So for instance composition with
a function of cost q has cost at most 2p+1+q.) -/
abbrev Cost (K p : ℕ) (x : E) (f : E → F) :=
  Compact.Tracks.Ctrl (unit K) p f x

end Budget

namespace Route

open Budget Two Final NC

variable {d : ℕ}

/-- Endpoint access back into the mixed coordinates. -/
def back (r : Route d) (b : Bool) (K : ℕ) (y : Loc d) : Input d :=
  (y.1, (r.tour K).back b (r.c.e.load b (r.ε b) y))

def count (r : Route d) (K : ℕ) := (r.layout K).total

variable (r : Route d)

/-- Endpoint correspondence at an input (compact bay on epoch cut). -/
structure Access (bay : Set (Loc d)) (K : ℕ) (x : Input d) (b : Bool) : Prop where
  mem : r.endpt b K x ∈ bay
  forward : Cost K 1 x (r.endpt b K)
  left : r.back b K (r.endpt b K x) = x
  backward : Cost K 4 (r.endpt b K x) (r.back b K)
  right : ∀ y ∈ ball (r.endpt b K x) (rad K 4),
    r.endpt b K (r.back b K y) = y

structure Run (bay : Bool → Set (Loc d)) (K : ℕ) (x : Input d) : Prop where
  ends (b) : r.Access (bay b) K x b
  param : dist x.1 r.p < r.c.δ
  valid : (r.tour K).Valid r.c.e r.p r.s.2 r.c.δ (r.layout K) x
  mark : ∀ i ≤ r.count K, Cost K 1 x ((r.tour K).mark i)
  knot : ∀ i < r.count K, Cost K 1 x ((r.tour K).knot i)

structure Session (M : ℕ) (bay : Bool → Set (Loc d)) (a : ℝ) (K : ℕ) : Prop where
  ready : r.Ready M
  enough : r.J true < K
  radius : rad K 1 ≤ a / 2
  chron : ∀ b, ∀ u ∈ r.c.shell, Cost K 1 u (r.c.chron b)
  run {x} : x ∈ ball r.center a → r.Run bay K x

structure Parallel {α : Type} (C : Ctx α) (K : α → ℕ) (x : α → Input d) : Prop where
  runs : Tour.RunsAt C (fun i => r.layout (K i)) (fun i => r.tour (K i)) x
  ep (b) : RunsR .nc C x ↔ RunsR .nc C (fun i => r.endpt b (K i) (x i))

/-- Use an input ball of radius a, endpoints staying in compact bays. -/
structure Patch (M : ℕ) (bay : Bool → Set (Loc d)) (a : ℝ) : Prop where
  ready : r.Ready M
  pos : 0 < a
  compact : ∀ b, IsCompact (bay b)
  valid : ∀ b, ∀ x ∈ bay b, r.cut.At x
  session : ∀ᶠ K in atTop, r.Session M bay a K
  est (b) : AEst atTop (fun _ => r.center) 1 (r.ep b) 1
  parallel {α : Type} {C : Ctx α} {K : α → ℕ} {x : α → Input d} :
    Runs .nc C K → C.Poly K → Tendsto K C.l atTop →
    (∀ᶠ i in C.l, x i ∈ ball r.center a) →
    r.Parallel C K x

/-! ### Construction -/

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem pay {ι : Type} {l : Filter ι} {K : ι → ℕ} {x : ι → E} {f : ι → E → F}
    (hk : Tendsto K l atTop) (h : AEst l x 1 f 1) :
    ∀ᶠ i in l, Cost (K i) 1 (x i) (f i) := by
  obtain ⟨s, hs, B, _, h⟩ := h.bound
  simp only [Pi.one_apply, abs_one, mul_one] at h
  have a := shrinks.eventually (ge_mem_nhds hs)
  have b := grows.eventually (eventually_ge_atTop B)
  exact (h.and (hk.eventually (a.and b))).mono fun i ⟨hi, hr, hc⟩ =>
    ⟨two _, (hi.shrink hr).mono hc⟩

theorem pay_compact [CompleteSpace F] {D : Set E} {f : E → F}
    (hc : IsCompact D) (h : ∀ x ∈ D, AnalyticAt ℝ f x) :
    ∀ᶠ K in atTop, ∀ x ∈ D, Cost K 1 x f := by
  have hg : Tendsto unit atTop atTop := by simpa only [cunit] using grows
  exact hg.eventually (Compact.Tracks.ctrl_compact hc h)

/-- With a fixed-size estimate at a fixed center, a limit at that center
is a joint limit. -/
theorem joint_limit {ι : Type} {l : Filter ι} {x : E} {y : F} {f : ι → E → F}
    (h : AEst l (fun _ => x) (fun _ => 1) f 1)
    (hy : Tendsto (fun i => f i x) l (𝓝 y)) :
    Tendsto (fun j => f j.1 j.2) (l ×ˢ 𝓝 x) (𝓝 y) := by
  have a := (Asymptotics.isLittleO_one_iff ℝ).mp h.littleO
  rw [near_const] at a
  have b := a.add (hy.comp tendsto_fst)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using b

end

theorem buffer {ι E : Type} [MetricSpace E] {l : Filter ι} {K : ι → ℕ}
    {x : ι → E} {x₀ : E} {P : E → Prop}
    (hk : Tendsto K l atTop) (hx : Tendsto x l (𝓝 x₀)) (h : ∀ᶠ z in 𝓝 x₀, P z) :
    ∀ᶠ i in l, ∀ z ∈ ball (x i) (rad (K i) 1), P z := by
  obtain ⟨s, hs, hs'⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [hx.eventually (ball_mem_nhds _ (half_pos hs)),
    hk.eventually (shrinks.eventually (ge_mem_nhds (half_pos hs)))] with i ha hb
  intro z hz
  exact hs' <| (dist_triangle z (x i) x₀).trans_lt
    ((add_lt_add (hz.trans_le hb) ha).trans_eq (add_halves s))

/-- Tour endpoint in knot coordinates. -/
def endPK (b : Bool) (K : ℕ) (x : Input d) : Engine.PK d :=
  (x.1, (r.tour K).endpt b x)

def germ := (@atTop ℕ _) ×ˢ 𝓝 r.center

structure Landed (b : Bool) (bay : Set (Loc d)) (D : ℕ → Input d → Prop)
    : Prop where
  eventual : ∀ᶠ w in r.germ, D w.1 w.2
  compact : IsCompact bay
  valid : ∀ x ∈ bay, r.cut.At x
  access {K x} : D K x → r.Access bay K x b
  est : AEst atTop (fun _ => r.center) 1 (r.ep b) 1
  runs {α : Type} {C : Ctx α} {K : α → ℕ} {x : α → Input d}
      (h : ∀ᶠ i in C.l, D (K i) (x i)) :
    RunsR .nc C (fun i => r.endPK b (K i) (x i)) ↔
    RunsR .nc C (fun i => r.endpt b (K i) (x i))

variable {r} {K M : ℕ} {x : Input d} {ρ H : ℝ}

/-- Endpoint inversion: from the chart and the tour. -/
theorem access (b : Bool) {bay : Set (Loc d)}
    (hx : x ∈ ball r.center (ρ / 2))
    (hb : (r.tour K).Bounds r.center ρ H (r.layout K))
    (hH : H ≤ cap K 1)
    (hm : r.endpt b K x ∈ bay)
    (he : Cost K 1 x (r.endpt b K))
    (hl : Cost K 1 (r.endpt b K x) (r.c.e.load b (r.ε b)))
    (hlx : r.c.e.load b (r.ε b) (r.endpt b K x) = r.endPK b K x)
    (hr : ∀ y ∈ ball (r.endpt b K x) (rad K 1),
      r.c.e.chart b (r.ε b) (r.c.e.load b (r.ε b) y) = y) :
    r.Access bay K x b := by
  obtain ⟨bound, inv⟩ := hb.right_inv x hx b
  refine ⟨hm, he, ?_, ?_, ?_⟩
  · unfold back
    rw [hlx, endPK, hb.left_inv x (ball_subset_ball ?_ hx) b]
    · rfl
    exact (le_add_of_nonneg_right (pos_of_mem_ball hx).le).trans_eq (add_halves ρ)
  · have a : Cost K 1 (r.endPK b K x) ((r.tour K).back b) :=
      ⟨two _, (bound.shrink (fits_rad K)).mono hH⟩
    rw [← hlx] at a
    exact hl.fst.pair (a.comp hl)
  · intro y hy
    have z := hl.maps 1 hy
    rw [hlx] at z
    have e : r.endPK b K (r.back b K y) = r.c.e.load b (r.ε b) y :=
      Prod.ext rfl (inv _ (ball_subset_ball (fits_rad K) z)).2
    exact (congrArg (r.c.e.chart b (r.ε b)) e).trans
      (hr y (ball_subset_ball (anti (by decide)) hy))

/-- Fixed-scale endpoint chart, for one side. We use convergence of
the reference endpoint and uniform analytic bounds on endpoints in
knot coordinates to stay in a single local chart. -/
theorem land (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d)
    (h : r.Ready M) (hp : 0 < ρ)
    (B : ∀ᶠ K in atTop, (r.tour K).Bounds r.center ρ H (r.layout K))
    (b : Bool) :
    ∃ bay D, r.Landed b bay D := by
  let f := r.c.e.chart b (r.ε b)
  let g := r.c.e.load b (r.ε b)
  have l : Engine.Local f g (r.p, r.a b) :=
    h.ready.ready.chart hd (h.good b).2 b _
  have e : AEst atTop (fun _ => r.center) 1 (r.endPK b) 1 := by
    have i : AEst atTop (fun _ : ℕ => r.center) 1 (fun _ y => y) 1 :=
      AEst.id (.of_forall fun _ => zero_lt_one) (Asymptotics.isBigO_const_one ..)
    refine i.fst.prodMk (g := fun K => (r.tour K).endpt b) ?_
    exact AEst.of_bound i.pos hp (Asymptotics.isBigO_const_one _ H _) <| B.mono fun K hb =>
      (hb.endpt b).shrink (mul_one _).le
  have y : Tendsto (fun K => r.endPK b K r.center) atTop (𝓝 (r.p, r.a b)) :=
    tendsto_const_nhds.prodMk_nhds (h.converges b)
  have E : AEst atTop (fun _ => r.center) 1 (r.endpt b) 1 :=
    e.post (AEst.fixed l.write.analyticAt y)
  have Y : Tendsto (fun w => r.endPK b w.1 w.2) r.germ (𝓝 (r.p, r.a b)) := joint_limit e y
  have Z : Tendsto (fun w => r.endpt b w.1 w.2) r.germ (𝓝 (r.anchor b)) :=
    Tendsto.comp l.write.analyticAt.continuousAt Y
  have ok : r.cut.At (r.anchor b) :=
    (h.ready.physical b (by simpa only [dist_self] using h.ready.pos)
      ⟨dy_pos _, h.small b⟩ (h.good b)).orbit.start
  obtain ⟨bay, hc, hb, hv⟩ := exists_compact_subset (ep.open_at r.cut) ok
  obtain ⟨s, hs, sf⟩ := l.write.nc
  obtain ⟨t, ht, tg⟩ := l.read.nc
  refine ⟨bay, fun K x => r.Access bay K x b ∧ r.endPK b K x ∈ s ∧
    r.endpt b K x ∈ t ∧ g (r.endpt b K x) = r.endPK b K x, ?_, hc, (fun _ hy => hv hy),
    (fun a => a.1), E.snd, ?_⟩
  · have tk : Tendsto Prod.fst r.germ atTop := tendsto_fst
    have tx : Tendsto Prod.snd r.germ (𝓝 r.center) := tendsto_snd
    have ne : AEst r.germ Prod.snd 1 (fun w => r.endpt b w.1) 1 := by
      rw [germ, ← near_const]
      exact E.near
    filter_upwards [tx.eventually (ball_mem_nhds _ (half_pos hp)),
      tk.eventually (B.and (grows.eventually (eventually_ge_atTop H))),
      Z.eventually (mem_interior_iff_mem_nhds.mp hb), pay tk ne,
      pay tk (AEst.fixed l.read.analyticAt Z), Y.eventually l.left_inv,
      buffer tk Z l.right_inv, Y.eventually hs, Z.eventually ht]
      with w hx H' hm he hl hlx right ha hb
    exact ⟨access b hx H'.1 H'.2 hm he hl hlx right, ha, hb, hlx⟩
  · intro α C K x H
    constructor
    · intro hx
      have := sf hx (H.mono fun _ h => h.2.1)
      exact this
    · exact fun hx => (tg hx (H.mono fun _ h => h.2.2.1)).congr (H.mono fun _ h => h.2.2.2)

theorem Ready.patch (h : r.Ready M) (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d) :
    ∃ bay a, r.Patch M bay a := by
  obtain ⟨ρ, hp, _, E⟩ := h.tours
  obtain ⟨H, _, B⟩ := E.bounds
  choose bay D L using land hd ep h hp B
  have tk : Tendsto Prod.fst r.germ atTop := tendsto_fst
  have tx : Tendsto Prod.snd r.germ (𝓝 r.center) := tendsto_snd
  have eventual : ∀ᶠ w in r.germ,
      w.2 ∈ ball r.center ρ ∧ (∀ b, D b w.1 w.2) ∧ r.Run bay w.1 w.2 := by
    filter_upwards [tx.eventually (ball_mem_nhds _ (half_pos hp)),
      tk.eventually E.valid, tk.eventually B, eventually_all.mpr (fun b => (L b).eventual),
      tx.fst_nhds.eventually (ball_mem_nhds _ h.ready.pos),
      tk.eventually (grows.eventually (eventually_ge_atTop H)),
      tk.eventually (shrinks.eventually (ge_mem_nhds (half_pos hp)))]
      with w hx v b d p c s
    have move : dist w.2 r.center + rad w.1 1 ≤ ρ := (add_le_add hx.le s).trans_eq (add_halves _)
    have m := ball_subset_ball (half_le_self hp.le) hx
    exact ⟨m, d, fun i => (L i).access (d i), p, v _ m,
      fun i hi => ⟨two _, ((b.mark i hi).move move).mono (fits w.1)⟩,
      fun i hi => ⟨two _, ((b.knot i hi).move move).mono c⟩⟩
  obtain ⟨_, u, _, v, rdy⟩ := eventually_prod_iff.mp eventual
  obtain ⟨a, ha, av⟩ := Metric.mem_nhds_iff.mp v
  refine ⟨bay, a, h, ha, fun b => (L b).compact, fun b => (L b).valid, ?_,
    fun b => (L b).est, ?_⟩
  · filter_upwards [u, eventually_gt_atTop (r.J true),
      shrinks.eventually (ge_mem_nhds (half_pos ha)), eventually_all.mpr
        (fun b => pay_compact h.ready.shell (fun x hx => (h.ready.nc b x hx).analyticAt))]
      with K k hi s chron
    exact ⟨h, hi, s, chron, fun hx => (rdy k (av hx)).2.2⟩
  · intro α C K x rk pk kt xmem
    have hh := ((kt.eventually u).and xmem).mono fun i h => rdy h.1 (av h.2)
    have runs := E.runs C K x rk pk kt (hh.mono fun _ h => h.1)
    exact ⟨runs, fun b => (runs.endpt b).trans ((L b).runs (hh.mono fun _ h => h.2.1 b))⟩

/-! ### Buffers in endpoint coordinates -/

variable {bay : Bool → Set (Loc d)} {a : ℝ}

theorem Session.pos (h : r.Session M bay a K) : 0 < a :=
  (div_pos_iff_of_pos_right zero_lt_two).mp ((Budget.pos ..).trans_le h.radius)

theorem Session.inner (h : r.Session M bay a K) :
    ball r.center (a / 2) ⊆ ball r.center a :=
  ball_subset_ball (half_le_self h.pos.le)

/-- Germ of right inverse reaching into the input patch. -/
theorem Session.germ (h : r.Session M bay a K)
    (hx : x ∈ ball r.center a) (b : Bool) :
    ∀ᶠ y in 𝓝 (r.endpt b K x),
      r.back b K y ∈ ball r.center a ∧ r.endpt b K (r.back b K y) = y := by
  have e := (h.run hx).ends b
  have c := e.backward.continuous.tendsto
  rw [e.left] at c
  exact (c.eventually (isOpen_ball.mem_nhds hx)).and
    ((eventually_mem_set.mpr (ball_mem_nhds _ (Budget.pos ..))).mono e.right)

/-- Buffer of right inverse, around inner endpoints. -/
theorem Session.buffer (h : r.Session M bay a K)
    (hx : x ∈ ball r.center (a / 2)) {b : Bool} {y : Loc d}
    (hy : y ∈ ball (r.endpt b K x) (rad K 10)) :
    r.back b K y ∈ ball r.center a ∧ r.endpt b K (r.back b K y) = y := by
  have e := (h.run (h.inner hx)).ends b
  have hy' := e.backward.maps 1 hy
  rw [e.left] at hy'
  exact ⟨(dist_triangle _ x _).trans_lt ((add_lt_add (hy'.trans_le h.radius) hx).trans_eq
    (add_halves _)), e.right y (ball_subset_ball (anti (by decide)) hy)⟩

/-- Transferring estimates on tour inputs to physical endpoint estimates. -/
theorem Session.transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : r.Session M bay a K) (hx : x ∈ ball r.center (a / 2)) {b : Bool}
    {f : Input d → E} {g : Loc d → E} {q : ℕ} (hq : 1 ≤ q)
    (hf : Cost K q x f)
    (hg : ∀ z ∈ ball r.center a, g (r.endpt b K z) = f z) :
    Cost K (9 + q) (r.endpt b K x) g := by
  have e := (h.run (h.inner hx)).ends b
  rw [← e.left] at hf
  refine ⟨two _, (hf.comp e.backward).bound.congr fun y hy => ?_⟩
  obtain ⟨m, eq⟩ := h.buffer hx (ball_subset_ball (anti (by omega)) hy)
  exact (congrArg g eq.symm).trans (hg _ m)

end Route
end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

/-!
## Part 2: Traversing a parabolic route

We build the middle leg, with its arrow and chopped path, from a session
(all data at a single K; see Part 1).

We read out the chopped path using the chronometric data of individual
steps (recorded in compact coordinates), then restore the possibly huge
outer position. The physical record proves these fit together. The full
arrow comes from the orbit on our patch; as usual extended arbitrarily
off it.

Results are stated at this one K with analytic tuition charged in powers of
our budget unit. See Part 3 for collecting in families as the scale varies,
aggregating the moment estimates, and parallel access.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Route

open Filter Metric Set Topology
open Budget Two Final Triple
open scoped FastNormed FastBox FastCoord

variable {d : ℕ}

variable (r : Route d) (K : ℕ)

/-! ### Readout -/

def yaw (i : ℕ) (x : Input d) := ((r.tour K).mark i x).2.1
def time (i : ℕ) (x : Input d) := ((r.tour K).mark i x).2.2

def finalYaw := r.yaw K (r.count K)
def finalTime := r.time K (r.count K)

def fee (x : Input d) :=
  r.finalTime K x - x.1.1 * r.finalYaw K x

/-- Readings for the forward arrow, from mixed input. -/
def forward (x : Input d) :=
  (r.ep false K x, r.fee K x, r.finalYaw K x)

/-- Readings for its inverse. -/
def backward (x : Input d) :=
  (r.ep true K x, -r.fee K x, -r.finalYaw K x)

def unit (i : ℕ) := dy ((r.layout K).level i)
def side (i : ℕ) := (r.layout K).side i

def arg (i : ℕ) (x : Input d) : StepArg d :=
  (x.1, r.unit K i, (r.tour K).knot i x, r.yaw K i x)

/-- For dummy last step, read out the preceding step. -/
def index (i : ℕ) := if i < r.count K then i else i - 1

def σ (i : ℕ) := r.unit K (r.index K i) ^ 2

/-- One step readout from mixed input: initial state and step
duration. At last index use final state (and dummy duration). -/
def pair (i : ℕ) (x : Input d) : Pt d × ℝ :=
  let j := r.index K i
  let w := r.c.chron (r.side K j) (r.arg K j x)
  let z := if i < r.count K then w.1 else w.2.1
  (shrink (r.σ K i)⁻¹ z, w.2.2)

def steps : Compact.Steps d where
  count := r.count K
  x i y := (r.pair K i (r.back true K y)).1
  t i y := (r.pair K i (r.back true K y)).2

def Extends (a : ℝ) (A : Arr d) : Prop :=
  ∀ x ∈ ball r.center a,
    A.eval (r.endpt true K x) = r.endpt false K x ∧
    A.K (r.endpt true K x) = r.fee K x

open Classical in
def iso (a : ℝ) : Arr d :=
  if h : ∃ A, r.Extends K a A then h.choose else 1

def dom (a : ℝ) (b : Bool) :=
  r.endpt b K '' ball r.center (a / 2)

/-- The middle construction for traversal. Domain corresponds to
the input patch at half radius. -/
def middle (a : ℝ) : Compact.Middle d where
  dom := r.dom K a true
  iso := r.iso K a
  steps := r.steps K
  σ := r.σ K

/-! ### Physical path -/

def loc (i : ℕ) (x : Input d) :=
  packed x.1 ((r.tour K).mark i x).1

def state (i : ℕ) (x : Input d) :=
  endpoint r.cut (r.yaw K i x) (r.loc K i x)

/-- Passage along an individual step, stated for marks. -/
structure March (M : ℕ) (c : Cycle d)
    (b : Bool) (p : Param) (ε : ℝ) (y : Knot (Center d))
    (u v : Mark (Center d)) : Prop where
  orbit : OnOrbit c.cut c.cut (packed p u.1) (packed p v.1)
    (v.2.2 - u.2.2) (v.2.1 - u.2.1)
  low : c.low ≤ v.2.2 - u.2.2
  record : c.StepRecord M b p ε y u.2.1
    (endpoint c.cut u.2.1 (packed p u.1))
    (endpoint c.cut v.2.1 (packed p v.1))
    (v.2.2 - u.2.2)

variable {r K} {M i : ℕ} {bay : Bool → Set (Loc d)} {a : ℝ} {x : Input d}

/-- From positive leg orientation to chronological -/
theorem march (pa : PassageAPI d)
    {b : Bool} {c : Cycle d} {p : Param} {ε : ℝ} {y : Knot (Center d)}
    {C κ : ℝ} {S : Step Param (Center d)} {u v : Mark (Center d)}
    (P : c.Physical M b p ε y
      (packed p (toReduced κ C b ε y))
      (packed p (toReduced κ C b ε (S.next p ε y)))
      (S.time p ε y) (S.yaw p ε y))
    (F : S.Follows p κ C b ε y (if b then u else v) (if b then v else u))
    (hu : |u.2.1| < c.δ) :
    March M c b p ε y u v := by
  rcases F with ⟨u₀, v₀, t⟩
  rw [← u₀, ← v₀] at P
  have r := P.record _ hu
  cases b
  · change u.2 = v.2 + (_, _) at t
    have e : v.2.1 - u.2.1 = -S.yaw p ε y := by
      rw [t]; exact sub_add_cancel_left _ _
    have s : v.2.2 - u.2.2 = -S.time p ε y := by
      rw [t]; exact sub_add_cancel_left _ _
    constructor
    · rw [s, e]
      exact pa.reverse P.orbit
    · rw [s]
      exact P.time.1
    · rw [s, show v.2.1 = u.2.1 + -S.yaw p ε y from sub_eq_iff_eq_add'.mp e]
      exact r
  · change v.2 = u.2 + (_, _) at t
    constructor
    · rw [t, Prod.fst_add, Prod.snd_add, add_sub_cancel_left, add_sub_cancel_left]
      exact P.orbit
    · rw [t, Prod.snd_add, add_sub_cancel_left]
      exact P.time.1
    · rw [t, Prod.snd_add, add_sub_cancel_left]
      exact r

/-- Session with available passage API. -/
structure Pass (r : Route d) (M : ℕ) (bay : Bool → Set (Loc d)) (a : ℝ) (K : ℕ) : Prop
    extends r.Session M bay a K where
  hd : d = 2 ∨ d = 3
  api : PassageAPI d

namespace Pass
variable (h : r.Pass M bay a K)
include h

theorem length : 0 < r.count K :=
  ((Layout.span_pos (l := r.layout K)).mpr h.enough).trans_le (Nat.le_add_right ..)

theorem step (hx : x ∈ ball r.center a) (hi : i < r.count K) :
    March M r.c (r.side K i) x.1 (r.unit K i) ((r.tour K).knot i x)
      ((r.tour K).mark i x) ((r.tour K).mark (i + 1) x) := by
  have g := h.run hx
  have e : r.unit K i < r.c.δ :=
    (dy_antitone ((r.layout K).le_level i)).trans_lt (h.ready.small _)
  obtain ⟨hy, _, F⟩ := g.valid.step i hi
  have P := h.ready.ready.physical (r.side K i) g.param ⟨dy_pos _, e⟩ hy
  exact march h.api P F (g.valid.yaw i hi.le)

theorem shell (hx : x ∈ ball r.center a) (hi : i < r.count K) :
    r.arg K i x ∈ r.c.shell :=
  (h.step hx hi).record.mem

theorem start (hx : x ∈ ball r.center a) :
    r.loc K 0 x = r.endpt true K x ∧ r.yaw K 0 x = 0 ∧ r.time K 0 x = 0 := by
  unfold loc yaw time
  rw [(h.run hx).valid.start]
  exact ⟨rfl, rfl, rfl⟩

theorem finish (hx : x ∈ ball r.center a) :
    r.loc K (r.count K) x = r.endpt false K x :=
  congrArg (packed x.1) (h.run hx).valid.finish

theorem trans {p q z : Loc d} {t s ℓ L : ℝ}
    (h₁ : OnOrbit r.cut r.cut p q t ℓ)
    (h₂ : OnOrbit r.cut r.cut q z (s - t) (L - ℓ)) :
    OnOrbit r.cut r.cut p z s L := by
  have a := (h.api.iff_hop h₁.start h₁.finish h₁.params).mp h₁
  have b := (h.api.iff_hop h₂.start h₂.finish h₂.params).mp h₂
  rw [h₁.params] at b
  apply (h.api.iff_hop h₁.start h₂.finish (h₂.params.trans h₁.params)).mpr
  have e : (s, L) = (t, ℓ) + (s - t, L - ℓ) := (add_sub_cancel _ _).symm
  rw [e]
  exact a.trans b h₁.start.param.2 h.hd

/-- Along one orbit between both endpoints. -/
theorem orbit (hx : x ∈ ball r.center a) :
    OnOrbit r.cut r.cut (r.endpt true K x) (r.endpt false K x)
      (r.finalTime K x) (r.finalYaw K x) := by
  obtain ⟨p, y, t⟩ := h.start hx
  suffices ∀ i, 0 < i → i ≤ r.count K →
      OnOrbit r.cut r.cut (r.loc K 0 x) (r.loc K i x) (r.time K i x) (r.yaw K i x) by
    rw [← p, ← h.finish hx]
    exact this _ h.length le_rfl
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro hle
    have o : OnOrbit r.cut r.cut (r.loc K 0 x) (r.loc K 1 x)
        (r.time K 1 x - r.time K 0 x) (r.yaw K 1 x - r.yaw K 0 x) :=
      (h.step hx hle).orbit
    rwa [t, y, sub_zero, sub_zero] at o
  | succ i _ ih =>
    exact fun hle => h.trans (ih (Nat.le_of_lt hle)) (h.step hx hle).orbit

/-! ### Scalar lift -/

/-- Extending the endpoint map by the permutation lemma. -/
theorem perm (p : Param) :
    ∃ e : Equiv.Perm (PC d), ∀ x ∈ ball r.center a, x.1 = p →
      e (r.ep true K x) = r.ep false K x := by
  let inv b z := r.back b K (p, z)
  let U := {x ∈ ball r.center a | x.1 = p}
  let D b := r.ep b K '' U
  let f := r.ep false K ∘ inv true
  have left (b) {x} (hx : x ∈ U) : inv b (r.ep b K x) = x := by
    unfold inv
    rw [← hx.2]
    exact ((h.run hx.1).ends b).left
  have bound (b) : Bornology.IsBounded (D b) := by
    refine (isBounded_iff_forall_norm_le).mpr ⟨cap K 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ((h.run hx.1).ends b).forward.snd.norm
  have goes {x} (hx : x ∈ U) : f (r.ep true K x) = r.ep false K x :=
    congrArg (r.ep false K) (left true hx)
  have maps : MapsTo f (D true) (D false) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hx, (goes hx).symm⟩
  have inj : LeftInvOn (r.ep true K ∘ inv false) f (D true) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [goes hx]
    exact congrArg (r.ep true K) (left false hx)
  obtain ⟨e, he⟩ := h.api.perm f (D true) inj.injOn (bound _) ((bound _).subset maps.image_subset)
  exact ⟨e, fun x hx hy => (he ⟨x, ⟨hx, hy⟩, rfl⟩).trans (goes ⟨hx, hy⟩)⟩

theorem iso_extends : r.Extends K a (r.iso K a) := by
  choose e he using h.perm
  have z : ∃ A, r.Extends K a A := by
    refine ⟨⟨e, r.fee K ∘ r.back true K⟩, fun x hx => ?_⟩
    exact ⟨Prod.ext rfl (he _ x hx rfl),
      congrArg (r.fee K) ((h.run hx).ends true).left⟩
  rw [iso, dite_eq_left z]
  exact z.choose_spec

/-- From orbit passage to scalar lift (using continuity suffices).
Thus time and yaw readings of the arrow will also be the ones we
established on our traversal. -/
theorem lift (hx : x ∈ ball r.center a) :
    (r.iso K a).Reg (epochPrim d) (epochPrim d) (r.endpt true K x) ∧
    (r.iso K a).clock (epochPrim d) (r.endpt true K x) = r.finalTime K x ∧
    (r.iso K a).yaw (epochPrim d) (r.endpt true K x) = r.finalYaw K x := by
  let A := r.iso K a
  have s := h.run hx
  have v := (s.ends true).backward.continuous
  have germ := h.germ hx true
  have m := s.mark _ le_rfl
  let u := r.endpt true K x
  have l : r.back true K u = x := (s.ends true).left
  have eq : A.f =ᶠ[𝓝 u] r.ep false K ∘ r.back true K := by
    filter_upwards [germ] with y hy
    have e := (h.iso_extends _ hy.1).1
    rw [hy.2] at e
    exact congrArg Prod.snd e
  have c : ContinuousAt A.f u := by
    refine (ContinuousAt.comp (g := r.ep false K) ?_ v).congr eq.symm
    rw [l]
    exact (s.ends false).forward.snd.continuous
  have t : ContinuousAt (r.finalTime K ∘ r.back true K) u := by
    refine ContinuousAt.comp ?_ v
    rw [l]
    exact m.snd.snd.continuous
  have q : ContinuousAt (r.finalYaw K ∘ r.back true K) u := by
    refine ContinuousAt.comp ?_ v
    rw [l]
    exact m.snd.fst.continuous
  obtain ⟨reg, _, ev⟩ := h.api.lift (c := r.cut) (k := r.cut) c t q (by
    filter_upwards [germ] with y hy
    have o := h.orbit hy.1
    obtain ⟨go, k⟩ := h.iso_extends _ hy.1
    rw [hy.2] at o go k
    rw [← go] at o
    exact ⟨o, k⟩)
  have w := ev.self_of_nhds
  rw [Function.comp_apply, Function.comp_apply, l] at w
  exact ⟨reg, w⟩

theorem forward_eq (hx : x ∈ ball r.center a) :
    CE.readout (epochPrim d) (r.iso K a) (r.endpt true K x) = r.forward K x := by
  obtain ⟨g, f⟩ := h.iso_extends _ hx
  exact Prod.ext (congrArg Prod.snd g) (Prod.ext f (h.lift hx).2.2)

theorem backward_reg (hx : x ∈ ball r.center a) :
    (r.iso K a)⁻¹.Reg (epochPrim d) (epochPrim d) (r.endpt false K x) := by
  rw [← (h.iso_extends _ hx).1]
  exact (h.lift hx).1.inv

theorem backward_eq (hx : x ∈ ball r.center a) :
    CE.readout (epochPrim d) (r.iso K a)⁻¹ (r.endpt false K x) = r.backward K x := by
  obtain ⟨g, f⟩ := h.iso_extends _ hx
  obtain ⟨reg, _, y⟩ := h.lift hx
  have e := Arr.eval_inv_eval (r.iso K a) (r.endpt true K x)
  rw [← g, CE.readout, Arr.K_inv, reg.yaw_inv, y, e, f]
  exact Prod.ext (congrArg Prod.snd e) rfl

theorem reaches :
    (r.iso K a).eval '' r.dom K a true = r.dom K a false := by
  rw [dom, dom, ← image_comp]
  exact EqOn.image_eq (fun _ hx => (h.iso_extends _ (h.inner hx)).1)

/-! ### Chopped path -/

theorem index_lt (hi : i ≤ r.count K) : r.index K i < r.count K := by
  unfold index
  split
  · assumption
  · have := h.length
    omega

omit h in
theorem sigma_pos : 0 < r.σ K i :=
  pow_pos (dy_pos _) _

theorem sigma_range (hi : i ≤ r.count K) :
    rad K 1 ≤ r.σ K i ∧ r.σ K i ≤ 1 := by
  have s := dy_antitone (Layout.level_lt (h.index_lt hi)).le
  refine ⟨(fits_rad K).trans ?_, pow_le_one₀ (dy_pos _).le (dy_le_one _)⟩
  exact (pow_le_pow_of_le_one (dy_pos K).le (dy_le_one K)
    (show 2 ≤ 12 by decide)).trans (pow_le_pow_left₀ (dy_pos K).le s _)

theorem segment (hx : x ∈ ball r.center a) (hi : i < r.count K) :
    r.c.chron (r.side K i) (r.arg K i x) =
      (shrink (r.unit K i ^ 2) (r.state K i x),
       shrink (r.unit K i ^ 2) (r.state K (i + 1) x),
       r.time K (i + 1) x - r.time K i x) :=
  (h.step hx hi).record.chron

theorem reads (hx : x ∈ ball r.center a) (i) :
    (r.middle K a).readout i (r.endpt true K x) =
      (r.forward K x, r.pair K i x) :=
  Prod.ext (h.forward_eq hx) (congrArg (r.pair K i) ((h.run hx).ends true).left)

theorem state_eq (hx : x ∈ ball r.center a) (hi : i ≤ r.count K) :
    (r.steps K).x i (r.endpt true K x) = r.state K i x := by
  suffices z : (r.pair K i x).1 = _ from
    (congrArg (fun w => w.2.1) (h.reads hx i)).trans z
  dsimp only [pair]
  rw [h.segment hx (h.index_lt hi)]
  split
  · rename_i hh
    exact (shrink_inv_shrink sigma_pos.ne' _).trans
      (congrArg (fun j => r.state K j x) (ite_eq_left hh))
  · refine (shrink_inv_shrink sigma_pos.ne' _).trans
      (congrArg (fun j => r.state K j x) ?_)
    rw [index, ite_eq_right ‹_›]
    have := h.length
    omega

theorem time_eq (hx : x ∈ ball r.center a) (hi : i < r.count K) :
    (r.steps K).t i (r.endpt true K x) = r.time K (i + 1) x - r.time K i x := by
  suffices z : (r.pair K i x).2 = _ from
    (congrArg (fun w => w.2.2) (h.reads hx i)).trans z
  dsimp only [pair]
  rw [index, ite_eq_left hi, h.segment hx hi]

theorem record (hx : x ∈ ball r.center a) (hi : i < r.count K) :
    r.c.StepRecord M (r.side K i) x.1 (r.unit K i) ((r.tour K).knot i x) (r.yaw K i x)
      ((r.steps K).x i (r.endpt true K x))
      ((r.steps K).x (i + 1) (r.endpt true K x))
      ((r.steps K).t i (r.endpt true K x)) := by
  rw [h.time_eq hx hi, h.state_eq hx hi.le, h.state_eq hx hi]
  exact (h.step hx hi).record

theorem duration (hx : x ∈ ball r.center a) :
    (r.steps K).duration (r.endpt true K x) =
      (r.iso K a).clock (epochPrim d) (r.endpt true K x) := by
  rw [(h.lift hx).2.1, Compact.Steps.duration]
  have s := Finset.sum_range_sub (fun i => r.time K i x) (r.count K)
  rw [(h.start hx).2.2, sub_zero] at s
  exact (Finset.sum_congr rfl (fun _ hi => h.time_eq hx (Finset.mem_range.mp hi))).trans s

theorem clock (hx : x ∈ ball r.center a) :
    r.count K * r.c.low ≤ (r.iso K a).clock (epochPrim d) (r.endpt true K x) := by
  rw [← h.duration hx, Compact.Steps.duration, ← nsmul_eq_mul,
    ← Finset.card_range (r.count K), ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  have s := Finset.mem_range.mp hi
  rw [h.time_eq hx s]
  exact (h.step hx s).low

theorem good (hx : x ∈ ball r.center a) (ht : 1 ≤ r.count K * r.c.low) :
    Compact.Middle.GoodAt r.cut r.cut r.c.footprint (r.middle K a) (r.endpt true K x) := by
  have g := (h.iso_extends _ hx).1
  obtain ⟨reg, _, w⟩ := h.lift hx
  have O := h.orbit hx
  unfold middle
  refine ⟨O.start, ?_, reg, ?_, ?_, h.duration hx,
    ((ht.trans (h.clock hx)).trans_eq (h.duration hx).symm), ?_⟩ <;> dsimp only
  · rw [g]; exact O.finish
  · rw [h.state_eq hx (Nat.zero_le _), state, (h.start hx).1, (h.start hx).2.1,
      endpoint, azimuth_zero]
    rfl
  · rw [g, w, show (r.steps K).count = r.count K from rfl,
      h.state_eq hx le_rfl, state, h.finish hx]
    rfl
  · intro i hi
    change i < r.count K at hi
    rw [σ, index, ite_eq_left hi]
    exact (h.record hx hi).remote

/-! ### Estimates -/

theorem arrow_cost (hx : x ∈ ball r.center a) :
    Cost K 3 x (r.forward K) ∧ Cost K 3 x (r.backward K) := by
  have s := h.run hx
  have m := s.mark _ le_rfl
  have y := m.snd.fst
  have f : Cost K 3 x (r.fee K) :=
    m.snd.snd.sub ((s.ends true).forward.fst.fst.smul m.snd.fst)
  have ep b := (s.ends b).forward.snd
  exact ⟨(ep false).pair (f.pair y), (ep true).pair (f.neg.pair y.neg)⟩

theorem arg_cost (hx : x ∈ ball r.center a) (hi : i < r.count K) :
    Cost K 1 x (r.arg K i) := by
  have s := h.run hx
  have c : Cost K 1 x (fun _ => r.unit K i) :=
    .const (two K) ((Real.norm_of_nonneg (dy_pos _).le).le.trans
      ((dy_le_one _).trans (one K 1)))
  exact (s.ends true).forward.fst.pair (c.pair ((s.knot i hi).pair (s.mark i hi.le).snd.fst))

theorem pair_cost (hx : x ∈ ball r.center a) (hi : i ≤ r.count K) :
    Cost K 5 x (r.pair K i) := by
  let j := r.index K i
  let w z := r.c.chron (r.side K j) (r.arg K j z)
  have hj := h.index_lt hi
  have p : Cost K 4 x w := (h.chron _ _ (h.shell hx hj)).comp (h.arg_cost hx hj)
  have b : Cost K 4 x (fun z => if i < r.count K then (w z).1 else (w z).2.1) := by
    by_cases l : i < r.count K
    · simpa only [l, ite_true] using p.fst
    · simpa only [l, ite_false] using p.snd.fst
  have u : Cost K 1 x (fun _ => (r.σ K i)⁻¹) := by
    refine .const (two K) ((Real.norm_of_nonneg (inv_pos.mpr sigma_pos).le).le.trans ?_)
    exact (inv_anti₀ (Budget.pos K 1) (h.sigma_range hi).1).trans_eq (inv_inv _)
  exact (((u.smul b.fst.fst).pair b.fst.snd).pair b.snd).pair p.snd.snd

theorem readout_cost (hx : x ∈ ball r.center (a / 2)) (hi : i ≤ r.count K) :
    Cost K 14 (r.endpt true K x) ((r.middle K a).readout i) := by
  have p := h.pair_cost (h.inner hx) hi
  have f := (h.arrow_cost (h.inner hx)).1
  exact h.transfer hx (by decide) (f.pair p) (fun z hz => h.reads hz i)

theorem inverse_cost (hx : x ∈ ball r.center (a / 2)) :
    Cost K 14 (r.endpt false K x) (CE.readout (epochPrim d) (r.iso K a)⁻¹) := by
  have f := (h.arrow_cost (h.inner hx)).2.relax (show 3 ≤ 5 by decide)
  exact h.transfer hx (by decide) f (fun z hz => h.backward_eq hz)

/-! ### At a prescribed buffer and allowance -/

variable {s H : ℝ} {p : Loc d} {b : Bool}
variable (hs : s ≤ rad K 15) (hH : cap K 15 ≤ H)

/-- Lift the thickened domain into our patch. -/
theorem on {u : ℝ} (hu : u ≤ rad K 10)
    (hp : p ∈ thickening u (r.dom K a b)) :
    r.back b K p ∈ ball r.center a ∧ r.endpt b K (r.back b K p) = p := by
  obtain ⟨_, ⟨x, hx, rfl⟩, d⟩ := mem_thickening_iff.mp hp
  exact h.buffer hx (d.trans_le hu)

include hs

theorem access (hp : p ∈ thickening s (r.dom K a b)) :
    r.back b K p ∈ ball r.center a ∧ r.endpt b K (r.back b K p) = p :=
  h.on (hs.trans (anti (by decide))) hp

theorem ends (hp : p ∈ thickening s (r.dom K a true)) :
    p ∈ bay true ∧ (r.iso K a).eval p ∈ bay false := by
  obtain ⟨hx, e⟩ := h.access hs hp
  rw [← e, (h.iso_extends _ hx).1]
  exact ⟨((h.run hx).ends _).mem, ((h.run hx).ends _).mem⟩

include hH

omit h in
theorem move {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Loc d → E} (hp : p ∈ thickening s (r.dom K a b))
    (hf : ∀ x ∈ ball r.center (a / 2), Cost K 14 (r.endpt b K x) f) :
    ABound s f p H := by
  obtain ⟨_, ⟨x, hx, rfl⟩, d⟩ := mem_thickening_iff.mp hp
  exact ((hf x hx).bound.move
    ((add_le_add (d.le.trans hs) hs).trans (double_rad K 14))).mono
      ((cap_mono (Nat.le_succ 14)).trans hH)

theorem bounded (hc : (r.count K : ℝ) ≤ H) (ht : 1 ≤ r.count K * r.c.low) :
    Compact.Middle.Bounded r.cut r.cut r.c.footprint s H (r.middle K a) := by
  refine ⟨hc, fun i hi => ?_, fun y hy => ?_, fun y hy i hi => ?_⟩
  · obtain ⟨u, v⟩ := h.sigma_range hi
    exact ⟨hs.trans ((anti (show 1 ≤ 15 by decide)).trans u),
      v.trans ((one K 15).trans hH)⟩
  · obtain ⟨hx, e⟩ := h.access hs hy
    rw [← e]
    exact h.good hx ht
  · exact move hs hH hy (fun _ hx => h.readout_cost hx hi)

theorem read (hp : p ∈ thickening s (r.dom K a false)) :
    Compact.ReadAt s H (epochPrim d) (epochPrim d) (r.iso K a)⁻¹ p := by
  refine ⟨?_, fun y hy => ?_, move hs hH hp (fun _ hx => h.inverse_cost hx)⟩
  · obtain ⟨hx, e⟩ := h.access hs hp
    rw [← e]
    exact ((h.run hx).ends false).forward.norm.trans
      ((cap_mono (show 1 ≤ 15 by decide)).trans hH)
  · have v : s + s ≤ rad K 10 := ((add_le_add hs hs).trans (double_rad K 14)).trans
      (anti (by decide))
    obtain ⟨hx, e⟩ := h.on v (thickening_thickening_subset s s _
      (ball_subset_thickening hp s hy))
    rw [← e]
    exact h.backward_reg hx

end Pass
end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Route

/-!
## Part 3: A middle passage with long duration and large moments

On a parabolic route, take the dyadic turnaround index K for inverse
square-root scale comparable to L^(-ρ/2). We combine the estimates and
predictions of Parts 1 and 2.

The number of steps gives duration bounded below by a constant times
L^(3ρ/2), hence eventually at least four times L^ρ. The moment of order j picks
up another L^(jρ) on the terminal blocks, without cancellation:
the sector estimates apply to every chopped piece on both legs.

Parallel access is direct from excursion data and NC analysis on compacts:
using the access equivalence from endpoints to inputs does **not** require
searching for a preimage or testing domain membership. All requests are
on-promises, including the buffers about stated domains.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

open Filter Metric Set Topology NC
open Budget Rates Two Final Triple
open scoped FastNormed FastBox FastCoord

namespace Route

variable {d : ℕ}

def turn (k : Knobs) (n : ℕ) := ⌈k.ρ / 2 * n⌉₊

def price (k : Knobs) (n : ℕ) := scaleL n ^ k.lo 30700
def width (k : Knobs) (n : ℕ) := scaleL n ^ (-k.lo 30700)
def wait (k : Knobs) (n : ℕ) := 4 * scaleL n ^ k.ρ

/-- Moment contribution at single step scale j (s indexes the order). -/
def growth (j s : ℕ) := ((dy j ^ 2) ^ s)⁻¹

/-- We use the last-level growth on both sides; other steps are no larger. -/
def peak (K s : ℕ) := growth (K - 1) s

/-- Slot ready for use at n. -/
structure Slot (r : Route d) (k : Knobs) (M : ℕ) (bay : Bool → Set (Loc d))
    (a : ℝ) (n : ℕ) : Prop extends r.Pass M bay a (turn k n) where
  wide : width k n ≤ rad (turn k n) 15
  pay : cap (turn k n) 15 ≤ price k n
  count : (r.count (turn k n) : ℝ) ≤ price k n
  wait : max 1 (wait k n) ≤ r.count (turn k n) * r.c.low

structure Factory (r : Route d) (k : Knobs) (M : ℕ) (bay : Bool → Set (Loc d))
    (a : ℝ) : Prop extends r.Patch M bay a where
  slots : ∀ᶠ n in atTop, r.Slot k M bay a n

variable {r : Route d} {M K n : ℕ} {bay : Bool → Set (Loc d)} {a : ℝ}

/-! ### Rates -/

theorem turn_grows (k : Knobs) : Tendsto (turn k) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos (k.lo_pos 31000))
  exact tendsto_atTop.mpr fun n =>
    (h.eventually (eventually_ge_atTop (n : ℝ))).mono fun _ h =>
      Nat.cast_le.mp (h.trans (Nat.le_ceil _))

def span (K : ℕ) : ℝ := 8 ^ K

section
variable (k : Knobs)

theorem dy_weight [k.Strong] : Weight atTop scaleL (fun n => dy (turn k n)) (-(k.ρ / 2)) := by
  have w : Weight atTop scaleL (grain (k.ρ / 2)) (-(k.ρ / 2)) := by rates scaleL.tendsto
  refine w.congr (.of_forall fun n => ?_)
  dsimp only
  rw [dy, turn, one_div, inv_pow, grain]

variable [k.Strong]

theorem span_weight : Weight atTop scaleL (fun n => span (turn k n)) (1.5 * k.ρ) := by
  have w : Weight atTop scaleL (fun n => (dy (turn k n) ^ 3)⁻¹) (1.5 * k.ρ) := by
    rates scaleL.tendsto [dy_weight k]
  refine w.congr (.of_forall fun n => ?_)
  dsimp only
  rw [span, dy_cube, inv_inv]

theorem peak_weight (j : ℕ) :
    Weight atTop scaleL (fun n => peak (turn k n) j) (k.ρ * j) := by
  have w : Weight atTop scaleL (fun n => dy (turn k n - 1)) (-(k.ρ / 2)) := by
    have w : Weight atTop scaleL (fun n => dy (turn k n) * 2) (-(k.ρ / 2)) := by
      rates scaleL.tendsto [dy_weight k]
    apply w.congr
    filter_upwards [(turn_grows k).eventually (eventually_ge_atTop 1)] with n hn
    have t := dy_succ (turn k n - 1)
    rw [Nat.sub_add_cancel hn] at t
    rw [t, div_mul_cancel₀ _ two_ne_zero]
  unfold peak growth
  rates scaleL.tendsto [w]

end

/-- Step count bounds and many steps in the terminal level. -/
theorem Pass.many (h : r.Pass M bay a K) :
    ∃ s : Finset ℕ, span K / 2 ≤ s.card ∧ s ⊆ Finset.range (r.count K) ∧
      ∀ i ∈ s, (r.layout K).level i = K - 1 := by
  obtain ⟨s, c, sub, ell⟩ := Layout.many_last (l := r.layout K) h.enough
  refine ⟨s, (div_le_iff₀' zero_lt_two).mpr ?_, sub, fun i hi => (ell i hi).2⟩
  unfold span
  change 8 ^ K ≤ _ at c
  exact_mod_cast c

theorem Pass.many_count (h : r.Pass M bay a K) :
    span K / 2 ≤ r.count K := by
  obtain ⟨s, c, sub, _⟩ := h.many
  exact c.trans (Nat.cast_le.mpr
    ((Finset.card_le_card sub).trans_eq (Finset.card_range _)))

theorem count_le : (r.count K : ℝ) ≤ 2 * span K := by
  unfold count span
  exact_mod_cast (r.layout K).total_le

/-- Verify price-tag allowances eventually cover the price sheet. -/
theorem factory (hd : d = 2 ∨ d = 3) (ep : EpochCut.API d) (pa : PassageAPI d)
    (h : r.Ready M) (k : Knobs) [k.Strong] :
    ∃ bay a, r.Factory k M bay a := by
  obtain ⟨bay, a, p⟩ := h.patch hd ep
  refine ⟨bay, a, p, ?_⟩
  have c : ∀ᶠ n in atTop, 2 * span (turn k n) ≤ price k n := by
    rates scaleL.tendsto [span_weight k]
  have w : ∀ᶠ n in atTop, max 1 (wait k n) ≤ span (turn k n) / 2 * r.c.low := by
    rates scaleL.tendsto [span_weight k, h.ready.low]
  have cost : ∀ᶠ n in atTop, cap (turn k n) 15 ≤ price k n := by
    rates scaleL.tendsto [dy_weight k]
  filter_upwards [(turn_grows k).eventually p.session, c, w, cost] with n hn hc hw hcost
  have pass : r.Pass M bay a (turn k n) := ⟨hn, hd, pa⟩
  refine ⟨pass, ?_, hcost, count_le.trans hc, hw.trans
    (mul_le_mul_of_nonneg_right pass.many_count h.ready.low.le)⟩
  rw [width, Real.rpow_neg (pow_nonneg zero_le_two _)]
  exact inv_anti₀ (zero_lt_one.trans_le (one ..)) hcost

/-! ### Aggregating moments -/

theorem growth_pos (j s : ℕ) : 0 < growth j s :=
  inv_pos.mpr (pow_pos (pow_pos (dy_pos j) _) _)

theorem growth_mono {i j s : ℕ} (h : i ≤ j) : growth i s ≤ growth j s :=
  inv_anti₀ (pow_pos (pow_pos (dy_pos _) _) _)
    (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (dy_pos _).le (dy_antitone h) _) _)

def term (r : Route d) (K j : ℕ) (p : Loc d) (i : ℕ) :=
  Compact.stepMoment j p.1.mass ((r.steps K).x i p) ((r.steps K).t i p)

namespace Pass

variable (h : r.Pass M bay a K) {j : ℕ} (hj : j ∈ Icc 2 M)
    {p : Loc d} (hp : p ∈ r.dom K a true)
include h hj hp

theorem term_bound {i : ℕ} (hi : i ∈ Finset.range (r.count K)) :
    growth ((r.layout K).level i) j * r.c.low ≤ r.c.phase j (r.term K j p i) ∧
    ‖r.term K j p i‖ ≤ peak K j * r.c.high := by
  obtain ⟨x, hx, rfl⟩ := hp
  have lt := Finset.mem_range.mp hi
  obtain ⟨u, v⟩ := (h.record (h.inner hx) lt).moment j hj
  have pos := pow_pos (pow_pos (dy_pos ((r.layout K).level i)) 2) j
  have lev : (r.layout K).level i ≤ K - 1 :=
    Nat.le_sub_one_of_lt (Layout.level_lt lt)
  exact ⟨(inv_mul_le_iff₀ pos).mpr u, ((le_inv_mul_iff₀ pos).mpr v).trans
    (mul_le_mul_of_nonneg_right (growth_mono lev) h.ready.ready.high.le)⟩

theorem upper :
    ‖(r.steps K).moment j p‖ ≤ 2 * span K * (peak K j * r.c.high) := by
  have pos := mul_pos (growth_pos (K - 1) j) h.ready.ready.high
  have s := Finset.sum_le_sum (fun _ hi => (h.term_bound hj hp hi).2)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s
  exact (norm_sum_le _ _).trans (s.trans (mul_le_mul_of_nonneg_right count_le pos.le))

theorem lower :
    span K / 2 * (peak K j * r.c.low) / (1 + ‖r.c.phase j‖) ≤
      ‖(r.steps K).moment j p‖ := by
  have low := h.ready.ready.low
  obtain ⟨s, c, sub, level⟩ := h.many
  have g : span K / 2 * (peak K j * r.c.low) ≤
      ∑ i ∈ s, r.c.phase j (r.term K j p i) := by
    have pos := mul_pos (growth_pos (K - 1) j) low
    refine (mul_le_mul_of_nonneg_right c pos.le).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    have u := (h.term_bound hj hp (sub hi)).1
    rwa [level _ hi] at u
  have f := g.trans (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i hi _ =>
    le_trans (mul_pos (growth_pos _ _) low).le (h.term_bound hj hp hi).1))
  rw [← map_sum] at f
  have z := (r.c.phase j).le_opNorm ((r.steps K).moment j p)
  apply (div_le_iff₀' (by positivity)).mpr
  exact f.trans (((le_abs_self _).trans z).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)))

end Pass

variable {k : Knobs}

open Asymptotics in
theorem Factory.moments [k.Strong] (F : r.Factory k M bay a) :
    Slot.LargeMoments k M (fun n => r.dom (turn k n) a true)
      (fun n => (r.steps (turn k n)).moment) := by
  intro j jl ju ι l n x hn hx
  have f : Weight atTop scaleL (fun n =>
      span (turn k n) / 2 * (peak (turn k n) j * r.c.low) / (1 + ‖r.c.phase j‖))
      (k.ρ * (j + 1.5)) := by
    rates scaleL.tendsto [span_weight k, peak_weight k j, F.ready.ready.low,
      show 0 < 1 + ‖r.c.phase j‖ from by positivity]
  have g : Weight atTop scaleL (fun n =>
      2 * span (turn k n) * (peak (turn k n) j * r.c.high)) (k.ρ * (j + 1.5)) := by
    rates scaleL.tendsto [span_weight k, peak_weight k j, F.ready.ready.high]
  refine ⟨IsBigO.trans ?_ (g.theta.1.comp_tendsto hn),
    (f.theta.2.comp_tendsto hn).trans ?_⟩
  · exact .of_norm_eventuallyLE (((hn.eventually F.slots).and hx).mono
      fun _ h => h.1.upper ⟨jl, ju⟩ h.2)
  · apply IsBigO.of_bound'
    filter_upwards [hn.eventually F.slots, hx, hn.eventually f.nonneg] with i s m p
    simpa only [Function.comp_apply, Real.norm_of_nonneg p] using s.lower ⟨jl, ju⟩ m

/-! ### Parallel predictions -/

variable {α : Type} {C : Ctx α} {x : α → Input d}

theorem turn_runs (k : Knobs) : Runs .nc C (fun i => turn k (C.n i)) := by
  unfold turn
  nc

theorem turn_poly (k : Knobs) : C.Poly (fun i => turn k (C.n i)) := by
  unfold turn
  nc

theorem count_runs (r : Route d) (k : Knobs) :
    Runs .nc C (fun i => r.count (turn k (C.n i))) :=
  Layout.runs_total r.J (turn_runs k) (turn_poly k)

namespace Factory

variable (F : r.Factory k M bay a) (ht : Tendsto C.n C.l atTop)
include F ht

local notation "ℓ" i : max => turn k (C.n i)

section
variable (mem : ∀ᶠ i in C.l, x i ∈ ball r.center a)
include mem

theorem access : r.Parallel C (fun i => ℓ i) x :=
  F.parallel (turn_runs k) (turn_poly k) ((turn_grows k).comp ht) mem

theorem arrows (hx : RunsR .nc C x) :
    RunsR .nc C (fun i => r.forward (ℓ i) (x i)) ∧
    RunsR .nc C (fun i => r.backward (ℓ i) (x i)) := by
  have p := F.access ht mem
  have m := p.runs.mark hx _ (count_runs r k) (.of_forall fun _ => le_rfl)
  have y := m.snd.fst
  have fee := m.snd.snd.sub (hx.fst.fst.mul y)
  have e b := ((p.ep b).mp hx).snd
  exact ⟨(e false).pair (fee.pair y), (e true).pair (fee.neg.pair y.neg)⟩

theorem steps (hx : RunsR .nc C x) {l : α → ℕ} (hl : Runs .nc C l)
    (hle : ∀ᶠ i in C.l, l i ≤ r.count (ℓ i)) :
    RunsR .nc C (fun i => r.σ (ℓ i) (l i)) ∧
    RunsR .nc C (fun i => r.pair (ℓ i) (l i) (x i)) := by
  let j i := r.index (ℓ i) (l i)
  have slot := ht.eventually F.slots
  have lt : ∀ᶠ i in C.l, j i < r.count (ℓ i) :=
    (slot.and hle).mono fun _ h => h.1.index_lt h.2
  have ct := count_runs (C := C) r k
  have jp : Runs .nc C j := by unfold j index; nc
  have test : Runs .nc C (fun i => l i < r.count (ℓ i)) := by nc
  let w i := r.arg (ℓ i) (j i) (x i)
  have unit : RunsQ .nc C (fun i => r.unit (ℓ i) (j i)) :=
    RunsQ.pow (x := fun _ => 1 / 2) (by nc)
      (Layout.runs_level r.J (turn_runs k) (turn_poly k) jp)
      ((turn_poly k).mono (lt.mono fun _ h => (Layout.level_lt h).le))
  have σ : RunsQ .nc C (fun i => r.σ (ℓ i) (l i)) :=
    unit.pow (k := fun _ => 2) (by nc) (by nc)
  have wr : RunsR .nc C w := by
    have u := (F.access ht mem).runs
    have yaw := (u.mark hx j jp (lt.mono fun _ h => h.le)).snd.fst
    exact hx.fst.pair (unit.runsR.pair ((u.knot hx j jp lt).pair yaw))
  have sh : ∀ᶠ i in C.l, w i ∈ r.c.shell :=
    (slot.and (mem.and lt)).mono fun _ h => h.1.shell h.2.1 h.2.2
  have c := F.ready.ready
  have nc := RunsR.switch (x := fun i b => r.c.chron b (w i))
    (fun b => NCAt.ncOn c.shell (c.nc b) wr sh)
    (Layout.runs_side r.J (turn_runs k) (turn_poly k) jp)
  have z := RunsR.ite test nc.fst nc.snd.fst
  have xy := ((σ.inv.runsR.smul z.fst.fst).pair z.fst.snd).pair z.snd
  exact ⟨σ.runsR, xy.pair nc.snd.snd⟩

end

/-- NC access to a mixed input starting in either endpoint buffer. -/
theorem fetch {b : Bool} {p : α → Loc d} (hp : RunsR .nc C p)
    (m : ∀ᶠ i in C.l, p i ∈ thickening (width k (C.n i)) (r.dom (ℓ i) a b)) :
    ∃ x, RunsR .nc C x ∧
      (∀ᶠ i in C.l, x i ∈ ball r.center a) ∧
      (∀ᶠ i in C.l, r.endpt b (ℓ i) (x i) = p i) := by
  have h := ((ht.eventually F.slots).and m).mono fun _ h => h.1.access h.1.wide h.2
  have t := F.access ht (h.mono fun _ u => u.1)
  exact ⟨_, (t.ep b).mpr (hp.congr (h.mono fun _ u => u.2.symm)), h.mono fun _ u => u.1,
    h.mono fun _ u => u.2⟩

end Factory

/-! ### Combining -/

variable (F : r.Factory k M bay a)
include F

theorem Factory.reverse : Compact.Read (k.lo 30700)
    (fun _ => epochPrim d) (fun _ => epochPrim d)
    (fun n => (r.iso (turn k n) a)⁻¹)
    (fun n => (r.iso (turn k n) a).eval '' (r.dom (turn k n) a true)) := by
  constructor
  · filter_upwards [F.slots] with n s y hy
    dsimp only [Compact.thick] at hy
    rw [s.reaches] at hy
    exact s.read s.wide s.pay hy
  · intro α C p ht hp hm
    have sh := ht.eventually F.slots
    obtain ⟨x, hx, mem, eq⟩ := F.fetch ht hp (b := false) (by
      filter_upwards [sh, hm] with i s m
      rw [← s.reaches]
      exact m)
    refine (F.arrows ht mem hx).2.congr ?_
    filter_upwards [sh, mem, eq] with i s m e
    rw [← e, s.backward_eq m]

theorem Factory.good [k.Strong] :
    Compact.Middle.Long k (k.lo 30700) M r.cut r.cut (fun n => r.middle (turn k n) a) := by
  have ready := F.ready.ready
  constructor
  · exact ⟨r.c.footprint, ready.compact, ready.remote,
      F.slots.mono fun _ s => s.bounded s.wide s.pay s.count ((le_max_left ..).trans s.wait)⟩
  · exact F.moments
  · exact fun _ => count_runs r k
  · intro α C ht p hp hm i hi hle
    obtain ⟨x, hx, mem, eq⟩ := F.fetch ht hp hm
    obtain ⟨sig, pair⟩ := F.steps ht mem hx hi hle
    refine sig.pair (((F.arrows ht mem hx).1.pair pair).congr ?_)
    filter_upwards [ht.eventually F.slots, mem, eq] with j s m e
    rw [← e, s.reads m]
  · exact ⟨bay true, bay false, F.compact _, F.valid _, F.compact _, F.valid _,
      F.slots.mono fun _ s _ hx => s.ends s.wide hx⟩
  · filter_upwards [F.slots] with n s
    rintro _ ⟨x, hx, rfl⟩
    exact (le_max_right ..).trans (s.wait.trans (s.clock (s.inner hx)))
  · exact F.reverse

theorem Factory.bridge [k.Strong] :
    Bridge k M r (turn k) (fun n => r.middle (turn k n) a) := by
  have inner := ball_mem_nhds r.center (half_pos F.pos)
  refine ⟨turn_grows k, F.good, ?_,
    fun b => (F.est b).reindex (turn_grows k), ?_⟩
  · filter_upwards [tendsto_fst.eventually F.slots, tendsto_snd.eventually inner] with j s hx
    exact ⟨⟨_, hx, rfl⟩, (s.iso_extends _ (s.inner hx)).1⟩
  · intro b
    refine ⟨_, ball_mem_nhds r.center F.pos, ?_⟩
    intro α C x ht hx mem
    exact (((F.access ht mem).ep b).mp hx).snd

end Route

public theorem bridgeTheorem (ep : EpochAPI) (pa : PassageSpec) : BridgeTheorem := by
  intro d hd
  filter_upwards [Knobs.eventually_strong] with k hk M r h
  obtain ⟨_, _, F⟩ := Route.factory hd (ep.atDim hd) (pa hd) h k
  exact ⟨_, _, F.bridge⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic
