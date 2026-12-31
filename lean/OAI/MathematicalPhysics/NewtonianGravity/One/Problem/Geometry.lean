module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Card
public import OAI.MathematicalPhysics.NewtonianGravity.One.Volume.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.One.OuterGrowth
import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Scales
import OAI.MathematicalPhysics.NewtonianGravity.One.Outer
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.One.GeometryOps
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.One.Train
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.Geometry

/-!
# Scales and ray geometry

Paper I §§Q, M. We set up asymptotics for the physical steps and
apply them to geometry of straight rays from the middle. See
`Miss.Flight` for the estimates along the motion itself.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem
open Set Filter
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastVolume OAI.MathematicalPhysics.NewtonianGravity.FastCoord
set_option maxSynthPendingDepth 3

/-!
## Asymptotics for the physical steps

We prove the conclusions along arbitrary families of queries at ultrafilters.
Unpacking every dependence of every constant is unnecessary. Work with
sizes allowing outer factors (depending on the design but not on the
run or encounter). Then prove steps with a constant bigger than all such
factors, a test that lowers to an outer bound as required.

We use these rules for comparing sizes, in particular:

* If two positive quantities have the same size, we can bound one by
  a sufficiently large factor times the other.
* The outer factors are dominated by any positive power of the query
  index $h$. In turn any power of $h$ is dominated by the encounter
  cost scale $a$. Any fixed power of $a$ is dominated by $1/w$.

Here and in the physical proofs, `growth` handles much of the ballpark
arithmetic.
-/

public section

section Ultra
variable {α β : Type} {u : Ultrafilter α}

lemma ul_ex {p : α → β → Prop} :
    (∀ᶠ i in u, ∃ x, p i x) ↔ ∃ x : α → β, ∀ᶠ i in u, p i (x i) := by
  refine ⟨fun h => ?_, fun ⟨x, h⟩ => h.mono fun _ hi => ⟨_, hi⟩⟩
  obtain ⟨_, x, _⟩ := h.exists
  have : Nonempty β := ⟨x⟩
  exact ⟨fun i => Classical.epsilon (p i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

lemma ul_all {p : α → β → Prop} :
    (∀ᶠ i in u, ∀ x, p i x) ↔ ∀ x : α → β, ∀ᶠ i in u, p i (x i) := by
  rw [← not_iff_not, ← Ultrafilter.eventually_not]
  simp only [not_forall, ul_ex, Ultrafilter.eventually_not]

end Ultra

variable {α κ : Type}

/-- Test for eventual bounds by outer constants. -/
lemma test_constants {Q : Type} {l : Filter Q} (o : Q → κ) {p : Q → ℝ → Prop}
    (h : ∀ {α : Type} (u : Ultrafilter α) (q : α → Q) (c : α → ℝ),
      Tendsto q u l → Above u (o ∘ q) c → ∀ᶠ i in u, p (q i) (c i)) :
    ∃ B : κ → ℝ, ∀ᶠ q in l, ∀ C, B (o q) ≤ C → p q C := by
  have e : ∀ᶠ i in l ×ˢ (atTop : Filter (κ → ℝ)), p i.1 (i.2 (o i.1)) := by
    refine Growth.eventually_ultra.mpr fun u hu =>
      h u Prod.fst _ (tendsto_fst.mono_left hu) (fun b => ?_)
    refine ((tendsto_snd.mono_left hu).eventually
      (eventually_ge_atTop (fun k => b k + 1))).mono ?_
    exact fun i hi => (lt_add_one (b (o i.1))).trans_le (hi (o i.1))
  obtain ⟨_, hq, _, hb, r⟩ := eventually_prod_iff.mp e
  obtain ⟨B, hB⟩ := eventually_atTop.mp hb
  refine ⟨B, hq.mono fun q hq C hC => ?_⟩
  simpa only [max_eq_right hC] using r hq (hB (fun k => max (B k) C) (fun _ => le_max_left ..))

/-- Positive size comparison. -/
@[expose] def Size (l : Filter α) (o : α → κ) (x y : α → ℝ) :=
  OuterBoth l o x y ∧ (∀ᶠ i in l, 0 < x i) ∧ ∀ᶠ i in l, 0 < y i

section
open Growth DesignGrowth
open scoped OAI.MathematicalPhysics.NewtonianGravity.Gauge
variable {l : Filter α} {o : α → κ} {x y : α → ℝ}

@[growth_iff] theorem size_ultra :
    Size l o x y ↔ ∀ u : Ultrafilter α, (u : Filter α) ≤ l →
      mag u x ≍⟦designGauge u o⟧ mag u y ∧ 0 < val u x ∧ 0 < val u y := by
  have e (u : Ultrafilter α) (f : α → ℝ) :
      0 < val u f ↔ ∀ᶠ i in u, 0 < f i := by rw [← val_zero u]; exact val_lt
  simp only [Size, outerBoth_ultra, forall_and, e]
  exact and_congr .rfl (and_congr eventually_ultra eventually_ultra)

end

variable {P : Problem}

namespace Query

variable (q : P.Query)

/-- Diameter and time scales. Definitionally `q.song.D q.i`, `q.song.T q.i`. -/
@[expose] def span := q.L / q.V ^ 2
@[expose] def tick := q.L / q.V ^ 3

lemma span_pos : 0 < q.span := div_pos q.L_pos (pow_pos q.V_pos _)
lemma tick_pos : 0 < q.tick := div_pos q.L_pos (pow_pos q.V_pos _)

lemma span_next_eq : q.next.span = q.gain.1 * q.span := by
  have h := q.song.D_step (edge q.i)
  rw [dst_edge, src_edge] at h
  exact h

lemma tick_next_eq : q.next.tick = q.gain.time * q.tick := by
  have h := q.song.T_step (edge q.i)
  rw [dst_edge, src_edge] at h
  exact h

lemma v_next_eq : q.next.V = q.gain.2 * q.V := by
  have h := q.song.V_step (edge q.i)
  rw [dst_edge, src_edge] at h
  exact h

lemma gainPos₁ : 0 < q.gain.1 :=
  pos_of_mul_pos_left (q.span_next_eq ▸ q.next.span_pos) q.span_pos.le

lemma gainPos₂ : 0 < q.gain.2 :=
  pos_of_mul_pos_left (q.v_next_eq ▸ q.next.V_pos) q.V_pos.le

end Query

/-- A family of queries over outer parameters. We keep the parameter
map `o` explicit for ease of matching with estimates from either half
of an edge. -/
structure Era (l : Filter α) (o : α → P.Outer) (q : α → P.Query) : Prop where
  query : Tendsto q l P.queries
  proj : o = Query.o ∘ q

namespace Era
variable {l : Filter α} {o : α → P.Outer} {q : α → P.Query}
variable (e : Era l o q)
include e

lemma next : Era l o (fun i => (q i).next) := ⟨P.tendsto_next.comp e.query, e.proj⟩

lemma prev : Era l o (fun i => (q i).prev) := ⟨P.tendsto_prev.comp e.query, e.proj⟩

lemma outerCost {E : Type} [Norm E] (c : P.Outer → E) :
    OuterBound l o (fun i => c (q i).o) := by
  rw [e.proj]
  exact ⟨fun k => ‖c k‖, Eventually.of_forall fun _ => le_refl _⟩

lemma knobCost {E : Type} [Norm E] (c : Three.Knobs → E) :
    OuterBound l o (fun i => c (q i).k) :=
  e.outerCost (fun k => c k.k)

lemma h : Above l o (fun i => (q i).h) := by
  rw [e.proj]; exact P.above_h.comp_tendsto e.query

lemma a : Above l o (fun i => (q i).a) := by
  rw [e.proj]; exact P.above_a.comp_tendsto e.query

lemma L : Above l o (fun i => (q i).L) := by
  rw [e.proj]; exact P.above_L.comp_tendsto e.query

lemma sep : Separated l (fun i => (q i).h) (fun i => (q i).a) := by
  growth [P.sep_h_u.comp_tendsto e.query, P.sep_u_a.comp_tendsto e.query]

lemma relief :
    ModUnit l (fun i => (q i).a) (fun i => (q i).relief) ∧
    OuterTiny l o (fun i => (q i).relief) ∧
    ∀ᶠ i in l, 0 < (q i).relief := by
  have u := P.above_u.comp_tendsto e.query
  rw [← e.proj] at u
  unfold Query.relief
  exact ⟨by growth [u, P.sep_u_a.comp_tendsto e.query],
    by growth [u], by growth [u]⟩

lemma delta :
    Tiny l (fun i => (q i).a) (fun i => (q i).deflection) ∧
    ∀ᶠ i in l, 0 < (q i).deflection ∧ (q i).deflection ^ 2 = (q i).w :=
  ⟨P.tiny_deflection.comp_tendsto e.query, Eventually.of_forall fun _ =>
    ⟨(q _).deflection_pos, (q _).sq_deflection⟩⟩

omit e in
lemma lengths (_e : Era l o q) :
    ∀ᶠ i in l, (q i).L⁻¹ ≤ (q i).w ^ 100 ∧ (q i).span = (q i).L / (q i).V ^ 2 ∧
      (q i).tick = (q i).L / (q i).V ^ 3 :=
  Eventually.of_forall fun i => ⟨(q i).w_L, rfl, rfl⟩

lemma speed :
    Separated l (fun i => (q i).a) (fun i => (q i).V) ∧
    ∀ᶠ i in l, 0 < (q i).V ∧ (q i).V ≤ (q i).L := by
  have t := (P.sep_a_Lpw (x := P.δ) P.margin.δpos).comp_tendsto e.query
  have v : ∀ i, (q i).L ^ P.δ ≤ (q i).V ∧ 0 < (q i).L ^ P.δ :=
    fun i => ⟨(q i).L_rpow_le_V, Real.rpow_pos_of_pos (q i).L_pos _⟩
  exact ⟨by growth [t, v], Eventually.of_forall fun i =>
    ⟨(q i).V_pos, (q i).V_le_L⟩⟩

omit e in
private theorem span_lower (P : Problem) :
    ∃ d : ℝ, 0 < d ∧ ∀ q : P.Query, q.L ^ d ≤ q.span := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun j => (P.pal.θ j : ℝ)) Finset.univ_nonempty
  let b := (P.pal.θ j : ℝ)
  have hb : b < 1/2 := (P.good j).2.1
  refine ⟨1 - b * 2, by est [hb], fun q => ?_⟩
  have hv : q.V ≤ q.L ^ b := q.song.V_le_L_rpow q.i fun _ => hj _ (Finset.mem_univ _)
  unfold Query.span
  rw [Real.rpow_sub q.L_pos, Real.rpow_one, Real.rpow_mul q.L_pos.le, Real.rpow_two]
  exact div_le_div_of_nonneg_left q.L_pos.le (pow_pos q.V_pos _)
    (pow_le_pow_left₀ q.V_pos.le hv _)

lemma span_pow {ε : ℝ} (hε : 0 < ε) :
    Separated l (fun i => (q i).a) (fun i => (q i).span ^ ε) := by
  obtain ⟨d, hd, h⟩ := span_lower P
  have h' : ∀ i, (q i).L ^ (d * ε) ≤ (q i).span ^ ε ∧ 0 < (q i).L ^ (d * ε) := by
    intro i
    rw [Real.rpow_mul (q i).L_pos.le]
    have p := Real.rpow_pos_of_pos (q i).L_pos d
    exact ⟨Real.rpow_le_rpow p.le (h (q i)) hε.le, Real.rpow_pos_of_pos p _⟩
  growth [(P.sep_a_Lpw (mul_pos hd hε)).comp_tendsto e.query, h']

lemma span : Above l o (fun i => (q i).span) := by
  have h := e.span_pow zero_lt_one
  simp only [Real.rpow_one] at h
  growth [e.a, h, show ∀ i, 0 < (q i).span from fun i => (q i).span_pos]

/-! ### Adjacent query -/

private lemma regular {f : P.Query → ℝ} (hf : Regular f) :
    Size l o (fun i => f (q i).next) (fun i => f (q i)) := by
  obtain ⟨r, h⟩ := hf.table
  choose b hb using fun k =>
    (Set.finite_range (fun i => max ‖r k i‖ ‖(r k i)⁻¹‖)).bddAbove
  let R := fun i => f (q i).next / f (q i)
  have b₁ : OuterBound l o R := by
    rw [e.proj]
    exact ⟨fun o => b o.k, Eventually.of_forall fun i => by
      dsimp only [R]; rw [h]; exact (le_max_left ..).trans (hb _ (mem_range_self _))⟩
  have b₂ : OuterBound l o (fun i => (R i)⁻¹) := by
    rw [e.proj]
    exact ⟨fun o => b o.k, Eventually.of_forall fun i => by
      dsimp only [R]; rw [h]; exact (le_max_right ..).trans (hb _ (mem_range_self _))⟩
  unfold R at *
  growth [b₁, b₂, show ∀ i, 0 < f (q i) ∧ 0 < f (q i).next from fun i => ⟨hf.pos _, hf.pos _⟩]

lemma next_a :
    Size l o (fun i => (q i).next.a) (fun i => (q i).a) :=
  e.regular P.a_regular

lemma next_w :
    Size l o (fun i => (q i).next.w) (fun i => (q i).w) :=
  e.regular P.w_regular

lemma next_L :
    Size l o (fun i => (q i).next.L) (fun i => (q i).L) :=
  e.regular P.L_regular

lemma next_V :
    Size l o (fun i => (q i).next.V) (fun i => (q i).V) :=
  e.regular P.V_regular

lemma next_span :
    Size l o (fun i => (q i).next.span) (fun i => (q i).span) :=
  e.regular (P.L_regular.div (P.V_regular.pow 2))

lemma next_tick :
    Size l o (fun i => (q i).next.tick) (fun i => (q i).tick) :=
  e.regular (P.L_regular.div (P.V_regular.pow 3))

lemma gain :
    Size l o (fun i => (q i).gain.1) (fun _ => 1) ∧
    Size l o (fun i => (q i).gain.2) (fun _ => 1) := by
  constructor
  · growth [e.next_span, show ∀ i, (q i).next.span = (q i).gain.1 * (q i).span
      from fun i => (q i).span_next_eq]
  · growth [e.next_V, show ∀ i, (q i).next.V = (q i).gain.2 * (q i).V
      from fun i => (q i).v_next_eq]

/-! ### Reading off recession

Diameters are on the diameter scale, and positions occupy at
least the fraction given by relief (up to outer factors). -/

lemma recession {E : Type} [SeminormedAddCommGroup E] {R : α → ℝ} {x : α → E}
    {ε : ℝ} (hε : 0 < ε)
    (hr : Size l o R (fun i => (q i).span))
    (hx : OuterLe l o (fun i => (q i).relief * (q i).span) x) :
    ∀ᶠ i in l, R i ^ (1 - ε) ≤ ‖x i‖ := by
  have hs : ∀ᶠ i in l, √((q i).span) ≤ R i := by growth [e.span, hr]
  let f := fun i => (q i).span ^ ((1/2 : ℝ) * ε)
  have hf : Separated l (fun i => (q i).a) f :=
    e.span_pow (mul_pos (by norm_num) hε)
  have pos : ∀ i, 0 < f i := fun _ => Real.rpow_pos_of_pos (q _).span_pos _
  have hi : ∀ᶠ i in l, R i / f i ≤ ‖x i‖ := by
    growth [hr, hx, e.relief, e.a, hf, pos]
  filter_upwards [hs, hr.2.1, hi] with i hs posR hi
  rw [Real.rpow_sub posR, Real.rpow_one]
  refine le_trans (div_le_div_of_nonneg_left posR.le (pos i) ?_) hi
  unfold f
  rw [Real.rpow_mul (q i).span_pos.le, ← Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow (Real.sqrt_nonneg _) hs hε.le

lemma budget (h : ∀ᶠ i in l, (q i).i = 0) :
    ∀ᶠ i in l, (q i).L ^ 100 ≤ Miss.budget (q i).x.c := by
  have big : ∀ᶠ i in l, 100 * P.l (q i).k ≤ (q i).h := by
    have h₀ := e.h (fun k => ((100 * P.l k.k : ℕ) : ℝ))
    rw [e.proj] at h₀
    exact h₀.mono fun _ hi => Nat.cast_le (α := ℝ) |>.mp hi.le
  filter_upwards [big, h] with i hb hi
  have hc : (q i).h = (q i).x.c := by rw [Query.h, hi]; rfl
  rw [Miss.budget, ← hc, Query.L, Song.L, ← pow_mul, sq, mul_comm _ 100,
    Song.n, ← mul_assoc]
  exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hb)

end Era
end

/-!
## Geometry of deflected rays

First we work with straight layouts in own units, without the gauge
rotation/scale. Consider both sides and all times (including either
prolongation).

Deflecting the split by a small velocity in the second axis keeps
the velocity projections in the first cone large. Moreover it prevents
the target hit: for the pair meant to meet, the deflected gap has a transverse
component of order (deflection × time). The same lower bound works
for all pairs. This will give the separation needed on the missed ray
of §Q; the argument works also for a past-directed miss.

The undeflected lines have a positional lower bound and concentrate
near a common axis at bounded times. We will use this for the through
flight.

Next, tracking from ideal straight data to the actual middle of a
half flight. Once we account for scale and rotation we can compare
the straight lines to the inertial rays from the middle. We need
only rough bounds on the reference flight duration to the middle.

Finally we draw the analogous conclusions for these physical rays.
The main results are `Piece.through`, `Piece.miss_gap` and
`Piece.miss_cone`.
-/

section

open scoped RealInnerProductSpace
variable {P : Problem} {α : Type}

/-! ### Straight geometry -/
namespace Query
variable (q : P.Query) (s : Side)

def bentSites (r : ℝ) :=
  Y.split P.sep q.site q.y 0 (q.vel s + r • axis P.D.d 1)

def lineVel (r : ℝ) : Config (SplitIx P.D.p) P.D.d :=
  Y.vel P.sep (q.bentSites s r)

/-- Line of a site, with physical-forward time in own flight units. -/
def line (r t : ℝ) (i : SplitIx P.D.p) :=
  Y.pos P.sep (q.bentSites s r) i + t • q.lineVel s r i

lemma bent_zero : q.bentSites s 0 = q.startSites s := by
  rw [bentSites, zero_smul, add_zero, startSites]

lemma lineVel_zero : q.lineVel s 0 = Y.vel P.sep (q.startSites s) := by
  rw [lineVel, bent_zero]

lemma line_path (t : ℝ) (i) :
    q.line s 0 (s.time (q.ownTime s * t)) i = Y.pos P.sep (q.path s t) i := by
  rw [path, Y.pos_free P.sepMass_pos, line, lineVel_zero, bent_zero]; rfl

lemma Exact.asPath {q : P.Query} (h : q.Exact) (s : Side) (t : ℝ) :
    ∃ u, ∀ i, q.line s 0 t i = Y.pos P.sep (q.path s u) i := by
  have hp : 0 < q.ownTime s := (inv_pos.mpr (P.layoutCap_pos _)).trans_le (h.cap s).time.1
  refine ⟨s.time t / q.ownTime s, fun i => ?_⟩
  rw [← line_path, mul_div_cancel₀ _ hp.ne', Side.time_time]

end Query

def weight (P : Problem) (k : StationIx P.D.p) : SplitIx P.D.p → ℝ :=
  Y.labelCases (1 - Y.fraction P.sep k) (fun j => if j = k then -Y.fraction P.sep k else 0)

lemma weight_ne (P : Problem) (k j : StationIx P.D.p) :
    weight P k Y.traveler ≠ weight P k (Y.station j) := by
  rw [weight, Y.labelCases_traveler, Y.labelCases_station]
  split
  · exact ne_of_gt ((neg_neg_of_pos (Y.fraction_pos P.sepMass_pos _)).trans
      (Y.one_sub_fraction_pos P.sepMass_pos _))
  · exact (Y.one_sub_fraction_pos P.sepMass_pos _).ne'

namespace Query
variable (q : P.Query) (s : Side)

lemma turnVel (r : ℝ) (i) :
    q.lineVel s r i = q.lineVel s 0 i + weight P q.site i • (r • axis P.D.d 1) := by
  rw [lineVel_zero, startSites, lineVel, bentSites, Y.vel_split P.sepMass_pos,
    Y.vel_split P.sepMass_pos, weight]
  induction i using Y.cases_split with
  | ht =>
    simp only [Y.splitCfg_traveler, Y.labelCases_traveler, smul_add, add_assoc]
  | hs j =>
    rw [Y.labelCases_station]
    split
    · next h =>
        simp only [h, Y.splitCfg_same, smul_add, neg_smul, sub_add_eq_sub_sub,
          ← sub_eq_add_neg]
    · next h =>
        rw [Y.splitCfg_other _ _ _ h, Y.splitCfg_other _ _ _ h, zero_smul, add_zero]

lemma turnLine (r t : ℝ) (i) :
    q.line s r t i = q.line s 0 t i + t • (weight P q.site i • (r • axis P.D.d 1)) := by
  rw [line, turnVel, smul_add, ← add_assoc, line, bentSites, bentSites,
    Y.pos_split P.sepMass_pos, Y.pos_split P.sepMass_pos]

lemma edge_hit {q : P.Query} (he : q.Exact) (s : Side)
    {k} (hk : k = q.site ∨ k = (q.across s).site)
    {i j} (ne : i ≠ j) (hc : Y.collapse k i = Y.collapse k j) :
    ∃ u, q.line s 0 u i = q.line s 0 u j ∧ weight P q.site i ≠ weight P q.site j := by
  have hit : ∃ u, q.line s 0 u Y.traveler = q.line s 0 u (Y.station k) := by
    rcases hk with rfl | rfl
    · refine ⟨0, ?_⟩
      simp only [line, zero_smul, add_zero]
      rw [← sub_eq_zero, Y.pos_sub, bentSites, Y.gap_split_traveler P.sepMass_pos,
        Y.gap_split_station P.sepMass_pos, sub_self]
    · refine ⟨s.time (q.ownTime s * 1), ?_⟩
      rw [line_path, line_path, ← sub_eq_zero, Y.pos_sub, he.target_hit, sub_self]
  obtain ⟨u, hu⟩ := hit
  refine ⟨u, ?_⟩
  induction i using Y.cases_split <;> induction j using Y.cases_split
  · exact False.elim (ne rfl)
  · rw [Y.collapse_traveler, Y.collapse_station] at hc
    exact ⟨hc ▸ hu, weight_ne P _ _⟩
  · rw [Y.collapse_station, Y.collapse_traveler] at hc
    exact ⟨hc.symm ▸ hu.symm, (weight_ne P _ _).symm⟩
  · rw [Y.collapse_station, Y.collapse_station] at hc
    exact False.elim (ne (congrArg _ hc))

lemma line_add (r t t' : ℝ) (i) :
    q.line s r (t + t') i = q.line s r t i + t' • q.lineVel s r i := by
  rw [line, add_smul, ← add_assoc, line]

lemma dichotomy {q : P.Query} (he : q.Exact) {C} (hc : q.Clear C)
    (s : Side) (t : ℝ) {i j} (ne : i ≠ j) :
    (∃ u : ℝ, q.line s 0 t i - q.line s 0 t j = u • (q.lineVel s 0 i - q.lineVel s 0 j) ∧
      weight P q.site i ≠ weight P q.site j) ∨
    q.relief ≤ ‖q.line s 0 t i - q.line s 0 t j‖ := by
  by_cases h : ∃ k, (k = q.site ∨ k = (q.across s).site) ∧ Y.collapse k i = Y.collapse k j
  · obtain ⟨k, hk, hij⟩ := h
    obtain ⟨u, hu, hw⟩ := edge_hit he s hk ne hij
    obtain ⟨v, rfl⟩ : ∃ v, t = u + v := ⟨t-u, (add_sub_cancel u t).symm⟩
    refine .inl ⟨v, ?_, hw⟩
    rw [line_add, line_add q s 0 u v j, hu, add_sub_add_left_eq_sub, smul_sub]
  · obtain ⟨r, hr⟩ := he.asPath s t
    right
    rw [hr, hr, Y.pos_sub]
    exact hc.apart s (fun hij => h ⟨_, .inl rfl, hij⟩)
      (fun hij => h ⟨_, .inr rfl, hij⟩) _

end Query

/-- Clearance calculation. `z` is the undeflected gap, `w` the deflected gap. -/
lemma miss_calc {κ : Type} {u : Ultrafilter α} {o : α → κ}
    {d : ℕ} (hd : d = 2 ∨ d = 3)
    {z w x v : α → V d} {t c r h : α → ℝ}
    (hz : ∀ i, z i = x i + t i • v i)
    (hw : ∀ i, w i = z i + t i • c i • r i • axis d 1)
    (hx : OuterBound u o x)
    (hv : OuterBound u o v)
    (hcone : OuterLe u o (fun _ => (1 : ℝ)) (fun i => ⟪axis d 0, v i⟫))
    (hc : OuterBound u o c)
    (hc' : OuterBound u o (fun i => (c i)⁻¹))
    (hh : ∀ᶠ i in u, 0 < h i)
    (hr : OuterTiny u o r)
    (hr' : OuterLt u o r h)
    (split : ∀ᶠ i in u, (∃ a : ℝ, z i = a • v i ∧ c i ≠ 0) ∨ h i ≤ ‖z i‖) :
    OuterLe u o (fun i => t i * r i) w := by
  rcases Ultrafilter.eventually_or.mp split with meet | apart
  · -- Parallel to the relative velocity. Project on axis 0 (unchanged).
    obtain ⟨a, ha⟩ := ul_ex.mp meet
    have proj : ∀ᶠ i in u, ⟪axis d 0, w i⟫ = a i * ⟪axis d 0, v i⟫ := by
      filter_upwards [ha] with i hi
      rw [hw, hi.1, inner_add_right]
      simp [real_inner_smul_right]
    have bound : OuterLe u o z w := by growth [ha, hv, proj, hcone]
    -- Thus deflected gap controls transverse term too.
    growth [bound, hw, hc', ha, norm_axis (show 1 < d by omega)]
  · -- Gap never smaller than relief, and grows linearly at large times.
    have bound : OuterLt u o (fun i => t i * r i) z := by
      growth [apart, hh, hz, hx, hcone, hr, hr']
    growth [bound, hw, hc]

public lemma outer_finite {κ E ι : Type} [Finite ι] [Norm E] {l : Filter α} {o : α → κ}
    (f : ι → E) (i : α → ι) :
    OuterBound l o (fun j => f (i j)) := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun i => ‖f i‖)).bddAbove
  exact ⟨fun _ => C, Eventually.of_forall fun j => hC (mem_range_self (i j))⟩

namespace Era
variable {u : Ultrafilter α} {o : α → P.Outer} {q : α → P.Query}
variable (e : Era u o q)
include e

public lemma deflection :
    OuterTiny u o (fun i => (q i).deflection) :=
  by growth [e.delta, e.a]

public lemma deflection_relief :
    OuterLt u o (fun i => (q i).deflection) (fun i => (q i).relief) :=
  by growth [e.delta, e.a, e.relief]

variable (layouts : P.Layouts) (s : Side)
include layouts

lemma edges :
    ∃ C : α → ℝ, Size u o C (fun _ => 1) ∧
      ∀ᶠ i in u, (q i).Exact ∧ (q i).Clear (C i) := by
  obtain ⟨C, hC⟩ := layouts.clear
  refine ⟨fun i => C (q i).k, ?_, e.query.eventually (layouts.exact.and hC)⟩
  growth [e.knobCost C, (e.query.eventually hC).mono fun _ hi => hi.one]

lemma bent {r : α → ℝ} (hr : OuterTiny u o r) :
    OuterBound u o (fun i => (q i).bentSites s (r i)) := by
  have hy := layouts.y_bound.comp_tendsto e.query
  have hv := (layouts.vel_unit s).comp_tendsto e.query
  rw [← e.proj] at hy hv
  unfold Query.bentSites Y.split
  growth [hr, hy, hv, outer_finite (o := o) (Y.splitL (d := P.D.d) P.sep)
    (fun i => (q i).site)]

lemma line_pos (j) :
    OuterBound u o (fun i => (q i).line s 0 0 j) := by
  simp only [Query.line, zero_smul, add_zero]
  change OuterBound u o (fun i => ContinuousLinearMap.proj (R := ℝ) j
    (Y.pos P.sep ((q i).bentSites s 0)))
  growth [e.bent layouts s (r := fun _ => 0) (by growth)]

lemma line_vel (j) :
    OuterBound u o (fun i => (q i).lineVel s 0 j) := by
  unfold Query.lineVel
  change OuterBound u o (fun i => ContinuousLinearMap.proj (R := ℝ) j
    (Y.vel P.sep ((q i).bentSites s 0)))
  growth [e.bent layouts s (r := fun _ => 0) (by growth)]

lemma line_cone {r : α → ℝ} (hr : OuterTiny u o r)
    {n : α → V P.D.d}
    (hn : ∀ᶠ i in u, ‖n i‖ = 1 ∧ 1 / 2 ≤ ⟪n i, axis P.D.d 0⟫)
    (j) :
    OuterLe u o (fun _ => (1 : ℝ)) (fun i => ⟪n i, (q i).lineVel s (r i) j⟫) := by
  obtain ⟨C, hC, h⟩ := e.edges layouts
  have h0 : ∀ᶠ i in u, (C i)⁻¹ ≤ |⟪n i, (q i).lineVel s 0 j⟫| := by
    filter_upwards [hn, h] with i hn hi
    rw [Query.lineVel_zero]
    exact (hi.2.cones s hn.1 hn.2).vel j
  simp only [fun i => (q i).turnVel s (r i), inner_add_right]
  growth [hr, hn, hC, h0, outer_finite (o := o) (fun k => weight P k j) (fun i => (q i).site)]

omit e layouts in
lemma axis0 (P : Problem) :
    ‖axis P.D.d 0‖ = 1 ∧ 1 / 2 ≤ ⟪axis P.D.d 0, axis P.D.d 0⟫ := by
  have hd := P.D.hd
  have h := norm_axis (show 0 < P.D.d by omega)
  rw [real_inner_self_eq_norm_sq, h]; norm_num

lemma bent_kinetic {r : α → ℝ} (hr : OuterTiny u o r) :
    Size u o (fun i => Y.kinetic P.sep ((q i).bentSites s (r i))) (fun _ => 1) := by
  let v := fun i => (q i).lineVel s (r i)
  have hv : OuterBound u o v := by
    unfold v Query.lineVel
    growth [e.bent layouts s hr]
  let a := axis P.D.d 0
  have hc : OuterLe u o (fun _ => (1 : ℝ)) (fun i => ⟪a, v i none⟫) :=
    e.line_cone layouts s hr (Eventually.of_forall fun _ => axis0 P) _
  change Size u o (fun i => P.sep.inertia (v i) / 2) _
  growth [hv, hc, P.sepMass_pos none,
    fun i => And.intro (P.sepMass_pos.le_inertia (v i) none) (P.sepMass_pos.inertia_le (v i))]

lemma line_miss (t : α → ℝ) {j k} (ne : j ≠ k) :
    OuterLe u o (fun i => t i * (q i).deflection)
      (fun i => (q i).line s (q i).deflection (t i) j - (q i).line s (q i).deflection (t i) k) := by
  obtain ⟨C, hC, h⟩ := e.edges layouts
  refine miss_calc (z := fun i => (q i).line s 0 (t i) j - (q i).line s 0 (t i) k)
    (x := fun i => (q i).line s 0 0 j - (q i).line s 0 0 k)
    (v := fun i => (q i).lineVel s 0 j - (q i).lineVel s 0 k)
    (c := fun i => weight P (q i).site j - weight P (q i).site k)
    P.D.hd ?_ ?_ ?_ ?_ ?_
    (outer_finite (fun b => weight P b j - weight P b k) _)
    (outer_finite (fun b => (weight P b j - weight P b k)⁻¹) _)
    e.relief.2.2 e.deflection e.deflection_relief ?_
  · intro i
    simp only [Query.line, zero_smul, add_zero, smul_sub, add_sub_add_comm]
  · intro i
    rw [Query.turnLine, Query.turnLine _ s (q i).deflection,
      add_sub_add_comm, sub_smul, smul_sub]
  · growth [e.line_pos layouts s j, e.line_pos layouts s k]
  · growth [e.line_vel layouts s j, e.line_vel layouts s k]
  · simp only [Query.lineVel_zero]
    growth [hC, h.mono fun _ hi => (hi.2.cones s (axis0 P).1 (axis0 P).2).vel_sub ne]
  · simp only [ne_eq, sub_eq_zero]
    exact h.mono fun i hi => Query.dichotomy hi.1 hi.2 s (t i) ne

lemma line_origin (t : α → ℝ) (j) :
    OuterLe u o (fun i => (q i).relief) (fun i => (q i).line s 0 (t i) j) := by
  obtain ⟨_, _, h⟩ := e.edges layouts
  have h₀ : ∀ᶠ i in u, (q i).relief ≤ ‖(q i).line s 0 (t i) j‖ := by
    filter_upwards [h] with i hi
    obtain ⟨_, hp⟩ := hi.1.asPath s (t i)
    rw [hp]
    exact hi.2.origin ..
  growth [e.relief.2.2, h₀]

lemma line_off :
    ∃ a : α → V P.D.d, (∀ᶠ i in u, ‖a i‖ = 1) ∧
      ∀ t : α → ℝ, OuterBound u o t → ∀ j,
        OuterLt u o (fun i => offLine (a i) ((q i).line .future 0 (t i) j))
          (fun i => Volume.err (q i).h) := by
  obtain ⟨_, _, h⟩ := e.edges layouts
  obtain ⟨a, ha⟩ := ul_ex.mp (h.mono fun _ hi => hi.2.off)
  refine ⟨a, ha.mono (fun _ hi => hi.1), fun t ht j => ?_⟩
  have add (a x y : V P.D.d) (t : ℝ) :
      offLine a (x + t • y) = offLine a x + t • offLine a y := by
    unfold offLine
    rw [inner_add_left, real_inner_smul_left, add_smul, add_sub_add_comm, mul_smul, smul_sub]
  simp only [Query.line, Query.lineVel_zero, Query.bent_zero, add, Volume.err]
  growth [ht, ha.mono fun _ hi => hi.2 j, e.h]

end Era

/-! ### Prediction at the middle

Straight record and actual record are both in *departure* units,
even for a half flight coming from the opposite end.
-/

namespace Query
variable (q : P.Query) (s : Side) (g : Gr P.D.d)

def liftLength := (q.blank s).gain.1 * g.lengthFactor
def liftSpeed := (q.blank s).gain.2 * g.sigma

/-- Time to middle in the count-based straight prediction,
unsigned when the parameters are in range (departure flight units for this link). -/
def slide (r : ℝ) :=
  (g.zeta * (q.fromQuery s).ω / 2) *
    Kepler.period P.κ (-((q.liftSpeed s g)^2 * Y.kinetic P.sep (q.bentSites s r)))

lemma ideal_eq (r : ℝ) (he : q.Exact) {C} (hc : q.Clear C) :
    q.ideal s g r =
      Y.free P.sep (s.time (q.slide s g r))
        (Y.act g.Q (Y.scale (q.liftLength s g) (q.liftSpeed s g) (q.bentSites s r))) := by
  let ℓ := q.liftLength s g; let v := q.liftSpeed s g
  let X := q.bentSites s r
  let h := q.blank s
  let x := h.bent r g
  have hy : h.y x = g.act q.y := by
    rw [Half.y, show x = _ from h.bent_eq r g]
    exact Gauge.makeY_center P.D.hd
      (gramOK_of_wedge (norm_pos_iff.mp (q.relief_pos.trans_le hc.rank))) he.angular g
  have hx : x.1 = 0 ∧ x.c.gr = g ∧ x.ticket.1 = q.vel s + r • axis P.D.d 1 := by
    rw [show x = _ from h.bent_eq r g]
    exact ⟨rfl, rfl, rfl⟩
  have map :
      Y.split P.sep h.q.site (Y.scale h.gain.1 h.gain.2 (h.y x)) 0
        ((h.gain.2 * x.c.gr.sigma) • x.c.gr.Q x.ticket.1)
        = Y.act g.Q (Y.scale ℓ v X) := by
    rw [hy, hx.2.1, hx.2.2, Gr.act_apply, ← Y.act_scale, Y.scale_scale]
    dsimp only [X, bentSites]
    rw [Y.scale_split P.sepMass_pos, smul_zero, Y.act_split P.sepMass_pos, map_zero, map_smul]
    rfl
  change h.sites (h.refCount g) x = _
  rw [Half.sites, hx.1, map, Y.atCount,
    Y.kinetic_act _ (g.isRot_Q P.D.hd).isOrth, Y.kinetic_scale, mul_zero, zero_sub]
  have mul (a b : ℝ) : s.time a * b = s.time (a * b) := by
    cases s <;> simp only [Side.time_future, Side.time_past, neg_mul]
  rw [mul]
  rfl

lemma ideal_lines (r : ℝ) (he : q.Exact) {C} (hc : q.Clear C)
    (hℓ : q.liftLength s g ≠ 0) (j) :
    let ℓ := q.liftLength s g; let v := q.liftSpeed s g
    let t := s.time (q.slide s g r) * v / ℓ
    Y.pos P.sep (q.ideal s g r) j = ℓ • g.Q (q.line s r t j) ∧
    Y.vel P.sep (q.ideal s g r) j = v • g.Q (q.lineVel s r j) := by
  rw [q.ideal_eq s g r he hc]
  constructor
  · rw [Y.pos_free P.sepMass_pos, Pi.add_apply, Pi.smul_apply,
      Y.pos_act, Y.pos_scale, Pi.smul_apply, map_smul,
      Y.vel_act, Y.vel_scale, Pi.smul_apply, map_smul, smul_smul,
      line, map_add, map_smul, smul_add, smul_smul, mul_div_cancel₀ _ hℓ]
    rfl
  · rw [Y.vel_free, Y.vel_act, Y.vel_scale, Pi.smul_apply, map_smul]
    rfl

end Query

@[expose] public def rayVel (P : Problem) (z : P.D.State) : Config (SplitIx P.D.p) P.D.d :=
  P.t.sites P.m z.2

/-- Ray from an actual state, in sites (i.e. with the travelling pair
replaced by its center). Time in physical forward orientation. -/
@[expose] public def rayPos (P : Problem) (z : P.D.State) (t : ℝ) : Config (SplitIx P.D.p) P.D.d :=
  P.t.sites P.m z.1 + t • P.rayVel z

public theorem Query.center_sim (q : P.Query) (z : P.D.State) :
    P.m.com (similarity q.V z) = 0 ↔ P.m.com z = 0 := by
  have h := q.V_pos.ne'
  rw [P.m.com_similarity, Prod.mk_eq_zero, smul_eq_zero, smul_eq_zero,
    or_iff_right (pow_ne_zero _ h), or_iff_right (inv_ne_zero h)]
  symm; exact Prod.ext_iff

lemma Query.trace_lines (q : P.Query) (s : Side) (z : P.D.State)
    (hz : P.m.com (similarity q.V z) = 0) (j) :
    P.rayPos z 0 j = (q.fromQuery s).span • Y.pos P.sep (q.traceSites s z) j ∧
    P.rayVel z j = (q.fromQuery s).V • Y.vel P.sep (q.traceSites s z) j := by
  let d := q.fromQuery s
  let X := similarity d.V z
  have c : P.m.com X = 0 := (d.center_sim z).mpr ((q.center_sim z).mp hz)
  constructor
  · have p : Y.pos P.sep (q.traceSites s z) = d.L⁻¹ • P.t.sites P.m (d.V ^ 2 • z.1) :=
      P.t.pos_read P.m_pos _ c
    have scale : (q.fromQuery s).span * (d.L⁻¹ * d.V ^ 2) = 1 := by
      rw [show (q.fromQuery s).span = d.span from rfl, span, div_mul_eq_mul_div, ← mul_assoc,
        mul_inv_cancel₀ d.L_pos.ne', one_mul, div_self (pow_ne_zero _ d.V_pos.ne')]
    rw [rayPos, zero_smul, add_zero, p, map_smul, smul_smul, Pi.smul_apply,
      smul_smul, scale, one_smul]
  · have p : Y.vel P.sep (q.traceSites s z) = P.t.sites P.m (d.V⁻¹ • z.2) :=
      P.t.vel_read P.m_pos _ c
    rw [p, map_smul, Pi.smul_apply, smul_inv_smul₀ d.V_pos.ne']
    rfl

public lemma box_factors {d : ℕ} {κ : Type} (o : α → κ)
    {l : Filter α} {g : α → Gr d} (hg : ∀ᶠ i in l, g i ∈ Half.box d) :
    Size l o (fun i => (g i).sigma) (fun _ => 1) ∧
    Size l o (fun i => (g i).zeta) (fun _ => 1) := by
  have h := hg.mono fun _ hi => Half.bounds_of_box hi
  exact ⟨by growth [h], by growth [h]⟩

namespace Era
variable {u : Ultrafilter α} {o : α → P.Outer} {q : α → P.Query}
variable (e : Era u o q)
include e

public lemma ownTime (layouts : P.Layouts) (s : Side) :
    Size u o (fun i => (q i).ownTime s) (fun _ => 1) := by
  have h : ∀ᶠ i in u, 0 < (q i).ownTime s :=
    (e.query.eventually layouts.exact).mono fun _ hi =>
      (inv_pos.mpr (P.layoutCap_pos _)).trans_le (hi.cap s).time.1
  rw [e.proj]
  growth [h, (layouts.ownTime_unit s).comp_tendsto e.query]

lemma wind (layouts : P.Layouts) :
    Size u o (fun i => (q i).ω) (fun _ => 1) := by
  have h : ∀ᶠ i in u, 0 < (q i).ω :=
    (e.query.eventually layouts.exact).mono fun _ hi =>
      (inv_pos.mpr (P.layoutCap_pos _)).trans_le (hi.cap .future).wind.1
  rw [e.proj]
  growth [h, layouts.ω_unit.comp_tendsto e.query]

lemma departure (s : Side) :
    Era u o (fun i => (q i).fromQuery s) ∧
    Size u o (fun i => ((q i).fromQuery s).span) (fun i => (q i).span) ∧
    Size u o (fun i => ((q i).fromQuery s).V) (fun i => (q i).V) ∧
    Size u o (fun i => ((q i).blank s).gain.1) (fun _ => 1) ∧
    Size u o (fun i => ((q i).blank s).gain.2) (fun _ => 1) := by
  cases s <;> simp only [Query.fromQuery, Half.gain, Half.dep, Query.blank,
    reduceCtorEq, ↓reduceIte]
  case future =>
    exact ⟨e, by growth [e.span], by growth [e.speed], by growth, by growth⟩
  case past =>
    have a := e.prev.next_span; have b := e.prev.next_V
    simp only [Query.prev_next] at a b
    exact ⟨e.prev, by growth [a], by growth [b], e.prev.gain⟩

lemma lifts (layouts : P.Layouts) (s : Side)
    {r : α → ℝ} (hr : OuterTiny u o r)
    {g : α → Gr P.D.d} (hg : ∀ᶠ i in u, g i ∈ Half.box P.D.d) :
    Size u o (fun i => (q i).liftLength s (g i)) (fun _ => 1) ∧
    Size u o (fun i => (q i).liftSpeed s (g i)) (fun _ => 1) ∧
    Size u o (fun i => (q i).slide s (g i) (r i)) (fun _ => 1) := by
  obtain ⟨d, _, _, gains⟩ := e.departure s
  have box := box_factors o hg
  have v : Size u o (fun i => (q i).liftSpeed s (g i)) (fun _ => 1) := by
    unfold Query.liftSpeed
    growth [gains, box]
  refine ⟨?_, v, ?_⟩
  · unfold Query.liftLength Gr.lengthFactor
    growth [gains, box]
  · unfold Query.slide Kepler.period Kepler.freq
    have k : 0 < P.κ := P.t.k_pos P.m_pos
    growth [e.bent_kinetic layouts s hr, v, d.wind layouts, box, k, Real.pi_pos]

end Era

variable {u : Ultrafilter α} {o : α → P.Outer} {q : α → P.Query}
  {s : Side} {r : α → ℝ} {z : α → P.D.State}

/-- After scaling and rotating, actual middle data shadow the straight
sites to much less than the deflection scale. -/
structure Tracks (u : Ultrafilter α) (o : α → P.Outer)
    (q : α → P.Query) (s : Side) (r : α → ℝ) (z : α → P.D.State)
    (g : α → Gr P.D.d) (ℓ v t : α → ℝ) : Prop where
  length : Size u o ℓ (fun i => (q i).span)
  speed : Size u o v (fun i => (q i).V)
  time : Size u o (fun i => s.time (t i)) (fun _ => 1)
  pos (j) : OuterLt u o (fun i =>
    P.rayPos (z i) 0 j - ℓ i • (g i).Q ((q i).line s (r i) (t i) j))
    (fun i => (q i).span * (q i).deflection)
  vel (j) : OuterLt u o (fun i =>
    P.rayVel (z i) j - v i • (g i).Q ((q i).lineVel s (r i) j))
    (fun i => (q i).V * (q i).deflection)

lemma unscale {κ E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {o : α → κ} {x y : α → E} {a b : α → F} {s v d r : α → ℝ}
    (f : E →L[ℝ] F)
    (hs : Size u o s d)
    (h : OuterLt u o (fun i => x i - y i) r)
    (hx : ∀ᶠ i in u, a i = s i • f (x i))
    (hy : ∀ᶠ i in u, f (y i) = v i • b i) :
    OuterLt u o (fun i => a i - (s i * v i) • b i) (fun i => d i * r i) := by
  have e : ∀ᶠ i in u, a i - (s i * v i) • b i = s i • f (x i - y i) := by
    filter_upwards [hx, hy] with i hx hy
    rw [hx, map_sub, hy, smul_sub, mul_smul]
  growth [hs, h, e]

lemma directed_unit {κ : Type} {o : α → κ} {ℓ v t : α → ℝ} (s : Side)
    (hℓ : Size u o ℓ (fun _ => 1)) (hv : Size u o v (fun _ => 1))
    (ht : Size u o t (fun _ => 1)) :
    Size u o (fun i => s.time (s.time (t i) * v i / ℓ i)) (fun _ => 1) := by
  cases s <;> simp only [Side.time_future, Side.time_past] <;> growth [hℓ, hv, ht]

lemma Piece.tracks {y : α → Tile P.D} {τ : α → ℝ}
    (p : Piece u q s y r τ z) (e : Era u o q) (layouts : P.Layouts)
    (hr : OuterTiny u o r) :
    ∃ ℓ v t, Tracks u o q s r z (fun i => (y i).1.gr) ℓ v t := by
  obtain ⟨hℓ, hv, ht⟩ := e.lifts layouts s hr p.mem
  obtain ⟨_, hlen, hspeed, _⟩ := e.departure s
  obtain ⟨_, _, hok⟩ := e.edges layouts
  have near : OuterLt u o
      (fun i => (q i).traceSites s (z i) - (q i).ideal s (y i).1.gr (r i))
      (fun i => (q i).deflection) := by growth [p.trace, e.a, e.delta]
  have trace (j) := p.portion.mono fun i hi =>
    (q i).trace_lines s (z i) hi.good_end.center j
  have ideal (j) := (hok.and hℓ.2.1).mono fun i hi =>
    (q i).ideal_lines s (y i).1.gr (r i) hi.1.1 hi.1.2 hi.2.ne' j
  let π (j) : Config (SplitIx P.D.p) P.D.d →L[ℝ] V P.D.d := ContinuousLinearMap.proj j
  refine ⟨fun i => ((q i).fromQuery s).span * (q i).liftLength s (y i).1.gr,
    fun i => ((q i).fromQuery s).V * (q i).liftSpeed s (y i).1.gr,
    _, by growth [hlen, hℓ], by growth [hspeed, hv], directed_unit s hℓ hv ht, ?_, ?_⟩
  · exact fun j => unscale ((π j).comp (Y.pos P.sep)) hlen near
      ((trace j).mono fun _ hi => hi.1) ((ideal j).mono fun _ hi => hi.1)
  · exact fun j => unscale ((π j).comp (Y.vel P.sep)) hspeed near
      ((trace j).mono fun _ hi => hi.2) ((ideal j).mono fun _ hi => hi.2)

/-! ### Estimates on physical rays -/

lemma Tracks.ray {g : α → Gr P.D.d} {ℓ v t : α → ℝ}
    (h : Tracks u o q s r z g ℓ v t) (b : α → ℝ) (j) :
    let t' i := t i + b i * v i / ℓ i
    OuterLt u o (fun i => P.rayPos (z i) (b i) j -
      ℓ i • (g i).Q ((q i).line s (r i) (t' i) j))
      (fun i => ((q i).span + |b i| * (q i).V) * (q i).deflection) := by
  intro t'
  have eq : ∀ᶠ i in u,
      P.rayPos (z i) (b i) j - ℓ i • (g i).Q ((q i).line s (r i) (t' i) j) =
      (P.rayPos (z i) 0 j - ℓ i • (g i).Q ((q i).line s (r i) (t i) j)) +
        b i • (P.rayVel (z i) j - v i • (g i).Q ((q i).lineVel s (r i) j)) := by
    filter_upwards [h.length.2.1] with i hp
    unfold t' rayPos
    rw [Query.line_add, map_add, map_smul, smul_add, smul_smul, mul_div_cancel₀ _ hp.ne',
      Pi.add_apply, Pi.smul_apply, add_sub_add_comm, mul_smul, ← smul_sub, zero_smul, add_zero]
  growth [eq, h.pos j, h.vel j, h.length, h.speed]

namespace Piece

variable {y : α → Tile P.D} {τ : α → ℝ}

lemma shifted {ℓ v t b : α → ℝ}
    (hℓ : Size u o ℓ (fun i => (q i).span)) (hv : Size u o v (fun i => (q i).V))
    (ht : Size u o (fun i => s.time (t i)) (fun _ => 1))
    (hb : ∀ᶠ i in u, 0 ≤ b i) :
    Size u o (fun i => ℓ i * |t i + s.time (b i) * v i / ℓ i|)
      (fun i => (q i).span + b i * (q i).V) := by
  cases s <;> simp only [Side.time_future, Side.time_past] at ht ⊢ <;>
    growth [hℓ, hv, ht, hb]

/-- Ray separation after a miss. -/
public lemma miss_gap (p : Piece u q s y (fun i => (q i).deflection) τ z)
    (e : Era u o q) (layouts : P.Layouts)
    {b : α → ℝ} (hb : ∀ᶠ i in u, 0 ≤ b i) {j k} (ne : j ≠ k) :
    OuterLe u o (fun i => ((q i).span + b i * (q i).V) * (q i).deflection)
      (fun i => P.rayPos (z i) (s.time (b i)) j - P.rayPos (z i) (s.time (b i)) k) := by
  obtain ⟨ℓ, v, t, h⟩ := p.tracks e layouts e.deflection
  let t' i := t i + s.time (b i) * v i / ℓ i
  let line i := (q i).line s (q i).deflection (t' i)
  let x i := P.rayPos (z i) (s.time (b i))
  let f i j := ℓ i • (y i).1.gr.Q (line i j)
  have near (j) : OuterLt u o (fun i => x i j - f i j)
      (fun i => ((q i).span + |s.time (b i)| * (q i).V) * (q i).deflection) :=
    h.ray _ j
  have gap : OuterLe u o (fun i => t' i * (q i).deflection)
      (fun i => line i j - line i k) := e.line_miss layouts s t' ne
  have scale : Size u o (fun i => ℓ i * |t' i|) (fun i => (q i).span + b i * (q i).V) :=
    shifted h.length h.speed h.time hb
  have mag (i) : ‖f i j - f i k‖ = |ℓ i| * ‖line i j - line i k‖ := by
    unfold f
    rw [← smul_sub, ← map_sub, norm_smul, ((y i).1.gr.isRot_Q P.D.hd).isOrth]; rfl
  have eq (i) : (x i j - x i k) - (f i j - f i k) =
      (x i j - f i j) - (x i k - f i k) := sub_sub_sub_comm ..
  have time (i) : |s.time (b i)| = |b i| := by cases s <;> simp
  change OuterLe u o _ (fun i => x i j - x i k)
  growth [scale, gap, mag, near j, near k, eq, time, hb, h.length, h.speed]

lemma cone_box {d : ℕ} (hd : d = 2 ∨ d = 3) {n x : V d} {g : Gr d}
    (hg : g ∈ Half.box d) (hn : ‖n‖ = 1) (hx : ‖x‖ = 1) (h : 3 / 5 ≤ ⟪n, x⟫) :
    ‖g.R n‖ = 1 ∧ 1 / 2 ≤ ⟪g.R n, x⟫ := by
  have unit : ‖g.R n‖ = ‖n‖ := (g.isRot_Q hd).isOrth.vadj _
  refine ⟨unit.trans hn, ?_⟩
  rw [Gr.R, ContinuousLinearMap.adjoint_inner_left, Gr.Q, cayleyRot,
    add_apply, one_apply_eq_self, smul_apply, add_apply, mul_apply_eq_comp,
    inner_add_right, real_inner_smul_right]
  est [hn, hx, h, (Half.bounds_of_box hg).1, norm_spin_le g.rot x,
    norm_spin_le g.rot (spin g.rot x)]

public lemma miss_cone (p : Piece u q s y (fun i => (q i).deflection) τ z)
    (e : Era u o q) (layouts : P.Layouts) {n : α → V P.D.d}
    (hn : ∀ᶠ i in u, ‖n i‖ = 1 ∧ 3 / 5 ≤ ⟪n i, axis P.D.d 0⟫)
    (j) :
    OuterLe u o (fun i => (q i).V) (fun i => ⟪n i, P.rayVel (z i) j⟫) := by
  obtain ⟨ℓ, v, t, h⟩ := p.tracks e layouts e.deflection
  let w i := (y i).1.gr.Q ((q i).lineVel s (q i).deflection j)
  have cone : OuterLe u o (fun _ => (1 : ℝ)) (fun i => ⟪n i, w i⟫) := by
    unfold w
    simp only [← ContinuousLinearMap.adjoint_inner_left]
    apply e.line_cone layouts s e.deflection
    filter_upwards [p.mem, hn] with i hi hn
    exact cone_box P.D.hd hi hn.1 (Era.axis0 P).1 hn.2
  have proj (i) : ⟪n i, P.rayVel (z i) j - v i • w i⟫ =
      ⟪n i, P.rayVel (z i) j⟫ - v i * ⟪n i, w i⟫ := by
    rw [inner_sub_right, real_inner_smul_right]
  dsimp only [w] at cone proj
  growth [cone, hn, e.deflection, proj, h.vel j, h.speed]

end Piece

public lemma Era.err (e : Era u o q) :
    OuterLt u o (fun i => (q i).relief) (fun i => Volume.err (q i).h) ∧
      ∀ᶠ i in u, 0 < Volume.err (q i).h := by
  unfold Volume.err Query.relief
  exact ⟨by growth [e.h, P.sep_h_u.comp_tendsto e.query], by growth [e.h]⟩

/-- Positional conclusions for through steps, robust to errors small
compared with the relief. -/
public structure Beam (u : Ultrafilter α) (o : α → P.Outer) (q : α → P.Query)
    (a x : α → V P.D.d) : Prop where
  unit : ∀ᶠ i in u, ‖a i‖ = 1
  far : OuterLe u o (fun i => (q i).relief * (q i).span) x
  off : OuterLt u o (fun i => offLine (a i) (x i)) (fun i => Volume.err (q i).h * (q i).span)

public lemma Beam.near {a x y : α → V P.D.d}
    (b : Beam u o q a x) (e : Era u o q)
    (h : OuterLt u o (fun i => y i - x i) (fun i => (q i).relief * (q i).span)) :
    Beam u o q a y := by
  refine ⟨b.unit, by growth [b.far, h], ?_⟩
  have eq (i) : offLine (a i) (y i) - offLine (a i) (x i) =
      (y i - x i) - ⟪y i - x i, a i⟫ • a i := by
    rw [inner_sub_left, sub_smul]; exact sub_sub_sub_comm ..
  growth [b.unit, b.off, eq, e.err, h]

/-- Positional beam on all the rays, on the flight time scale. -/
public structure ClearRays (u : Ultrafilter α) (o : α → P.Outer) (q : α → P.Query)
    (z : α → P.D.State) (a : α → V P.D.d) : Prop where
  unit : ∀ᶠ i in u, ‖a i‖ = 1
  beam {b : α → ℝ} : OuterLe u o b (fun i => (q i).tick) →
    ∀ j, Beam u o q a (fun i => P.rayPos (z i) (b i) j)

lemma off_norm {d : ℕ} {Q : V d →L[ℝ] V d} (hQ : IsOrth Q)
    (ℓ : ℝ) (a x : V d) :
    ‖offLine (Q a) (ℓ • Q x)‖ = |ℓ| * ‖offLine a x‖ := by
  unfold offLine
  rw [real_inner_smul_left, hQ.inner_map_map, mul_smul, ← smul_sub, ← map_smul,
    ← map_sub, norm_smul, hQ.norm_map]; rfl

public lemma Piece.through {y : α → Tile P.D} {τ : α → ℝ}
    (p : Piece u q .future y (fun _ => 0) τ z)
    (e : Era u o q) (layouts : P.Layouts) :
    ∃ a, ClearRays u o q z a := by
  obtain ⟨ℓ, v, t, h⟩ := p.tracks e layouts (by growth)
  obtain ⟨a, ha, off⟩ := e.line_off layouts
  let Q i := (y i).1.gr.Q
  have rot (i) : IsOrth (Q i) := ((y i).1.gr.isRot_Q P.D.hd).isOrth
  have unit := ha.mono fun i hi => (rot i (a i)).trans hi
  refine ⟨_, unit, fun {b} hb j => ?_⟩
  let s i := t i + b i * v i / ℓ i
  let x i := (q i).line .future 0 (s i) j
  have bs : OuterLe u o (fun i => b i * v i) ℓ := by
    growth [hb, h.length, h.speed, e.lengths]
  have sx : OuterBound u o s := by
    have bt : Size u o t (fun _ => 1) := h.time
    unfold s
    growth [bt, bs]
  have ideal : Beam u o q (fun i => Q i (a i)) (fun i => ℓ i • Q i (x i)) := by
    unfold x
    refine ⟨unit, ?_, ?_⟩
    · growth [h.length, e.line_origin layouts .future s j,
        fun i => rot i ((q i).line .future 0 (s i) j)]
    · growth [h.length, off s sx j, fun i =>
        off_norm (rot i) (ℓ i) (a i) ((q i).line .future 0 (s i) j)]
  apply ideal.near e
  unfold x s Q
  have near := h.ray b j
  growth [near, e.deflection_relief, bs, h.length, h.speed]

end

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
