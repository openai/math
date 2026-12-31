module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Surface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Offset
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.HarnessAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthRunCut
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction

/-!
# Slow host: replacing the cusp

At fresh points the host formula is exact: replace the slow field
by the dust (from uncut), the regular part and a sum of new pulses
(Shelf expansion). Gating was just for extending the host formula
deeper. At all points the host differs from the uncut host by the
bump and a sum of gated pulse differences, as germs, with sums over
lamps (lit births).

We also get an identity along a plot sending a scalar multiple of the
reference messages, again at fresh points. This identifies responses
without any estimate on truncating the reference cusp.

Finally, slow estimates on the resulting host. Observe slow lamps
via birth-centered comoving windows, then via the slow caps at the
host event. We also estimate the small local operator applied to the
new beams. Collect using the exact finite sum formulas.

See especially
* `lamps_mem`, `lamps_fold` (practical lighting criterion);
* `Bond.expand` (fresh expansion; uses `shelf_fresh`),
  `Rigged.recall` (fresh comparison);
* `Rigged.operator` (match with pulse linearization);
* `Bond.warm`, `Bond.polar` (host estimates via `change_sum`),
  `Bond.quiet` (beam linearization).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

public section
noncomputable section

open scoped Dominance Price
open ER Wedge Packet Filter Topology Function
open scoped Accelerate
set_option synthInstance.maxSize 512

variable [Epoch]

-- We work in uniform context (`Ladder`, `Buffer`, `Basis`) for convenience;
-- not minimizing hypotheses for internal steps.

set_option linter.unusedSectionVars false

variable [Ladder] [Buffer] [Basis]
variable {m : Mode} {s : ℋ Strokes} {pc : ℋ Pay}
variable {x : ℋ Event}

open Harness Splice

variable {i : ℋ BID} {t : ℋ ℝ}

/-! ## Lights -/

/-- In season, not before slot minus one. -/
def After [Cur] (i : BID) (t : ℝ) :=
  t ∈ Set.Icc ((birth i).slot - 1) ((birth i).atDepth (-0.03))

lemma After.season [Cur] {i : BID} {t : ℝ} (h : After i t) :
    t ∈ (birth i).season :=
  ⟨le_trans (by price only) h.1, h.2⟩

private lemma after_closed [Cur] (i : BID) : IsClosed {t | After i t} :=
  isClosed_Icc

private lemma gate_after [Cur] {i : BID} {t : ℝ} (h : Stroke.gate (birth i) t ≠ 0) :
    After i t := by
  obtain ⟨hl, hu⟩ := mul_ne_zero_iff.mp h
  constructor
  · by_contra he
    exact hl (Real.smoothTransition.zero_of_nonpos (by price only [he]))
  · by_contra he
    exact hu (Real.smoothTransition.zero_of_nonpos (by price only [he]))

lemma late_depth (hi : Born i) (lo : K.Lo (-0.51*p) ((birth i).d t))
    (ub : K.Bd 0 ((birth i).d t)) :
    Ev (After i t ∧ (birth i).freeze < t ∧
      Stroke.gate (birth i) =ᶠ[𝓝 t] fun _ => 1) := by
  have f := Birth.d_before Basis.good.pos (Basis.roster_.timed hi).freeze.bd lo (by price only)
  have u := Birth.d_before Basis.good.pos ub
    (Birth.d_mag Basis.good.pos (birth i) (-0.03) (-1)).lo (by price only)
  evt [f, u, (Basis.roster_.timed hi).time] with f u e
  have g : Stroke.gate (birth i) =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds f u] with s hs
    rw [Stroke.gate, Real.smoothTransition.one_of_one_le (by price only [hs.1, e.1, e.2.1]),
      Real.smoothTransition.one_of_one_le (by price only [hs.2]), mul_one]
  exact ⟨gate_after (by rw [g.eq_of_nhds]; exact one_ne_zero), f, g⟩

abbrev Hall (x : ℋ Event) (i : ℋ BID) :=
  Ev (Aisle (birth i).parcel (birth i).center x)

lemma Hall.lane (ha : Hall x i) (hi : Born i) : InLane i x :=
  Basis.lanes_.lane hi (by evt [ha]; exact ha.2)

open Classical in
/-- Lit here means: after (slightly before) slot, still in season, in the aisle. -/
lemma lamps_mem :
    LitHere x i ↔ Born i ∧ Ev (After i (x 0)) ∧ Hall x i := by
  unfold LitHere Born Hall
  rw [← Ev.and_iff, ← Ev.and_iff]
  apply Ev.iff_iff.mp
  evt [chart_left, Basis.roster_.keys, Basis.roster_.cover] with left k cover
  rw [lamps, Finset.mem_filter, Coal.LitUp, left _, chart_time]
  constructor
  · rintro ⟨hi, ht, hl, ha⟩
    exact ⟨k _ _ hi, ⟨hl, ht.2⟩, ha⟩
  · rintro ⟨hi, ht, ha⟩
    exact ⟨cover _ hi _ _ (by simp) (.inl ht.season), ht.season, ht.1, ha⟩

lemma slow_mem :
    Ev (i ∈ slowLamps x) ↔ LitHere x i ∧ Ev (slowID i = true) := by
  simp only [slowLamps, Finset.mem_filter, Ev.and_iff]

lemma ribbon_mem :
    Ev (i ∈ ribbons x) ↔ LitHere x i ∧ Ev (slowID i = false) := by
  simp only [ribbons, Finset.mem_filter, Bool.not_eq_true', Ev.and_iff]

private lemma subset_card {S T : ℋ (Finset BID)} (s : Ev (S ⊆ T))
    (h : K.Bd 0 (T.card : ℋ ℝ)) :
    K.Bd 0 (S.card : ℋ ℝ) := by
  have : Ev (‖(S.card : ℝ)‖ ≤ T.card) := by
    evt [s]
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Finset.card_le_card s
  dominance only [this, h]

open Classical in
lemma lamps_card (x : ℋ Event) : K.Bd 0 ((lamps x).card : ℋ ℝ) :=
  subset_card (.all fun h => (Finset.mem_filter.mp h).1) (Basis.roster_.watch (x 0))

lemma slow_card (x : ℋ Event) : K.Bd 0 ((slowLamps x).card : ℋ ℝ) :=
  subset_card (.all fun h => (Finset.mem_filter.mp h).1) (lamps_card x)

lemma season_window (hi : Born i) (ht : Ev (t ∈ (birth i).season)) :
    window (birth i) t := by
  unfold window
  dominance only [((Basis.roster_.timed hi).season ht).2]

namespace LitHere

variable (h : LitHere x i)
include h

lemma born : Born i := (lamps_mem.mp h).1

lemma hall : Hall x i := (lamps_mem.mp h).2.2

lemma season : Ev (x 0 ∈ (birth i).season) :=
  (lamps_mem.mp h).2.1.mono fun a => a.season

lemma lane : InLane i x := h.hall.lane h.born

lemma radius : K.g.Dom (ocean.ρ x) ((birth i).d (x 0)) := h.lane.radius

lemma radial : K.g.Dom ((birth i).d (x 0)) (ocean.ρ x) := h.lane.radial

lemma size : K.g.Dom (Splice.size x) ((birth i).d (x 0)) := h.lane.size

lemma pos : Ev (0 < (birth i).d (x 0)) :=
  Ev.all ((birth i).d_pos _)

lemma lo : K.Lo (-1.01*p) ((birth i).d (x 0)) :=
  ((Basis.roster_.timed h.born).season h.season).1

lemma bd : K.Bd 0 ((birth i).d (x 0)) :=
  Basis.lanes_.aisle h.born h.hall

lemma small (hx : ¬ Far x) : ¬ K.Lo 0 ((birth i).d (x 0)) := by
  dominance only [h.radial, rho_size x, hx]

lemma polar (hx : ¬ Far x) : Polar x := h.lane.active (h.small hx)

lemma not_tiny : ¬ Tiny x := by
  dominance only [h.radial, rho_size x, h.lo]

lemma not_below : ¬ Below x := by
  apply Ev.not_iff.mp
  evt [h.lane.gap, rho_nonneg x, Buffer.rims.widthPos] with g n p'
  change |ocean.v x| < 0.00001 * rimWidth * ocean.ρ x at g
  intro he
  have b := (interior_subset he).2
  change ocean.v x ≤ ocean.ρ x * (-0.05 * rimWidth - ocean.ρ x ^ barrierExp rates) at b
  price only [b, n, g, p', Real.rpow_nonneg n (barrierExp rates)]

lemma late (hx : Fresh x) :
    Ev ((birth i).freeze < x 0 ∧ Stroke.gate (birth i) =ᶠ[𝓝 (x 0)] fun _ => 1) :=
  (late_depth h.born (by dominance only [h.size, hx]) h.bd).mono fun h => h.2

lemma fair (hx : Full x) : FairDeck x (birth i).center :=
  ⟨hx, by change K.Lo _ ((birth i).d (x 0)); dominance only [h.lo], h.bd, h.lane.space⟩

end LitHere

lemma lamps_empty (hx : ∀ i : ℋ BID, ¬ LitHere x i) : Ev (lamps x = ∅) := by
  suffices Ev (∀ i, i ∉ lamps x) by
    evt [this]
    ext
    simp [this]
  exact Ev.forall_iff.mpr fun i => Ev.not_iff.mpr (hx i)

private lemma slow_empty (hx : Below x ∨ Tiny x) : Ev (slowLamps x = ∅) := by
  evt [lamps_empty (x := x) (fun _ h => hx.elim h.not_below h.not_tiny)] with e
  simp [slowLamps, e]

/-! ## Finite sums of germs -/

section
open scoped EvRW
variable {E I : Type} [AddCommMonoid E] [Nonempty I]
variable {S T : ℋ (Finset I)} {f g : ℋ (I → Pic E)}

private lemma like_all (h : ∀ i : ℋ I, Ev (i ∈ S) → Like (f i) (g i) x) :
    Ev (∀ᶠ z in 𝓝 (0, x), ∀ i ∈ S, uncurry (f i) z = uncurry (g i) z) := by
  have a : Ev (∀ i ∈ S, uncurry (f i) =ᶠ[𝓝 (0, x)] uncurry (g i)) :=
    Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr (h i)
  evt [a]
  exact (eventually_all_finset S).mpr a

lemma Like.sum (h : ∀ i : ℋ I, Ev (i ∈ S) → Like (f i) (g i) x) :
    Like (∑ i ∈ S, f i) (∑ i ∈ S, g i) x := by
  evt [like_all h] with u
  filter_upwards [u] with _ a
  simp only [uncurry, Finset.sum_apply]
  exact Finset.sum_congr rfl a

lemma Like.sum_subset (hs : Ev (T ⊆ S))
    (hoff : ∀ i : ℋ I, Ev (i ∈ S) → ¬ Ev (i ∈ T) → Like (f i) 0 x) :
    Like (∑ i ∈ S, f i) (∑ i ∈ T, f i) x := by
  classical
  have h := like_all (x := x) (f := f) (g := fun _ => 0) (S := S \ T) (fun i hi => by
    simp only [Finset.mem_sdiff, Ev.and_iff, Ev.not_iff] at hi
    exact hoff i hi.1 hi.2)
  evt [hs, h]
  filter_upwards [h] with _ a
  simp only [uncurry, Finset.sum_apply]
  exact (Finset.sum_subset hs fun i hi hn => a i (Finset.mem_sdiff.mpr ⟨hi, hn⟩)).symm

lemma Like.sum_zero (h : ∀ i : ℋ I, Ev (i ∈ S) → Like (f i) 0 x) :
    Like (∑ i ∈ S, f i) 0 x := by
  simpa using Like.sum (g := fun _ => 0) h

lemma Like.sum_eq_single {j : ℋ I}
    (off : ∀ i : ℋ I, Ev (i ∈ S) → ¬ Ev (i = j) → Like (f i) 0 x)
    (absent : ¬ Ev (j ∈ S) → Like (f j) 0 x) :
    Like (∑ i ∈ S, f i) (f j) x := by
  by_cases hj : Ev (j ∈ S)
  · have h : Ev ({j} ⊆ S) := by simpa using hj
    simpa using Like.sum_subset h fun i hi hn => off i hi (by simpa using hn)
  · refine Like.trans (.sum_zero ?_) (absent hj).symm
    intro i hi
    exact off i hi fun e => hj (by evrw [← e]; exact hi)

end

/-! ## Truncating folds -/

/-- Time map of a track germ. -/
lemma track_time [Cur] (x : Event) :
    Tendsto (fun z : Track => z.2 0) (𝓝 (0, chart x)) (𝓝 (x 0)) :=
  ((continuous_apply 0).comp continuous_snd).continuousAt

lemma lamps_fold (x : ℋ Event) (f : ℋ (BID → Film))
    (hw : ∀ i : ℋ BID, Born i →
      Ev (∀ q y, f i q y ≠ 0 → y 0 ∈ (birth i).season))
    (ho : ∀ i : ℋ BID, Born i → Ev (¬ Coal.LitUp i (chart x)) →
      Like (f i) 0 (chart x)) :
    Like (fun q y => fold (fun i => f i q y)) (∑ i ∈ lamps x, f i) (chart x) := by
  classical
  refine Like.trans (g := ∑ i ∈ watch (x 0), f i) ?_ ?_
  · -- Watch works as germ: it covers the season tests even at nearby times.
    have a : Ev (∀ i : BID, i.2 ∈ origins → ∀ q y,
        f i q y ≠ 0 → y 0 ∈ (birth i).season) :=
      Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr (hw i)
    evt [a, Basis.roster_.cover, Basis.roster_.keys] with a c k
    filter_upwards [track_time x (Metric.closedBall_mem_nhds _ zero_lt_one)] with z hz
    simp only [uncurry, Finset.sum_apply, fold]
    rw [tsum_eq_sum (s := watch (x 0))]
    · exact Finset.sum_congr rfl fun i hi => ite_eq_left (k _ _ hi)
    · intro i hi
      split
      · rename_i he
        by_contra hn
        exact hi (c _ he (z.2 0) _ hz (.inl (a i he _ _ hn)))
      · rfl
  · refine Like.sum_subset (by evt []; exact Finset.filter_subset _ _) ?_
    intro i hi hn
    apply ho i
    · evt [hi, Basis.roster_.keys] with hi k
      exact k _ _ hi
    · simp only [lamps, Finset.mem_filter, Ev.and_iff, hi, true_and] at hn
      exact Ev.not_iff.mpr hn

private def gatePic [Cur] (i : BID) : Pic ℝ :=
  fun _ y => Stroke.gate (birth i) (y 0)

private def gated [Cur] (f : BID → Film) : Film :=
  fun q => Stroke.gated fun i => f i q

private lemma Strokes.host_eq [Cur] (s : Strokes) :
    s.host = s.before + (gated s.beam - gated s.old) := by
  funext q y
  rw [host, Stroke.host, Draft.lab, Draft.back_trim]
  rfl

/-! ## Gated terms -/

lemma Strokes.msg_null [Cur] (s : Strokes) (i : BID) :
    (s.coal i).msg 0 = letter i := by
  change (s.atQ 0).msg i = _
  rw [s.at_zero, msg_zero]

lemma Strokes.msg_affine [Cur] (s : Strokes) (i : BID) (q : X 2) :
    (s.coal i).msg q = letter i + ∑ j, q j • (s j).sent i := by
  rw [Fin.sum_univ_two]
  rfl

lemma affix (s : ℋ Strokes) {v : ℋ (X 2)} {a : ℋ ℝ}
    (base : Stitch.Put (birth i).parcel (letter i) a)
    (put : ∀ j, Stitch.Put (birth i).parcel ((s j).sent i) (v j * a)) :
    Affixed (birth i).parcel (s.coal i).msg 0 v a := by
  refine ⟨by simp only [Strokes.msg_null]; exact base, _, ?_, put⟩
  evt []
  simp only [Pi.zero_apply, sub_zero, Strokes.msg_null]
  exact s.msg_affine i

private lemma Bond.new_affix (h : Bond m pc s t)
    (hi : Born i) (hs : Ev (slowID i = true)) (ht : Ev (t ∈ (birth i).season)) :
    Affixed (birth i).parcel (s.coal i).msg 0 (pc t) 1 :=
  affix s (Basis.shelf_.slow hi hs) fun j => by
    simp only [mul_one]
    exact h.put hi hs (Close.refl t) ht j

private lemma old_affix (hi : Born i) (hs : Ev (slowID i = true)) (v : ℋ (X 2)) :
    Affixed (birth i).parcel (fun _ => letter i) 0 v 1 :=
  ⟨Basis.shelf_.slow hi hs, fun _ => 0, by evt []; simp, fun _ => .nil⟩

lemma Rigged.virtual (h : Rigged m pc s) (hi : Born i)
    (ht : Ev (t ∈ (birth i).season)) :
    VirtualTime m pc s.atQ (birth i) t :=
  (h.healthy.virtual _).time (season_window hi ht)

lemma Rigged.virtual_deck (h : Rigged m pc s) (hi : LitHere x i) (hx : Full x)
    {v : ℋ (X 2)} {M : PM} {C : ℋ Event}
    (hp : ∀ j, K.g.Dom (pc (x 0) j) (v j)) (hc : ∀ j, fare m.cap (C j)) :
    Zoom ((deck M v x (birth i).center C).through (pose (s.coal i).stage))
      ((deck M v x (birth i).center C).through s.chartP) := by
  have t := h.virtual hi.born hi.season
  simpa only [pose_ref] using! transit_deck (M := M)
    (pose_arch (h.healthy.reference (x 0))).aims (pose_arch t.present) t.forward
    (hi.fair hx) hc hp

/-- CLM version of `realPair` on tensors. -/
@[expose] def pairReal : Ten ℂ →L[ℝ] Ten ℝ :=
  (2 : ℝ) • (ContinuousLinearMap.pi fun i =>
    Complex.reCLM.comp (ContinuousLinearMap.proj i))

lemma pair_zero : realPair 0 = (0 : Ten ℝ) := map_zero pairReal

lemma Like.pair_off {f : ℋ (X 2 → CLight)}
    (h : Ev (uncurry f =ᶠ[𝓝 (0, x)] 0)) :
    Like (fun q => realPair ∘ f q) 0 x := by
  evt [h]
  filter_upwards [h] with z e
  simp only [uncurry, Pi.zero_apply] at e
  exact (congrArg realPair e).trans pair_zero

lemma beam_off {R : ℋ ℝ} {v : ℋ (X 2)} {l : ℋ StagePlot} {M : ℋ (X 2 → CMsg)}
    {a : ℋ ℝ} (hl : Lit l 0 (x 0) R v) (aff : Affixed (birth i).parcel M 0 v a)
    (hn : ¬ Hall x i) :
    Like (fun q => realPair ∘ (l q).beam (birth i).center (M q)) 0 (chart x) := by
  have hb : Ev (¬ Aisle (birth i).parcel (birth i).center ((l 0).back (chart x))) := by
    evt [Ev.not_iff.mpr hn, hl.anchor, chart_left] with hn e f
    rw [e, show hearth.back (chart x) = x from f _]
    exact hn
  have hl' : Lit l 0 (chart x 0) R v := hl
  exact Like.pair_off (Basis.blaze_.off aff hl' hb)

/-- To evaluate a gated sum it suffices to know support during seasons. -/
private lemma gated_sum {f : ℋ (BID → Film)}
    (off : ∀ i : ℋ BID, Born i → Ev (slowID i = true) →
      Ev (x 0 ∈ (birth i).season) → ¬ Hall x i → Like (f i) 0 (chart x)) :
    Like (gated f) (∑ i ∈ slowLamps x, gatePic i • f i) (chart x) := by
  let g : ℋ (BID → Film) := fun i q y =>
    if slowID i then Stroke.gate (birth i) (y 0) • f i q y else 0
  refine Like.trans (lamps_fold x g ?_ ?_) ?_
  · intro i _
    evt []
    intro q y n
    apply After.season
    refine gate_after fun e => n ?_
    simp [g, e]
  · intro i hi hn
    by_cases hs : Ev (slowID i = true)
    · by_cases ha : Ev (After i (x 0))
      · have no : ¬ Hall x i := Ev.not_iff.mp (by
          evt [ha, hn, chart_left] with a n left
          rw [Coal.LitUp, chart_time, left] at n
          exact fun b => n ⟨a.season, a.1, b⟩)
        evt [off i hi hs (ha.mono fun a => a.season) no] with e
        filter_upwards [e] with z hz
        change f i z.1 z.2 = 0 at hz
        simp [uncurry, g, hz]
      · evt [Ev.not_iff.mpr ha] with n
        filter_upwards [track_time x ((after_closed i).isOpen_compl.mem_nhds n)] with z hz
        have e : Stroke.gate (birth i) (z.2 0) = 0 := by_contradiction fun c => hz (gate_after c)
        simp [uncurry, g, e]
    · apply Like.of_eq
      evt [Ev.not_iff.mpr hs] with h
      funext q y
      simp [g, h]
  · apply Like.of_eq
    evt []
    funext q y
    simp only [Finset.sum_apply, g, slowLamps, Finset.sum_filter]
    rfl

private lemma Bond.gated_new (h : Bond m pc s (x 0)) :
    Like (gated s.beam) (∑ i ∈ slowLamps x, gatePic i • s.beam i) (chart x) :=
  gated_sum fun _ hi hs ht hn =>
    beam_off (h.rig.virtual hi ht).present.lit (h.new_affix hi hs ht) hn

private lemma Bond.gated_old (h : Bond m pc s (x 0)) :
    Like (gated s.old) (∑ i ∈ slowLamps x, gatePic i • s.old i) (chart x) :=
  gated_sum fun _ hi hs _ hn =>
    beam_off (h.rig.healthy.reference (x 0)).lit (old_affix hi hs _) hn

/-! ## Fresh expansion

At slightly weaker depth (−0.5), the reference cusp at the lab
event is entirely late. This is a pointwise assertion, not a
term-by-term germ assertion: it justifies taking germs even though
the original sum is infinite.
-/

private lemma aisle_scaled :
    Ev (∀ i : BID, i.2 ∈ origins → slowID i = true →
      ∀ (l : Stage) (r : ℝ) (y : Event),
        realPair (l.beam (birth i).center (r • letter i) y) ≠ 0 →
          Aisle (birth i).parcel (birth i).center (l.back y)) := by
  refine Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => Ev.imp_iff.mpr fun hs => ?_
  have a : Affixed (birth i).parcel (fun q : X 1 => q 0 • letter i) 0 1 1 := by
    refine ⟨?_, fun _ => letter i, by evt []; simp, fun _ => ?_⟩
    · simp only [Pi.zero_apply, zero_smul]
      exact .nil
    · simp only [Pi.one_apply, mul_one]
      exact Basis.shelf_.slow hi hs
  evt [Basis.blaze_.loc a] with loc
  intro l r y ne
  exact loc l (fun _ => r) _ _ fun e => ne ((congrArg realPair e).trans pair_zero)

private lemma aisle_late :
    Ev (∀ (i : BID) (y : Event), i.2 ∈ origins →
      Aisle (birth i).parcel (birth i).center y →
      pay (-0.50*p) < size y →
      Stroke.gate (birth i) (y 0) = 1) := by
  simp only [Ev.forall_iff, Ev.imp_iff]
  intro i y hi ha hf
  have d := (Hall.lane ha hi).size
  exact (late_depth hi (by dominance only [d, hf]) (Basis.lanes_.aisle hi ha)).mono
    fun h => h.2.2.eq_of_nhds

private def scaledBeam [Cur] (l : Stage) (r : ℝ) (i : BID) : TenF :=
  realPair ∘ l.beam (birth i).center (r • letter i)

private lemma shelf_fresh :
    Ev (∀ (l : Stage) (r : ℝ) (y : Event),
      l.amp (y 0) = 1 → l.chart (l.back y) = y →
      pay (-0.50*p) < size (l.back y) →
      Source.cusp (l.axis (y 0)) (l.slots (y 0)) rates Δ
        (fun _ => r • msgOn tuned) (y 0) (X.tail (l.back y)) =
        Stroke.gated (scaledBeam l r) y) := by
  evt [aisle_scaled, aisle_late, Basis.shelf_.cusp] with supp late cusp
  intro l r y ha hy hf
  have e := cusp l r (l.back y) ha (by rw [hy])
  rw [hy] at e
  refine e.trans (tsum_congr fun i => ?_)
  refine if_ctx_congr Iff.rfl (fun hi => if_ctx_congr Iff.rfl (fun hs => ?_) (fun _ => rfl))
    (fun _ => rfl)
  change scaledBeam l r i y = Stroke.gate (birth i) (y 0) • scaledBeam l r i y
  by_cases n : scaledBeam l r i y = 0
  · rw [n, smul_zero]
  · have g : Stroke.gate (birth i) (y 0) = 1 :=
      late i (l.back y) hi (supp i hi hs _ _ _ n) hf
    rw [g, one_smul]

private def voice [Cur] (b : Stroke) (r : ℝ) : Draft :=
  (b.draft.conf, r • msgOn tuned)

private lemma voice_lab [Cur] (b : Stroke) (r : ℝ) (y : Event) :
    (voice b r).trim.lab y =
      b.draft.trim.rem (b.draft.back y) +
      Source.cusp (b.draft.trim.conf.axis (y 0)) (b.reference.slots (y 0)) rates Δ
        (fun _ => r • msgOn tuned) (y 0) (X.tail (b.reference.back y)) := by
  rw [Draft.lab, Draft.back_trim, b.reference_back]
  rfl

namespace Rigged

variable (h : Rigged m pc s)
include h

private lemma axis (x : ℋ Event) :
    Ev (∀ᶠ z in 𝓝 (0, chart x),
      (s.atQ z.1).draft.trim.conf.axis (z.2 0) = (s.atQ z.1).reference.axis (z.2 0)) := by
  let o : ℋ (ℝ → Event) := ocean.axis
  evt [(h.rem (o (x 0))).agrees, m.good.under_axis, (h.healthy.reference (x 0)).inv]
    with eq under inv
  have ht : Tendsto (fun z : Track => (z.1, z.2 0)) (𝓝 (0, chart x)) (𝓝 (0, x 0)) := by
    change ContinuousAt _ _
    fun_prop
  have ot : Tendsto (fun z : Track => (z.1, o (z.2 0))) (𝓝 (0, chart x))
      (𝓝 (0, o (x 0))) := by
    change ContinuousAt _ _
    unfold o Drum.axis
    fun_prop
  filter_upwards [ot.eventually (eq (under _)), ht.eventually inv] with z e a
  have f : (s.atQ z.1).draft.back
      ((s.atQ z.1).reference.chart (o (z.2 0))) = o (z.2 0) := by
    rw [← Stroke.reference_back]
    exact (a (o (z.2 0)) rfl).1
  change s.rem z.1 (o (z.2 0)) = s.part z.1 ((s.atQ z.1).draft.back
    ((s.atQ z.1).reference.chart (o (z.2 0))))
  rw [f]
  exact e (under _)

private lemma voice_eq (hx : Fresh x) :
    Ev (∀ᶠ z in 𝓝 (0, chart x), ∀ r,
      (voice (s.atQ z.1) r).trim.lab z.2 = s.rem z.1 (s.backP z.1 z.2) +
        Stroke.gated (scaledBeam (s.atQ z.1).reference r) z.2) := by
  have l : Ev (pay (-0.50*p) < size x) := by dominance only [hx, size_nonneg x]
  have a := pose_arch (h.healthy.reference (x 0))
  evt [l, size_cont, a.back, a.right, h.axis x, shelf_fresh] with l c t right ax e
  filter_upwards [t.eventually (c.continuousAt.eventually (eventually_gt_nhds l)),
    right, ax] with z roomy right ax
  intro r
  rw [voice_lab, ax, e _ r z.2 rfl right roomy]
  rfl

private lemma draft_voice :
    Ev (∀ q, voice (s.atQ q) 1 = (s.atQ q).draft) := by
  evt [(h 0).msg, (h 1).msg] with h₀ h₁
  intro q
  refine Prod.ext rfl ?_
  change 1 • msgOn tuned =
    msgOn tuned + (q 0 • (s 0).dx.msg + q 1 • (s 1).dx.msg)
  simp only [h₀, h₁, smul_zero, add_zero, one_smul]

private lemma fresh_host (hx : Fresh x) :
    Like s.host (pull (s.rem + s.bump) s.backP + gated s.beam) (chart x) := by
  evt [h.voice_eq hx, h.draft_voice] with e draft
  filter_upwards [e] with z hz
  have v := hz 1
  have one : scaledBeam (s.atQ z.1).reference 1 = (s.atQ z.1).old := by
    funext i
    rw [scaledBeam, one_smul, Stroke.old]
  rw [draft, one] at v
  rw [uncurry, Strokes.host, Stroke.host, v, add_right_comm (s.rem _ _), add_assoc,
    add_sub_cancel]
  rfl

end Rigged

private lemma gate_through (hi : LitHere x i) (hx : Fresh x) (f : ℋ Film) :
    Like (gatePic i • f) f (chart x) := by
  evt [hi.late hx] with l
  filter_upwards [(track_time x).eventually l.2] with z hz
  change Stroke.gate (birth i) (z.2 0) • f z.1 z.2 = _
  rw [hz, one_smul]
  rfl

/-- On fresh shells, all the old cusp cancels; only lit new beams remain.
Eulerian germ. -/
lemma Bond.expand (h : Bond m pc s (x 0)) (hx : Fresh x) (_hw : Wet x) :
    Like s.host (s.regular + s.dust + ∑ i ∈ slowLamps x, s.beam i) (chart x) := by
  refine (h.rig.fresh_host hx).trans (.add ?_ (h.gated_new.trans (.sum ?_)))
  · apply Like.of_eq
    evt []
    funext q y
    change s.rem q (s.backP q y) + s.bump q (s.backP q y) =
      (s.part q (s.backP q y) + s.bump q (s.backP q y)) +
        (s.rem q (s.backP q y) - s.part q (s.backP q y))
    rw [add_right_comm (s.part _ _), add_sub_cancel]
  · intro i hi
    exact gate_through (slow_mem.mp hi).1 hx _

private lemma voice_line [Cur] (s : Strokes) (c t : ℝ)
    (ha : (s 0).bump = 0 ∧ (s 0).M = 0 ∧ (s 0).sent = c • letter) :
    let q := Pi.single 0 t
    let r := 1 + t * c
    voice (s.atQ q) r = uDraftOn tuned + t • (s 0).dx.scaled tuned c ∧
    s.bump q = 0 ∧
    (fun i => s.beam i q) = scaledBeam (s.atQ q).reference r := by
  simp only [Strokes.beam, Strokes.bump, s.at_single]
  have b : (t • s 0).bump = 0 := by
    change t • (s 0).bump = 0
    rw [ha.1, smul_zero]
  have m : (t • s 0).M = 0 := by
    change t • (s 0).M = 0
    rw [ha.2.1, smul_zero]
  have e (i : BID) : (t • s 0).msg i = (1 + t*c) • letter i := by
    change letter i + t • (s 0).sent i = _
    rw [ha.2.2, add_smul, one_smul, mul_smul]
    rfl
  refine ⟨Prod.ext rfl ?_, b, ?_⟩
  · change (1 + t*c) • msgOn tuned = msgOn tuned + t • c • msgOn tuned
    rw [add_smul, one_smul, mul_smul]
  · funext i
    rw [Stroke.beam, (t • s 0).stage_eq b m, e]
    rfl

lemma single_nhds (x : Event) :
    Tendsto (fun z : ℝ × Event => ((Pi.single 0 z.1 : X 2), z.2))
      (𝓝 (0, x)) (𝓝 (0, x)) := by
  have u := continuous_single (A := fun _ : Fin 2 => ℝ) 0
  simpa using ((u.comp continuous_fst).prodMk continuous_snd).tendsto (0, x)

/-- In the common-scale direction the replacement is exactly the
reference slow plot with scaled message. Even at sensors this allows
using the uncut response. -/
lemma Rigged.recall (h : Rigged m pc s) {c : ℋ ℝ}
    (ha : Ev ((s 0).bump = 0 ∧ (s 0).M = 0 ∧ (s 0).sent = c • letter))
    (hx : Fresh x) :
    Ev (uncurry (fun t : ℝ => s.host (Pi.single 0 t)) =ᶠ[𝓝 (0, chart x)]
      uncurry (fun t => (uDraftOn tuned + t • (s 0).dx.scaled tuned c).trim.lab)) := by
  evt [ha, h.fresh_host hx, h.voice_eq hx] with ha host ref
  have t := single_nhds (chart x)
  filter_upwards [t.eventually host, t.eventually ref] with z hz e
  obtain ⟨line, b, beams⟩ := voice_line s c z.1 ha
  refine hz.trans ?_
  simp only [uncurry, pull, Pi.add_apply, comp_apply, gated]
  rw [← line, e _, b, Pi.zero_apply, add_zero, beams]

open Gauge
variable {v : ℋ (X 2)} {M : PM}

/-! ## Matching the stage operator -/

lemma frozen_germ {f g : TenF} {u w : Frozen} {y : Event}
    (e : f =ᶠ[𝓝 y] g)
    (a : u.a =ᶠ[𝓝 y] w.a) (l : u.lam y = w.lam y) (h : u.f y = w.f y) :
    u.input f y = w.input g y :=
  Frozen.input_congr_at e (Frozen.data_congr_at a l h)

/-- Through the stage L, in real fields. -/
@[expose] def lampOp [Cur] (s : Strokes) (i : BID) (f : X 2 → CLight) : Film :=
  fun q => realPair ∘ ((s.coal i).stage q).L (f q)

/-- At a lit birth, even the frozen settings match those of the virtual
stage (deep enough past the turn-on of the adjustments). -/
lemma Rigged.operator (h : Rigged m pc s) (hi : LitHere x i)
    (f : ℋ (X 2 → CLight)) :
    Like (s.lin (fun q => realPair ∘ f q)) (lampOp s i f) (chart x) := by
  have l : K.Lo (-1.15*p) ((birth i).d (x 0)) := by dominance only [hi.lo]
  evt [(h.healthy.virtual _).turn l] with e
  filter_upwards [(track_time x).eventually e.eventually_nhds] with z hz
  let j := (s.coal i).stage z.1
  have b : j.fr.input j.g z.2 = (s.law z.1).base.input (s.regular z.1) z.2 := by
    refine frozen_germ ?_ ?_ rfl rfl
    · exact (((continuous_apply 0).continuousAt (x := z.2)).eventually hz).mono fun y hy =>
        (hy _ y rfl).1
    · exact (((continuous_apply 0).continuousAt (x := z.2)).eventually hz).mono fun y hy =>
        (hy _ y rfl).2
  symm
  refine (j.pair_L _ _).trans ?_
  simp only [uncurry, Strokes.lin, Frozen.linF, Frozen.varF, b]

lemma Joint.pair {f : ℋ (X 2 → CLight)} (h : Joint f x) :
    Joint (fun q => realPair ∘ f q) x :=
  h.clm pairReal

lemma Seen.pair {f : ℋ (X 2 → CLight)} {G : Glass} {w : ℋ ℝ}
    (h : Seen G f w) : Seen G (fun q => realPair ∘ f q) w :=
  h.clm pairReal

/-! ## Slow-lamp windows -/

private lemma gate_seen (m : Mode) (x : ℋ Event) (i : ℋ BID) :
    Seen (flat ⊤ v x m.cap) (gatePic i) 1 := by
  have d : K.g.Drift ⊤ (fun z : Track => z.2 0) (0, x)
      (Sum.elim v (fun _ => m.cap)) 1 :=
    Drift.coord_self (Sum.inr 0) (by simpa using m.cap_big)
  have l := (d.sub (Drift.const (birth i).slot)).smoothTransition
  have u := ((Drift.const ((birth i).atDepth (-0.03))).sub d).smoothTransition
  exact (l.mul u).mono (by dominance only)

/-- Slow-cap window at birth offset. -/
private def post (v : ℋ (X 2)) (x : ℋ Event) (i : ℋ BID) (m : Mode) :=
  deck ⊤ v x (birth i).center (fun _ => m.cap)

lemma LitHere.shift (hi : LitHere x i) (hp : Polar x)
    {C : ℋ Event} :
    Zoom (deck M v x (birth i).center C) (box M v x C) :=
  deck_shift (by
    change K.g.Dom _ ((birth i).d (x 0))
    dominance only [hi.radius, hp.offset])

private lemma LitHere.post_nook (hi : LitHere x i) (hp : Polar x) :
    Zoom ((post (pc (x 0)) x i m).through s.chartP) (nook m s ⊤ pc x) :=
  Zoom.through ((hi.shift hp).trans (Zoom.enlarge (m.good.cap_lo hp))) _

private lemma Rigged.post_bay (h : Rigged m pc s) (hi : LitHere x i) (hx : Bay x) :
    Zoom ((post (pc (x 0)) x i m).through s.chartP) (flat ⊤ (pc (x 0)) (chart x) m.cap) :=
  ((deck_out hx.1.full hi.bd m.cap_big .refl (fun _ => by
    change K.g.Dom m.cap (m.cap * (birth i).d (x 0))
    dominance only [hx.2, hi.size])).through _).trans (h.zoom_lab hx.1.full)

/-- Slow beam in its stage deck. -/
private lemma slow_blaze (hi : LitHere x i) (hs : Ev (slowID i = true))
    {l : ℋ StagePlot} (hl : Lit l 0 (x 0) m.cap v)
    {N : ℋ (X 2 → CMsg)} (aff : Affixed (birth i).parcel N 0 v 1) :
    let f : ℋ (X 2 → CLight) := fun q => (l q).beam (birth i).center (N q)
    Joint f (chart x) ∧
    Seen ((post v x i m).through (pose l)) (fun q => realPair ∘ f q)
      ((birth i).d (x 0) ^ density) ∧
    (Mid x → Seen ((post v x i m).through (pose l))
      (fun q => realPair ∘ (l q).L (f q)) (wool * ocean.ρ x ^ (nTail-1))) := by
  intro f
  have hp := (Basis.roster_.proper hi.born).shape
  have b := Basis.blaze_.blazing (x := (birth i).uncom x) (c := (birth i).center)
    hp aff hl hi.bd hi.lane.space
  have tax : Ev ((birth i).parcel.tax = 1) := by
    evt [hs]
    simp only [slowID, Bool.not_eq_true'] at hs
    simp [Parcel.tax, hs]
  have cost : K.g.Dom ((birth i).parcel.cost m.cap) m.cap := by
    have e : Ev ((birth i).parcel.speed = 1) := by
      evt [hs]
      simp only [slowID, Bool.not_eq_true'] at hs
      simp [Parcel.speed, hs]
    unfold Parcel.cost
    dominance only [m.cap_big, e]
  refine ⟨Basis.blaze_.uc (y := chart x) hp aff hl _, ?_, ?_⟩
  · apply Seen.pair
    refine (b.size.cost ?_).mono ?_
    · rintro (_|j)
      · exact .refl
      cases j using Fin.cases with
      | zero => exact .refl
      | succ j => exact cost
    · change K.g.Dom ((birth i).d (x 0) ^ density * _ * _) _
      dominance only [tax]
  · intro hx
    apply Seen.pair
    refine ((b.quiet (hi.small hx.2)).cost ?_).mono ?_
    · rintro (_|_)
      · exact .refl
      · exact cost
    · change K.g.Dom ((birth i).d (x 0) ^ (density + α * cfg.D / 20) * _ * _ * _) _
      have e : nTail - 1 ≤ density + α * cfg.D / 20 := by
        change _ ≤ density + α * srcDepth / 20
        price only [density_lo, nTail_eq]
      dominance -lex only [e, hi.bd, hi.pos, hi.radial, hx.1.pos, nTail_gt, tax]

namespace Bond

variable (h : Bond m pc s (x 0))
include h

private lemma virtual_post (hi : LitHere x i) (hx : Full x) :
    Zoom ((post (pc (x 0)) x i m).through (pose (s.coal i).stage))
      ((post (pc (x 0)) x i m).through s.chartP) :=
  h.rig.virtual_deck hi hx (fun _ => .refl) fun _ => fare_cap m

private lemma new (hx : Full x) (hi : LitHere x i) (hs : Ev (slowID i = true)) :
    Seen ((post (pc (x 0)) x i m).through s.chartP)
      (s.beam i) ((birth i).d (x 0) ^ density) :=
  (slow_blaze hi hs (h.rig.virtual hi.born hi.season).present.lit
    (h.new_affix hi.born hs hi.season)).2.1.zoom (h.virtual_post hi hx)

private lemma old (hi : LitHere x i) (hs : Ev (slowID i = true)) :
    Seen ((post (pc (x 0)) x i m).through s.chartP)
      (s.old i) ((birth i).d (x 0) ^ density) := by
  simpa only [pose_ref] using!
    (slow_blaze hi hs (h.rig.healthy.reference (x 0)).lit (old_affix hi.born hs _)).2.1

/-- The linearized residual on the new beam fits the *acceleration*
tail: this is the indicial cancellation, applied at the virtual stage. -/
lemma quiet (hx : Mid x) {i : ℋ BID}
    (hi : Ev (i ∈ slowLamps x)) :
    Joint (s.beam i) (chart x) ∧
    Seen ((box ⊤ (pc (x 0)) x (m.slow.cap x)).through s.chartP)
      (s.lin (s.beam i)) (wool * ocean.ρ x ^ (nTail-1)) := by
  obtain ⟨hi, hs⟩ := slow_mem.mp hi
  let f : ℋ (X 2 → CLight) :=
    fun q => ((s.coal i).stage q).beam (birth i).center ((s.coal i).msg q)
  have b := slow_blaze hi hs (h.rig.virtual hi.born hi.season).present.lit
    (h.new_affix hi.born hs hi.season)
  have hf : Joint f (chart x) := b.1
  refine ⟨Joint.pair hf, Seen.congr ?_ h.rig.nook_target (h.rig.operator hi f)⟩
  exact ((b.2.2 hx).zoom (h.virtual_post hi hx.1.wet.full)).zoom (hi.post_nook hx.1)

private lemma change_sum (hx : Full x) {g : Glass} {w : ℋ ℝ}
    (t : g.Targets (chart x))
    (z : Zoom (flat ⊤ (pc (x 0)) (chart x) m.cap) g)
    (zp : ∀ i : ℋ BID, LitHere x i →
      Zoom ((post (pc (x 0)) x i m).through s.chartP) g)
    (d : ∀ i : ℋ BID, LitHere x i → K.g.Dom ((birth i).d (x 0) ^ density) w) :
    Seen g (s.host - s.before) w := by
  have aux (f : ℋ (BID → Film))
      (e : Like (gated f) (∑ i ∈ slowLamps x, gatePic i • f i) (chart x))
      (b : ∀ i : ℋ BID, LitHere x i → Ev (slowID i = true) →
        Seen ((post (pc (x 0)) x i m).through s.chartP) (f i) ((birth i).d (x 0) ^ density)) :
      Seen g (gated f) w := by
    refine Seen.congr (Seen.sum (slow_card x) ?_) t e
    intro i hi
    obtain ⟨hi, hs⟩ := slow_mem.mp hi
    refine (((gate_seen m (chart x) i).zoom z).smul ((b i hi hs).zoom (zp i hi))).mono ?_
    simpa using d i hi
  simp only [Strokes.host_eq, add_sub_cancel_left]
  exact (aux _ h.gated_new fun _ => h.new hx).sub (aux _ h.gated_old fun _ => h.old)

lemma warm (hx : Bay x) :
    Seen (flat ⊤ (pc (x 0)) (chart x) m.cap) s.host 1 := by
  have d := h.change_sum hx.1.full target_flat (by intro _ _ _ _ _ h; exact h)
    (fun _ hi => h.rig.post_bay hi hx)
    (w := 1) (fun _ hi => by dominance only [hi.bd, hi.pos, density_lo])
  simpa only [sub_add_cancel] using d.add (h.rig.before_warm hx)

lemma lower (hx : Below x) :
    Like s.host s.regular (chart x) := by
  simp only [Strokes.host_eq]
  refine ((h.rig.before_lower hx).add (h.gated_new.sub h.gated_old)).trans (.of_eq ?_)
  evt [slow_empty (.inl hx)] with e
  simp [e]

lemma polar (hp : Polar x) :
    Seen (nook m s ⊤ pc x) (s.host - s.regular) (ocean.ρ x ^ density) := by
  have d := h.change_sum hp.wet.full h.rig.nook_target (h.rig.nook_in hp)
    (fun _ hi => hi.post_nook hp) (w := ocean.ρ x ^ density)
    (fun _ hi => by dominance only [hi.radial, hi.pos, hp.pos, density_lo])
  simpa only [sub_add_sub_cancel] using d.add (h.rig.before_cold hp)

lemma cold (hx : Mid x) :
    Seen ((box ⊤ (pc (x 0)) x (m.slow.cap x)).through s.chartP)
      (s.host - s.regular) (ocean.ρ x ^ density) :=
  h.polar hx.1

end Bond

/-! ## Germ linearity -/

variable {f g : ℋ Film}

lemma Like.lin (e : Like f g x) (s : ℋ Strokes) :
    Like (s.lin f) (s.lin g) x := by
  evt [e.thick] with t
  filter_upwards [t] with z hz
  exact Frozen.linF_congr_at .rfl rfl hz

lemma lin_add (hf : Joint f x) (hg : Joint g x) (s : ℋ Strokes) :
    Like (s.lin (f + g)) (s.lin f + s.lin g) x := by
  evt [slice_smooth hf 2, slice_smooth hg 2] with a b
  filter_upwards [a, b] with z a b using Frozen.linF_apply_add _ _ a b

variable {S : ℋ (Finset BID)} {a : ℋ (BID → Film)}

private lemma joint_sum (h : ∀ i : ℋ BID, Ev (i ∈ S) → Joint (a i) x) :
    Joint (∑ i ∈ S, a i) x := by
  intro n hn
  have k : Ev (∀ i ∈ S, CAt n (uncurry (a i)) (0, x)) :=
    Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => h i hi n hn
  evt [k]
  have e : uncurry (∑ i ∈ S, a i) = fun z => ∑ i ∈ S, uncurry (a i) z := by
    ext1
    simp [uncurry, Finset.sum_apply]
  rw [e]
  exact ContDiffAt.sum k

lemma lin_sum (hc : ∀ i : ℋ BID, Ev (i ∈ S) → Joint (a i) x) (s : ℋ Strokes) :
    Like (s.lin (∑ i ∈ S, a i)) (∑ i ∈ S, s.lin (a i)) x := by
  have k : Ev (∀ i ∈ S, ∀ᶠ z in 𝓝 (0, x), CAt 2 (a i z.1) z.2) :=
    Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => slice_smooth (hc i hi) 2
  evt [k]
  filter_upwards [(eventually_all_finset S).mpr k] with z h
  simp only [uncurry, Finset.sum_apply, Strokes.lin]
  exact map_sum_on (fun f => CAt 2 f z.2)
    (fun f => (s.law z.1).base.linF (s.regular z.1) f z.2)
    (fun ha hb => ha.add hb) contDiffAt_const (Frozen.linF_apply_add _ _) h

lemma Like.lin_add_sum (e : Like f (g + ∑ i ∈ S, a i) x) (hg : Joint g x)
    (hc : ∀ i : ℋ BID, Ev (i ∈ S) → Joint (a i) x) (s : ℋ Strokes) :
    Like (s.lin f) (s.lin g + ∑ i ∈ S, s.lin (a i)) x :=
  ((e.lin s).trans (lin_add hg (joint_sum hc) s)).trans (.add .refl (lin_sum hc s))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
