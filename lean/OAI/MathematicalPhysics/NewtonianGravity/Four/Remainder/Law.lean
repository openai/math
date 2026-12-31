module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Remainder.Match
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Threshold
import OAI.MathematicalPhysics.NewtonianGravity.Four.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Four.Hierarchy
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.MainBasic

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Remainder
noncomputable section

open Set Filter MeasureTheory Probabilities
open scoped ENNReal

/-! ### Helpers: effective Σ and Π -/

section

variable {α : Type} [Rep α]

/-- Effective Σ and Π at the *next* index (level `n+2`). -/
structure Both (o : Oracle) (n : ℕ) (p : α → Prop) : Prop where
  s : EffS o (n + 1) p
  p' : EffP o (n + 1) p

namespace Both

variable {o : Oracle} {n : ℕ} {p q : α → Prop}

lemma not (hp : Both o n p) : Both o n (fun x => ¬p x) :=
  ⟨hp.p'.not, hp.s.not⟩

lemma and (hp : Both o n p) (hq : Both o n q) :
    Both o n (fun x => p x ∧ q x) :=
  ⟨hp.s.and hq.s, hp.p'.and hq.p'⟩

lemma comp {β : Type} [Rep β] {f : β → α} (hp : Both o n p) (hf : Comp o f) :
    Both o n (fun x => p (f x)) :=
  ⟨hp.s.comp hf, hp.p'.comp hf⟩

lemma congr (hp : Both o n p) (h : ∀ x, p x ↔ q x) : Both o n q :=
  ⟨hp.s.congr h, hp.p'.congr h⟩

variable [Based α] [EffReg α]

lemma ofS (hp : EffS o n p) : Both o n p := ⟨hp.step, hp.toP⟩

lemma ofP (hp : EffP o n p) : Both o n p := ⟨hp.toS, hp.step⟩

end Both

end


/-! ## Basic events -/

variable {N d : ℕ}
local notation "Z" => Phase (Fin N) d
variable {m : Mass (Fin N)} {μ : Measure (Phase (Fin N) d)} {A S : Set (Phase (Fin N) d)}
  {k : Kind} {z : Phase (Fin N) d}

local notation "lo" => Mass.lowerPower (d := d) m Side.future
local notation "hi" => Mass.upperPower (d := d) m Side.future
local notation "R" => massOracle m

public lemma lifetime_mem (he : k.Has m .future z) : z ∈ lifetime m k := by
  cases k with
  | expl => exact lt_top_iff_ne_top.mpr he.2.1
  | super => exact he.2.1

lemma meas_pair : Measurable (fun z => (lo z, hi z)) :=
  (m.measurable_lowerPower _).prodMk (m.measurable_upperPower _)

public lemma meas_powerEvent {p : EReal → EReal → Prop}
    (hp : MeasurableSet {y : EReal × EReal | p y.1 y.2}) :
    MeasurableSet (powerEvent (d := d) k m p) :=
  k.measurableSet_has.inter (hp.preimage meas_pair)

public lemma meas_lifetime : MeasurableSet (lifetime (d := d) m k) := by
  have h := (m.vf d).measurable_life .future
  cases k
  · exact measurableSet_lt h measurable_const
  · exact measurableSet_eq_fun h measurable_const

private lemma meas_imp {p : Z → Prop} (q : Prop) (hp : MeasurableSet {z | p z}) :
    MeasurableSet {z | q → p z} := by
  by_cases h : q
  · simpa only [h, true_implies] using hp
  · simp [h]

public lemma testable (m : Mass (Fin N)) (hA : MeasurableSet A) (k : Kind) (past pin : Bool) :
    Testable m A (domain m k A past pin) := by
  have hd := (m.vf d).measurable_life .past
  have h : MeasurableSet (domain m k A past pin) :=
    ((hA.inter meas_lifetime).inter (meas_imp _ (measurableSet_eq_fun hd measurable_const))).inter
      (meas_imp _ (measurableSet_eq_fun (m.measurable_upperPower _) measurable_const))
  exact ⟨hA, h, fun _ he => h.inter (he.preimage (m.measurable_lowerPower _))⟩

/-! ## Venue

Interface to other arguments:

* a controlled conull set X (on which the region is effective,
  and lifetime classes only have the endpoints we expect),
* and a realization guarantee in the region with complete past.

These can be used independently; we needn't know if realized orbits are
in the conull set.
-/

public structure Venue (m : Mass (Fin N)) (μ : Measure Z) (A : Set Z) where
  prob : IsProbabilityMeasure μ
  comp : Comp (massOracle m) μ
  meas : MeasurableSet A
  X : Set Z
  ae : ∀ᵐ z ∂μ, z ∈ X
  accept : Comp (massOracle m) (fun x : X => (x : Z) ∈ A)
  proper {z : Z} {k : Kind} : z ∈ X → z ∈ lifetime m k → Proper m .future k z
  B : Set Z
  sub : B ⊆ A ∩ {z | (m.vf d).life .past z = ⊤}
  realize : Streams.RealizeAt m μ B

namespace Venue

variable (v : Venue m μ A)
include v

public lemma end_of (hx : z ∈ v.X) (hz : z ∈ lifetime m k)
    (hl : (k.floor : EReal) < lo z) : k.Has m .future z := by
  cases k with
  | expl => exact v.proper hx hz
  | super =>
    change (m.vf d).life .future z = ⊤ at hz
    exact Mass.super_of_one_lt_lowerPower
      ((m.vf d).life_pos_iff.mp (hz.symm ▸ ENNReal.zero_lt_top)) hz hl

/-- Pass to X for effectiveness. -/
lemma conull :
    ∃ ν : Measure v.X, IsProbabilityMeasure ν ∧ Comp R ν ∧ ν.map Subtype.val = μ := by
  classical
  have := v.prob
  obtain ⟨z, hz⟩ := v.ae.exists
  let f (x : Z) : v.X := if h : x ∈ v.X then ⟨x, h⟩ else ⟨z, hz⟩
  have cf : CompOn R f v.X :=
    Comp.id.congr fun x => by simp [f, x.property]
  have af := Comp.aemeasurable_of_compOn cf v.ae
  refine ⟨_, inferInstance, v.comp.measure_map_of_ae cf v.ae, ?_⟩
  rw [measurable_subtype_coe.aemeasurable.map_map_of_aemeasurable af]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [v.ae] with x hx
  exact congrArg Subtype.val (dite_eq_left hx)

lemma measure_eq {ν : Measure v.X} (eq : ν.map Subtype.val = μ) (hS : MeasurableSet S) :
    μ.real S = ν.real {x : v.X | (x : Z) ∈ S} :=
  congrArg ENNReal.toReal ((congrArg (fun ρ : Measure Z => ρ S) eq.symm).trans
    (Measure.map_apply measurable_subtype_coe hS))

lemma comp_measure {j : ℕ} (hS : MeasurableSet S)
    (hs : Both R j (fun x : v.X => (x : Z) ∈ S)) :
    Comp (iterJump R (j+1)) (μ.real S) := by
  obtain ⟨ν, _, c, eq⟩ := v.conull
  rw [v.measure_eq eq hS]
  exact Comp.of_cuts' (hs.s.lower_prob' c) (hs.p'.upper_prob' c)

/-! ## Lifetime -/

lemma both_A (j : ℕ) : Both R j (fun x : v.X => (x : Z) ∈ A) :=
  .ofS (.of_comp v.accept)

public lemma comp_A : Comp (jump R) (μ.real A) :=
  v.comp_measure (j := 0) v.meas (v.both_A 0)

variable {j : ℕ}

lemma both_top (hj : 1 ≤ j) (s : Side) :
    Both R j (fun x : v.X => (m.vf d).life s x = ⊤) := by
  have iff (t : ℝ≥0∞) : t = ⊤ ↔ ∀ n : ℕ, ↑n < t :=
    ⟨fun h n => h.symm ▸ ENNReal.natCast_lt_top _,
      fun h => by_contra fun ne => (ENNReal.exists_nat_gt ne).elim fun n hn => hn.asymm (h n)⟩
  simp only [iff]
  have := Comp.masses m
  exact .ofP (EffP.mono (EffS.forall (.of_comp (by effective))) hj)

lemma both_lifetime (hj : 1 ≤ j) (k : Kind) :
    Both R j (fun x : v.X => (x : Z) ∈ lifetime m k) := by
  cases k with
  | super => exact v.both_top hj _
  | expl => exact (v.both_top hj .future).not.congr fun _ => lt_top_iff_ne_top.symm

public lemma comp_lifetime (k : Kind) :
    Comp (iterJump R 2) (μ.real (A ∩ lifetime m k)) :=
  v.comp_measure (v.meas.inter meas_lifetime) ((v.both_A _).and (v.both_lifetime le_rfl k))

/-- Use late matches to realize long finite lifetimes, escaping
the stage tests "lifetime at most q*s". -/
public lemma finite_life (hN : 6 ≤ N) :
    IsOmega (jump R) (μ.real (A ∩ lifetime m .expl)) := by
  have := v.prob
  obtain ⟨w, cw⟩ := Match.exists_jump (massOracle m)
  obtain ⟨c, hc, delay⟩ := v.realize.delay hN cw
  obtain ⟨q, hq, hqc⟩ := exists_rat_btwn hc
  have qp (s : ℕ) := mul_nonneg hq.le (Nat.cast_nonneg (α := ℝ) s)
  let E (s : ℕ) := {z | (m.vf d).life .future z ≤ ENNReal.ofReal ((q : ℝ) * s)}
  have me : Monotone E := by
    intro s t hst z hz
    exact le_trans hz (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hst) hq.le))
  have ue : (⋃ s, E s) = lifetime m .expl := by
    ext z
    rw [mem_iUnion]
    change _ ↔ (m.vf d).life .future z < ⊤
    constructor
    · rintro ⟨s, hz⟩
      exact lt_of_le_of_lt hz ENNReal.ofReal_lt_top
    · intro hz
      obtain ⟨s, hs⟩ := exists_nat_gt (((m.vf d).life .future z).toReal / q)
      exact ⟨s, (ENNReal.le_ofReal_iff_toReal_le hz.ne (qp s)).mpr ((div_lt_iff₀' hq).mp hs).le⟩
  have ms (s) : MeasurableSet (A ∩ E s) := v.meas.inter
    (measurableSet_le ((m.vf d).measurable_life _) measurable_const)
  refine (w.remainder (fun s => A ∩ E s) (monotone_const.inter me)
    (by rw [← inter_iUnion, ue]) ms ?_ ?_).2
  · have eff : EffS R 1 (fun z : v.X × ℕ => (z.1 : Z) ∈ A ∩ E z.2) := by
      refine ((v.both_A 0).s.comp Comp.prod_fst).and (EffP.of_comp ?_).toS
      simp only [E, mem_ofPred, not_le]
      have := Comp.masses m
      effective
    obtain ⟨ν, _, cν, eq⟩ := v.conull
    simp only [v.measure_eq eq (ms _)]
    exact eff.lower_prob cν
  · refine ⟨c, hc, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with s hs
    intro a b hab hx
    have hl := delay s a b hab (fun x h => by
      obtain ⟨⟨e, he⟩, he'⟩ := hx x h
      exact ⟨⟨e, not_not.mpr he⟩, he'⟩)
    refine hl.trans (measureReal_mono ?_)
    rintro z ⟨hz, he, ht⟩
    refine ⟨⟨(v.sub hz).1, lifetime_mem (k := .expl) he⟩, fun hs' => ?_⟩
    have hle := (ENNReal.le_ofReal_iff_toReal_le he.2.1 (qp s)).mp hs'.2
    exact (mul_lt_mul_of_pos_right hqc (Nat.cast_pos.mpr hs)).not_ge (ht.trans hle)

/-! ## Atoms: necessity by majority

If a cut test has a particular answer pattern on an event of positive
probability, the pattern is computable (as a semidecision) at the jump
for one-sided probabilities. This is `EffS.majority`, a variant of the
launch-removal argument. We apply it to negated high and low tests.
-/

public lemma necessity_lower (f : Bool) (hs : S ⊆ lifetime m k) {b : ℝ}
    (hp : 0 < μ.real S) (hl : ∀ z ∈ S, lo z = b)
    (hf : f = true → ∀ z ∈ S, hi z < ⊤) :
    Comp (iterJump R (cost k f)) (lower b) := by
  have := v.prob
  apply (low .future k f (Comp.masses m) Comp.prod_fst Comp.prod_snd).not.majority v.comp
  refine (ENNReal.toReal_pos_iff.mp hp).1.trans_le (measure_mono_ae ?_)
  filter_upwards [v.ae] with z hx
  intro hz q
  simp only [(v.proper hx (hs hz)).low_iff (fun h => hf h z hz), hl z hz, not_le]
  rfl

public lemma necessity_upper (hs : S ⊆ lifetime m k) {b : ℝ}
    (hp : 0 < μ.real S) (hu : ∀ z ∈ S, hi z = b) :
    Comp (iterJump R 1) (upper b) := by
  have := v.prob
  apply (high .future k (Comp.masses m) Comp.prod_fst Comp.prod_snd).not.majority v.comp
  refine (ENNReal.toReal_pos_iff.mp hp).1.trans_le (measure_mono_ae ?_)
  filter_upwards [v.ae] with z hx
  intro hz q
  simp only [(v.proper hx (hs hz)).high_iff, hu z hz, not_le]
  rfl

end Venue

/-! ## The law and its cost -/

open scoped Classical in
def stat (m : Mass (Fin N)) (S : Set Z) (z : Z) : EReal × EReal :=
  if z ∈ S then (m.lowerPower .future z, m.upperPower .future z) else (⊤, ⊥)

/-- Pair law on S; outside S, dummy pair (⊤,⊥). -/
public def law (m : Mass (Fin N)) (μ : Measure Z) (S : Set Z) :=
  μ.map (stat m S)

lemma measurable_stat (hS : MeasurableSet S) : Measurable (stat m S) :=
  Measurable.ite hS meas_pair measurable_const

lemma map_eq (hS : MeasurableSet S) {D : Set (EReal × EReal)} (hD : MeasurableSet D) :
    (law m μ S).real D = μ.real (stat m S ⁻¹' D) :=
  congrArg ENNReal.toReal (Measure.map_apply (measurable_stat hS) hD)

public lemma transfer (hS : MeasurableSet S) {D : Set (EReal × EReal)} (hD : MeasurableSet D)
    (h0 : (⊤, ⊥) ∉ D) {E : Set Z}
    (h : ∀ z, z ∈ E ↔ z ∈ S ∧ (lo z, hi z) ∈ D) :
    μ.real E = (law m μ S).real D := by
  rw [map_eq hS hD]
  congr 1
  ext z
  rw [h, mem_preimage, stat]
  split
  · exact and_iff_right ‹_›
  · next hz => exact iff_of_false (fun g => hz g.1) h0

namespace Venue

variable (v : Venue m μ A)

lemma prob_law (_hS : MeasurableSet S) (hp : IsProbabilityMeasure μ) :
    IsProbabilityMeasure (law m μ S) := by
  unfold law
  infer_instance

lemma one_le_cost (k : Kind) (f : Bool) : 1 ≤ cost k f := by
  cases k <;> cases f <;> decide

/-- An affordable sector for focused (`f = true`) or general power questions. -/
structure Affordable (k : Kind) (f : Bool) (S : Set Z) : Prop where
  meas : MeasurableSet S
  both : Both R (cost k f) (fun x : v.X => (x : Z) ∈ S)
  life : S ⊆ lifetime m k
  finite : f = true → ∀ z ∈ S, hi z < ⊤

namespace Affordable

variable {v} {f : Bool} (h : v.Affordable k f S)
include h

lemma rays (x : v.X) (q : ℚ) :
    (¬lower (stat m S x).1 q ↔
      (x : Z) ∈ S ∧ Low m .future k f (x : Z) q) ∧
    (¬upper (stat m S x).2 q ↔
      (x : Z) ∈ S ∧ High m .future k (x : Z) q) := by
  rw [stat]
  split
  · next hx =>
      have hp := v.proper x.property (h.life hx)
      rw [and_iff_right hx, and_iff_right hx, hp.low_iff (fun hf => h.finite hf _ hx),
        hp.high_iff]
      exact ⟨not_lt, not_lt⟩
  · next hx =>
      rw [iff_false_intro hx, false_and, false_and, iff_false, iff_false, not_not, not_not]
      exact ⟨EReal.coe_lt_top _, EReal.bot_lt_coe _⟩

lemma comp : Comp (iterJump R (cost k f + 1)) (law m μ S) := by
  let y (x : v.X) := stat m S x
  obtain ⟨ν, _, c, eq⟩ := v.conull
  have e : ν.map y = law m μ S :=
    (Measure.map_map (measurable_stat h.meas) measurable_subtype_coe).symm.trans
      (congrArg (Measure.map (stat m S)) eq)
  have cx : Comp R (fun z : v.X × ℚ => (z.1 : Z)) := by effective
  have ha := h.both.comp (Comp.prod_fst (β := ℚ))
  have hl : Both R (cost k f) (fun z : v.X × ℚ => lower (y z.1).1 z.2) :=
    (ha.and (.ofP (low .future k f (Comp.masses m) cx Comp.prod_snd))).not.congr
      fun _ => (not_congr (h.rays ..).1.symm).trans not_not
  have hu : Both R (cost k f) (fun z : v.X × ℚ => upper (y z.1).2 z.2) :=
    (ha.and (.ofP ((high .future k (Comp.masses m) cx Comp.prod_snd).mono
      (one_le_cost k f)))).not.congr fun _ => (not_congr (h.rays ..).2.symm).trans not_not
  rw [← e]
  have cp : Comp R (fun z : (v.X × ℚ) × ℚ => (z.1.1, z.2)) := by effective
  refine EffS.map_measure_ereal_prod hl.s ?_ ?_ hu.s c
  · simp only [upper_iff_exists_not_lower]
    exact EffS.exists (.and (.of_ans (by effective)) (hl.not.s.comp cp))
  · simp only [lower_iff_exists_not_upper]
    exact EffS.exists (.and (.of_ans (by effective)) (hu.not.s.comp cp))

/-- Richness criterion: realizations in B along the segment satisfy the sector. -/
lemma rich {a b : ℝ} (hI : Icc a b ⊆ k.interior N d)
    (cb : Comp (jump R) b) {w : EReal}
    (hw : w = if k = .expl ∧ f = false then ⊤ else (b : EReal))
    (hs : ∀ t ∈ Icc a b, ∀ z ∈ v.B, k.Has m .future z → lo z = t → hi z = w → z ∈ S) :
    Rich (iterJump R (cost k f)) (law m μ S) (Icc a b) w := by
  have := v.prob
  refine ⟨prob_law h.meas v.prob, h.comp, ?_⟩
  intro g cg hg
  obtain ⟨c, hc, hr⟩ : ∃ c : ℝ, 0 < c ∧ ∀ r s, Ioo r s ⊆ Ioo 0 1 →
      c * (s-r) ≤ μ.real {z | z ∈ v.B ∧ ∃ x ∈ Ioo r s, k.Has m .future z ∧
        lo z = g x ∧ hi z = w} := by
    rw [hw]
    split
    · next e =>
        obtain ⟨rfl, rfl⟩ := e
        exact v.realize.withdraw hI hg cg
    · next e =>
        have : cost k f = 1 := by
          cases k <;> cases f
          · exact (e ⟨rfl, rfl⟩).elim
          all_goals rfl
        rw [this] at cg
        exact v.realize.streams hI (fun x => ⟨(hg x).1, (hg x).2, le_rfl⟩) cg (by effective)
  refine ⟨c, hc, fun r s hrs D hD hin => ?_⟩
  rw [map_eq h.meas hD]
  refine (hr r s hrs).trans (measureReal_mono ?_)
  rintro z ⟨hz, x, hx, he, hl, hu⟩
  rw [mem_preimage, stat, ite_eq_left (hs _ (hg x) z hz he hl hu), hl, hu]
  exact hin x hx

end Affordable

/-! ## Full sector

Use the domain itself as sector, provided pinning is only used at explosions.
Then the pinning question is just whether all high cuts pass.

Only richness will be needed downstream: it will of course include law
computability and probability normalization.
-/

lemma upper_top_iff (hz : Proper m .future k z) :
    hi z = ⊤ ↔ ∀ q, High m .future k z q := by
  simp only [hz.high_iff]
  refine ⟨fun e q => e.symm ▸ le_top, fun h => ?_⟩
  by_contra ne
  obtain ⟨q, hq, -⟩ := EReal.exists_rat_btwn_of_lt (lt_top_iff_ne_top.mpr ne)
  exact hq.not_ge (h q)

lemma affordable_domain (past pin : Bool) (hp : pin = true → k = .expl) :
    v.Affordable k false (domain m k A past pin) where
  meas := (testable m v.meas k past pin).2.1
  life := fun _ h => h.1.1.2
  finite := fun e => nomatch e
  both := by
    have hj := one_le_cost k false
    have hbase := (v.both_A _).and (v.both_lifetime hj k)
    have hpast : Both R (cost k false)
        (fun x : v.X => past = true → (m.vf d).life .past x = ⊤) := by
      cases past
      · exact .ofS (.of_comp (by simp; effective))
      · simpa only [true_implies] using v.both_top hj .past
    cases pin
    · exact (hbase.and hpast).congr fun _ =>
        (and_iff_left (fun e => nomatch e)).symm
    · obtain rfl := hp rfl
      have hh : EffP R 1 (fun x : v.X => ∀ q, High m .future .expl (x : Z) q) :=
        EffP.forall (high .future .expl (Comp.masses m) (by effective) Comp.prod_snd)
      refine ((hbase.and hpast).and (.ofP (hh.mono hj))).congr fun x => ?_
      simp only [domain, mem_inter_iff, mem_ofPred, true_implies]
      exact and_congr_right fun g => (upper_top_iff (v.proper x.property g.1.2)).symm

/-- Height of a horizontal slice ending at b. For the full exploding
sector we withdraw to infinite upper power. -/
@[expose] public def height (k : Kind) (b : ℝ) : EReal :=
  if k = .expl then ⊤ else b

include v in
public lemma rich_domain (past pin : Bool) (hp : pin = true → k = .expl)
    {a b : ℝ} (hI : Icc a b ⊆ k.interior N d) (cb : Comp (jump R) b) :
    Rich (iterJump R k.kappa) (law m μ (domain m k A past pin)) (Icc a b) (height k b) := by
  refine (v.affordable_domain past pin hp).rich hI cb (by simp [height]) ?_
  intro t _ z hz he _ hu
  refine ⟨⟨⟨(v.sub hz).1, lifetime_mem he⟩, fun _ => (v.sub hz).2⟩, fun e => ?_⟩
  obtain rfl := hp e
  exact hu

end Venue

/-! ## Focused sector and common-power targets

To test convergence into an open range, focus on powers that can
be bracketed inside that range. This lets us incorporate the range
without an extra jump. To intersect additionally with a closed target,
we can test it directly in that focused law.
-/

public lemma around {U : Set ℝ} (ho : IsOpen U) {b : ℝ} (hb : b ∈ U) :
    ∃ q r : ℚ, (q : ℝ) < b ∧ b < r ∧ Icc (q : ℝ) (r : ℝ) ⊆ U := by
  obtain ⟨x, y, ⟨hx, hy⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hb)
  obtain ⟨q, hq, hqb⟩ := exists_rat_btwn hx
  obtain ⟨r, hbr, hr⟩ := exists_rat_btwn hy
  exact ⟨q, r, hqb, hbr, (Icc_subset_Ioo hq hr).trans h⟩

def bracket (k : Kind) (U : Set ℝ) (q r : ℚ) :=
  k.floor < q ∧ ∀ x ∈ Icc (q : ℝ) (r : ℝ), x ∈ U

def band (k : Kind) (U : Set ℝ) (x y : EReal) :=
  ∃ q r, bracket k U q r ∧ ((q : ℝ) : EReal) < x ∧ y < ((r : ℝ) : EReal)

/-- Focused sector for an open target U. -/
def focus (m : Mass (Fin N)) (A : Set Z) (k : Kind) (U : Set ℝ) :=
  A ∩ powerEvent k m (band k U)

variable {U : Set ℝ} {o : Oracle}

lemma diagonal (ho : IsOpen U) (x : EReal) :
    band k U x x ↔ ∃ b ∈ U, k.floor < b ∧ x = b := by
  constructor
  · rintro ⟨q, r, ⟨h, hu⟩, hq, hr⟩
    obtain ⟨b, rfl⟩ : ∃ b : ℝ, x = b :=
      ⟨_, (EReal.coe_toReal (hr.trans (EReal.coe_lt_top _)).ne
        ((EReal.bot_lt_coe _).trans hq).ne').symm⟩
    rw [EReal.coe_lt_coe_iff] at hq hr
    exact ⟨_, hu _ ⟨hq.le, hr.le⟩, h.trans hq, rfl⟩
  · rintro ⟨b, hb, hfb, rfl⟩
    obtain ⟨q, r, hq, hr, h⟩ := around (ho.inter isOpen_Ioi) ⟨hb, hfb⟩
    exact ⟨q, r, ⟨(h (left_mem_Icc.mpr (hq.trans hr).le)).2, fun _ hz => (h hz).1⟩,
      EReal.coe_lt_coe_iff.mpr hq, EReal.coe_lt_coe_iff.mpr hr⟩

@[local effective] lemma comp_bracket (k : Kind) (cu : Comp o U) : Comp o (bracket k U) := by
  have : Comp o k.floor := by cases k <;> dsimp [Kind.floor] <;> effective
  unfold bracket
  effective

lemma meas_focus (cu : Comp o U) (hA : MeasurableSet A) : MeasurableSet (focus m A k U) := by
  have c : Comp o {z : EReal × EReal | band k U z.1 z.2} := by unfold band; effective
  exact hA.inter (meas_powerEvent c.isOpen.measurableSet)

namespace Venue

variable (v : Venue m μ A)

lemma affordable_focus (cu : Comp R U) : v.Affordable k true (focus m A k U) where
  meas := meas_focus cu v.meas
  life := fun _ h => lifetime_mem h.2.1
  finite _ := by
    rintro z ⟨-, -, q, r, -, -, hr⟩
    exact hr.trans (EReal.coe_lt_top _)
  both := by
    have test : EffS R 1 (fun x : v.X => ∃ q r, bracket k U q r ∧
        ¬Low m .future k true (x : Z) q ∧ ¬High m .future k (x : Z) r) :=
      EffS.exists (EffS.exists (.and (.of_comp (by effective)) (.and
        (low .future k true (Comp.masses m) (by effective) (by effective)).not
        (high .future k (Comp.masses m) (by effective) (by effective)).not)))
    refine ((v.both_A _).and ((v.both_lifetime le_rfl k).and (.ofS test))).congr fun x => ?_
    constructor
    · rintro ⟨ha, ht, q, r, h, hq, hr⟩
      have hp := v.proper x.property ht
      -- Upper cut already tells us we're in the finite sector.
      rw [hp.high_iff, not_le] at hr
      rw [hp.low_iff (fun _ => hr.trans (EReal.coe_lt_top _)), not_le] at hq
      exact ⟨ha, v.end_of x.property ht ((EReal.coe_lt_coe_iff.mpr h.1).trans hq),
        q, r, h, hq, hr⟩
    · rintro ⟨ha, he, q, r, h, hq, hr⟩
      refine ⟨ha, lifetime_mem he, q, r, h, ?_⟩
      have hp := v.proper x.property (lifetime_mem he)
      rw [hp.low_iff (fun _ => hr.trans (EReal.coe_lt_top _)), hp.high_iff]
      exact ⟨hq.not_ge, hr.not_ge⟩

include v in
lemma rich_focus (cu : Comp R U) {b : ℝ} (hb : b ∈ U)
    (hint : b ∈ k.interior N d) (cb : Comp (jump R) b) :
    ∃ a < b, Rich (jump R) (law m μ (focus m A k U)) (Icc a b) b := by
  obtain ⟨q, r, hq, hr, h⟩ :=
    around (cu.isOpen.inter Kind.interior_isOpen) ⟨hb, hint⟩
  obtain ⟨a, hqa, hab⟩ := exists_between hq
  have sub : Icc a b ⊆ k.interior N d :=
    fun _ hz => (h (Icc_subset_Icc hqa.le hr.le hz)).2
  refine ⟨a, hab, (v.affordable_focus cu).rich sub cb (by simp) ?_⟩
  intro t ht z hz he hl hu
  refine ⟨(v.sub hz).1, he, ?_⟩
  rw [hl, hu]
  exact ⟨q, r, ⟨Kind.floor_lt (h (left_mem_Icc.mpr (hq.trans hr).le)).2,
    fun _ hx => (h hx).1⟩, EReal.coe_lt_coe_iff.mpr (hqa.trans_le ht.1),
    EReal.coe_lt_coe_iff.mpr hr⟩

end Venue

variable {L : Set ℝ}

/-- Convergence restricted to the intersection of an open target and a
closed target. For the diagonal test on the focused sector it's enough
to test the closed part of this target. -/
lemma Venue.common (v : Venue m μ A)
    (cu : Comp R U)
    {K : Set EReal} (ck : Comp (jump R) (fun x => x ∉ K))
    (hL : ∀ b, b ∈ L ↔ b ∈ U ∧ (b : EReal) ∈ K)
    {b : ℝ} (hb : b ∈ L) (hi' : b ∈ k.interior N d) (cb : Comp (jump R) b) :
    MeasurableSet (convergence (d := d) m k L) ∧
      IsOmega (iterJump R 2) (1 - μ.real (A ∩ convergence m k L)) := by
  let D := {z : EReal × EReal | z.1 = z.2 ∧ z.1 ∈ K}
  obtain ⟨hb, hk⟩ := (hL b).mp hb
  obtain ⟨a, hab, rich⟩ := v.rich_focus cu hb hi' cb
  have cd : Comp (jump R) (fun z => z ∉ D) := by
    simp only [D, mem_ofPred, not_and_or, ← ne_eq]
    effective
  have e (z : Z) : z ∈ convergence m k L ↔
      z ∈ powerEvent k m (band k U) ∧ (lo z, hi z) ∈ D := by
    constructor
    · rintro ⟨he, x, hx, hf, hl, hu⟩
      refine ⟨⟨he, ?_⟩, hl.trans hu.symm, ?_⟩
      · rw [hl, hu]
        exact (diagonal cu.isOpen _).mpr ⟨x, ((hL x).mp hx).1, hf, rfl⟩
      · exact hl.symm ▸ ((hL x).mp hx).2
    · change (_ ∧ _) ∧ lo z = hi z ∧ lo z ∈ K → _
      rintro ⟨⟨he, bw⟩, h, hx⟩
      rw [← h, diagonal cu.isOpen] at bw
      obtain ⟨x, hu, hf, hl⟩ := bw
      exact ⟨he, x, (hL x).mpr ⟨hu, hl ▸ hx⟩, hf, hl, h.symm.trans hl⟩
  obtain ⟨hD, hΩ⟩ := rich.closed hab Subset.rfl (by effective) (Comp.toJump (by effective))
    cd.toJump ⟨rfl, hk⟩ (fun _ hx g => (EReal.coe_lt_coe_iff.mpr hx.2).ne g.1)
  constructor
  · have eq : convergence m k L = focus m univ k U ∩ (fun z : Z => (lo z, hi z)) ⁻¹' D := by
      rw [focus, univ_inter]
      exact Set.ext e
    rw [eq]
    exact (meas_focus cu MeasurableSet.univ).inter (hD.preimage meas_pair)
  · have eq := transfer (m := m) (μ := μ) (meas_focus (k := k) cu v.meas) hD
      (fun h => top_ne_bot h.1) (E := A ∩ convergence m k L) (fun z => by
        rw [mem_inter_iff, e, ← and_assoc]
        exact Iff.rfl)
    rw [eq]
    exact hΩ

/-! ### Compact targets -/

/-- Quantification over a named compact: test balls about the approximants
for inclusion in an open. -/
lemma quantify {α : Type} [Rep α] [Based α] (hn : Named o L) {p : α → ℝ → Prop}
    (cp : Comp o p) :
    Comp o (fun x => ∀ y ∈ L, p x y) ∧ Comp o (fun x => ∃ y ∈ L, p x y) := by
  obtain ⟨hk, a, ca, h⟩ := hn
  have hp (x) : IsOpen {y | p x y} := by
    obtain ⟨_, hx⟩ := Comp.exists_oracle x
    exact ((cp.mono .ojoin_left).app (hx.mono .ojoin_right)).isOpen_pred
  let B (n : ℕ) (q : ℚ) := Metric.closedBall (q : ℝ) (2⁻¹ ^ n)
  change ∀ n, (∀ x ∈ L, ∃ q ∈ a n, x ∈ B n q) ∧ (∀ q ∈ a n, ∃ x ∈ L, x ∈ B n q) at h
  let test x n q := ∀ y ∈ B n q, p x y
  have ct : Comp o test := by
    simp only [test, B, Real.closedBall_eq_Icc]
    effective
    norm_num
  have good x (K : Set ℝ) (hK : IsCompact K) (sub : K ⊆ {y | p x y}) :
      ∃ n, ∀ q, ∀ y ∈ K, y ∈ B n q → test x n q := by
    obtain ⟨δ, pos, hv⟩ := hK.exists_thickening_subset_open (hp x) sub
    obtain ⟨n, lt⟩ := exists_pow_lt_of_lt_one (half_pos pos) (show (2:ℝ)⁻¹ < 1 by norm_num)
    refine ⟨n, fun q y hy g z hz => hv (Metric.mem_thickening_iff.mpr ⟨y, hy, ?_⟩)⟩
    exact (dist_triangle_right z y q).trans_lt
      ((add_lt_add (lt_of_le_of_lt hz lt) (lt_of_le_of_lt g lt)).trans_eq (add_halves δ))
  constructor
  · have c : Comp o (fun x => ∃ n, ∀ q ∈ a n, test x n q) := by effective
    refine c.congr_iff fun x => ⟨?_, ?_⟩
    · rintro ⟨n, t⟩ y hy
      obtain ⟨q, hq, g⟩ := (h n).1 y hy
      exact t q hq y g
    · intro all
      obtain ⟨n, t⟩ := good x L hk (fun y => all y)
      refine ⟨n, fun q hq => ?_⟩
      obtain ⟨y, hy, g⟩ := (h n).2 q hq
      exact t q y hy g
  · have c : Comp o (fun x => ∃ n, ∃ q ∈ a n, test x n q) := by effective
    refine c.congr_iff fun x => ⟨?_, ?_⟩
    · rintro ⟨n, q, hq, t⟩
      obtain ⟨y, hy, g⟩ := (h n).2 q hq
      exact ⟨y, hy, t y g⟩
    · rintro ⟨y, hy, g⟩
      obtain ⟨n, t⟩ := good x {y} isCompact_singleton (singleton_subset_iff.mpr g)
      obtain ⟨q, hq, b⟩ := (h n).1 y hy
      exact ⟨n, q, hq, t q y rfl b⟩

public lemma comp_univ {α : Type} [Rep α] : Comp o (univ : Set α) := by
  change Comp o (fun _ : α => True)
  effective

lemma closed_named (hn : Named o L) : Comp o (fun x => x ∉ (↑) '' L : EReal → Prop) := by
  simp only [mem_image, not_exists, not_and, ← ne_eq]
  exact (quantify hn (by effective)).1

/-- Find a computable point nonuniformly in the open range: take a nearest
point in the compact to a suitable rational. -/
lemma named_witness (hn : Named o L) (ho : IsOpen U) (hh : (L ∩ U).Nonempty) :
    ∃ b ∈ L, b ∈ U ∧ Comp o b := by
  obtain ⟨x, hx, hx'⟩ := hh
  obtain ⟨δ, pos, hv⟩ := Metric.isOpen_iff.mp ho x hx'
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_dist_lt x (half_pos pos)
  have cd : Continuous (fun y : ℝ => dist y q) := continuous_id.dist continuous_const
  obtain ⟨b, hb, h⟩ := hn.1.exists_isMinOn ⟨x, hx⟩ cd.continuousOn
  refine ⟨b, hb, hv ?_, ?_⟩
  · exact (dist_triangle_right b x q).trans_lt
      ((add_lt_add ((h hx).trans_lt hq) hq).trans_eq (add_halves δ))
  have cb : Comp o (dist b q) := by
    apply Comp.of_cuts'
    · have := quantify hn (p := fun r : ℚ => fun y => (r:ℝ) < dist y q)
        (by effective)
      exact this.1.congr_iff fun r => by
        rw [real_lower]
        exact ⟨fun g => g b hb, fun lt _ hy => lt.trans_le (h hy)⟩
    · have := quantify hn (p := fun r : ℚ => fun y => dist y q < (r:ℝ))
        (by effective)
      exact this.2.congr_iff fun r => by
        rw [real_upper]
        exact ⟨fun ⟨_, hy, lt⟩ => (h hy).trans_lt lt, fun lt => ⟨b, hb, lt⟩⟩
  rcases le_total b (q:ℝ) with le | ge
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr le)] at cb
    rw [← sub_sub_cancel (q:ℝ) b]
    effective
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ge)] at cb
    rw [← sub_add_cancel b (q:ℝ)]
    effective

/-! ### Convergence results in a venue -/

namespace Venue

variable (v : Venue m μ A)
include v

public lemma common_limit (ne : (k.interior N d).Nonempty)
    (hL : LimitTarget k N d R L) :
    MeasurableSet (convergence (d := d) m k L) ∧
      IsOmega (iterJump R 2) (1 - μ.real (A ∩ convergence m k L)) := by
  obtain ⟨hh, h⟩ : (L ∩ k.interior N d).Nonempty ∧ (Comp R L ∨ Named (jump R) L) := by
    rcases hL with rfl | h
    · exact ⟨by simpa only [univ_inter], Or.inl comp_univ⟩
    · exact h
  rcases h with c | hn
  · obtain ⟨q, hq, hqi⟩ := Rat.denseRange_cast.exists_mem_open
      (c.isOpen.inter Kind.interior_isOpen) hh
    exact v.common c (K := univ) (by simp; effective) (by simp)
      hq hqi (by effective)
  · obtain ⟨b, hb, hbi, cb⟩ := named_witness hn Kind.interior_isOpen hh
    exact v.common comp_univ (closed_named hn) (by simp)
      hb hbi cb

public lemma common_point {b : ℝ} (hb : b ∈ k.interior N d) (cb : Comp (jump R) b) :
    IsOmega (iterJump R 2) (1 - μ.real (A ∩ convergence m k {b})) :=
  (v.common comp_univ
    (K := {(b : EReal)}) (by simp only [mem_singleton_iff, ← ne_eq]; effective)
    (by simp) (mem_singleton _) hb cb).2

end Venue
end
end OAI.MathematicalPhysics.NewtonianGravity.Four.Remainder
