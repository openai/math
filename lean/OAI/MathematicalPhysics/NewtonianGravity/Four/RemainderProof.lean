module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Specs
public import Mathlib.Probability.ProductMeasure
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import OAI.MathematicalPhysics.NewtonianGravity.Four.Remainder.Law
import OAI.MathematicalPhysics.NewtonianGravity.Four.Law
import OAI.MathematicalPhysics.NewtonianGravity.Four.Randomness
import OAI.MathematicalPhysics.NewtonianGravity.Four.Hierarchy
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Basic
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.MeasureTheory.Topology

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Remainder

open Set Filter MeasureTheory Probabilities

section ThresholdAndHigher

variable {o : Oracle} {a b : ℝ} {k : Kind} {N d : ℕ}

/-! ## Normalizing -/

lemma pos_of_one_sub (h : IsOmega o (1-b)) : 0 < b :=
  sub_lt_self_iff .. |>.mp h.mem_Ioo.2

lemma normalize (h : IsOmega o b) (hle : b ≤ a) (ca : Comp o a) :
    0 < a ∧ IsOmega o (b / a) := by
  have ha := h.mem_Ioo.1.trans_le hle
  refine ⟨ha, h.of_residual a⁻¹ (inv_pos.mpr ha) (by effective; exact fun _ => ha.ne') ?_
    ⟨(div_pos h.mem_Ioo.1 ha).le, (div_le_one ha).mpr hle⟩⟩
  rw [← inv_mul_eq_div, sub_self]
  effective

lemma normalize_neg (h : IsOmega o (1-b)) (hle : b ≤ a) (ca : Comp o a) :
    0 < a ∧ IsOmega o (1 - b / a) := by
  have hb := pos_of_one_sub h
  have ha := hb.trans_le hle
  refine ⟨ha, h.of_residual a⁻¹ (inv_pos.mpr ha) (by effective; exact fun _ => ha.ne') ?_
    ⟨sub_nonneg.mpr ((div_le_one ha).mpr hle), sub_le_self _ (div_pos hb ha).le⟩⟩
  rw [show 1 - b / a - a⁻¹ * (1-b) = 1 - a⁻¹ by ring]
  effective
  exact fun _ => ha.ne'

lemma denom {μ : Measure (Phase (Fin N) d)} [IsProbabilityMeasure μ]
    {A D : Set (Phase (Fin N) d)} (sub : D ⊆ A)
    (cA : Comp o (μ.real A)) (cD : Comp o (μ.real D)) (h : a ∈ denominators μ A D) :
    μ.real D ≤ a ∧ Comp o a := by
  rcases h with rfl | rfl | h
  · exact ⟨measureReal_le_one, by effective⟩
  · exact ⟨measureReal_mono sub, cA⟩
  · rw [mem_singleton_iff.mp h]
    exact ⟨le_rfl, cD⟩

lemma uniform_div {r : Oracle} {n : ℕ} {p : Set EReal → ℝ}
    (h : Uniform r n o p) (hp : ∀ E, 0 ≤ p E) (ha : 0 < a) (ca : Comp o a) :
    Uniform r n o (fun E => p E / a) := by
  intro E
  constructor
  · intro eff
    exact EffReal.lower_div ((h E).1 eff) (by effective) (fun _ => hp _) (fun _ => ha)
  · intro eff
    exact EffReal.upper_div ((h E).2 eff) (by effective) (fun _ => hp _) (fun _ => ha)

/-! ## Interiors -/

lemma five (h : k.Available N) : 5 ≤ N := by
  cases k with
  | expl => exact le_trans (by decide : 5 ≤ 6) h
  | super => exact h

lemma available (hb : b ∈ k.interior N d) : k.Available N := by
  by_contra h
  cases k <;> simp only [Kind.interior, Kind.Available, One.explInterior, One.superInterior] at *
  all_goals rw [ite_eq_left (lt_of_not_ge h)] at hb; exact hb

lemma start_lt_stop : start k < stop k := by cases k <;> norm_num [start, stop]

lemma standard (d : ℕ) (h : k.Available N) :
    Icc (start k) (stop k) ⊆ k.interior N d := by
  cases k <;> simp only [Kind.interior, One.explInterior, One.superInterior, start, stop]
  · rw [ite_eq_right (not_lt.mpr h)]
    split <;> exact Icc_subset_Ici_self.trans (Ici_subset_Ioi.mpr (by norm_num))
  · rw [ite_eq_right (not_lt.mpr h)]
    split
    · exact Icc_subset_Ioo (by norm_num) (by norm_num)
    · exact Icc_subset_Ici_self.trans (Ici_subset_Ioi.mpr (by norm_num))

lemma start_mem (d : ℕ) (h : k.Available N) :
    start k ∈ k.interior N d :=
  standard d h (left_mem_Icc.mpr start_lt_stop.le)

lemma stop_mem (d : ℕ) (h : k.Available N) : stop k ∈ k.interior N d :=
  standard d h (right_mem_Icc.mpr start_lt_stop.le)

lemma comp_stop : Comp o (stop k) := by
  cases k <;> simp only [stop] <;> effective
  norm_num

/-! ## Results on raw (unnormalized) probabilities -/

variable {m : Mass (Fin N)} {μ : Measure (Phase (Fin N) d)} {A : Set (Phase (Fin N) d)}
  {past pin : Bool}

namespace Venue

variable (v : Venue m μ A)

local notation "R" => massOracle m
local notation "O" => iterJump R k.kappa
local notation "D" => domain m k A past pin
local notation:max "p" E:arg => μ.real (test m D E)

section

/-! ### Thresholds -/

include v

lemma necessary (h : 0 < p {(b : EReal)}) : LeftCE O b := by
  rw [leftCE_iff]
  exact v.necessity_lower false (fun _ hz => hz.1.1.1.2) h (fun _ hz => hz.2)
    (fun h => nomatch h)

/-- All three boundary results, via a slice passing through b. -/
lemma boundary (hp : pin = true → k = .expl) (hb : b ∈ k.interior N d)
    (cb : Comp O (lower b)) :
    IsOmega (jump O) (1 - p {(b : EReal)}) ∧
      IsOmega (jump O) (p (Iio b)) ∧
      (k = .super → IsOmega (jump O) (p (Ioo 1 b))) := by
  obtain ⟨q, r, hq, hr, hI⟩ := around Kind.interior_isOpen hb
  have rich := v.rich_domain past pin hp hI (by effective)
  have sub := Icc_subset_Icc (le_refl (q:ℝ)) hr.le
  have cv : Comp (jump O) (height k r) := by unfold height; split <;> effective
  have cb' := cb.of_lower_jump'
  let F (E : Set EReal) := {y : EReal × EReal | y.1 ∈ E}
  have eq {E} (he : MeasurableSet (F E)) (h : (⊤ : EReal) ∉ E) :
      p E = (law m μ D).real (F E) :=
    transfer (testable m v.meas k past pin).2.1 he h (fun _ => Iff.rfl)
  have op {E} (ce : Comp (jump O) (F E)) (ht : (⊤ : EReal) ∉ E) (hout : (b : EReal) ∉ E)
      (hin : ∀ x ∈ Ico (q:ℝ) b, (x : EReal) ∈ E) : IsOmega (jump O) (p E) := by
    obtain ⟨he, hΩ⟩ := rich.boundary hq sub cb cv ce hout hin
    rwa [eq he ht]
  refine ⟨?_, ?_, ?_⟩
  · have c : Comp (jump O) (fun y => y ∉ F {(b : EReal)}) := by
      simp only [F, mem_ofPred, mem_singleton_iff, ← ne_eq]
      effective
    obtain ⟨he, hΩ⟩ := rich.closed hq sub cb cv c rfl
      (fun _ hx => (EReal.coe_lt_coe_iff.mpr hx.2).ne)
    rwa [eq he (EReal.coe_lt_top b).ne']
  · exact op (by simp only [F, mem_Iio]; effective) (by simp) (by simp)
      (fun _ hx => EReal.coe_lt_coe_iff.mpr hx.2)
  · rintro rfl
    refine op (by simp only [F, mem_Ioo]; effective) (by simp) (by simp) ?_
    intro x hx
    have lt := Kind.floor_lt (hI ⟨hx.1, (hx.2.trans hr).le⟩)
    exact ⟨EReal.coe_lt_coe_iff.mpr lt, EReal.coe_lt_coe_iff.mpr hx.2⟩

end

/-! ### Gate for measurements

Pin at explosions by the choice of law; pin on complete motions only by
an extra test in power space. We can always ask that we have real
observations (not dummy) by either an open or a closed test.
-/

def base (k : Kind) (pin : Bool) :=
  pin && k == .expl

lemma base_ok : base k pin = true → k = .expl := by simp [base]

def gate (k : Kind) (pin closed : Bool) : Set (EReal × EReal) :=
  {y | (pin = true → k = .super → y.2 = pinned k) ∧
    (if closed then y.1 ≤ y.2 else y ≠ (⊤, ⊥))}

lemma closed_gate : Comp o (fun y => y ∉ gate k pin true) := by
  simp only [gate, ↓reduceIte, mem_ofPred, not_and_or, Classical.not_imp, ← ne_eq, not_le]
  have : Comp o (pinned k) := by
    cases k <;> simp only [pinned] <;> effective
    norm_num
  effective

lemma lower_gate {n : ℕ} (hp : n = 0 → pin = true → k = .expl) :
    ∃ closed, EffS o n (fun y => y ∈ gate k pin closed) := by
  cases n with
  | succ n => exact ⟨true, (EffP.of_comp closed_gate).toS⟩
  | zero =>
    have iff y : y ∈ gate k pin false ↔ y ≠ (⊤, ⊥) :=
      and_iff_right (fun h e => by have := hp rfl h; rw [e] at this; cases this)
    refine ⟨false, EffS.of_comp ?_⟩
    simp only [iff, Ne, Prod.ext_iff, not_and_or]
    simp only [← ne_eq]
    effective

include v in
lemma gate_measure {E : Set EReal} {closed : Bool}
    (meas : MeasurableSet {y ∈ gate k pin closed | y.1 ∈ E}) :
    p E = (law m μ (domain m k A past (base k pin))).real {y ∈ gate k pin closed | y.1 ∈ E} := by
  have realObs (y : EReal × EReal) (hy : y.1 ≤ y.2) :
      if closed then y.1 ≤ y.2 else y ≠ (⊤, ⊥) := by
    split
    · exact hy
    · rintro rfl
      exact bot_lt_top.not_ge hy
  refine transfer (testable m v.meas k past _).2.1 meas ?_ (fun z => ?_)
  · rintro ⟨⟨-, bad⟩, -⟩
    split at bad
    · exact bot_lt_top.not_ge bad
    · exact bad rfl
  constructor
  · rintro ⟨⟨pre, ok⟩, t⟩
    exact ⟨⟨pre, fun h => ok (Bool.and_eq_true_iff.mp h).1⟩,
      ⟨fun h _ => ok h, realObs _ (m.lowerPower_le_upperPower _ _)⟩, t⟩
  · rintro ⟨⟨pre, ok⟩, ⟨late, -⟩, t⟩
    refine ⟨⟨pre, fun h => ?_⟩, t⟩
    cases k with
    | super => exact late h rfl
    | expl => exact ok (by simp [base, h])

variable {n : ℕ}
include v

/-! ### Higher probabilities -/

-- Slice needed on [a,b]; if pinning on the complete side take b = 9/8.
lemma encoded {E : Set EReal} (hI : Icc a b ⊆ k.interior N d)
    (cb : Comp (jump R) b)
    (hp : pin = true → k = .super → b = stop k)
    (enc : Encodes O n (Icc a b) E) :
    IsOmega (iterJump R (k.kappa + 1 + (n+1))) (p E) := by
  have rich := v.rich_domain past (base k pin) base_ok hI cb
  have ok : ∀ x ∈ Icc a b, ((x : EReal), height k b) ∈ gate k pin true := by
    intro x hx
    refine ⟨fun h e => ?_, ?_⟩
    · rw [hp h e, e]
      rfl
    · change (x : EReal) ≤ height k b
      cases k with
      | expl => exact le_top
      | super => exact EReal.coe_le_coe_iff.mpr hx.2
  obtain ⟨meas, hΩ⟩ := rich.higher enc closed_gate ok
  rw [iter_iter] at hΩ
  rwa [v.gate_measure meas, add_assoc, add_comm 1]

lemma sharp_omega (hN : k.Available N)
    (hp : n = 0 → pin = true → k = .expl) :
    IsOmega (iterJump R (k.kappa + 1 + n)) (p (sharp k n)) := by
  cases n with
  | succ n =>
    exact v.encoded (standard d hN) comp_stop (by simp) (sharp_encodes k n)
  | zero =>
    cases k with
    | expl =>
      exact (v.boundary (hp rfl) (start_mem d hN) (by simp only [start]; effective)).2.1
    | super =>
      exact (v.boundary (hp rfl) (stop_mem d hN) (by simp only [stop]; effective; norm_num)).2.2 rfl

lemma rational_omega (hN : k.Available N) (dyadic : Bool) (U : Set ℝ)
    (hu : U = univ ∨ (Comp R U ∧ (U ∩ k.interior N d).Nonempty ∧ (pin = true → k = .expl))) :
    IsOmega (iterJump R (k.kappa + 2)) (p (rationals k dyadic U)) := by
  rcases hu with rfl | ⟨cu, ⟨x, hx⟩, hp⟩
  · exact v.encoded (n := 0) (standard d hN) comp_stop (by simp)
      (rational_encodes dyadic (Kind.floor_lt (start_mem d hN)) start_lt_stop comp_univ
        (subset_univ _))
  · obtain ⟨q, r, hq, hr, h⟩ := around (cu.isOpen.inter Kind.interior_isOpen) hx
    have lt := hq.trans hr
    rw [subset_inter_iff] at h
    refine v.encoded (n := 0) h.2 (by effective) ?_
      (rational_encodes dyadic (Kind.floor_lt (h.2 (left_mem_Icc.mpr lt.le))) lt
        (cu.toIterJump _) h.1)
    rintro e rfl
    cases hp e

lemma uniform (hN : k.Available N) (hp : n = 0 → pin = true → k = .expl) :
    Uniform R n (iterJump R (k.kappa + 1 + n)) (fun E => p E) := by
  have rich := v.rich_domain past (base k pin) base_ok (standard d hN) comp_stop
  have := rich.prob
  rw [← iter_iter]
  intro E
  let event c (z : (EReal × EReal) × ℕ) := z.1 ∈ gate k pin c ∧ z.1.1 ∈ E z.2
  have eq {c} (meas : MeasurableSet {z | event c z}) (i) :
      p (E i) = (law m μ (domain m k A past (base k pin))).real {y | event c (y,i)} :=
    v.gate_measure (meas.preimage (measurable_id.prodMk measurable_const))
  have f : Comp R (fun z : (EReal × EReal) × ℕ => (z.1.1, z.2)) := by effective
  have up := (Comp.orcl (o := R)).toIterJump (k.kappa + 1)
  constructor <;> intro eff
  · obtain ⟨c, g⟩ := lower_gate (o := R) hp
    have h : EffS R n (event c) := (g.comp Comp.prod_fst).and (eff.comp f)
    simp only [eq h.measurableSet]
    exact (h.oracle_mono up).lower_prob rich.comp
  · have h : EffP R n (event true) :=
      ((EffP.of_comp closed_gate).comp Comp.prod_fst).and (eff.comp f)
    simp only [eq h.measurableSet]
    exact (h.oracle_mono up).upper_prob rich.comp

/-! ### Domain and denominator -/

lemma comp_domain (hN : k.Available N) (hp : n = 0 → pin = true → k = .expl) :
    Comp (iterJump R (k.kappa + 1 + n)) (μ.real D) := by
  obtain ⟨hl, hu⟩ := v.uniform (past := past) hN hp (fun _ => univ)
  simp only [test, mem_univ, ofPred_true, inter_univ] at hl hu
  exact Comp.of_cuts'
    ((hl (EffS.of_comp (by effective))).app (Disc.comp 0))
    ((hu (EffP.of_comp (by effective))).app (Disc.comp 0))

lemma denominator (hN : k.Available N) (hp : n = 0 → pin = true → k = .expl)
    (ha : a ∈ denominators μ A D) :
    0 < a ∧ Comp (iterJump R (k.kappa + 1 + n)) a ∧ ∀ E, p E ≤ a := by
  have := v.prob
  have up : Comp (iterJump R (k.kappa + 1 + n)) (jump R) :=
    Comp.iterJump_le (i := 1) (by omega)
  obtain ⟨hle, ca⟩ := denom (fun _ h => h.1.1.1) (v.comp_A.mono up)
    (v.comp_domain hN hp) ha
  have bound (E) : p E ≤ a := (measureReal_mono inter_subset_left).trans hle
  exact ⟨(v.sharp_omega hN hp).mem_Ioo.1.trans_le (bound _), ca, bound⟩

end Venue

/-! ## Conditional and unconditional results -/

def Venues : Prop :=
  ∀ {N d : ℕ} {m : Mass (Fin N)} {l : Level d} {μ : Measure (Phase (Fin N) d)},
    VariableExperiment m l μ → 5 ≤ N →
      ∀ {A}, Region m A → Nonempty (Venue m μ A)

lemma Venues.threshold (venues : Venues) : ThresholdProbabilities := by
  intro N d m l μ h A hA k hN past pin hp D O
  obtain ⟨v⟩ := venues h (five hN) hA
  refine ⟨testable m v.meas k past pin, ?_⟩
  intro a ha p
  obtain ⟨pos, ca, bound⟩ := v.denominator hN (n := 0) (fun _ => hp) ha
  refine ⟨pos, ?_⟩
  intro b hb
  have nec (hp : 0 < p {(b : EReal)}) : LeftCE O b :=
    v.necessary ((div_pos_iff_of_pos_right pos).mp hp)
  by_cases left : LeftCE O b
  · obtain ⟨hx, hy, hz⟩ := v.boundary (past := past) hp hb (leftCE_iff.mp left)
    have nx := (normalize_neg hx (bound _) ca).2
    exact ⟨⟨nec, fun _ => pos_of_one_sub nx⟩, fun _ =>
      ⟨nx, (normalize hy (bound _) ca).2, fun e => (normalize (hz e) (bound _) ca).2⟩⟩
  · exact ⟨⟨nec, fun h => (left h).elim⟩, fun h => (left (nec h)).elim⟩

lemma Venues.higher (venues : Venues) : HigherProbabilities where
  universal R n := universal R n EReal
  sharp_class := sharp_class
  sharp_ranges := sharp_ranges
  rational_class := rational_class
  results h _ hA _ hN past pin := by
    obtain ⟨v⟩ := venues h (five hN) hA
    intro R D
    refine ⟨testable _ v.meas _ past pin, ?_⟩
    intro a ha p
    obtain ⟨pos, c1, bound⟩ := v.denominator hN (n := 1) (fun e => nomatch e) ha
    refine ⟨pos, ?_, ?_⟩
    · intro n hp
      have ca := (v.denominator hN hp ha).2.1
      exact ⟨uniform_div (v.uniform hN hp) (fun _ => measureReal_nonneg) pos ca,
        (normalize (v.sharp_omega hN hp) (bound _) ca).2⟩
    · intro dyadic U hu
      exact (normalize (v.rational_omega hN dyadic U hu) (bound _) c1).2

end ThresholdAndHigher

variable {N d : ℕ} {m : Mass (Fin N)} {μ : Measure (Phase (Fin N) d)}
  {l : Level d} {A S : Set (Phase (Fin N) d)} {k : Kind}

local notation "R" => massOracle m

/-! ## Exclusion inputs -/

section
variable (hex : One.Exclusions) (h : VariableExperiment m l μ)
include hex h

lemma exclusions : One.ExclusionsAt m l := by
  refine hex h.count h.dim h.pos h.total ?_
  cases l with
  | joint => exact h.varying.elim
  | _ => trivial

lemma proper : ∀ᵐ z ∂μ, ∀ k, z ∈ lifetime m k → Proper m .future k z := by
  have := h.toSetup.nontrivial
  apply h.density.ac.ae_le
  filter_upwards [(exclusions hex h).ae_classified] with z hz k hz'
  cases k with
  | expl =>
    change (m.vf d).life .future z < ⊤ at hz'
    rcases hz .future with hn | hs | he
    · exact (hz'.ne hn.2.1).elim
    · exact (hz'.ne hs.2.1).elim
    · exact he
  | super =>
    change (m.vf d).life .future z = ⊤ at hz'
    refine ⟨hz', ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact diameter_pos ((m.vf d).flow_mem ((m.vf d).life_top_iff.mp hz' t ht))

end

/-! ## Venues -/

lemma venue_of (hex : One.Exclusions) (hr : Streams.RealizeSpec)
    (h : VariableExperiment m l μ) (hN : 5 ≤ N) (hA : MeasurableSet A)
    {n} (r : Readings N d n) (w : ℕ) (sub : r.agree m w ⊆ A)
    {E : Set (Phase (Fin N) d)} (ce : Comp R E) (agree : ∀ᵐ z ∂μ, z ∈ E ↔ z ∈ A) :
    Nonempty (Venue m μ A) := by
  let X := {z | (∀ k, z ∈ lifetime m k → Proper m .future k z) ∧ (z ∈ E ↔ z ∈ A)}
  have c : Comp R (fun x : X => (x : Phase (Fin N) d) ∈ E) := by effective
  exact ⟨{
    prob := h.prob
    comp := h.comp_massOracle
    meas := hA
    X := X
    ae := (proper hex h).and agree
    proper := fun hx => hx.1 _
    accept := c.congr_iff fun x => x.2.2
    B := _
    realize := hr h hN r w
    sub := inter_subset_inter_left _ sub
  }⟩

lemma venues (hex : One.Exclusions) (hr : Streams.RealizeSpec) :
    Venues := by
  intro N d m l μ h hN A region
  rcases region with rfl | ⟨n, r, W, -, -, eff, ⟨w, hw⟩, cw, rfl⟩
  · -- No voting required; realize via the empty reading list.
    let r : Readings N d 0 := Readings.tuple 0 Fin.elim0
    exact venue_of hex hr h hN MeasurableSet.univ r 0 (subset_univ _)
      comp_univ (Eventually.of_forall fun _ => Iff.rfl)
  · -- Use any accepted word; reading events are effectively open modulo null.
    have eq := h.varying.volumeOracle_eq m
    rw [← eq] at eff
    obtain ⟨E, ce, ae⟩ := eff.ae h.toLevelExperiment
    rw [eq] at ce
    have c : Comp (massOracle m) {z | ∃ w ∈ W, z ∈ E (fun _ => w)} := by effective
    refine venue_of hex hr h hN (.iUnion fun _ => .iUnion fun _ => r.measurableSet_event m _)
      r w (subset_biUnion_of_mem hw) c ?_
    filter_upwards [ae] with z hz
    simp only [mem_iUnion, Readings.agree, hz, exists_prop]

/-! ## Observations -/

lemma survival (laws : UniversalLaws) (h : VariableExperiment m l μ)
    {t : ℝ} (ht : 0 < t) (ct : Comp R t) :
    let S := {z : Phase (Fin N) d | ENNReal.ofReal t < (m.vf d).life .future z}
    MeasurableSet S ∧ (6 ≤ N → IsOmega R (μ.real S)) := by
  have eq : {z : Phase (Fin N) d | ENNReal.ofReal t < (m.vf d).life .future z} = (m.vf d).source t :=
    Set.ext fun _ => ((m.vf d).time_mem_times .future ht.le).symm
  rw [eq]
  refine ⟨((m.vf d).isOpen_source t).measurableSet, fun hN => ?_⟩
  rw [← h.varying.volumeOracle_eq m] at ct ⊢
  exact laws.allSurvivalOmega h.toLevelExperiment hN ht.ne' ct

lemma observe (laws : UniversalLaws) (h : VariableExperiment m l μ)
    (obs : Observation m S A) (meas : MeasurableSet A) :
    MeasurableSet S ∧ (6 ≤ N → IsOmega R (μ.real S)) := by
  rcases obs with ⟨-, t, ht, ct, rfl⟩ | ⟨votes, rfl⟩
  · exact survival laws h ht ct
  refine ⟨meas, fun hN => ?_⟩
  obtain ⟨n, r, W, hn, nz, eff, ne, cw, rfl⟩ := votes
  have := h.prob
  rw [← h.varying.volumeOracle_eq m] at eff cw ⊢
  have hu := (laws h.toLevelExperiment hN hn nz eff).1 (.inr h.varying)
  exact r.accept_isOmega (Readings.injective_const hn) hu cw ne

/-! ## The three probabilities -/

lemma Venues.three (venues : Venues) (hex : One.Exclusions)
    (laws : UniversalLaws) : ThreeProbabilities := by
  constructor
  · intro N d m l μ h hN L
    have negative := exclusions hex h
    have zero : μ (lifetime m .expl) = 0 := by
      rw [← compl_mem_ae_iff]
      apply h.density.ac.ae_le
      filter_upwards [negative.ae_complete hN] with z hz ht
      exact (show (m.vf d).life .future z < ⊤ from ht).ne (hz _)
    refine ⟨zero, measure_mono_null (fun _ hz => lifetime_mem hz.1) zero, fun small => ?_⟩
    rw [← compl_mem_ae_iff]
    apply h.density.ac.ae_le
    filter_upwards [negative.ae_normal small] with z hz hg
    exact (hz .future).not_super hg.1
  · intro N d m l μ h S A obs k hN L hL r F D G
    have reg : Region m A := obs.imp And.left And.left
    obtain ⟨v⟩ := venues h (five hN) reg
    obtain ⟨mS, result⟩ := observe laws h obs v.meas
    obtain ⟨mG, raw⟩ := v.common_limit ⟨_, start_mem d hN⟩ hL
    have sub : A ∩ G ⊆ D := fun _ hz => ⟨hz.1, lifetime_mem hz.2.1⟩
    refine ⟨mS, v.meas, meas_lifetime, v.meas.inter meas_lifetime, mG, sub, ?_⟩
    intro b hb p
    have := h.prob
    -- The lifetime conditioning denominator is cheap enough at jump 2.
    obtain ⟨ble, cb⟩ := denom inter_subset_left v.comp_A.toJump (v.comp_lifetime k) hb
    obtain ⟨pos, hp⟩ := normalize_neg raw ((measureReal_mono sub).trans ble) cb
    refine ⟨pos, hp, ?_⟩
    intro h6 a ha s f
    -- Only conditioning on A allowed for the finite-lifetime result,
    -- so we may normalize it even at jump 1.
    have da : a ∈ denominators μ A A := ha.imp_right Or.inr
    obtain ⟨ale, ca⟩ := denom Subset.rfl v.comp_A v.comp_A da
    have hf := (normalize (v.finite_life h6)
      ((measureReal_mono inter_subset_left).trans ale) ca).2
    have hs := result h6
    refine ⟨hs, hf, mlRandom_of_isOmega _ _ Fin.val Fin.val_injective ?_⟩
    intro i
    fin_cases i
    · exact .inl hs
    · exact .inl hf
    · exact .inr hp

/-! ## The introduction events

Those concerning powers explicitly specify superhyperbolic or explosive
motion. To get them from lower-power tests we use targets above the floor,
so when the target is met the given lifetime class a.e. implies the right
kind of motion.
-/

def query (k : Kind) (pin : Bool) (E : Set EReal) (u v : EReal) :=
  if pin then u ∈ E ∧ v = pinned k else u ∈ E

lemma Venue.query_test (v : Venue m μ univ) (pin : Bool) {E : Set EReal}
    (meas : MeasurableSet E) (hi : E ⊆ Ioi (k.floor : EReal)) :
    let S := powerEvent k m (query k pin E)
    MeasurableSet S ∧ μ.real S = μ.real (test m (domain m k univ false pin) E) := by
  constructor
  · apply meas_powerEvent
    cases pin with
    | false => exact meas.preimage measurable_fst
    | true =>
      exact (meas.preimage measurable_fst).inter
        (measurableSet_eq_fun measurable_snd measurable_const)
  · apply measureReal_congr
    have iff (u y : EReal) : query k pin E u y ↔ u ∈ E ∧ (pin = true → y = pinned k) := by
      cases pin <;> simp [query]
    filter_upwards [v.ae] with z hx
    apply propext
    constructor
    · rintro ⟨he, h⟩
      obtain ⟨ht, hp⟩ := (iff _ _).mp h
      exact ⟨⟨⟨⟨trivial, lifetime_mem he⟩, fun e => nomatch e⟩, hp⟩, ht⟩
    · rintro ⟨⟨base, hp⟩, ht⟩
      exact ⟨v.end_of hx base.1.2 (hi ht), (iff _ _).mpr ⟨ht, hp⟩⟩

/-! ### Atoms of the powers -/

lemma atom {p : ℝ} {o : Oracle} {C : Prop}
    (h : 0 < p → C) (hΩ : C → IsOmega o (1 - p)) :
    (0 < p ↔ C) ∧ (0 < p → IsOmega o (1 - p)) :=
  ⟨⟨h, fun c => pos_of_one_sub (hΩ c)⟩, fun hp => hΩ (h hp)⟩

lemma Venues.atoms (venues : Venues) : AtomsOfPowers := by
  intro N d m l μ h k b hb S T p q r
  obtain ⟨v⟩ := venues h (five (available hb)) (.inl rfl)
  have lt := Kind.floor_lt hb
  constructor
  · obtain ⟨meas, eq⟩ := v.query_test false (measurableSet_singleton _)
      (singleton_subset_iff.mpr (EReal.coe_lt_coe_iff.mpr lt))
    refine ⟨meas, ?_⟩
    change p = _ at eq
    rw [eq]
    exact atom v.necessary (fun left =>
      (v.boundary (pin := false) (fun e => nomatch e) hb (leftCE_iff.mp left)).1)
  · have eq : convergence m k {b} = T := by
      simp only [T, convergence, mem_singleton_iff, exists_eq_left, lt, true_and]
    have sub : T ⊆ lifetime m k := fun _ hz => lifetime_mem hz.1
    refine ⟨meas_powerEvent
      ((measurableSet_eq_fun measurable_fst measurable_const).inter
        (measurableSet_eq_fun measurable_snd measurable_const)), atom ?_ ?_⟩
    · intro pos
      apply Comp.of_cuts'
      · refine v.necessity_lower true sub pos (fun _ hz => hz.2.1) ?_
        exact fun _ _ hz => hz.2.2.trans_lt (EReal.coe_lt_top _)
      · exact v.necessity_upper sub pos (fun _ hz => hz.2.2)
    · intro c
      simpa only [univ_inter, eq] using v.common_point hb c

/-! ### Random probabilities -/

lemma of_rows {o : Oracle} {α : Type} [MeasurableSpace α] {μ : Measure α}
    (S : ℕ → Set α) (j : ℕ → ℕ) (hj : Function.Injective j)
    (flip : ℕ → Prop) [DecidablePred flip]
    (h : ∀ i, MeasurableSet (S i) ∧ IsOmega (iterJump o (j i))
      (if flip i then 1 - μ.real (S i) else μ.real (S i))) :
    (∀ i, MeasurableSet (S i) ∧
      let p := μ.real (S i)
      p ∈ Ioo 0 1 ∧ IsOmega (iterJump o (j i)) (if flip i then 1 - p else p)) ∧
    (∀ {n : ℕ} (r : Fin n → ℕ), Function.Injective r →
      MLRandom o volume (fun i => μ.real (S (r i)))) := by
  constructor
  · intro i
    obtain ⟨meas, hΩ⟩ := h i
    refine ⟨meas, ?_, hΩ⟩
    split at hΩ
    · exact ⟨pos_of_one_sub hΩ, sub_pos.mp hΩ.mem_Ioo.1⟩
    · exact hΩ.mem_Ioo
  · intro n r hr
    apply mlRandom_of_isOmega _ _ (j ∘ r) (hj.comp hr)
    intro i
    specialize h (r i)
    split at h
    · exact .inr h.2
    · exact .inl h.2

namespace Venue

variable (v : Venue m μ univ)
include v

lemma row_limit (hN : k.Available N) :
    MeasurableSet (convergence (d := d) m k univ) ∧
    IsOmega (iterJump R 2) (1 - μ.real (convergence m k univ)) := by
  simpa only [univ_inter] using v.common_limit ⟨_, start_mem d hN⟩ (.inl rfl)

lemma row_high (hN : k.Available N) (n : ℕ) :
    let S := powerEvent k m (fun u _ => u ∈ sharp k (n+2))
    MeasurableSet S ∧ IsOmega (iterJump R ((n+2) + (k.kappa + 1))) (μ.real S) := by
  intro S
  have hi : sharp k (n+2) ⊆ Ioi (k.floor : EReal) := by
    cases k with
    | expl =>
      exact fun _ hx => lt_of_lt_of_le
        (EReal.coe_lt_coe_iff.mpr (by norm_num [Kind.floor]))
        ((sharp_ranges _).1 hx).1
    | super => exact fun _ hx => ((sharp_ranges _).2 hx).1
  obtain ⟨meas, eq⟩ := v.query_test false (sharp_class _ _).measurableSet hi
  change μ.real S = _ at eq
  rw [eq, add_comm (n+2)]
  exact ⟨meas, v.sharp_omega hN (by simp)⟩

lemma row_rational_five (hN : Kind.super.Available N) :
    MeasurableSet (fiveEvent (d := d) m 1) ∧ IsOmega (iterJump R 3) (μ.real (fiveEvent m 1)) := by
  have hi : rationals .super false univ ⊆ Ioi (Kind.super.floor : EReal) := by
    rintro _ ⟨q, -, h, -, rfl⟩
    exact EReal.coe_lt_coe_iff.mpr (by change 1 < (q:ℝ); exact_mod_cast h rfl)
  obtain ⟨meas, eq⟩ := v.query_test false
    (rational_class R _ _ _ comp_univ).measurableSet hi
  change μ.real (fiveEvent m 1) = _ at eq
  rw [eq]
  exact ⟨meas, v.rational_omega hN _ _ (.inl rfl)⟩

lemma row_rational_six (hN : Kind.expl.Available N) :
    MeasurableSet (sixEvent (d := d) m 4) ∧ IsOmega (iterJump R 4) (μ.real (sixEvent m 4)) := by
  have hi : rationals .expl false (Ioo 4 5) ⊆ Ioi (Kind.expl.floor : EReal) := by
    rintro _ ⟨_, -, -, h, rfl⟩
    exact EReal.coe_lt_coe_iff.mpr (lt_trans (by norm_num [Kind.floor]) h.1)
  have c : Comp R (Ioo (4 : ℝ) 5) := by unfold Ioo; effective
  obtain ⟨meas, eq⟩ := v.query_test true (rational_class _ _ _ _ c).measurableSet hi
  change μ.real (sixEvent m 4) = _ at eq
  rw [eq]
  refine ⟨meas, v.rational_omega hN _ _ (.inr ⟨c, ?_, fun _ => rfl⟩)⟩
  obtain ⟨x, hx, hx'⟩ := exists_between (show (4:ℝ) < 5 by norm_num)
  exact ⟨x, ⟨hx, hx'⟩, standard d hN ⟨hx.le, hx'.le⟩⟩

lemma row_four (hN : Kind.expl.Available N) :
    MeasurableSet (sixEvent (d := d) m 3) ∧
    IsOmega (iterJump R 3) (1 - μ.real (sixEvent m 3)) := by
  have h : (4:ℝ) ∈ Kind.expl.interior N d := start_mem d hN
  obtain ⟨meas, eq⟩ := v.query_test true (measurableSet_singleton _)
    (singleton_subset_iff.mpr (EReal.coe_lt_coe_iff.mpr (Kind.floor_lt h)))
  change μ.real (sixEvent m 3) = _ at eq
  rw [eq]
  exact ⟨meas, (v.boundary (fun _ => rfl) h (by effective)).1⟩

end Venue

lemma Venues.random (venues : Venues) (laws : UniversalLaws) :
    RandomProbabilities := by
  refine ⟨fun k n => (sharp_class k n).measurableSet, ?_, ?_⟩
  · intro N d m l μ h hN
    obtain ⟨v⟩ := venues h hN (.inl rfl)
    change Kind.super.Available N at hN
    refine of_rows (fiveEvent m) (· + 2) (add_left_injective _) (· = 0) ?_
    intro i
    match i with
    | 0 => exact v.row_limit hN
    | 1 => exact v.row_rational_five hN
    | n+2 => exact v.row_high hN n
  · intro N d m l μ h hN
    change Kind.expl.Available N at hN
    obtain ⟨v⟩ := venues h (five hN) (.inl rfl)
    refine of_rows (sixEvent m) id Function.injective_id (fun i => i = 2 ∨ i = 3) ?_
    intro i
    match i with
    | 0 =>
      have hs := survival laws h one_pos (by effective)
      rw [ENNReal.ofReal_one] at hs
      exact ⟨hs.1, hs.2 hN⟩
    | 1 =>
      have hf := v.finite_life hN
      rw [univ_inter] at hf
      exact ⟨meas_lifetime (m := m) (k := .expl), hf⟩
    | 2 => exact v.row_limit hN
    | 3 => exact v.row_four hN
    | 4 => exact v.row_rational_six hN
    | n+5 => exact v.row_high hN n

/-! ## Assembly -/

public theorem results (hex : One.Exclusions)
    (laws : UniversalLaws) (hr : Streams.RealizeSpec) :
    ThreeProbabilities ∧ ThresholdProbabilities ∧ HigherProbabilities ∧
      RandomProbabilities ∧ AtomsOfPowers := by
  have v : Venues := venues hex hr
  exact ⟨v.three hex laws, v.threshold, v.higher, v.random laws, v.atoms⟩

end OAI.MathematicalPhysics.NewtonianGravity.Four.Remainder

namespace OAI.MathematicalPhysics.NewtonianGravity.Four


open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {N d : ℕ} {m : Mass (Fin N)} {lev : Level d} {μ : Measure (Phase (Fin N) d)}

/-! ## Conditional convergence -/

public theorem AtomsOfPowers.ratio (ha : AtomsOfPowers) (h : VariableExperiment m lev μ)
    (b : ℝ) (hb : b ∈ Kind.expl.interior N d) (cb : Comp (jump (massOracle m)) b) :
    let p := μ.real (powerEvent .expl m (fun u _ => u = b))
    let q := μ.real (powerEvent .expl m (fun u v => u = b ∧ v = b))
    IsOmega (iterJump (massOracle m) 3) (q / p) := by
  intro p q
  have := h.prob
  have claims := ha h .expl b hb
  have le : q ≤ p := measureReal_mono (fun _ hz => ⟨hz.1, hz.2.1⟩)
  have hq : 0 < q := claims.2.2.1.mpr cb
  have hp := hq.trans_le le
  let o := iterJump (massOracle m) 3
  have om : IsOmega o (1-p) := claims.1.2.2 hp
  have cq : Comp o (1-q) := (claims.2.2.2 hq).comp_jump
  have cq' : Comp o q := by rw [← sub_sub_cancel 1 q]; effective
  have cp : Comp o (upper p) := by
    have := om.comp_lower
    rw [← sub_sub_cancel 1 p]
    effective
  apply om.of_residual (q/p) (div_pos hq hp)
  · effective
    · exact fun _ => hq.le
    · exact fun _ => hp
  · rw [mul_sub, mul_one, sub_sub_cancel, div_mul_cancel₀ _ hp.ne']
    effective
  · exact ⟨(div_pos hq hp).le, (div_le_one hp).mpr le⟩

/-! ## Nonrandom sequence -/

/-- Countable product Lebesgue on the unit cube. -/
@[expose] public def sequenceVolume : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ => volume.restrict (Ioo 0 1)

/-- If a tail lies below some b < 1, a cylinder test works. Here finite advice
(a cutoff, a rational bound, a window length) can simplify the test. -/
lemma nonrandom {x : ℕ → ℝ} {b : ℝ} (hb : b < 1) (s : ℕ)
    (hx : ∀ n, x (n+s) ≤ b) : ¬MLRandom 0 sequenceVolume x := by
  intro rand
  obtain ⟨r, rb, hr'⟩ := exists_rat_btwn hb
  let ν : Measure ℝ := volume.restrict (Ioo 0 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have lt : ν (Iio r) < 1 := by
    unfold ν
    rw [Measure.restrict_apply measurableSet_Iio, inter_comm, Ioo_inter_Iio, min_eq_right hr'.le,
      Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact hr'
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one lt).eventually
    (gt_mem_nhds (show (0 : ℝ≥0∞) < 2⁻¹ by simp))).exists
  let G (n : ℕ) := {f : ℕ → ℝ | ∀ j < k*n, f (j+s) < r}
  have c : Comp 0 G := by unfold G; effective
  have inG (n) : x ∈ G n := fun _ _ => (hx _).trans_lt rb
  refine (rand G c ?_).elim fun n h => h (inG n)
  intro n
  let e : ℕ ↪ ℕ := ⟨(· + s), add_left_injective _⟩
  have sub : G n ⊆ ((↑((Finset.range (k*n)).map e)) : Set ℕ).pi (fun _ => Iio r) := by
    intro f hf i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact hf _ (Finset.mem_range.mp hj)
  refine (measure_mono sub).trans ?_
  change Measure.infinitePi (fun _ => ν) _ ≤ _
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iio), Finset.prod_const,
    Finset.card_map, Finset.card_range, pow_mul]
  exact pow_le_pow_left' hk.le n

/-- A positive atom outside all the higher targets keeps all tail probabilities
uniformly away from one. -/
lemma nonrandom_power (ha : AtomsOfPowers) (h : VariableExperiment m lev μ)
    (S : ℕ → Set (Phase (Fin N) d)) (s : ℕ)
    (k : Kind) (c : ℚ) (hc : (c : ℝ) ∈ k.interior N d)
    (out : ∀ n, ((c : ℝ) : EReal) ∉ Probabilities.sharp k (n+1))
    (eq : ∀ n, S (n+s) = powerEvent k m (fun u _ => u ∈ Probabilities.sharp k (n+2))) :
    ¬MLRandom 0 sequenceVolume (fun i => μ.real (S i)) := by
  let T : Set (Phase (Fin N) d) := powerEvent k m
    (fun u v => u = (c : ℝ) ∧ v = (c : ℝ))
  have := h.prob
  have claim := ha h k _ hc
  have hT : μ.real Tᶜ < 1 := by
    rw [measureReal_compl claim.2.1, probReal_univ, sub_lt_self_iff]
    exact claim.2.2.1.mpr (by effective)
  apply nonrandom hT s
  intro n
  rw [eq]
  refine measureReal_mono ?_
  intro z hz hz'
  exact out (n+1) (hz'.2.1 ▸ hz.2)

public theorem AtomsOfPowers.nonrandom_five (ha : AtomsOfPowers)
    (h : VariableExperiment m lev μ)
    (hN : 5 ≤ N) :
    ¬MLRandom 0 sequenceVolume (fun i => μ.real (fiveEvent m i)) := by
  refine nonrandom_power ha h _ 2 .super (9/8) ?_ ?_ (fun _ => rfl)
  · rw [Kind.interior, One.superInterior, ite_eq_right hN.not_gt]
    split <;> norm_num [mem_Ioo, mem_Ioi]
  · intro n hx
    have := EReal.coe_lt_coe_iff.mp ((Remainder.sharp_ranges n).2 hx).2
    norm_num at this

public theorem AtomsOfPowers.nonrandom_six (ha : AtomsOfPowers)
    (h : VariableExperiment m lev μ)
    (hN : 6 ≤ N) :
    ¬MLRandom 0 sequenceVolume (fun i => μ.real (sixEvent m i)) := by
  refine nonrandom_power ha h _ 5 .expl (7/2) ?_ ?_ (fun _ => rfl)
  · rw [Kind.interior, One.explInterior, ite_eq_right hN.not_gt]
    split <;> norm_num [mem_Ioi]
  · intro n hx
    have := (EReal.coe_le_coe_iff (x := 4)).mp ((Remainder.sharp_ranges n).1 hx).1
    norm_num at this

/-! ## Algebraic independence of random tuples -/

variable {n : ℕ} {o : Oracle}

/-- Fubini proof of nullity, slicing by lines through one nonzero value. -/
lemma ae_analytic {f : (Fin n → ℝ) → ℝ} (hf : ∀ x, AnalyticAt ℝ f x)
    {a : Fin n → ℝ} (ha : f a ≠ 0) :
    ∀ᵐ x ∂volume, f x ≠ 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have h : ∀ᵐ t : ℝ ∂volume, ∀ᵐ x ∂volume, f (a + t • x) ≠ 0 := by
    rw [Measure.ae_ae_comm]
    · refine .of_forall fun x => ?_
      have hl : AnalyticOnNhd ℝ (fun t : ℝ => f (a + t • x)) univ :=
        fun _ _ => (hf _).comp (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      rcases hl.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hz | hn
      · exact False.elim (ha (by simpa using hz (mem_univ 0)))
      · rw [← Measure.restrict_univ (μ := volume)]
        exact ae_restrict_le_codiscreteWithin MeasurableSet.univ hn
    · exact (isOpen_ne_fun (hc.comp (continuous_const.add
        (continuous_fst.smul continuous_snd))) continuous_const).measurableSet
  obtain ⟨t, ht, hx⟩ := ((show ∀ᵐ t : ℝ ∂volume, t ≠ 0 by simp [ae_iff]).and h).exists
  have htx := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ht)).ae hx
  simpa only [smul_inv_smul₀ ht, add_neg_cancel_left] using
    (quasiMeasurePreserving_add_left volume (-a)).ae htx

/-- Random tuple avoids a null zero set, searching for a threshold as
in "Random finite vectors and a nonrandom sequence". -/
lemma avoids_zero {x : Fin n → ℝ} (hr : MLRandom o volume x)
    (hx : ∀ i, x i ∈ Ioo 0 1) {f : (Fin n → ℝ) → ℝ} (cf : Comp o f)
    (hn : ∀ᵐ y ∂volume, f y ≠ 0) : f x ≠ 0 := by
  let U : Set (Fin n → ℝ) := univ.pi fun _ => Ioo 0 1
  have vol : volume U = 1 := by
    simp only [U, volume_pi_pi, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]
  have cu : Comp o U := by
    rw [show U = {y | ∀ i, 0 < y i ∧ y i < 1} by ext; exact mem_univ_pi]
    effective
  let V (k : ℕ) := {y ∈ U | (1/2)^k < |f y|}
  have cv : Comp o V := by unfold V; effective; intro; norm_num
  have mv : Monotone V := fun _ _ h _ hy => ⟨hy.1,
    (pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1/2 from one_half_pos.le) one_half_lt_one.le h).trans_lt hy.2⟩
  have all : volume (⋃ k, V k) = 1 := by
    refine Eq.trans (measure_congr ?_) vol
    filter_upwards [hn] with y hy
    apply propext
    rw [mem_iUnion]
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr hy) one_half_lt_one
    exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨k, h, hk⟩⟩
  have cvl := (Comp.volume_fin_real (o := o)).const.lower_measure cv
  have test : Comp o (fun i k : ℕ => 1 < volume (V k) + 2⁻¹ ^ i) := by effective
  obtain ⟨k, ck, hk⟩ := test.search (fun i => by
    have ht := tendsto_measure_iUnion_atTop (μ := volume) mv
    rw [all] at ht
    have lt : (1 : ℝ≥0∞) < 1 + 2⁻¹ ^ i :=
      ENNReal.lt_add_right (by simp) (pow_ne_zero _ (by simp))
    exact ((ht.add_const _).eventually (lt_mem_nhds lt)).exists)
  let G (i) := {y ∈ U | |f y| < (1/2)^k i}
  have cg : Comp o G := by unfold G; effective; intro; norm_num
  have bound (i) : volume (G i) ≤ 2⁻¹ ^ i := by
    have le : volume (V (k i)) + volume (G i) ≤ 1 := by
      have d : Disjoint (V (k i)) (G i) := disjoint_left.mpr fun _ h h' => h.2.asymm h'.2
      rw [← measure_union d (cg.app (Disc.comp i)).isOpen.measurableSet, ← vol]
      exact measure_mono (union_subset (fun _ h => h.1) (fun _ h => h.1))
    exact (lt_of_add_lt_add_left (le.trans_lt (hk i))).le
  obtain ⟨i, hi⟩ := hr G cg bound
  exact fun eq => hi ⟨fun i _ => hx i, by rw [eq, abs_zero]; positivity⟩

/-- Subfield of computable reals relative to the oracle. -/
@[expose] public def computedField (o : Oracle) : Subfield ℝ where
  carrier := {x | Comp o x}
  zero_mem' := by change Comp o (0 : ℝ); effective
  one_mem' := by change Comp o (1 : ℝ); effective
  add_mem' := by simp only [mem_ofPred]; intros; effective
  mul_mem' := by simp only [mem_ofPred]; intros; effective
  neg_mem' := by simp only [mem_ofPred]; intros; effective
  inv_mem' := by
    simp only [mem_ofPred]
    intro x hx
    by_cases e : x = 0
    · rw [e, inv_zero]
      effective
    effective
    exact fun _ => e

lemma polynomial (p : MvPolynomial (Fin n) (computedField o)) :
    Comp o (fun x : Fin n → ℝ => MvPolynomial.aeval x p) ∧
      (∀ y, AnalyticAt ℝ (fun x : Fin n → ℝ => MvPolynomial.aeval x p) y) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ca : Comp o (a : ℝ) := a.property
    simp only [MvPolynomial.aeval_C]
    exact ⟨ca.const, fun _ => analyticAt_const⟩
  | add p q hp hq =>
    obtain ⟨cp, ap⟩ := hp
    obtain ⟨cq, aq⟩ := hq
    simp only [map_add]
    exact ⟨by effective, fun _ => (ap _).add (aq _)⟩
  | mul_X p i hp =>
    obtain ⟨cp, ap⟩ := hp
    simp only [map_mul, MvPolynomial.aeval_X]
    let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact ⟨by effective, fun _ => (ap _).mul (L.analyticAt _)⟩

/-- Random tuple in the open unit cube: algebraically independent over
the computable field (cf. "Random finite vectors and a nonrandom sequence"). -/
public theorem MLRandom.algebraicIndependent {x : Fin n → ℝ}
    (hr : MLRandom o volume x) (hx : ∀ i, x i ∈ Ioo 0 1) :
    AlgebraicIndependent (computedField o) x := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  apply MvPolynomial.map_injective (algebraMap _ ℝ) Subtype.val_injective
  apply MvPolynomial.funext
  intro a
  rw [map_zero, map_zero, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  obtain ⟨cf, hf⟩ := polynomial p
  exact of_not_not fun ha => avoids_zero hr hx cf (ae_analytic hf ha) hp

public theorem RandomProbabilities.alg_five (hp : RandomProbabilities)
    (h : VariableExperiment m lev μ)
    (hN : 5 ≤ N) (r : Fin n → ℕ) (hr : Function.Injective r) :
    AlgebraicIndependent (computedField (massOracle m)) (fun i => μ.real (fiveEvent m (r i))) :=
  ((hp.five h hN).2 _ hr).algebraicIndependent fun _ => ((hp.five h hN).1 _).2.1

public theorem RandomProbabilities.alg_six (hp : RandomProbabilities)
    (h : VariableExperiment m lev μ)
    (hN : 6 ≤ N) (r : Fin n → ℕ) (hr : Function.Injective r) :
    AlgebraicIndependent (computedField (massOracle m)) (fun i => μ.real (sixEvent m (r i))) :=
  ((hp.six h hN).2 _ hr).algebraicIndependent fun _ => ((hp.six h hN).1 _).2.1

end OAI.MathematicalPhysics.NewtonianGravity.Four
