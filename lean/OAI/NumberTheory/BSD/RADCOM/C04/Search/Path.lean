module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Tune
public import OAI.NumberTheory.HeckeWeil.M.Walk

/-! Partial walks in the search. Compatibility with HW.M.Walk
and null model for their law. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search
open OAI.NumberTheory.HeckeWeil.M OAI.NumberTheory.HeckeWeil.M.Gauss Set MeasureTheory

variable {ι : Type*}

section Standard
open ProbabilityTheory

def iid (ι : Type*) [Fintype ι] (v : ℝ) : Model ι where
  P := Measure.pi (fun _ => gaussianReal 0 v.toNNReal)
  prob := inferInstance
  normal X := by
    classical
    obtain ⟨a, h⟩ : ∃ a : ι → ℝ, ∀ ω, X ω = ∑ i, a i * ω i := by
      induction X using RV.induction with
      | coord i => exact ⟨fun j => if i = j then 1 else 0, by simp⟩
      | zero => exact ⟨0, by simp⟩
      | add x y i j =>
        obtain ⟨a,h⟩ := i
        obtain ⟨b,k⟩ := j
        exact ⟨a+b, by simp [h,k, add_mul, Finset.sum_add_distrib]⟩
      | smul r x i =>
        obtain ⟨a,h⟩ := i
        exact ⟨fun j => r * a j, by simp [h, mul_assoc, Finset.mul_sum]⟩
    refine .of_mgf X.measurable.aemeasurable (v := ∑ i, (v.toNNReal : ℝ) * a i ^ 2)
      (by positivity) (fun t => ?_)
    simp only [mgf, h, Finset.mul_sum, ← mul_assoc, Real.exp_sum]
    rw [integral_fintype_prod_eq_prod (fun i x => Real.exp (t * a i * x)),
      Finset.sum_mul, Finset.sum_div, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    change mgf id _ (t * a i) = _
    rw [mgf_id_gaussianReal]
    apply congrArg Real.exp
    ring

lemma iid_cov [Fintype ι] [DecidableEq ι] {v : ℝ} (hv : 0 ≤ v) (i j : ι) :
    (iid ι v).c (coord i) (coord j) = if i = j then v else 0 := by
  split
  · next e =>
      subst j
      rw [← Model.variance_eq]
      change Var[id ∘ Function.eval i; Measure.pi (fun _ => gaussianReal 0 v.toNNReal)] = _
      rw [← variance_map aemeasurable_id (measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval _ _).map_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hv]
  · next e =>
      have h : iIndepFun (fun i ω => coord i ω) (iid ι v).P :=
        iIndepFun_pi (fun _ => aemeasurable_id)
      exact (h.indepFun e).covariance_eq_zero ((iid ι v).L2 _) ((iid ι v).L2 _)

end Standard

abbrev ticks (a : ℕ) := Finset.Icc 1 a
abbrev Tick (a : ℕ) := {q // q ∈ ticks a}
abbrev Duration (g n : ℕ) := Tick (horizon g n)

lemma tick_le {a q : ℕ} (hq : q ∈ ticks a) : q ≤ a := (Finset.mem_Icc.mp hq).2

lemma tick_pos {a q : ℕ} (hq : q ∈ ticks a) : 0 < q := (Finset.mem_Icc.mp hq).1

lemma ticks_mono {a b : ℕ} (h : a ≤ b) : ticks a ⊆ ticks b :=
  Finset.Icc_subset_Icc le_rfl h

structure Route (g n : ℕ) (ι : Type*) where
  info : ℝ
  step : ℕ → RV ι

variable {g n : ℕ}

namespace Route

variable (r : Route g n ι)

def time (q : ℕ) := q * dt g n r.info

def S (q : ℕ) := ∑ t ∈ ticks q, r.step t

def ok (k q : ℕ) : Set (Sample ι) :=
  {ω | r.time q / 2 - η k ≤ r.S q ω}

def pass (k : ℕ) : Set (Sample ι) :=
  {ω | ∀ q ∈ ticks (horizon g n), ω ∈ r.ok k q}

def fail (k a : ℕ) : Set (Sample ι) :=
  {ω | r.S a ω < r.time a / 2 - η k ∧
    ∀ q ∈ ticks (horizon g n), q < a → ω ∈ r.ok k q}

def Coins (M : Model ι) (a : ℕ) : Prop :=
  ∀ i ∈ ticks a, ∀ j ∈ ticks a, M.c (r.step i) (r.step j) =
    if i = j then dt g n r.info else 0

def walk (t : Trial g n r.info) : Walk ι :=
  ⟨horizon g n, horizon_pos .., dt g n r.info, t.dt_pos, r.S⟩

variable {a q k : ℕ} {m : MeasurableSpace (Sample ι)}

lemma miss {ω} (h : ω ∈ r.fail k a) : ω ∉ r.ok k a := h.1.not_ge

lemma meas (p : ∀ i ∈ ticks a, Measurable[m] (r.step i)) :
    Measurable[m] (r.S a) := by
  show Measurable[m] (fun ω => r.S a ω)
  simp only [S, RV.sum_eval]
  exact Finset.measurable_fun_sum _ p

lemma ok_meas (k) (p : ∀ i ∈ ticks a, Measurable[m] (r.step i)) :
    MeasurableSet[m] (r.ok k a) :=
  measurableSet_le measurable_const (r.meas p)

lemma ok_eq (r' : Route g n ι) (k a) (e : r.info = r'.info)
    (same : ∀ i ∈ ticks a, r.step i = r'.step i) : r.ok k a = r'.ok k a := by
  unfold ok S time
  rw [e, Finset.sum_congr rfl same]

lemma pass_meas (k) (p : ∀ i ∈ ticks (horizon g n), Measurable[m] (r.step i)) :
    MeasurableSet[m] (r.pass k) := by
  unfold pass
  simp only [ofPred_forall]
  exact .iInter fun _ => .iInter fun h => r.ok_meas k (fun _ hi =>
    p _ (ticks_mono (tick_le h) hi))

lemma fail_meas (k) (p : ∀ i ∈ ticks a, Measurable[m] (r.step i)) :
    MeasurableSet[m] (r.fail k a) := by
  unfold fail
  simp only [ofPred_and, ofPred_forall]
  exact (measurableSet_lt (r.meas p) measurable_const).inter (.iInter fun _ =>
    .iInter fun _ => .iInter fun h => r.ok_meas k (fun _ hi => p _ (ticks_mono h.le hi)))

variable {r} {M : Model ι}

lemma Coins.mono {b} (c : r.Coins M b) (le : a ≤ b) : r.Coins M a :=
  fun _ hi _ hj => c _ (ticks_mono le hi) _ (ticks_mono le hj)

lemma Coins.cov (c : r.Coins M a) {i j} (ij : i ≤ j) (ja : j ≤ a) :
    M.c (r.S i) (r.S j) = r.time i := by
  unfold S
  rw [Model.c_sum_left]
  simp only [Model.c_sum_right]
  have e (p) (hp : p ∈ ticks i) : ∑ q ∈ ticks j, M.c (r.step p) (r.step q) =
      dt g n r.info := by
    rw [Finset.sum_congr rfl (fun q hq => c p (ticks_mono (ij.trans ja) hp) q (ticks_mono ja hq))]
    simp [ticks_mono ij hp]
  rw [Finset.sum_congr rfl e]
  simp [time, ticks]

lemma Coins.cov_min (c : r.Coins M a) {i j} (ia : i ≤ a) (ja : j ≤ a) :
    M.c (r.S i) (r.S j) = r.time (min i j) := by
  rcases le_total i j with le | le
  · rw [min_eq_left le, c.cov le ja]
  · rw [min_eq_right le, M.symm, c.cov le ia]

lemma Coins.brownian (c : r.Coins M (horizon g n)) (t : Trial g n r.info) :
    (r.walk t).Brownian M :=
  fun _ _ _ hj le => c.cov le (tick_le hj)

/-- Failure probability for a given duration depends only on the law up to it. -/
lemma Coins.fail_eq (c : r.Coins M a) {κ : Type*} {r' : Route g n κ} {N : Model κ}
    (c' : r'.Coins N a) (e : r.info = r'.info) (k) :
    M.P.real (r.fail k a) = N.P.real (r'.fail k a) := by
  let b := fun q => r.time q / 2 - η k
  let f : Set (Sample ℕ) := {ω | ω a < b a ∧
    ∀ q ∈ ticks (horizon g n), q < a → b q ≤ ω q}
  have m : MeasurableSet f := by
    unfold f
    simp only [ofPred_and, ofPred_forall]
    exact (measurableSet_lt (measurable_pi_apply _) measurable_const).inter
      (.iInter fun _ => .iInter fun _ => .iInter fun _ =>
        measurableSet_le measurable_const (measurable_pi_apply _))
  have h := (M.families N (fun q => r.S (min q a)) (fun q => r'.S (min q a)) (fun i j => by
    rw [c.cov_min (min_le_right ..) (min_le_right ..),
      c'.cov_min (min_le_right ..) (min_le_right ..), time, time, e])).measure_mem_eq m
  simpa +contextual only [f,b,preimage,mem_ofPred_eq,min_self,min_eq_left_of_lt, fail, ok,
    time,e,Measure.real] using congrArg ENNReal.toReal h

end Route

section
variable (g n)

def nullRoute (I : ℝ) : Route g n (Duration g n) :=
  ⟨I, fun q => if h : q ∈ ticks (horizon g n) then coord ⟨q,h⟩ else 0⟩

def nullModel (I : ℝ) : Model (Duration g n) := iid _ (dt g n I)

/-- Null mass at specified rejection duration. -/
def ticket (k : ℕ) (I : ℝ) (a : Duration g n) : ℝ :=
  (nullModel g n I).P.real ((nullRoute g n I).fail k a)

end

lemma ticket_nonneg (k : ℕ) (I : ℝ) (a : Duration g n) :
    0 ≤ ticket g n k I a :=
  measureReal_nonneg

lemma Trial.coins {I} (t : Trial g n I) :
    (nullRoute g n I).Coins (nullModel g n I) (horizon g n) := by
  intro i hi j hj
  simp only [nullRoute, nullModel, dite_eq_left hi, dite_eq_left hj, iid_cov t.dt_pos.le,
    Subtype.mk.injEq]

lemma Route.Coins.failure {r : Route g n ι} {M : Model ι} {a : Duration g n}
    (c : r.Coins M a) (t : Trial g n r.info) (k) :
    M.P.real (r.fail k a) = ticket g n k r.info a :=
  c.fail_eq (t.coins.mono (tick_le a.prop)) rfl k

end OAI.NumberTheory.BSD.RADCOM.Find.Search
