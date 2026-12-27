module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Mosaic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy.Studio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs.Code
import Mathlib.Probability.Independence.Integration

/-!
# Gaussian readings

Register-and-reading data needed for the energy argument. A session
fixes the incidence-side object and string space (active + inactive).
It provides both the arena (for transport) and readings as scores (with
pairing, to check the energy gap). In particular each encoding gets
its apartment: ordinary Gaussian variables representing the digit
scores, with process addition, min and max realized by flag operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy
open P2 SharedCat Obs MeasureTheory

/-- Masked sum on Gaussian coordinates. -/
def part {ι : Type} (s : Finset ι) (x : ι → ℝ) : ℝ := ∑ i ∈ s, x i

@[fun_prop] lemma part_meas {ι : Type} (s : Finset ι) : Measurable (part s) := by
  unfold part; fun_prop

abbrev iid (ι : Type) [Fintype ι] (v : ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun _ => Gaussian.law v

/-- One-way list loss for pairings; a is list log divided by n log q. -/
def loss (V a : ℝ) := a + √a * √(V + a)

def charge (q : ℕ) (n : ℝ) (d : ℕ) := Real.log d / (Real.log q * n)

/-- Y is the digit factor (register), Z the common domain on
which readings are played. -/
structure Session (X : Type*) [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    (α β : Type) (q : ℕ) (n V : ℝ) extends Plane X where
  q_min : 2 ≤ q
  n_pos : 0 < n
  mosaic : Mosaic toPlane
  digit : Obs (α × β) → Score Y
  variance : Obs (α × β) → ℝ
  var_pos (o) : 0 ≤ variance o
  var_le (o) : variance o ≤ V
  var_digits {o : Obs (α × β)} {k} (ho : o.Digits q k) : variance o = k / n
  law (o) : (digit o).law = Gaussian.law (variance o)
  list_pair {o p : Obs (α × β)} {d} (h : o.ListBound p d) :
    |(digit o).inner (digit p) - variance o| ≤ loss V (charge q n d)
  mutual_list {o p : Obs (α × β)} {d} (h₁ : o.ListBound p d) (h₂ : p.ListBound o d) :
    (digit o).d₂ (digit p) ≤ 2 * √(charge q n d)
  permY (e : Equiv.Perm (α × β)) : Y ≃o Y
  permZ (e : Equiv.Perm (α × β)) : Z ≃o Z
  perm_level (e o a) : permY e ((digit o).level a) = (digit (o.comap e)).level a
  perm_size (e z) : size (permZ e z) = size z
  perm_block (e x y) : permZ e (toPlane.block x y) = toPlane.block x (permY e y)
  flat {ι : Type} [Fintype ι] (e : DigitCode α ι q) : Studio Y (iid ι (1 / n))
  flat_part {ι : Type} [Fintype ι] (e : DigitCode α ι q) (s : Finset ι) :
    (flat e).flag (part s) = digit (ofCode e s).fst

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
    {α β : Type} {q d : ℕ} {n V h : ℝ}

lemma log_nat_nonneg (d : ℕ) : 0 ≤ Real.log d := by
  cases d with
  | zero => simp
  | succ d => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos d)

lemma charge_nonneg (hn : 0 < n) : 0 ≤ charge q n d :=
  div_nonneg (log_nat_nonneg _) (mul_nonneg (log_nat_nonneg _) hn.le)

lemma loss_nonneg (V) {a} (ha : 0 ≤ a) : 0 ≤ loss V a := by unfold loss; positivity

namespace Session
variable (R : Session X α β q n V)

include R in
lemma v_nonneg : 0 ≤ V := (R.var_pos .full).trans (R.var_le _)

theorem digit_l2 (o) : (R.digit o).L2 := by
  rw [Score.L2, R.law]; exact Gaussian.memLp

theorem clip_trace {h} (hh : 0 ≤ h) (o) :
    (clip h (R.digit o)).trace = 0 := by
  rw [Score.trace, law_clip, R.law, integral_map (by fun_prop) (by fun_prop)]
  exact Gaussian.integral_clip hh

theorem clip_l2 (h o) : (clip h (R.digit o)).L2 :=
  ((R.digit_l2 o).inf (Score.L2.const _)).sup (Score.L2.const _)

private theorem clip_d₁ (h o p) :
    (clip h (R.digit o)).d₁ (clip h (R.digit p)) ≤ (R.digit o).d₂ (R.digit p) := by
  have ho := (R.digit_l2 o).l1
  have hp := (R.digit_l2 p).l1
  apply (Score.d₁_sup (ho.inf (Score.L1.const h)) (hp.inf (Score.L1.const h))
    (Score.L1.const _)).trans
  apply (Score.d₁_inf ho hp (Score.L1.const h)).trans
  apply le_of_sq_le_sq _ (Score.d₂_nonneg ..)
  simpa [R.topY] using Score.d₁_sq_le (R.digit_l2 o) (R.digit_l2 p)

abbrev arena : Arena X (α × β) n where
  toPlane := R.toPlane
  level h o := (clip h (R.digit o)).level
  level_antitone _ _ := Score.antitone _
  level_int h hh o := by
    have e := Score.trace_interval (show -h ≤ h by linarith)
      (le_clip (R.digit o) h) (clip_le (R.digit o) hh)
    rw [R.topY, R.clip_trace hh] at e
    linarith
  level_error h hh o p d ho hp := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have h₁ := R.clip_d₁ h o p
    apply (setIntegral_le_integral
      (Score.integrable_gap (R.clip_l2 h o).l1 (R.clip_l2 h p).l1)
      (Filter.Eventually.of_forall fun _ => dist_nonneg)).trans
    apply h₁.trans
    apply (R.mutual_list ho hp).trans
    rw [charge, div_div]
    have hq := R.q_min
    have hn := R.n_pos
    have hd := log_nat_nonneg d
    gcongr
    exact_mod_cast hq
  action := R.permZ
  action_size := R.perm_size
  action_block e x h o a := by
    simp only [R.perm_block, clip, Score.level_sup, Score.level_inf, Score.level_const,
      map_sup, map_inf, R.perm_level]
    split_ifs <;> simp

theorem level_eq (h o) : R.arena.level h o = (clip h (R.digit o)).level := rfl

lemma clip_pair (hh : 0 < h) (o p) :
    |(clip h (R.digit o)).inner (clip h (R.digit p)) - (R.digit o).inner (R.digit p)| ≤
      tail V h :=
  clip_pair_error _ _ hh (R.var_pos _) (R.var_pos _) (R.var_le _) (R.var_le _)
    (R.law _) (R.law _)

variable {I : Type} [Fintype I]

def read (h) (K : I → X) (o : I → Obs (α × β)) :=
  R.mosaic.play h K fun i => clip h (R.digit (o i))

lemma box (hh : 0 ≤ h) (K : I → X) (o) : Box h (R.read h K o) :=
  R.mosaic.box hh K fun _ => clip_box _ hh

lemma trace (hh : 0 ≤ h) (K : I → X) (o) :
    |(R.read h K o).trace| ≤ h * deficit K := by
  simpa [read, R.clip_trace hh] using R.mosaic.trace hh K
    (fun i => clip_box (R.digit (o i)) hh)

lemma levels (h) (K : I → X) (o) (t) :
    (R.read h K o).level t = if t ≤ h then R.arena.reading h K o t else ⊥ :=
  R.mosaic.levels ..

lemma reads (hh : 0 ≤ h) {K : I → X} (hk : Finset.univ.inf K = ⊥) (o) :
    (R.read h K o).level = R.arena.reading h K o :=
  funext fun t => R.mosaic.levels_eq hk (fun _ => clip_box _ hh) t

end Session

/-! ## Coordinates -/

section
open ProbabilityTheory

variable {ι : Type} [Fintype ι] {v : ℝ}

lemma iid_eval (i : ι) :
    MeasurePreserving (fun x => x i) (iid ι v) (Gaussian.law v) :=
  measurePreserving_eval _ _

lemma iid_mem (i : ι) : MemLp (fun x => x i) 2 (iid ι v) :=
  Gaussian.memLp.comp_measurePreserving (iid_eval i)

lemma part_mem (s : Finset ι) : MemLp (part s) 2 (iid ι v) :=
  memLp_finsetSum s fun i _ => iid_mem i

variable [DecidableEq ι]

lemma iid_mul (hv : 0 ≤ v) (i j : ι) :
    ∫ x, x i * x j ∂iid ι v = if i = j then v else 0 := by
  by_cases h : i = j
  · subst j
    have hv' := Gaussian.second hv
    rw [← (iid_eval i).map_eq, integral_map (iid_eval (v := v) i).measurable.aemeasurable
      (by fun_prop)] at hv'
    simpa [sq] using hv'
  · have ind : iIndepFun (fun i x => x i) (iid ι v) :=
      iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
    rw [(ind.indepFun h).integral_fun_mul_eq_mul_integral
      (iid_mem i).aestronglyMeasurable (iid_mem j).aestronglyMeasurable, _root_.ite_eq_right h]
    apply mul_eq_zero_of_left
    have uz : ∫ x, x ∂Gaussian.law v = 0 := by simp [Gaussian.law]
    rwa [← (iid_eval i).map_eq, integral_map (iid_eval (v := v) i).measurable.aemeasurable
      (by fun_prop)] at uz

lemma part_mul (hv : 0 ≤ v) (s t : Finset ι) :
    ∫ x, part s x * part t x ∂iid ι v = (s ∩ t).card * v := by
  have step (i : ι) :
      ∫ x, x i * part t x ∂iid ι v = if i ∈ t then v else 0 := by
    simp_rw [part, Finset.mul_sum]
    rw [integral_finsetSum _ (fun j _ => by exact (iid_mem i).integrable_mul (iid_mem j))]
    simp [iid_mul hv]
  change ∫ x : ι → ℝ, (∑ i ∈ s, x i) * _ ∂_ = _
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => by exact (iid_mem i).integrable_mul (part_mem t))]
  simp_rw [step]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul]

lemma Session.overlap (R : Session X α β q n V)
    (e : DigitCode α ι q) (s t : Finset ι) :
    (R.digit (ofCode e s).fst).inner (R.digit (ofCode e t).fst) = (s ∩ t).card / n := by
  have hn := R.n_pos
  rw [← R.flat_part, ← R.flat_part, Studio.inner _ (part_meas _) (part_meas _),
    part_mul (by positivity), mul_one_div]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Energy
