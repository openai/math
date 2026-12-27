module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.House.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Average
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WeilDegree

/-!
# Local continuity budgets: raw profiles

Charge the excess against the Y duration, with thickness **in X units**
on each relative label (as in Toll).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.CategoryTheory CategoryTheory Limits MeasureTheory Filter
open scoped Topology ENNReal

namespace BSD.P3.Timepiece.Escapement.House
open P2 SharedCat
open scoped Cut
variable {p : Nat.Primes} {I : Type}

variable (X Y : Fob p)
open WeilGroup

def reelAt (ψ : Phase p) (z : TimeAxis) : WeilGroup p :=
  ((X.smul_eq_iff Y (z • ψ) ψ z).mp rfl).choose

private lemma reelAt_eq (ψ : Phase p) (z : TimeAxis) :
    X.rep (z • ψ) * deck (reelAt X Y ψ z) / Y.rep ψ = z :=
  ((X.smul_eq_iff Y (z • ψ) ψ z).mp rfl).choose_spec.symm

/-- Effective profile in raw incidence coordinates; Y phase, X units.
Also defined for signed profiles. -/
def raw (f : Prof p) (ψ : Phase p) (z : TimeAxis) : ℝ :=
  outProf f (reelAt X Y ψ z) / (X.rep (z • ψ)).R

lemma raw_strength (f : Prof p) (φ ψ : Phase p) (w : WeilGroup p) :
    (X.rep φ).R * raw X Y f ψ (X.rep φ * deck w / Y.rep ψ) = outProf f w := by
  have e := reelAt_eq X Y ψ (X.rep φ * deck w / Y.rep ψ)
  rw [X.wind_smul] at e
  rw [raw, X.wind_smul, mul_div_cancel₀ _ (X.rep φ).R_ne_zero,
    deck_injective (mul_left_cancel (div_left_inj.mp e))]

lemma raw_zero (ψ z) : raw X Y 0 ψ z = 0 := by simp [raw]

lemma raw_add (f g : Prof p) (ψ z) :
    raw X Y (f+g) ψ z = raw X Y f ψ z + raw X Y g ψ z := by simp [raw, add_div]

lemma raw_smul (a : ℝ) (f : Prof p) (ψ z) :
    raw X Y (a • f) ψ z = a * raw X Y f ψ z := by simp [raw, mul_div_assoc]

lemma raw_nonneg {f} (hf : 0 ≤ f) (ψ z) : 0 ≤ raw X Y f ψ z :=
  div_nonneg (outProf_nonneg hf _) (TimeType.R_pos _).le

lemma measurable_raw (f : Prof p) :
    Measurable fun t : Phase p × TimeAxis => raw X Y f t.1 t.2 := by
  classical
  have out : Measurable (outProf f) :=
    Measurable.dite f.continuous.measurable measurable_const inert.isOpen.measurableSet
  have reel : Measurable fun t : Phase p × TimeAxis => reelAt X Y t.1 t.2 := by
    rw [← deck_isClosedEmbedding.measurableEmbedding.measurable_comp_iff]
    have e (ψ z) :
        deck (reelAt X Y ψ z) = (X.rep (z • ψ))⁻¹ * (z * Y.rep ψ) :=
      eq_inv_mul_iff_mul_eq.mpr (div_eq_iff_eq_mul.mp (reelAt_eq ..))
    simp only [Function.comp_def, e]
    fun_prop
  exact (out.comp reel).div (by unfold TimeType.R; fun_prop)

abbrev Canvas (p : Nat.Primes) := Phase p → TimeAxis → ℝ≥0∞

def flood (f : Prof p) : Canvas p := fun ψ z => ENNReal.ofReal (raw X Y f ψ z)

lemma measurable_flood (f : Prof p) (ψ) : Measurable (flood X Y f ψ) :=
  ((measurable_raw X Y f).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal

open Phase

lemma flood_total {f : Prof p} (hf : 0 ≤ f) (ψ : Phase p) :
    ∫⁻ z, flood X Y f ψ z = ENNReal.ofReal (X.weight * wd f) := by
  rw [X.passage Y ψ (measurable_flood ..), ENNReal.ofReal_mul X.weight_pos.le, Fob.weight,
    ofReal_integral_eq_lintegral_ofReal (X.dot_memLp.integrable le_top)
      (.of_forall fun φ => (X.dot_pos φ).le),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun φ => ?_
  have width : ∫⁻ w, ENNReal.ofReal (outProf f w) = ENNReal.ofReal (wd f) := by
    rw [inert.lintegral_veil _ (fun w hw => by simp [outProf_of_notMem _ hw]),
      wd_apply, ofReal_integral_eq_lintegral_ofReal f.int (.of_forall hf)]
    simp
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← width,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun w => ?_
  rw [← raw_strength X Y f φ ψ, ENNReal.ofReal_mul (TimeType.R_pos _).le, ← mul_assoc,
    ← ENNReal.ofReal_mul (X.dot_pos φ).le, Fob.dot, div_mul_cancel₀ _ (TimeType.R_ne_zero _)]
  rfl

private lemma msweeps {U : Set (Phase p)} (hU : MeasurableSet U) (ψ : Phase p) :
    MeasurableSet {z : TimeAxis | z • ψ ∈ U} := hU.preimage (by fun_prop)

def paintCost (U V : Set (Phase p)) (d : Duration p) (h : Canvas p) : ℝ≥0∞ :=
  ∫⁻ ψ in V, (∫⁻ z in {z : TimeAxis | z • ψ ∈ U}, h ψ z) * ENNReal.ofReal (d ψ)

variable (R : Realization) (c : Nat.Primes) (n : ℕ)
variable [Fintype I] [LinearOrder I]
variable (s : State p I) (i j : I) (U V : Set (Phase p))

def seats : ℝ :=
  price R c n I * ∏ k ∈ (Finset.univ.erase i).erase j, mass (s.rim k).depth

/-- One-edge bound on an error with budget field h (in raw thickness units). -/
def bill (h : Canvas p) : ℝ≥0∞ :=
  ENNReal.ofReal (seats R c n s i j) * paintCost U V (s.rim j).depth h

def weight : ℝ := seats R c n s i j * X.weight * mass (s.rim j).depth

lemma seats_nonneg : 0 ≤ seats R c n s i j :=
  mul_nonneg (price_nonneg ..)
    (Finset.prod_nonneg fun _ _ => map_nonneg _ (Rim.nonneg _))

lemma weight_nonneg : 0 ≤ weight X R c n s i j :=
  mul_nonneg (mul_nonneg (seats_nonneg ..) X.weight_pos.le) (map_nonneg _ (Rim.nonneg _))

lemma bill_zero : bill R c n s i j U V 0 = 0 := by simp [bill, paintCost]

lemma bill_add_flood (h : Canvas p) {f : Prof p} (hf : 0 ≤ f) :
    bill R c n s i j U V (h + flood X Y f) ≤
      bill R c n s i j U V h + ENNReal.ofReal (weight X R c n s i j * wd f) := by
  rw [weight, mul_right_comm _ _ (wd f), mul_assoc (seats ..), mul_assoc,
    ENNReal.ofReal_mul (seats_nonneg ..), bill, bill, ← mul_add]
  gcongr
  rw [paintCost, paintCost, ENNReal.ofReal_mul (mul_nonneg X.weight_pos.le (wd_nonneg hf)),
    Duration.mass_eq, ofReal_integral_eq_lintegral_ofReal (Duration.integrable _)
      (Duration.nonneg_iff.mp (Rim.nonneg _)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (add_le_add le_rfl (setLIntegral_le_lintegral V _))
  rw [← lintegral_add_right _ ((Duration.measurable _).ennreal_ofReal.const_mul _)]
  refine lintegral_mono fun ψ => ?_
  rw [← add_mul]
  simp only [Pi.add_apply]
  rw [lintegral_add_right _ (measurable_flood ..), ← flood_total X Y hf ψ]
  exact mul_le_mul_left (add_le_add le_rfl (setLIntegral_le_lintegral ..)) _

private lemma sweep_parts {U} (hU : MeasurableSet U) (b : Buckets p)
    (ψ : Phase p) (h : Canvas p) :
    ∑ a, ∫⁻ z in {z : TimeAxis | z • ψ ∈ U ∩ b.bin a}, h ψ z =
      ∫⁻ z in {z : TimeAxis | z • ψ ∈ U}, h ψ z := by
  rw [← tsum_fintype (L := .unconditional _), ← lintegral_iUnion]
  · simp_rw [mem_inter_iff, _root_.Set.ofPred_and]
    rw [← inter_iUnion]
    have : (⋃ a, {z : TimeAxis | z • ψ ∈ b.bin a}) = univ := by
      apply eq_univ_of_forall
      intro z
      simpa [mem_iUnion] using b.curtain.cover.ge (mem_univ (z • ψ))
    rw [this, inter_univ]
  · exact fun _ => msweeps (hU.inter (b.curtain.measurable _)) ψ
  · exact fun _ _ h => disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp (b.curtain.disjoint h) hx.2 hy.2

private lemma sum_lintegral_le {α J : Type} [MeasurableSpace α] {μ : Measure α}
    (S : Finset J) (f : J → α → ℝ≥0∞) :
    ∑ j ∈ S, ∫⁻ x, f j x ∂μ ≤ ∫⁻ x, ∑ j ∈ S, f j x ∂μ := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert j S hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add ..)

variable {s i j U V}

private lemma west_sum (hU : MeasurableSet U) (b : Buckets p) (d) (h : Canvas p) :
    ∑ a, paintCost (U ∩ b.bin a) V d h ≤ paintCost U V d h := by
  unfold paintCost
  refine (sum_lintegral_le ..).trans_eq (lintegral_congr fun ψ => ?_)
  rw [← Finset.sum_mul, sweep_parts hU]

private lemma east_sum (hV : MeasurableSet V) (b : Buckets p) (d) (h : Canvas p) :
    ∑ a, paintCost U (V ∩ b.bin a) d h = paintCost U V d h := by
  unfold paintCost
  rw [← tsum_fintype (L := .unconditional _), ← lintegral_iUnion, ← inter_iUnion, b.curtain.cover, inter_univ]
  · exact fun _ => hV.inter (b.curtain.measurable _)
  · exact fun _ _ h => (b.curtain.disjoint h).mono inter_subset_right inter_subset_right

private lemma bill_pane (W Z) (h : Canvas p) :
    bill R c n (s.pane i j W Z) i j U V h ≤ bill R c n s i j U V h := by
  have seats_eq : seats R c n (s.pane i j W Z) i j = seats R c n s i j := by
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun k hk => ?_)
    simp only [Finset.mem_erase] at hk
    rw [s.rim_pane _ _ _ _ hk.2.1 hk.1]
  rw [bill, bill, seats_eq]
  refine mul_le_mul_right (lintegral_mono_ae ?_) _
  filter_upwards [ae_restrict_of_ae (Duration.le_iff.mp (s.depth_pane_le i j W Z j))] with ψ hψ
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hψ) _

abbrev Grid.left (g : Grid p) (k : g.Cell) := g.west.bin k.1
abbrev Grid.right (g : Grid p) (k : g.Cell) := g.east.bin k.2
abbrev Grid.pane (g : Grid p) (s : State p I) (i j : I) (k : g.Cell) :=
  s.pane i j (g.left k) (g.right k)

lemma bill_parts (hs : Scene s i j U V) (g : Grid p) (h : Canvas p) :
    ∑ k, bill R c n (g.pane s i j k) i j (U ∩ g.left k) (V ∩ g.right k) h ≤
      bill R c n s i j U V h := by
  refine (Finset.sum_le_sum fun k _ => bill_pane ..).trans ?_
  simp only [bill, ← Finset.mul_sum, Fintype.sum_prod_type, Grid.left, Grid.right, east_sum hs.my]
  exact mul_le_mul_right (west_sum hs.mx ..) _

lemma bill_joint (hs : Scene s i j U V) (l r h : Canvas p)
    (bound : ∀ ψ ∈ V, ∀ z : TimeAxis, z • ψ ∈ U → l ψ z + r ψ z ≤ h ψ z) :
    bill R c n s i j U V l + bill R c n s i j U V r ≤ bill R c n s i j U V h := by
  rw [bill, bill, bill, ← mul_add]
  refine mul_le_mul_right ((le_lintegral_add ..).trans (setLIntegral_mono' hs.my fun ψ hy => ?_)) _
  rw [← add_mul]
  exact mul_le_mul_left ((le_lintegral_add ..).trans
    (setLIntegral_mono' (hs.mx.preimage (by fun_prop)) (bound ψ hy))) _

end BSD.P3.Timepiece.Escapement.House

end OAI.NumberTheory.BirchSwinnertonDyer
