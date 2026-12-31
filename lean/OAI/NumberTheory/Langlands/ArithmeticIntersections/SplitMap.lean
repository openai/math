module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.SubMeasure

/-! # Pullback of profiles to split kernels -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Split

variable {G C : Type} [Group G] [TopologicalSpace G] [Group C] [TopologicalSpace C]
variable (H : OpenSubgroup G) (φ : H →ₜ* C)

open Classical in
/-- Retract the open subgroup by sending the complement to 1. -/
def back (g : G) : H := if h : g ∈ H then ⟨g, h⟩ else 1

lemma coe_back {g : G} (h : g ∈ H) : (back H g : G) = g := by simp [back, h]

@[simp]
lemma back_coe (g : H) : back H (g : G) = g := Subtype.ext (coe_back H g.property)

/-- Split motion. -/
def proj (g : G) : C := φ (back H g)

/-- Split motion, including time. -/
def send (z : TimeGroup G) : TimeGroup C := (z.1, proj H φ z.2)

lemma send_incl (z : TimeGroup H) : send H φ (incl H z) = TimeGroup.map φ z := by
  simp [send, proj, TimeGroup.map]

/-- Split lift of test functions, including normalization. -/
def liftTest (f : TimeGroup C → ℝ) (z : TimeGroup G) : ℝ :=
  (Prod.snd ⁻¹' (H : Set G)).indicator (fun z => H.index * f (send H φ z)) z

lemma liftTest_pos (f : TimeGroup C → ℝ) {z : TimeGroup G} (hz : z.2 ∈ H) :
    liftTest H φ f z = H.index * f (send H φ z) :=
  by apply Set.indicator_of_mem; exact hz

lemma liftTest_neg (f : TimeGroup C → ℝ) {z : TimeGroup G} (hz : z.2 ∉ H) :
    liftTest H φ f z = 0 :=
  by apply Set.indicator_of_notMem; exact hz

variable [IsTopologicalGroup G]

lemma continuous_back : Continuous (back H) := by
  classical
  have e : (Subtype.val ∘ back H) = (H : Set G).piecewise id (fun _ => 1) := by
    ext g
    simp [back, Set.piecewise]
    split <;> simp_all
  apply continuous_induced_rng.2
  rw [e]
  exact continuous_id.piecewise (by simp [H.isClopen.frontier_eq]) continuous_const

lemma continuous_proj : Continuous (proj H φ) := φ.continuous.comp (continuous_back H)

lemma continuous_send : Continuous (send H φ) :=
  continuous_fst.prodMk ((continuous_proj H φ).comp continuous_snd)

lemma continuous_liftTest {f : TimeGroup C → ℝ} (hf : Continuous f) :
    Continuous (liftTest H φ f) :=
  (continuous_const.mul (hf.comp (continuous_send H φ))).indicator
    (by simp [(H.isClopen.preimage continuous_snd).frontier_eq])

end Split

/-- Compact support after any time-preserving map. -/
lemma compactSupport_time {G C : Type} [TopologicalSpace G] [TopologicalSpace C] [CompactSpace G] [R1Space G]
    (q : TimeGroup G → TimeGroup C) (hq : ∀ z, (q z).1 = z.1)
    {f : TimeGroup C → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (f ∘ q) :=
  .of_support_subset_isCompact ((hf.image continuous_fst).prod isCompact_univ)
    (fun z hz => ⟨⟨_, subset_closure (s := Function.support f) hz, hq z⟩, Set.mem_univ _⟩)

namespace Split

open Analysis.Langlands

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [Group C]
variable (H : OpenSubgroup G) (φ : H →ₜ* C)

lemma signal_liftTest {f : TimeGroup C → ℝ} (hf : IsSignal f) :
    IsSignal (liftTest H φ f) :=
  ((hf.comp (continuous_send H φ).measurable
    (compactSupport_time (send H φ) (fun _ => rfl) hf.hasCompactSupport)).const_smul (H.index : ℝ)).indicator
    (measurable_snd H.isOpen.measurableSet)

/-- Split pullback of a profile. -/
def lift (f : Profile C) : Profile G where
  toFun := liftTest H φ f
  isSignal := signal_liftTest H φ f.isSignal
  nonneg := fun z => Set.indicator_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (f.nonneg _)) z

lemma lift_pos (f : Profile C) {z : TimeGroup G} (hz : z.2 ∈ H) :
    lift H φ f z = H.index * f (send H φ z) := liftTest_pos H φ f hz

lemma lift_neg (f : Profile C) {z : TimeGroup G} (hz : z.2 ∉ H) :
    lift H φ f z = 0 := liftTest_neg H φ f hz

lemma lift_sup (f g : Profile C) : lift H φ (f ⊔ g) = lift H φ f ⊔ lift H φ g := by
  ext z
  change _ = max (lift H φ f z) (lift H φ g z)
  by_cases h : z.2 ∈ H
  · rw [lift_pos _ _ _ h, lift_pos _ _ _ h, lift_pos _ _ _ h]
    exact mul_max_of_nonneg _ _ (Nat.cast_nonneg _)
  · simp only [lift_neg _ _ _ h, max_self]

omit [MeasurableSpace G] [BorelSpace G] in
lemma one_le_index : (1 : ℝ) ≤ H.index := by
  have : H.toSubgroup.FiniteIndex := _root_.Subgroup.finiteIndex_of_finite_quotient
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (_root_.Subgroup.finiteIndex_iff.1 this)

variable [IsTopologicalGroup C] [CompactSpace C]

lemma integral_liftTest (hφ : Function.Surjective φ) {f : TimeGroup C → ℝ} (hf : Measurable f) :
    ∫ z, liftTest H φ f z ∂kappa G = ∫ z, f z ∂kappa C := by
  have h := kappa_preserving φ hφ
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable,
    ← subMeasure_kappa H, integral_subMeasure, nsmul_eq_mul, ← integral_const_mul]
  congr 1
  funext z
  by_cases hz : z.2 ∈ H
  · rw [liftTest_pos _ _ _ hz]
    obtain ⟨z, rfl⟩ := (mem_range_incl H z).2 hz
    rw [send_incl, extend_incl]
  · rw [liftTest_neg _ _ _ hz, extend_eq_zero _ _ hz, mul_zero]

lemma mass_lift (hφ : Function.Surjective φ) (f : Profile C) :
    (lift H φ f).mass = f.mass := integral_liftTest H φ hφ f.measurable

lemma moment_lift (hφ : Function.Surjective φ) (f : Profile C) :
    (lift H φ f).moment = f.moment := by
  have hm : Measurable fun z : TimeGroup C => Real.exp z.1.toAdd := by
    apply Continuous.measurable
    exact continuous_fst.rexp
  rw [Profile.moment, Profile.moment]
  refine Eq.trans ?_ (integral_liftTest H φ hφ (f := fun z => _ * f z) (hm.mul f.measurable))
  congr 1
  funext z
  by_cases hz : z.2 ∈ H
  · rw [liftTest_pos _ _ _ hz, lift_pos _ _ _ hz]
    exact mul_left_comm ..
  · rw [liftTest_neg _ _ _ hz, lift_neg _ _ _ hz, mul_zero]

end Split

end OAI.NumberTheory.Langlands.ArithmeticIntersections
