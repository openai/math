module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Lebesgue norm estimates for energy arguments

Basic calculus of boundedness and smallness in Lebesgue norms, in
ultrafilter notation. In applications the functions are continuous;
we use the norms on functions, not quotient spaces.

* `Cost`: the two estimates on hyperscalars, bounded for `big`, infinitesimal
  for `tiny`.
* `LP`: bundles eventual Lᵖ with the selected estimate on the norm.
* `dual_test`: to show the L² norm is infinitesimal one may test on
  smooth compactly supported functions in the open set.
* `sobolev`: Sobolev cost control H¹ to L⁴.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Energy

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra MeasureTheory Filter Set
open scoped ENNReal FastInstances FastInstances.Normed

inductive Size
  | big
  | tiny

open Size

abbrev Size.mul : Size → Size → Size
  | tiny, _ => tiny
  | big, b => b

def Cost : Size → Hy ℝ → Prop
  | big, x => x ≲ 1
  | tiny, x => x ≺ 1

variable {a b : Size}

namespace Cost

variable {x y : Hy ℝ}

theorem const (x : ℝ) : Cost big x := Bound.const _

theorem bound (h : Cost a x) : Cost big x := by
  cases a
  · exact h
  · exact StrictBound.bound h

theorem relax (h : Cost tiny x) : Cost a x := by
  cases a
  · exact h.bound
  · exact h

theorem zero : Cost a 0 := relax (Little.zero.strict (.of_forall one_ne_zero))

theorem strict (h : Cost tiny x) : x ≺ 1 := h

theorem down (h : Cost a y) (g : x ≲ y) : Cost a x := by
  cases a
  · exact g.trans h
  · exact g.trans_strict h

theorem congr (h : Cost a y) (g : Ev (x = y)) : Cost a x := h.down (.of_ev_eq g)

theorem add (h : Cost a x) (g : Cost a y) : Cost a (x+y) := by
  cases a
  · exact Bound.add h g
  · exact StrictBound.add h g

theorem abs (h : Cost a x) : Cost a |x| := h.down (abs_same _).1

theorem neg (h : Cost a x) : Cost a (-x) := h.down (neg_same _).1

theorem sub (h : Cost a x) (g : Cost a y) : Cost a (x-y) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

theorem mul (h : Cost a x) (g : Cost b y) : Cost (a.mul b) (x*y) := by
  cases a
  · cases b
    · exact (Bound.mul h g).trans (.const _)
    · exact (Bound.mul_strict h g (.of_forall one_ne_zero)).trans_bound (.const _)
  · exact (StrictBound.mul_bound h g.bound (.of_forall one_ne_zero)).trans_bound (.const _)

theorem mul_right (h : Cost a x) (g : Cost big y) : Cost a (x*y) := by
  cases a <;> exact h.mul g

theorem sq (h : Cost a x) : Cost a (x^2) := by
  simpa only [pow_two] using h.mul_right h.bound

theorem of_sq (h : Cost a (x^2)) : Cost a x := by
  cases a
  · exact (h.add (const 1)).down (.of_abs_le (.of_forall (by
      intro i
      rw [abs_of_nonneg (by positivity : 0 ≤ x^2+1)]
      nlinarith [sq_abs x, sq_nonneg (|x|-1)])))
  · intro hn
    exact h (by simpa only [one_pow] using hn.pow 2)

end Cost

variable {α E F G : Type} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

structure LP (a : Size) (μ : Measure α) (p : ℝ≥0∞) (f : Hy (α → E)) : Prop where
  mem : Ev (MemLp f p μ)
  cost : Cost a (lpNorm f p μ)

namespace LP

variable {μ ν : Measure α} {p q r : ℝ≥0∞} {f g : Hy (α → E)}

theorem bound (h : LP a μ p f) : LP big μ p f := ⟨h.mem, h.cost.bound⟩

theorem relax (h : LP tiny μ p f) : LP a μ p f := ⟨h.mem, h.cost.relax⟩

theorem fixed {f : α → E} (h : MemLp f p μ) : LP big μ p f :=
  ⟨.of_forall h, .const _⟩

theorem zero : LP a μ p (fun (_ : α) => (0 : E)) :=
  ⟨.of_forall MemLp.zero, Cost.zero.congr (.of_forall (lpNorm_zero ..))⟩

theorem meas (h : LP a μ p f) : Ev (AEStronglyMeasurable f μ) :=
  h.mem.mono fun h => h.aestronglyMeasurable

theorem of_le {x : Hy ℝ} (hx : Cost a x) (hm : Ev (AEStronglyMeasurable f μ))
    (h : Ev (eLpNorm f p μ ≤ ENNReal.ofReal x)) : LP a μ p f := by
  refine ⟨(hm.and h).mono fun ⟨hm,h⟩ => memLp_iff.mpr (h.trans_lt ENNReal.ofReal_lt_top),
    hx.abs.down (.of_le (.of_forall lpNorm_nonneg) ?_)⟩
  filter_upwards [hm,h] with i hm h
  rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal (abs_nonneg x)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans
    (ENNReal.ofReal_le_ofReal (le_abs_self _)))

theorem compare (h : LP a μ p f) {g : Hy (α → F)} (hm : Ev (AEStronglyMeasurable g ν))
    (hgf : Ev (eLpNorm g q ν ≤ eLpNorm f p μ)) : LP a ν q g :=
  of_le h.cost hm ((hgf.and h.mem).mono fun ⟨h,hf⟩ => h.trans (ofReal_lpNorm hf).ge)

theorem mono (h : LP a μ p f) {g : Hy (α → F)} (hm : Ev (AEStronglyMeasurable g μ))
    (hgf : Ev (∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖)) : LP a μ p g :=
  h.compare hm ((hm.and hgf).mono fun ⟨m, h⟩ => eLpNorm_mono_ae m h)

theorem ae (h : LP a μ p f) (e : Ev (g =ᵐ[μ] f)) : LP a μ p g :=
  h.compare ((h.meas.and e).mono fun ⟨h,e⟩ => h.congr e.symm)
    (e.mono fun e => (eLpNorm_congr_ae e).le)

theorem congr (h : LP a μ p f) (e : Ev (g = f)) : LP a μ p g :=
  h.ae (e.mono fun e => e ▸ EventuallyEq.rfl)

theorem eqOn {U : Set α} (h : LP a (μ.restrict U) p f) (hU : MeasurableSet U)
    (e : Ev (EqOn g f U)) : LP a (μ.restrict U) p g :=
  h.ae (e.mono fun e => (ae_restrict_mem hU).mono fun _ hx => e hx)

theorem measure (h : LP a μ p f) (hle : ν ≤ μ) : LP a ν p f :=
  h.compare (h.meas.mono fun h => h.mono_measure hle)
    (.of_forall (eLpNorm_mono_measure _ hle))

theorem restrict (h : LP a μ p f) (s : Set α) : LP a (μ.restrict s) p f :=
  h.measure Measure.restrict_le_self

theorem subset {s t : Set α} (h : LP a (μ.restrict t) p f) (hs : s ⊆ t) :
    LP a (μ.restrict s) p f :=
  h.measure (Measure.restrict_mono hs le_rfl)

theorem add (hf : LP a μ p f) (hg : LP a μ p g) : LP a μ p (fun x => f x + g x) := by
  refine of_le ((Cost.const p.LpAddConst.toReal).mul (hf.cost.add hg.cost))
    ((hf.meas.and hg.meas).mono fun ⟨h,k⟩ => h.add k) ?_
  filter_upwards [hf.mem,hg.mem] with i h k
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (ENNReal.LpAddConst_lt_top _).ne,
    ENNReal.ofReal_add lpNorm_nonneg lpNorm_nonneg, ofReal_lpNorm h, ofReal_lpNorm k]
  exact eLpNorm_add_le' _

theorem neg (h : LP a μ p f) : LP a μ p (fun x => -f x) :=
  h.compare (h.meas.mono fun h => h.neg) (.of_forall (eLpNorm_neg ..).le)

theorem sub (hf : LP a μ p f) (hg : LP a μ p g) : LP a μ p (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} {s : Finset ι} {v : Hy (α → ι → E)}
    (h : ∀ i ∈ s, LP a μ p (fun x => v x i)) : LP a μ p (fun x => ∑ i ∈ s, v x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem norm (h : LP a μ p f) : LP a μ p (fun x => ‖f x‖) :=
  h.mono (h.meas.mono fun h => h.norm) (.of_forall (.of_forall fun _ => (norm_norm _).le))

theorem dominated (h : LP a μ p f) {g : Hy (α → F)} {c : Hy ℝ}
    (hc : Cost b c) (hm : Ev (AEStronglyMeasurable g μ))
    (hg : Ev (∀ᵐ x ∂μ, ‖g x‖ ≤ c * ‖f x‖)) : LP (b.mul a) μ p g := by
  refine of_le (hc.mul h.cost) hm ?_
  filter_upwards [h.mem, hm, hg] with i h hmeas hg
  rw [ENNReal.ofReal_mul' lpNorm_nonneg, ofReal_lpNorm h]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hg _

theorem mul {f g : Hy (α → ℝ)} [p.HolderTriple q r] (hf : LP a μ p f)
    (hg : LP b μ q g) : LP (a.mul b) μ r (fun x => f x * g x) := by
  refine of_le (hf.cost.mul hg.cost) ((hf.meas.and hg.meas).mono fun ⟨h,k⟩ => h.mul k) ?_
  filter_upwards [hf.mem,hg.mem] with i h k
  rw [ENNReal.ofReal_mul lpNorm_nonneg, ofReal_lpNorm h, ofReal_lpNorm k]
  simpa only [ENNReal.coe_one, one_mul] using
    (eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := p) (q := q) (r := r)
      (· * ·) 1 continuous_mul h.aestronglyMeasurable k.aestronglyMeasurable
      (.of_forall fun _ => by rw [nnnorm_mul, one_mul]))

theorem lower [IsFiniteMeasure μ] (h : LP a μ p f) (hq : q ≤ p) : LP a μ q f := by
  rcases eq_or_ne μ 0 with rfl|hn
  · exact zero.ae (.of_forall (by intro; rw [ae_zero]; exact eventually_bot))
  let c := μ univ ^ (1 / q.toReal - 1 / p.toReal)
  have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero (by simpa) (measure_ne_top _ _)
  refine of_le (h.cost.mul_right (.const c.toReal)) h.meas ?_
  filter_upwards [h.mem] with i hi
  rw [ENNReal.ofReal_mul lpNorm_nonneg, ofReal_lpNorm hi, ENNReal.ofReal_toReal hc]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hi.aestronglyMeasurable

theorem sup {c : Hy ℝ} (hc : Cost a c) (hm : Ev (AEStronglyMeasurable f μ))
    (h : Ev (∀ᵐ x ∂μ, ‖f x‖ ≤ c)) : LP a μ ∞ f :=
  of_le hc hm ((hm.and h).mono fun ⟨hm, h⟩ => by
    rw [eLpNorm_exponent_top hm]
    exact eLpNormEssSup_le_of_ae_bound h)

section
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

theorem scale {c : Hy ℝ} (h : LP a μ p f) (hc : Cost b c) :
    LP (b.mul a) μ p (fun x => c • f x) :=
  h.dominated hc.abs (h.meas.mono fun h => h.const_smul _) (.of_forall
    (.of_forall fun _ => (norm_smul ..).le))

theorem map (L : E →L[ℝ] F) (h : LP a μ p f) : LP a μ p (fun x => L (f x)) :=
  h.dominated (.const ‖L‖) (h.meas.mono fun h => L.continuous.comp_aestronglyMeasurable h)
    (.of_forall (.of_forall fun _ => L.le_opNorm _))

theorem bil [p.HolderTriple q r] (L : E →L[ℝ] F →L[ℝ] G) {g : Hy (α → F)}
    (hf : LP a μ p f) (hg : LP b μ q g) : LP (a.mul b) μ r (fun x => L (f x) (g x)) := by
  refine (hf.norm.mul hg.norm).dominated (.const ‖L‖)
    ((hf.meas.and hg.meas).mono fun ⟨h,k⟩ =>
      L.continuous₂.comp_aestronglyMeasurable (h.prodMk k)) (.of_forall (.of_forall ?_))
  intro x
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← mul_assoc]
  exact L.le_opNorm₂ _ _

theorem smul [p.HolderTriple q r] {g : Hy (α → ℝ)} (hg : LP a μ p g) (hf : LP b μ q f) :
    LP (a.mul b) μ r (fun x => g x • f x) :=
  bil (ContinuousLinearMap.lsmul ..) hg hf

theorem pair {g : Hy (α → F)} (hf : LP a μ p f) (hg : LP a μ p g) :
    LP a μ p (fun x => (f x, g x)) := by
  simpa only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, zero_add, add_zero] using
    (hf.map (.inl ℝ E F)).add (hg.map (.inr ℝ E F))

variable {ι : Type} [Fintype ι] {v : Hy (α → ι → E)}

theorem app (h : LP a μ p v) (i : ι) : LP a μ p (fun x => v x i) :=
  h.map (.proj i)

theorem pi (h : ∀ i, LP a μ p (fun x => v x i)) : LP a μ p v := by
  classical
  have hw : LP a μ p (fun x => ∑ i, Pi.single i (v x i)) :=
    sum fun i _ => (h i).map (ContinuousLinearMap.single ℝ (fun _ => E) i)
  refine hw.congr (.of_forall ?_)
  intro j
  ext x i
  simp [Finset.sum_apply, Pi.single_apply]

end

theorem integral (h : LP a μ 1 f) [NormedSpace ℝ E] : Cost a ‖∫ x, f x ∂μ‖ := by
  refine h.cost.down (.of_le (.of_forall (norm_nonneg _)) ?_)
  filter_upwards [h.meas] with i hi
  rw [lpNorm_one_eq_integral_norm hi]
  exact norm_integral_le_integral_norm _

theorem int {f : Hy (α → ℝ)} (h : LP a μ 1 f) : Cost a (∫ x, f x ∂μ) :=
  h.integral.down (abs_same _).2

/-! ### Finite covers -/

variable {s t : Set α}

theorem indicator (h : LP a (μ.restrict s) p f) (hs : MeasurableSet s) :
    LP a μ p (s.indicator f) :=
  h.compare (h.mem.mono fun h => ((memLp_indicator_iff_restrict hs).mpr h).aestronglyMeasurable)
    (.of_forall (eLpNorm_indicator_eq_eLpNorm_restrict hs).le)

theorem whole (h : LP a (μ.restrict s) p f) (hs : MeasurableSet s)
    (hsupp : Ev (Function.support f ⊆ s)) : LP a μ p f :=
  (h.indicator hs).congr (hsupp.mono fun h => (indicator_eq_self.2 h).symm)

theorem union (h : LP a (μ.restrict s) p f) (k : LP a (μ.restrict t) p f)
    (hs : MeasurableSet s) (ht : MeasurableSet t) : LP a (μ.restrict (s ∪ t)) p f := by
  have k' : LP a (μ.restrict (t \ s)) p f := k.subset sdiff_subset
  refine (((h.indicator hs).add (k'.indicator (ht.diff hs))).restrict _).eqOn (hs.union ht)
    (.of_forall ?_)
  intro i x hx
  by_cases hx' : x ∈ s
  · simp [hx']
  · simp [hx', hx.resolve_left hx']

theorem biUnion {ι : Type*} (l : Finset ι) {U : ι → Set α}
    (hm : ∀ i, MeasurableSet (U i)) (h : ∀ i, LP a (μ.restrict (U i)) p f) :
    LP a (μ.restrict (⋃ i ∈ l, U i)) p f := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact zero.eqOn MeasurableSet.empty (.of_forall (fun h => h.elim))
  | @insert i l _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i).union ih (hm i) (l.measurableSet_biUnion fun i _ => hm i)

theorem of_local [TopologicalSpace α] [OpensMeasurableSpace α]
    (hs : MeasurableSet s) (hc : IsCompact (closure s))
    (hl : ∀ x ∈ closure s, ∃ U, IsOpen U ∧ x ∈ U ∧ LP a (μ.restrict (s ∩ U)) p f) :
    LP a (μ.restrict s) p f := by
  choose U ho hx hu using fun x : closure s => hl x x.property
  obtain ⟨l,h⟩ := hc.elim_finite_subcover U ho fun x hx' =>
    mem_iUnion.mpr ⟨⟨x,hx'⟩,hx ⟨x,hx'⟩⟩
  refine (biUnion l (fun i => hs.inter (ho i).measurableSet) hu).subset ?_
  intro x hx
  obtain ⟨i,hi,hU⟩ := mem_iUnion₂.mp (h (subset_closure hx))
  exact mem_iUnion₂.mpr ⟨i,hi,hx,hU⟩

end LP

/-! ## Specializations to Euclidean fields -/

open scoped FastInstances.Elementwise Matrix.Norms.Elementwise
open Matrix

sb_fix_matrix

private theorem mkHolder {p q r : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (he : p.toReal⁻¹ + q.toReal⁻¹ = r.toReal⁻¹) : p.HolderTriple q r := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by simp [hp,hq]) (by simp [hr])).mp
  rw [ENNReal.toReal_add (by simp [hp]) (by simp [hq])]
  simpa only [ENNReal.toReal_inv] using he

scoped instance fourFour : ENNReal.HolderTriple 4 4 2 :=
  mkHolder (by simp) (by simp) (by simp) (by norm_num [ENNReal.toReal_div])

scoped instance fourTwo : ENNReal.HolderTriple 4 2 (4/3) :=
  mkHolder (by simp) (by simp) (by simp) (by norm_num [ENNReal.toReal_div])
scoped instance conjFour : ENNReal.HolderTriple 4 (4/3) 1 :=
  mkHolder (by simp) (by simp) (by simp) (by norm_num [ENNReal.toReal_div])

variable {I J : Type} [Fintype I] [Fintype J]

namespace LP

variable {μ : Measure α} {p q r : ℝ≥0∞} {f g : Hy (α → I → ℝ)}
  {m : Hy (α → Matrix J I ℝ)}

theorem dot [p.HolderTriple q r] (hf : LP a μ p f) (hg : LP b μ q g) :
    LP (a.mul b) μ r (fun x => f x ⬝ᵥ g x) := by
  unfold dotProduct
  exact sum fun i _ => (hf.app i).mul (hg.app i)

theorem row (h : LP a μ p m) (i : J) : LP a μ p (fun x => m x i) :=
  app (v := fun x i => m x i) h i

theorem rows (h : ∀ i, LP a μ p (fun x => m x i)) : LP a μ p m := pi h

theorem mv [p.HolderTriple q r] (h : LP a μ p m) (hf : LP b μ q f) :
    LP (a.mul b) μ r (fun x => m x *ᵥ f x) :=
  pi fun i => (h.row i).dot hf

theorem transpose (h : LP a μ p m) : LP a μ p (fun x => (m x)ᵀ) :=
  rows fun j => pi fun i => (h.row i).app j

end LP

variable {μ : Measure α}

theorem LP.integrable {f : Hy (α → E)} (h : LP a μ 1 f) : Ev (Integrable f μ) :=
  h.mem.mono fun h => memLp_one_iff_integrable.mp h

theorem power {f : α → E} (hf : AEStronglyMeasurable f μ) (n : ℕ) (hn : n ≠ 0) :
    lpNorm f n μ ^ n = ∫ x, ‖f x‖ ^ n ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hn) (by simp) hf]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _) hn

theorem LP.two {f : Hy (α → E)} (hm : Ev (MemLp f 2 μ))
    (h : Cost a (∫ x, ‖f x‖ ^ 2 ∂μ)) : LP a μ 2 f :=
  ⟨hm, Cost.of_sq (h.congr (hm.mono fun h => power h.aestronglyMeasurable 2 (by decide)))⟩

theorem LP.four {f : Hy (α → E)} (hm : Ev (MemLp f 4 μ))
    (h : Cost a (∫ x, ‖f x‖ ^ 4 ∂μ)) : LP a μ 4 f := by
  refine ⟨hm, Cost.of_sq (Cost.of_sq (h.congr ?_))⟩
  exact hm.mono fun h => by rw [← pow_mul]; exact power h.aestronglyMeasurable 4 (by decide)

section
variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K U : Set E}

theorem cutoff (hK : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x ∈ K, χ x = 1) ∧ ∀ x, χ x ∈ Icc 0 1 := by
  obtain ⟨L, hL, hi, hs⟩ := exists_compact_between hK ho hs
  obtain ⟨χ,hc,hr,hχ,he⟩ := exists_contMDiff_support_eq_eq_one_iff
    (modelWithCornersSelf ℝ E) (n := ⊤) isOpen_interior hK.isClosed hi
  have ht : tsupport χ ⊆ L := closure_minimal (hχ ▸ interior_subset) hL.isClosed
  exact ⟨χ, contMDiff_iff_contDiff.mp hc, hL.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans hs, fun x => (he x).mp, fun x => hr (mem_range_self _)⟩

variable [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] [NormedSpace ℝ F]

theorem smooth_dense (ho : IsOpen U) (hf : μ U ≠ ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {f : E → F} (hm : MemLp f p (μ.restrict U)) {ε : ℝ} (he : 0 < ε) :
    ∃ u, ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∧
      eLpNorm (f-u) p (μ.restrict U) ≤ ENNReal.ofReal ε := by
  obtain ⟨g,hg,cg,hle⟩ := hm.exist_eLpNorm_sub_le hp' hp (half_pos he)
  obtain ⟨C,hC⟩ := hg.exists_bound_of_continuous cg.continuous
  obtain ⟨δ,hd,h⟩ := exists_eLpNorm_indicator_le (μ := μ) hp' C
    (ENNReal.ofReal_pos.mpr (half_pos he)).ne'
  obtain ⟨K,hs,hK,hμ⟩ := ho.measurableSet.exists_isCompact_sdiff_lt hf
    (ENNReal.coe_ne_zero.mpr hd.ne')
  obtain ⟨χ,cχ,kχ,tχ,eχ,hχ⟩ := cutoff hK ho hs
  let u x := χ x • g x
  have cu := cχ.smul cg
  refine ⟨u,cu,kχ.smul_right,(tsupport_smul_subset_left ..).trans tχ,?_⟩
  have hu : eLpNorm (g-u) p (μ.restrict U) ≤ ENNReal.ofReal (ε/2) := by
    apply le_trans _ (h _ hμ.le (ho.measurableSet.diff hK.measurableSet).nullMeasurableSet)
    refine (eLpNorm_mono_ae (f := g - u) (cg.sub cu).continuous.aestronglyMeasurable ?_).trans
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [Pi.sub_apply]
    by_cases hx' : x ∈ K
    · simp [u,eχ x hx']
    · rw [indicator_of_mem (show x ∈ U \ K from ⟨hx,hx'⟩),
        show g x - u x = (1-χ x) • g x by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hχ x).2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hχ x).1)).trans
        ((hC x).trans (le_abs_self _))
  rw [← sub_add_sub_cancel f g u]
  refine (eLpNorm_add_le hp).trans ((add_le_add hle hu).trans ?_)
  rw [← ENNReal.ofReal_add (half_pos he).le (half_pos he).le, add_halves]

theorem small (P : Hy (ℝ → Prop)) (h : ∀ ε ∈ Ioc (0 : ℝ) 1, Ev (P ε)) :
    ∃ ε : Hy ℝ, Cost tiny ε ∧ Ev (ε ∈ Ioc (0 : ℝ) 1) ∧ Ev (P ε) := by
  let d (n : ℕ) := 1 / ((n : ℝ)+1)
  have hd n : d n ∈ Ioc (0 : ℝ) 1 := ⟨by unfold d; positivity,
    one_div_le_one_div_of_le one_pos (le_add_of_nonneg_left (Nat.cast_nonneg n))
      |>.trans (div_self one_ne_zero).le⟩
  obtain ⟨N,hN,h⟩ := overspill (fun n => P (d n)) (fun n => h _ (hd n))
  refine ⟨d N, Little.strict ?_ (.of_forall one_ne_zero), .of_forall (hd _), h⟩
  intro c hc
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hc
  filter_upwards [near_atTop.mp hN n] with i hi
  rw [abs_one, mul_one, abs_of_pos (hd _).1]
  exact (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hi 1)).trans hn.le

theorem smooth_approx (ho : IsOpen U) (hf : μ U ≠ ∞) {f : Hy (E → F)}
    (hm : Ev (MemLp f 2 (μ.restrict U))) :
    ∃ u : Hy (E → F), Ev (ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ U) ∧
      LP tiny (μ.restrict U) 2 (fun x => f x - u x) := by
  obtain ⟨ε,hε,he,_⟩ := small (fun _ => True) (fun _ _ => .of_forall trivial)
  have hd : Ev (∃ u, ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∧
      eLpNorm (f-u) 2 (μ.restrict U) ≤ ENNReal.ofReal ε) := by
    filter_upwards [hm,he] with i hm he using
      smooth_dense ho hf (by norm_num) (by simp) hm he.1
  obtain ⟨u,hu⟩ := ev_exists.mp hd
  exact ⟨u, hu.mono (fun h => ⟨h.1,h.2.1,h.2.2.1⟩), .of_le hε
    ((hm.and hu.left).mono fun ⟨h,k⟩ => h.aestronglyMeasurable.sub k.continuous.aestronglyMeasurable)
    hu.right.right.right⟩
end

theorem norm_sq_le_dot (v : I → ℝ) : ‖v‖ ^ 2 ≤ v ⬝ᵥ v := by
  suffices h : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) from
    (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).le
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  refine Real.le_sqrt_of_sq_le ?_
  rw [Real.norm_eq_abs, sq_abs, pow_two]
  exact Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)

theorem LP.energy {f : Hy (α → I → ℝ)} (hf : LP big μ 2 f)
    (h : Cost tiny (∫ x, f x ⬝ᵥ f x ∂μ)) : LP tiny μ 2 f := by
  have hn : LP big μ 1 (fun x => ‖f x‖ ^ 2) := by
    simpa only [pow_two] using hf.norm.mul hf.norm
  refine two hf.mem (h.down (.of_le (.of_forall
    (integral_nonneg fun _ => sq_nonneg _)) ?_))
  filter_upwards [hn.integrable,(hf.dot hf).integrable] with i h k
  exact integral_mono h k fun _ => norm_sq_le_dot _

theorem dual_test [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {U : Set E} (ho : IsOpen U) (hf : μ U ≠ ∞)
    {f : Hy (E → I → ℝ)} (h : LP big (μ.restrict U) 2 f)
    (ht : ∀ u : Hy (E → I → ℝ),
      Ev (ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ U) →
      LP big μ 2 u → Cost tiny (∫ x in U, u x ⬝ᵥ f x ∂μ)) :
    LP tiny (μ.restrict U) 2 f := by
  obtain ⟨u,hu,hk⟩ := smooth_approx ho hf h.mem
  have hb : LP big (μ.restrict U) 2 u := by simpa using h.sub hk.bound
  have ht' := ht u hu (hb.whole ho.measurableSet
    (hu.mono fun h => (subset_tsupport _).trans h.2.2))
  refine h.energy ((((hk.dot h).int).add ht').congr ?_)
  filter_upwards [(hk.dot h).integrable,(hb.dot h).integrable] with i hi hj
  rw [← integral_add hi hj]
  simp [sub_dotProduct]

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {p : ℝ≥0∞}

theorem LP.eval {f : Hy (α → E →L[ℝ] F)} (h : LP a μ p f) (v : E) :
    LP a μ p (fun x => f x v) := h.map (.apply ℝ F v)

theorem LP.of_columns [DecidableEq I] {f : Hy (α → (I → ℝ) →L[ℝ] F)}
    (h : ∀ i, LP a μ p (fun x => f x (Pi.single i 1))) : LP a μ p f := by
  let L i := ContinuousLinearMap.smulRightL ℝ (I → ℝ) F (.proj i)
  have hh : LP a μ p (fun x => ∑ i, L i (f x (Pi.single i 1))) :=
    .sum fun i _ => (h i).map _
  refine hh.congr (.of_forall ?_)
  intro j
  funext x
  ext v
  rw [_root_.sum_apply]
  change f x v = ∑ i, v i • f x (Pi.single i 1)
  rw [← show f x (∑ i, v i • Pi.single i (1 : ℝ)) = _ from
    (map_sum ..).trans (Finset.sum_congr rfl fun i _ => map_smul ..)]
  congr 1
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem sobolev [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (hd : Module.finrank ℝ E = 4)
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : Hy (E → F)}
    (hc : Ev (ContDiff ℝ 1 f ∧ HasCompactSupport f))
    (h : LP a μ 2 (fderiv ℝ f)) : LP a μ 4 f := by
  refine LP.of_le ((Cost.const (SNormLESNormFDerivOfEqConst F μ 2)).mul h.cost)
    (hc.mono fun hh => hh.1.continuous.aestronglyMeasurable) ?_
  filter_upwards [hc,h.mem] with i h k
  rw [ENNReal.ofReal_mul' lpNorm_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_lpNorm k]
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat] using
    eLpNorm_le_eLpNorm_fderiv_of_eq (p := 2) (p' := 4) μ h.1 h.2
      (by norm_num) (by omega) (by norm_num [hd])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Energy
