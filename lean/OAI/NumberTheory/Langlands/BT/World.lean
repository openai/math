module

public import OAI.NumberTheory.Langlands.BT.WorldAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.WindowFlat.Affine
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Chart.ChartLemma
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanRMK

/-!
# Simultaneous measurements on a flat

Apply the parallel-flats chart result from P2 to the scalar-bounded
component of a BT geometry. Readings of the chart form a random linear
functional, giving the desired Borel measure on the dual.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BT

open FundamentalCurve

open LocalLaw MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem has_linear (f : E → ℝ) (z : f 0 = 0)
    (aff : ∀ (t : Fraction) x y,
      f ((1-t.val) • x + t.val • y) = (1-t.val) * f x + t.val * f y) :
    ∃ ℓ : StrongDual ℝ E, ∀ x, ℓ x = f x := by
  have half x y : f ((1/2:ℝ) • (x+y)) = f x/2 + f y/2 := by
    have h := aff ⟨1/2,by constructor <;> norm_num⟩ x y
    dsimp only at h
    rw [show (1-1/2:ℝ)=1/2 by norm_num] at h
    rw [smul_add,h]
    ring
  have add x y : f (x+y) = f x + f y := by
    have h := half (x+y) 0
    rw [add_zero,z,half] at h
    linarith
  have neg x : f (-x) = -f x := by
    have h := add (-x) x
    rw [neg_add_cancel,z] at h
    linarith
  have small (t : ℝ) (ht : 0 < t) (lt : t < 1) (x) : f (t • x) = t*f x := by
    simpa only [smul_zero,zero_add,z,mul_zero] using aff ⟨t,ht,lt⟩ 0 x
  have pos (t : ℝ) (ht : 0 < t) (x) : f (t • x) = t*f x := by
    rcases lt_trichotomy t 1 with l|e|l
    · exact small t ht l x
    · rw [e,one_smul,one_mul]
    · have h := small t⁻¹ (inv_pos.mpr ht) (inv_lt_one_of_one_lt₀ l) (t • x)
      rw [inv_smul_smul₀ ht.ne'] at h
      rw [h,mul_inv_cancel_left₀ ht.ne']
  have smul (t : ℝ) x : f (t • x) = t*f x := by
    rcases lt_trichotomy 0 t with l|e|l
    · exact pos t l x
    · rw [← e,zero_smul,z,zero_mul]
    · have h := pos (-t) (neg_pos.mpr l) x
      rwa [neg_smul,neg,neg_mul,neg_inj] at h
  let g : E →ₗ[ℝ] ℝ := { toFun := f, map_add' := add, map_smul' := smul }
  exact ⟨g.toContinuousLinearMap,fun _ => rfl⟩

private theorem forms {L : Type*} [Lattice L] [Ranked L] [Window L]
    (F : E → L) (aff : WindowFlat F) (W : WideEnsemble)
    (C : Chart (F 0) W.mean) (read : ∀ x, ∃ v, C.reads (F x) v) :
    ∃ q : W.space → StrongDual ℝ E, Continuous q ∧
      ∀ x, C.reads (F x) (fun u => q u x) := by
  choose v hv using read
  have ex u : ∃ ℓ : StrongDual ℝ E, ∀ x, ℓ x = v x u := by
    apply has_linear (fun x => v x u)
    · exact congrFun ((C.eq_iff (hv 0) C.base).mp rfl) u
    · intro t x y
      exact C.reads_blend (t := t) (hv x) (hv y) (by rw [← aff]; exact hv _) u
  choose q hq using ex
  refine ⟨q,continuous_clm_apply.mpr fun x => ?_, fun x => ?_⟩
  · simpa only [hq] using C.continuous (hv x)
  · simpa only [hq] using hv x

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

private def boundsL (o : X) : Sublattice X :=
  ⟨{x | IsScalarBound o x}, fun _ h _ => IsScalarBound.sup h,
    fun _ h _ => IsScalarBound.inf h⟩

private def liftShift (o : X) (s : ℝ) : boundsL o ≃o boundsL o where
  toFun x := ⟨_, IsScalarBound.shift x.2 s⟩
  invFun x := ⟨_, IsScalarBound.shift x.2 (-s)⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_rel_iff' := shift_le_shift_iff

variable [MetricSpace X] [BTMetric X] [Flat X]

private theorem interp_id (x : X) (t : Fraction) : interp x x t.val = x := by
  have hl := (isLUB_interp x x t.2.1.le t.2.2.le).1 (Set.mem_range_self 0)
  have hu := (isGLB_interp x x t.2.1.le t.2.2.le).1 (Set.mem_range_self 0)
  simp only [mul_zero, sub_self, shift_zero, sup_idem, inf_idem] at hl hu
  exact le_antisymm hu hl

variable [MeasurableSpace (StrongDual ℝ E)] [BorelSpace (StrongDual ℝ E)]
section
variable [Fact (0 < mass X)]

local instance normalizedRank (o : X) : Ranked (boundsL o) where
  rk x := rk x.val / mass X
  rk_strictMono _ _ h := (div_lt_div_iff_of_pos_right Fact.out).mpr (rk_strictMono h)
  rk_sup_add_rk_inf x y := by
    change rk (x.val ⊔ y.val) / _ + rk (x.val ⊓ y.val) / _ = _
    rw [← add_div, rk_sup_add_rk_inf, add_div]

local instance normalizedWindow (o : X) : Window (boundsL o) where
  roll := liftShift o
  roll_zero x := Subtype.ext (shift_zero x.val)
  roll_roll s t x := Subtype.ext (by
    change shift (shift x.val t) s = shift x.val (s+t)
    rw [shift_shift,add_comm])
  roll_mono _ _ h x := shift_mono (le_refl x.val) h
  rk_roll s x := by
    change rk (shift x.val s) / mass X = rk x.val / mass X + s
    rw [rk_shift,add_div,mul_div_cancel_left₀ s (Fact.out : 0 < mass X).ne']
  reach x y := ((IsScalarBound.symm y.2).trans x.2).upper
  blend t x y := ⟨interp x.val y.val t.val,
    (IsScalarBound.inf x.2 y.2).of_mem (IsScalarBound.sup x.2 y.2)
      ((interp_id _ t).symm.trans_le (interp_mono inf_le_left inf_le_right t.val))
      ((interp_mono le_sup_left le_sup_right t.val).trans_eq (interp_id _ t))⟩
  blend_self t x := Subtype.ext (interp_id x.val t)
  blend_mono t _ _ _ _ hx hy := interp_mono (X := X) hx hy t.val
  blend_roll t a b x y :=
    Subtype.ext (interp_shift_shift x.val y.val t.2.1.le t.2.2.le a b)
  rk_blend t x y := by
    change rk (interp x.val y.val t.val) / mass X =
      (1-t.val)*(rk x.val / mass X) + t.val*(rk y.val / mass X)
    rw [rk_interp _ _ t.2.1.le t.2.2.le]
    ring

open scoped NNReal

private theorem world_pos (F : E → X)
    (aff : ∀ x y : E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      F ((1-t) • x + t • y) = interp (F x) (F y) t)
    (bd : ∀ x, IsScalarBound (F 0) (F x)) : Nonempty (World F) := by
  have pos : 0 < mass X := Fact.out
  let f (x : E) : boundsL (F 0) := ⟨F x,bd x⟩
  have flat : LocalLaw.WindowFlat f :=
    fun x y t => Subtype.ext (aff x y t.val t.2.1.le t.2.2.le)
  obtain ⟨W,C,h⟩ := flat.chart
  obtain ⟨q,cq,hq⟩ := forms f flat W C h
  borelize W.space
  obtain ⟨μ, prob, -, eq⟩ := W.mean.exists_rmk
  let m : ℝ≥0 := ⟨mass X,pos.le⟩
  -- Scale before pushing forward; concentration on range is immediate.
  refine ⟨{
    μ := (m • μ).map q
    finite := by infer_instance
    compact := ⟨Set.range q,isCompact_range cq,?_⟩
    Rel := fun g x => Continuous g ∧ ∃ y, C.reads y (g ∘ q) ∧ y.val = x
    linear := fun x => ⟨by fun_prop, f x,hq x,rfl⟩
    roll := by
      rintro g _ ⟨cg,x,hx,rfl⟩ s
      exact ⟨cg.add continuous_const,roll s x,C.shift hx s,rfl⟩
    sup := by
      rintro _ _ _ _ ⟨c,x,hx,rfl⟩ ⟨d,y,hy,rfl⟩
      exact ⟨c.max d, x ⊔ y, C.sup hx hy, rfl⟩
    inf := by
      rintro _ _ _ _ ⟨c,x,hx,rfl⟩ ⟨d,y,hy,rfl⟩
      exact ⟨c.min d, x ⊓ y, C.inf hx hy, rfl⟩
    continuous := fun _ _ h => h.1
    rk_eq := ?_ }⟩
  · apply (ae_map_iff cq.measurable.aemeasurable (isCompact_range cq).measurableSet).mpr
    exact Filter.Eventually.of_forall (fun u => Set.mem_range_self u)
  · rintro g _ ⟨cg,x,hx,rfl⟩
    rw [integral_map cq.measurable.aemeasurable cg.aestronglyMeasurable,
      integral_smul_nnreal_measure]
    change _ = _ + m • ∫ u, (g ∘ q) u ∂μ
    rw [eq _ (cg.comp cq), ← C.rk_eq hx]
    change rk x.val = rk (F 0) + mass X * (rk x.val / mass X - rk (F 0) / mass X)
    rw [← sub_div,mul_div_cancel₀ _ pos.ne',add_sub_cancel]

end

public instance : WorldAPI where
  flat_world {E} _ _ _ _ _ {X} _ _ _ _ _ _ F aff bd := by
    rcases lt_or_eq_of_le (mass_nonneg (X := X)) with pos|z
    · have : Fact (0 < mass X) := ⟨pos⟩
      exact world_pos F aff bd
    refine ⟨{
      μ := 0
      finite := by infer_instance
      compact := ⟨∅,isCompact_empty,by simp⟩
      Rel := fun g x => Continuous g ∧ IsScalarBound (F 0) x
      linear := fun x => ⟨by fun_prop, bd x⟩
      roll := fun _ _ h s => ⟨h.1.add continuous_const,h.2.shift s⟩
      sup := fun _ _ _ _ h k => ⟨h.1.max k.1,h.2.sup k.2⟩
      inf := fun _ _ _ _ h k => ⟨h.1.min k.1,h.2.inf k.2⟩
      continuous := fun _ _ h => h.1
      rk_eq := ?_ }⟩
    rintro g x ⟨-,t,h,k⟩
    rw [integral_zero_measure,add_zero]
    have l := rk_mono h
    have u := rk_mono k
    rw [rk_shift, ← z, zero_mul, add_zero] at l u
    exact le_antisymm u l

end OAI.NumberTheory.Langlands.BT
