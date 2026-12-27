module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Tilt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Stabilizer

/-!
# The truncated integral: basic lemmas
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

scoped instance slots : Fintype Slot := Fintype.ofFinite _

variable {γ δ : SL(2,ℤ)} {f g : ℍ → ℂ} {k : ℤ}

def label (γ : SL(2,ℤ)) : Slot := QuotientGroup.mk γ⁻¹

theorem label_eq : label γ = label δ ↔ γ * δ⁻¹ ∈ grp := by
  rw [label,label,QuotientGroup.eq, inv_inv]

theorem label_shard (q : Slot) : label (shard q) = q := by
  by_cases h : q = keySlot
  · rw [h,shard,_root_.ite_eq_left rfl,label,inv_one]
    rfl
  · rw [shard,_root_.ite_eq_right h,label,inv_inv]
    exact q.out_eq

theorem shard_key : shard keySlot = 1 := by rw [shard,_root_.ite_eq_left rfl]

theorem shard_notMem {q : Slot} (h : q ≠ keySlot) : shard q ∉ grp := by
  intro e
  apply h
  rw [← label_shard q, ← label_shard keySlot, label_eq, shard_key, inv_one, mul_one]
  exact e

theorem exists_shard (γ : SL(2,ℤ)) : ∃ q, ∃ δ ∈ grp, γ = δ * shard q := by
  let q := label γ
  exact ⟨q,_,label_eq.mp (label_shard q).symm, by group⟩

def belt : grp × Slot ≃ SL(2,ℤ) :=
  Equiv.ofBijective (fun p => p.1.val * shard p.2) (by
    have lab (γ : grp) (q) : label (γ.val * shard q) = q :=
      Eq.trans (label_eq.mpr (by rw [mul_inv_cancel_right]; exact γ.property)) (label_shard q)
    constructor
    · rintro ⟨γ,q⟩ ⟨δ,s⟩ e
      change γ.val * shard q = δ.val * shard s at e
      have : q = s := by rw [← lab γ q,e,lab]
      subst s
      exact Prod.ext (Subtype.ext (mul_right_cancel e)) rfl
    · intro γ
      obtain ⟨q,δ,h,e⟩ := exists_shard γ
      exact ⟨(⟨δ,h⟩,q),e.symm⟩)

theorem same_slash (hf : Invariant grp k f) (h : label γ = label δ) :
    f ∣[k] γ = f ∣[k] δ := by
  rw [show γ = γ * δ⁻¹ * δ by group, SlashAction.slash_mul,hf _ (label_eq.mp h)]

def chorus (k : ℤ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ q : Slot, (f ∣[k] shard q) z

theorem chorus_zero (f : ℍ → ℂ) (z : ℍ) :
    chorus 0 f z = ∑ q : Slot, f (shard q • z) := by
  simp only [chorus,slash_zero]

theorem chorus_cont (hf : Continuous f) (k : ℤ) : Continuous (chorus k f) :=
  continuous_finsetSum _ fun q _ => slash_cont hf k (shard q)

theorem chorus_of_reps (hf : Invariant grp k f) (p : Slot → SL(2,ℤ))
    (hp : Function.Injective (fun q => label (p q))) (z : ℍ) :
    chorus k f z = ∑ q, (f ∣[k] p q) z := by
  let σ : Slot ≃ Slot :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hp)
  unfold chorus
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl (fun q _ => congrFun (same_slash hf ?_) _)
  exact label_shard _

theorem chorus_slash (hf : Invariant grp k f) (γ : SL(2,ℤ)) :
    chorus k f ∣[k] γ = chorus k f := by
  have h : Function.Injective (fun q => label (shard q * γ)) := by
    intro q s e
    have v := label_eq.mp e
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right] at v
    simpa [label_shard] using label_eq.mpr v
  funext z
  rw [slash_apply,chorus_of_reps hf _ h z,chorus,Finset.sum_mul]
  simp only [SlashAction.slash_mul]
  exact Finset.sum_congr rfl (fun _ _ => (slash_apply _ _ _).symm)

theorem chorus_anti (hf : Invariant grp 0 f)
    (hd : ∀ z, f (deck • z) = - f z) :
    chorus 0 f = fun _ => 0 := by
  have h : Function.Injective (fun q => label (deck * shard q)) := by
    intro q s e
    have v := label_eq.mp e
    rw [show deck * shard q * (deck * shard s)⁻¹ =
      deck * (shard q * (shard s)⁻¹) * deck⁻¹ by group, deck_conj_iff] at v
    simpa [label_shard] using label_eq.mpr v
  funext z
  have v := chorus_of_reps hf _ h z
  simp only [slash_zero,mul_smul,hd,Finset.sum_neg_distrib,← chorus_zero] at v
  linear_combination v / 2

theorem tile_compact (T : ℝ) : IsCompact (tile T) :=
  ModularGroup.isCompact_truncatedFundamentalDomain T

def islands (T : ℝ) : Set ℍ :=
  ⋃ q, (fun z => shard q • z) '' tile T

theorem islands_compact (T : ℝ) : IsCompact (islands T) :=
  isCompact_iUnion fun _ => (tile_compact T).image (continuous_smul_sl _)

scoped instance (T : ℝ) : IsFiniteMeasure (bucket T) := by
  have : IsFiniteMeasure (volume.restrict (tile T)) :=
    isFiniteMeasure_restrict.mpr ((tile_compact T).measure_lt_top).ne
  unfold bucket
  infer_instance

theorem ae_islands (T : ℝ) : ∀ᵐ z ∂bucket T, z ∈ islands T := by
  suffices ∀ q, ∀ᵐ z ∂(volume.restrict (tile T)).map (fun z => shard q • z), z ∈ islands T by
    change bucket T (islands T)ᶜ = 0
    rw [bucket,Measure.sum_apply _ (islands_compact T).measurableSet.compl]
    exact ENNReal.tsum_eq_zero.mpr (fun q => this q)
  intro q
  rw [ae_map_iff (p := fun z => z ∈ islands T) (continuous_smul_sl _).aemeasurable (islands_compact T).measurableSet]
  filter_upwards [ae_restrict_mem (tile_compact T).measurableSet] with z hz
  exact mem_iUnion.mpr ⟨q,z,hz,rfl⟩

theorem in_bucket {E : Type*} [NormedAddCommGroup E] {F : ℍ → E}
    (h : Continuous F) (T : ℝ) : Integrable F (bucket T) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_islands T)]
  exact h.continuousOn.integrableOn_compact (islands_compact T)

theorem trunc_add (hf : Continuous f) (hg : Continuous g) (T : ℝ) :
    trunc T (fun z => f z + g z) = trunc T f + trunc T g :=
  integral_add (in_bucket hf T) (in_bucket hg T)

theorem trunc_eq (hf : Continuous f) (T : ℝ) :
    trunc T f = ∫ z in tile T, chorus 0 f z := by
  rw [trunc,bucket,integral_sum_measure (by exact in_bucket hf T),tsum_fintype]
  simp only [chorus_zero]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl (fun q _ =>
      integral_map (continuous_smul_sl _).aemeasurable hf.aestronglyMeasurable)
  · exact fun q _ =>
      (hf.comp (continuous_smul_sl _)).continuousOn.integrableOn_compact (tile_compact T)

theorem trunc_anti (hf : Continuous f) (hi : Invariant grp 0 f)
    (hd : ∀ z, f (deck • z) = - f z) (T : ℝ) :
    trunc T f = 0 := by
  rw [trunc_eq hf, chorus_anti hi hd, integral_zero]

/-- f is C¹ and L f = g. -/
def Low (f g : ℍ → ℂ) : Prop := Draws f (fun z => g z / (z.im : ℂ)^2)

theorem im_c_ne (z : ℍ) : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_ne_zero

namespace Low

theorem continuous (h : Low f g) : Continuous f := Draws.continuous h

theorem down (h : Low f g) : Continuous g := by
  have c := (Draws.down h).mul ((Complex.continuous_ofReal.comp continuous_im).pow 2)
  change Continuous (fun z => g z / (z.im : ℂ)^2 * (z.im : ℂ)^2) at c
  simpa only [div_mul_cancel₀ _ (pow_ne_zero _ (im_c_ne _))] using c

theorem slash (h : Low f g) (γ : SL(2,ℤ)) :
    Low (f ∣[(2:ℤ)] γ) (g ∣[(0:ℤ)] γ) := by
  have t := (Draws.pre h _ (jac_hol γ).continuous (smul_deriv γ)).mul
    (Draws.hol (jac_hol γ))
  rw [Low,funext (slash_two f γ)]
  refine t.adjust (fun z => ?_)
  rw [mul_zero,add_zero, slash_zero]
  rw [← mul_div_assoc, div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero _ (im_c_ne _)) (pow_ne_zero _ (im_c_ne _))]
  rw [im_smul_sq]
  ring

theorem trace (h : Low f g) : Low (chorus 2 f) (chorus 0 g) :=
  (Draws.sum (s := Finset.univ) (fun q _ => h.slash (shard q))).adjust (fun z => by
    rw [chorus,Finset.sum_div])

end Low

variable {t : ℝ}

def left : ℝ := -(1/2)
def right : ℝ := 1/2

theorem left_le : left ≤ right := by norm_num [left,right]

theorem band_eq (t) (f) : band t f = ∫ x in Ioc left right, f (pt x t) :=
  intervalIntegral.integral_of_le left_le

theorem band_int (hf : Continuous f) (ht : 0 < t) :
    IntervalIntegrable (fun x => f (pt x t)) volume left right :=
  (hf.comp (continuous_pt ht)).intervalIntegrable _ _

theorem band_add (hf : Continuous f) (hg : Continuous g) (ht : 0 < t) :
    band t (fun z => f z + g z) = band t f + band t g :=
  intervalIntegral.integral_add (band_int hf ht) (band_int hg ht)

theorem band_sub (hf : Continuous f) (hg : Continuous g) (ht : 0 < t) :
    band t (fun z => f z - g z) = band t f - band t g :=
  intervalIntegral.integral_sub (band_int hf ht) (band_int hg ht)

theorem band_mul (c : ℂ) (t f) :
    band t (fun z => c * f z) = c * band t f :=
  intervalIntegral.integral_const_mul ..

theorem band_sum {ι : Type*} {F : ι → ℍ → ℂ} {s : Finset ι}
    (hf : ∀ i ∈ s, Continuous (F i)) (ht : 0 < t) :
    band t (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, band t (F i) :=
  intervalIntegral.integral_finsetSum (fun i e => band_int (hf i e) ht)

theorem band_bound {C : ℝ} (hf : ∀ x ∈ Icc left right, ‖f (pt x t)‖ ≤ C) :
    ‖band t f‖ ≤ C := by
  calc
    _ ≤ C * |right-left| := intervalIntegral.norm_integral_le_of_norm_le_const (by
      rw [uIoc_of_le left_le]
      exact fun x e => hf x (Ioc_subset_Icc_self e))
    _ = C := by norm_num [left,right]

theorem pt_cont {X : Type*} [TopologicalSpace X] {a b : X → ℝ} {x}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (h : 0 < b x) :
    ContinuousAt (fun w => pt (a w) (b w)) x :=
  (mdifferentiableAt_ofComplex (by simpa using h)).continuousAt.comp
    ((Complex.continuous_ofReal.continuousAt.comp ha).add
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hb)))

theorem band_cts (hf : Continuous f) (ht : 0 < t) :
    ContinuousAt (fun u => band u f) t := by
  suffices ContinuousOn (fun u => band u f) (Ioi 0) from
    this.continuousAt (Ioi_mem_nhds ht)
  rw [_root_.continuousOn_iff_continuous_domRestrict]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u : Ioi (0:ℝ) => fun x => f (pt x u)) (continuous_iff_continuousAt.mpr fun p =>
      hf.continuousAt.comp (pt_cont continuous_snd.continuousAt
        (continuous_subtype_val.comp continuous_fst).continuousAt p.1.property)) _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
