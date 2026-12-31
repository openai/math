module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Harvest
import OAI.Analysis.Langlands.Age.Pitch
import OAI.Analysis.Langlands.Age.Score.Kernel
import OAI.Analysis.Langlands.Age.Mask
import OAI.Analysis.Langlands.Age.Convolve

/-!

# Making packets

Convolve two boxes to get spectral test slots with exact plateaux.
-/

section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory
open scoped ENNReal

open TimeGroup Set

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

namespace Ribbon

open Analysis.Langlands

variable (r : Ribbon R) (v : Bool)

def shoal : Set R.Time :=
  {x | x.toAdd ∈ Ioc r.lo r.hi} ×ˢ {y | R.paint y = R.paint r.hue}

lemma shoal_mass : kappa R.G r.shoal = ENNReal.ofReal r.area := by
  rw [shoal,kappa,Measure.prod_prod]
  rw [show volume {x : Multiplicative ℝ | x.toAdd ∈ Ioc r.lo r.hi} = _ from
    preserving_toAdd.measure_preimage measurableSet_Ioc.nullMeasurableSet]
  rw [area, ENNReal.ofReal_mul r.width_pos.le]
  simp [width,Spectrum.inkMass,Measure.real]

lemma clopen : IsClopen {x | R.paint x = R.paint r.hue} := by
  refine ⟨?_,R.color _⟩
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr fun y hy =>
    ⟨_,?_,R.color y,rfl⟩
  exact fun x hx he => hy (hx.symm.trans he)

def paste : Age R.G :=
  (Age.box (if v then -1/2 else 1/2) r.lo r.hi).mask r.clopen

lemma paste_apply (z : R.Time) :
    air v z * r.paste v z = r.shoal.indicator (fun _ => 1) z := by
  by_cases h : R.paint z.2 = R.paint r.hue <;>
    by_cases k : z.1.toAdd ∈ Ioc r.lo r.hi <;>
    simp only [paste,Age.mask_apply,indicator,mem_preimage,mem_ofPred,Age.box_apply,
      shoal,mem_prod,h,k] <;>
    cases v <;> norm_num [air,Age.u]
  rw [←Real.exp_add]
  ring_nf
  simp

lemma total : ∫ z, air v z * r.paste v z ∂kappa R.G = r.area := by
  have hm : MeasurableSet r.shoal := (measurableSet_Ioc.preimage
      (by fun_prop : Measurable (fun x : Multiplicative ℝ => x.toAdd))).prod
    (R.color _).measurableSet
  simp [paste_apply, integral_indicator hm,Measure.real,shoal_mass,r.area_pos.le]

lemma on {z : R.Time} (hz : r.paste v z ≠ 0) : z ∈ r.shoal := by
  by_contra mf
  have h := r.paste_apply v z
  rw [indicator_of_notMem mf] at h
  exact mul_ne_zero (air_pos v z).ne' hz h

lemma paste_nonneg : 0 ≤ r.paste v := Age.le_iff.mpr fun z =>
  nonneg_of_mul_nonneg_right (by rw [paste_apply]; exact indicator_nonneg (fun _ _ => zero_le_one) z)
    (air_pos v z)

lemma compact : (r.paste v).Compact := by
  refine ⟨max (-r.lo) r.hi,fun z hz => ?_⟩
  by_contra nz
  obtain ⟨⟨l,u⟩,-⟩ := r.on v nz
  exact hz ⟨(neg_le.mp (le_max_left ..)).trans l.le,u.trans (le_max_right ..)⟩

lemma air_pair (x y : R.Time) :
    air v y = air v x * air v (x⁻¹*y) := by rw [←air_mul,mul_inv_cancel_left]

lemma paste_int : Integrable (fun z => air v z * r.paste v z) (kappa R.G) := by
  cases v
  · simpa only [air,Bool.false_eq_true,↓reduceIte,one_mul] using (r.paste false).integrable
  · exact (r.paste true).integrable_u

lemma paste_eq (x y : R.Time) (ht : x.1 = y.1) (hc : R.paint x.2 = R.paint y.2) :
    r.paste v x = r.paste v y := by
  simp [paste,Age.mask_apply,indicator,Age.box_apply,ht]
  split <;> split <;> simp_all

variable (b : Ribbon R) (t : ℝ)

def pulp := (t/r.area) • (r.paste v).convolve (b.paste v)

lemma tile (ht : 0 ≤ t) : R.Tile (r.pulp v b t) where
  nonneg := smul_nonneg (div_nonneg ht r.area_pos.le)
    (Age.convolve_nonneg (r.compact _) (b.compact _) (r.paste_nonneg _) (b.paste_nonneg _))
  compact := ((r.compact _).convolve (b.compact _)).smul _
  continuous := continuous_const.mul (Age.continuous_convolve (r.compact _) (b.compact _))
  test := (R.valid.test_convolve (r.compact _) (b.compact _)).smul _

lemma pulp_eq (x y : R.Time) (ht : x.1 = y.1) (hc : R.paint x.2 = R.paint y.2) :
    r.pulp v b t x = r.pulp v b t y := by
  simp only [pulp,Age.smul_apply,Age.convolve_apply (r.compact v) (b.compact v)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [b.paste_eq v (z⁻¹*x) (z⁻¹*y)] <;> simp [ht,hc]

lemma support (z : R.Time) (ne : r.pulp v b t z ≠ 0) :
    ∃ x ∈ r.shoal, ∃ y ∈ b.shoal, z = x * y := by
  rw [pulp,Age.smul_apply,Age.coe_convolve (r.compact _) (b.compact _)] at ne
  obtain ⟨x,y,hx,hy,e⟩ := Age.exists_mul_of_conv_ne (right_ne_zero_of_mul ne)
  exact ⟨x,r.on v hx,y,b.on v hy,e⟩

lemma coated (z : R.Time) :
    air v z * r.pulp v b t z =
      t/r.area * ∫ x, air v x * r.paste v x *
        b.shoal.indicator (fun _ => (1 : ℝ)) (x⁻¹*z) ∂kappa R.G := by
  rw [pulp,Age.smul_apply,Age.convolve_apply (r.compact _) (b.compact _),
    mul_left_comm,← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← b.paste_apply v,air_pair v x z]; ring

lemma limit (ht : 0 ≤ t) (z : R.Time) : air v z * r.pulp v b t z ≤ t := by
  rw [coated]
  nth_rw 2 [← div_mul_cancel₀ t r.area_pos.ne']
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg ht r.area_pos.le)
  rw [←r.total v]
  refine integral_mono_of_nonneg ?_ (r.paste_int _) (Eventually.of_forall fun x => ?_)
  · exact Eventually.of_forall fun x => mul_nonneg
      (mul_nonneg (air_pos _ _).le (Age.le_iff.mp (r.paste_nonneg _) _))
      (indicator_nonneg (fun _ _ => zero_le_one) _)
  · exact mul_le_of_le_one_right
      (mul_nonneg (air_pos _ _).le (Age.le_iff.mp (r.paste_nonneg _) _))
      (by simp [indicator]; split <;> simp)

lemma exact_coat (z : R.Time) (h : ∀ x ∈ r.shoal, x⁻¹*z ∈ b.shoal) :
    air v z * r.pulp v b t z = t := by
  rw [coated]
  nth_rw 2 [← div_mul_cancel₀ t r.area_pos.ne']
  congr 1
  rw [←r.total v]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases n : r.paste v x = 0
  · simp [n]
  · simp [h x (r.on v n)]

end Ribbon

public theorem Spectrum.podRich (R : Spectrum ι) : R.PodRich := by
  intro v t ht coat core width nest
  obtain ⟨lo,hi,color⟩ := nest
  let ε := min (core.lo - coat.lo) (coat.hi - core.hi) / 3
  have pos : 0 < ε := div_pos (lt_min (sub_pos.mpr lo) (sub_pos.mpr hi)) (by norm_num)
  have left : 2*ε < core.lo - coat.lo := by
    dsimp [ε]
    linarith [min_le_left (core.lo - coat.lo) (coat.hi - core.hi)]
  have right : 2*ε < coat.hi - core.hi := by
    dsimp [ε]
    linarith [min_le_right (core.lo - coat.lo) (coat.hi - core.hi)]
  let r : Ribbon R := ⟨-ε,ε, by linarith,1⟩
  let b : Ribbon R := ⟨core.lo-ε,core.hi+ε, by linarith [core.lt],coat.hue⟩
  have sup (z) (hz : r.pulp v b t z ≠ 0) : z ∈ coat.band := by
    obtain ⟨x,⟨⟨xlo,xhi⟩,xc⟩,y,⟨⟨ylo,yhi⟩,yc⟩,rfl⟩ := r.support v b t z hz
    simp only [r,b,mem_ofPred_eq,map_one] at xc yc xlo xhi ylo yhi
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp [xc,yc]⟩
  have hue : R.PureColor (r.pulp v b t) :=
    ⟨⟨coat.hue, fun z h => not_ne_iff.mp (fun nz => h (sup z nz).2)⟩,
      fun _ _ _ h => r.pulp_eq v b t _ _ rfl h⟩
  refine ⟨⟨coat,core,⟨lo,hi,color⟩,width,_,r.tile v b t ht.le,hue,sup,
    r.limit v b t ht.le, ?_⟩,rfl,rfl⟩
  rintro z ⟨⟨zlo,zhi⟩,zc⟩
  apply r.exact_coat
  rintro x ⟨⟨xlo,xhi⟩,xc⟩
  simp only [r,mem_ofPred_eq,color,map_one] at xc zc xlo xhi
  exact ⟨⟨by simp [b]; linarith, by simp [b]; linarith⟩, by simp [b,xc,zc]⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
