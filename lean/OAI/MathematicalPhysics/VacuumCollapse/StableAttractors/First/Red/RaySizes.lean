module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Gentle
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Length quantities in ray dynamics

`width` measures tangent variation, `rayFreq` is normalized
frequency. The state has two dilation scales (space and frequency).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

namespace RaySizes

theorem width_nonneg (y v : RayPt) : 0 ≤ width y v := /-impl-/
  le_max_of_le_left (div_nonneg (len_nonneg _) (len_nonneg _))

theorem width_sub (y v w : RayPt) :
    width y (v - w) ≤ width y v + width y w := /-impl-/ by
  rw [width, Prod.fst_sub, Prod.snd_sub]
  apply max_le
  · apply (div_le_div_of_nonneg_right (len_sub_le ..) (len_nonneg _)).trans
    rw [add_div]
    exact add_le_add (le_max_left ..) (le_max_left ..)
  · apply (div_le_div_of_nonneg_right (len_sub_le ..) (len_nonneg _)).trans
    rw [add_div]
    exact add_le_add (le_max_right ..) (le_max_right ..)

theorem width_smul (y v : RayPt) (a : ℝ) : width y (a • v) = |a| * width y v := /-impl-/ by
  simp only [width, Prod.smul_fst, Prod.smul_snd, len_smul, mul_div_assoc,
    mul_max_of_nonneg _ _ (abs_nonneg a)]

theorem width_pos {y v : RayPt} (hy : y ∈ rays) (hv : v ≠ 0) : 0 < width y v := /-impl-/ by
  by_cases h : v.1 = 0
  · have n : v.2 ≠ 0 := fun e => hv (Prod.ext h e)
    exact lt_max_iff.mpr (.inr (div_pos (len_pos.mpr n) (len_pos.mpr hy.2)))
  · exact lt_max_iff.mpr (.inl (div_pos (len_pos.mpr h) (len_pos.mpr hy.1)))

theorem width_cont {X : Type} [TopologicalSpace X] {x : X} {y v : X → RayPt}
    (cy : ContinuousAt y x) (cv : ContinuousAt v x) (hy : y x ∈ rays) :
    ContinuousAt (fun z => width (y z) (v z)) x := /-impl-/
  ((continuous_len.continuousAt.comp cv.fst).div (continuous_len.continuousAt.comp cy.fst)
      (len_pos.mpr hy.1).ne').max
    ((continuous_len.continuousAt.comp cv.snd).div (continuous_len.continuousAt.comp cy.snd)
      (len_pos.mpr hy.2).ne')

theorem rayFreq_nonneg (y) : 0 ≤ rayFreq y := /-impl-/
  mul_nonneg (len_nonneg _) (len_nonneg _)

theorem rayFreq_pos {y : RayPt} (hy : y ∈ rays) : 0 < rayFreq y := /-impl-/
  mul_pos (len_pos.mpr hy.1) (len_pos.mpr hy.2)

theorem continuous_rayFreq : Continuous rayFreq := /-impl-/
  (continuous_len.comp continuous_fst).mul (continuous_len.comp continuous_snd)

variable {a b : ℝ}

def resize (a b : ℝ) : RayPt →L[ℝ] RayPt :=
  (a • ContinuousLinearMap.id ℝ _).prodMap (b • ContinuousLinearMap.id ℝ _)

theorem resize_eq (z) : resize a b z = (a • z.1, b • z.2) := /-impl-/ rfl

theorem resized (ha : 0 < a) (hb : 0 < b) {z} (hz : z ∈ rays) :
    resize a b z ∈ rays := /-impl-/ ⟨smul_ne_zero ha.ne' hz.1, smul_ne_zero hb.ne' hz.2⟩

theorem width_resize (ha : 0 < a) (hb : 0 < b) (y v : RayPt) :
    width (resize a b y) (resize a b v) = width y v := /-impl-/ by
  change max (len (a • v.1) / len (a • y.1)) (len (b • v.2) / len (b • y.2)) = _
  simp only [len_smul, abs_of_pos ha, abs_of_pos hb, mul_div_mul_left _ _ ha.ne',
    mul_div_mul_left _ _ hb.ne', width]

theorem rayFreq_resize (ha : 0 < a) (hb : 0 < b) (y) :
    rayFreq (resize a b y) = (a*b) * rayFreq y := /-impl-/ by
  simp only [rayFreq, resize_eq, len_smul, abs_of_pos ha, abs_of_pos hb]
  exact mul_mul_mul_comm ..

end RaySizes

open RaySizes
variable {g : Met} {K L : ℝ}

theorem gentleStep.weaken {t : ℝ} {z} (h : gentleStep g t z K) (hle : K ≤ L) :
    gentleStep g t z L := /-impl-/
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hle (rayFreq_nonneg _)),
    h.2.1.trans (mul_le_mul_of_nonneg_right hle (rayFreq_nonneg _)),
    fun v => ⟨(h.2.2 v).1.trans (mul_le_mul_of_nonneg_right hle (width_nonneg ..)),
      (h.2.2 v).2.trans (mul_le_mul_of_nonneg_right hle (width_nonneg ..))⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
