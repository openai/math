module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Aim
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI

/-! Focusing can be done simultaneously on the width axis once the
regularity law holds (`transfer:focus`, `transfer:regular`). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal
open scoped NNReal

namespace KernelSource

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [Arith.Coherent R] {k : KernelSource R G}
variable {f : Profile G} {w v : ℝ}

namespace RegularLaws

lemma height_eq (h : k.RegularLaws) (hf : LowerSemicontinuous f) (w : ℝ) :
    k.height w f = ENNReal.ofReal ((w - f.mass) * f.moment) + k.surcharge f w :=
  (add_tsub_cancel_of_le (h.height_lb hf w)).symm

lemma surcharge_expand (h : k.RegularLaws) (hf : LowerSemicontinuous f)
    (hw : f.mass ≤ w) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hv : t * (v - f.mass) ≤ w - f.mass) :
    ENNReal.ofReal t * k.surcharge f v ≤ k.surcharge f w := by
  rcases le_total v w with hvw|hvw
  · exact (mul_le_of_le_one_left bot_le (by simpa using ENNReal.ofReal_le_ofReal ht')).trans
      ((h.monotone_surcharge hf) hvw)
  let a : ℝ≥0 := ⟨t, ht⟩
  let b : ℝ≥0 := ⟨1-t, sub_nonneg.mpr ht'⟩
  have hab : a + b = 1 := NNReal.eq (show t + (1-t) = 1 by ring)
  have hl : a • v + b • f.mass ≤ w := by
    change t * v + (1-t) * f.mass ≤ _
    linarith only [hv]
  rw [show ENNReal.ofReal t = (a : ℝ≥0∞) from (ENNReal.coe_nnreal_eq a).symm,
    ← smul_eq_mul, ← ENNReal.smul_def]
  exact (le_add_of_nonneg_right bot_le).trans
    (((h.concave_surcharge hf).2 (Set.mem_Ici.mpr (hw.trans hvw)) Set.self_mem_Ici
      zero_le zero_le hab).trans ((h.monotone_surcharge hf) hl))

end RegularLaws

namespace Aims

variable [T2Space G] [SecondCountableTopology G]
  {ι : Type*} {l : Filter ι} {z : TimeGroup G} {F : ι → Profile G} {v : ι → ℝ}

omit [Arith.Coherent R] in
lemma surcharge (h : k.Aims l v z F)
    (hv : ∀ᶠ i in l, (F i).mass ≤ v i) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ i in l, k.surcharge (F i) (v i) ≤ ENNReal.ofReal (c * (F i).mass) := by
  filter_upwards [h.cheap (half_pos hc), hv, h.moment_pos, h.mass_pos,
    h.moment.eventually (ge_mem_nhds (half_pos hc))] with i hi hv hmp hp hm
  rw [KernelSource.surcharge, tsub_le_iff_right,
    ← ENNReal.ofReal_add (mul_nonneg hc.le hp.le) (mul_nonneg (sub_nonneg.mpr hv) hmp.le)]
  refine hi.trans (ENNReal.ofReal_le_ofReal ?_)
  have hl := mul_le_mul_of_nonneg_right (show (F i).moment ≤ c/2 from hm) hp.le
  linarith only [hl]

lemma change_width (h : k.Aims l v z F) (hk : k.RegularLaws) (hw : 0 < w)
    (hv : ∀ᶠ i in l, w ≤ v i) {u : ι → ℝ} {C : ℝ} (hu : ∀ᶠ i in l, u i ≤ C) :
    k.Aims l u z F := by
  obtain ⟨t,ht,ht',htC⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * C ≤ w/2 := by
    by_cases hC : 0 < C
    · exact ⟨_, lt_min zero_lt_one (div_pos (half_pos hw) hC), min_le_left ..,
        (le_div_iff₀ hC).mp (min_le_right ..)⟩
    exact ⟨1,one_pos,le_rfl,by rw [one_mul]; exact (not_lt.mp hC).trans (half_pos hw).le⟩
  have hv' : ∀ᶠ i in l, (F i).mass ≤ v i := by
    filter_upwards [hv, h.mass.eventually (ge_mem_nhds hw)] with i hi hi' using le_trans hi' hi
  intro U hU c hc
  filter_upwards [hv, hu, hv', h.moment_pos, h U hU c hc,
    h.surcharge hv' (mul_pos ht hc), h.mass.eventually (ge_mem_nhds (half_pos hw))] with
    i hv hu hmv hm hf hs hmw
  change (F i).mass ≤ w/2 at hmw
  have hf0 := hf.mass_pos.le
  have hl : t * (u i - (F i).mass) ≤ v i - (F i).mass :=
    (mul_le_mul_of_nonneg_left ((sub_le_self _ hf0).trans hu) ht.le).trans
      (htC.trans (by linarith only [hv,hmw]))
  have hs' := (hk.surcharge_expand hf.lsc hmv ht.le ht' hl).trans hs
  rw [mul_assoc, ENNReal.ofReal_mul ht.le,
    ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top] at hs'
  refine ⟨hf.mass_pos, hf.lsc, hf.support, hf.le, ?_⟩
  rcases lt_or_ge (u i) 0 with hneg|hpos
  · rw [k.height_of_neg hneg]; exact zero_le
  rw [hk.height_eq hf.lsc,
    ENNReal.ofReal_add (mul_nonneg hpos hm.le) (mul_nonneg hc.le hf0)]
  exact add_le_add (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (sub_le_self _ hf0) hm.le)) hs'

end Aims

variable [T2Space G] [SecondCountableTopology G]

/-- All positive widths have the same focusing filter. -/
lemma RegularLaws.focusing_eq (hk : k.RegularLaws) (hw : 0 < w) (hv : 0 < v)
    (z : TimeGroup G) : k.focusing w z = k.focusing v z :=
  le_antisymm
    (tendsto_id'.mp (aims_const.mp ((k.aims_focusing w z).change_width hk hw
      (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_rfl))))
    (tendsto_id'.mp (aims_const.mp ((k.aims_focusing v z).change_width hk hv
      (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_rfl))))

end KernelSource

end OAI.NumberTheory.Langlands.ArithmeticIntersections
