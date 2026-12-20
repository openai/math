module

public import OAI.NumberTheory.BSD.C14.Separate.Market

/-!
# Area under survival curves
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness HeckeWeil.AR MeasureTheory

private abbrev μ := volume.restrict (Set.Ioc (-3:ℝ) 3)

variable {a b c d : ℝ → ℝ}

private lemma area_int (ha : Antitone a) : Integrable a μ := by
  exact (ha.intervalIntegrable (a := -3) (b := 3)).1

lemma area_pair (ha : Antitone a) (hb : Antitone b) (hc : Antitone c) (hd : Antitone d)
    (h : ∀ t, a t + b t ≤ c t + d t) :
    area a + area b ≤ area c + area d := by
  have := integral_mono ((area_int ha).add (area_int hb)) ((area_int hc).add (area_int hd)) h
  rw [integral_add' (area_int ha) (area_int hb), integral_add' (area_int hc) (area_int hd)] at this
  unfold area
  linarith only [this]

lemma area_mono (ha : Antitone a) (hb : Antitone b) (h : ∀ t, a t ≤ b t) :
    area a ≤ area b :=
  sub_le_sub (integral_mono (area_int ha) (area_int hb) h) le_rfl

variable {X : Type*} [Flags X] {x : X}

def tail (x : X) (t : ℝ) : ℝ := len (cut x t)

lemma tail_anti (x : X) : Antitone (tail x) := fun _ _ h => len_mono (antitone_cut x h)

lemma integral_tail {r : ℝ} (hr : 0 ≤ r) (hx : InCap (-r) r x) :
    (∫ t in Set.Ioc (-r) r, tail x t) = len x + r * rate X := by
  rw [← sub_eq_iff_eq_add, len_eq_cut,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := tailLen (cut x)) (s := Set.Ioc (-r) r)]
  · have he : tailLen (cut x) = fun t =>
        tail x t - (Set.Iic (0:ℝ)).indicator (fun _ => total (Obj X)) t := rfl
    rw [he, integral_sub (tail_anti x).intervalIntegrable.1
      ((integrable_const _).indicator measurableSet_Iic),
      setIntegral_indicator measurableSet_Iic,
      Set.Ioc_inter_Iic, min_eq_right hr, setIntegral_const, Real.volume_real_Ioc]
    simp [hr, total_obj]
  · intro t ht
    rcases le_or_gt t (-r) with e|e
    · simp [tailLen, hx.cut_top e, show t ≤ 0 by linarith]
    · have hi := lt_of_not_ge fun h => ht ⟨e,h⟩
      simp [tailLen, hx.cut_bot hi, (hr.trans_lt hi).not_ge]

lemma Boxed.inCap (hx : Boxed x) : InCap (-1) 1 x := hx

lemma Boxed.area (hx : Boxed x) (h : rate X = 1) : Separate.area (tail x) = len x := by
  rw [Separate.area,
    integral_tail (by norm_num) (hx.inCap.mono (by norm_num) (by norm_num)),
    h, mul_one, add_sub_cancel_right]

lemma area_tail (hx : InCap (-3) 3 x) (h : 0 < rate X) :
    area (fun t => tail x t / rate X) = len x / rate X := by
  rw [area, integral_div, integral_tail (by norm_num) hx]
  field_simp
  ring

lemma gap_area (ha : Antitone a) (hb : Antitone b) (h : ∀ t, a t ≤ b t)
    {t r : ℝ} (ht : t ≤ 3) (hr : 0 < r) (hl : -3 ≤ t-r) :
    b t ≤ a (t-r) + (area b - area a)/r := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hr]
  let f := (Set.Ioc (t-r) t).indicator (fun _ => b t - a (t-r))
  have harea : ∫ x, f x ∂μ ≤ ∫ x, b x - a x ∂μ := by
    refine integral_mono ((integrable_const _).indicator measurableSet_Ioc)
      ((area_int hb).sub (area_int ha)) fun x => ?_
    change f x ≤ b x - a x
    by_cases hx : x ∈ Set.Ioc (t-r) t
    · rw [show f x = _ from Set.indicator_of_mem hx _]
      exact sub_le_sub (hb hx.2) (ha hx.1.le)
    · rw [show f x = _ from Set.indicator_of_notMem hx _]
      exact sub_nonneg.mpr (h x)
  rw [integral_sub (area_int hb) (area_int ha)] at harea
  dsimp only [f, μ] at harea
  rw [setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc hl ht),
    setIntegral_const, Real.volume_real_Ioc, sub_sub_cancel,
    max_eq_left hr.le, smul_eq_mul] at harea
  unfold area
  linarith only [harea]

end OAI.NumberTheory.BSD.C14.Separate
