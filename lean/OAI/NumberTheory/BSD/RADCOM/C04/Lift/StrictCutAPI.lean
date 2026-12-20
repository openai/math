module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.StrictCut
public import OAI.NumberTheory.HeckeWeil.AR.CutLaw
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Strict levels and score laws
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR Filter Set
open scoped Topology

variable {X : Type*} [Flags X] {x y : X} {s t : ℝ}

theorem cut_le_strictCut (x : X) (h : s < t) : cut x t ≤ strictCut x s :=
  le_iSup₂_of_le t h le_rfl

theorem strictCut_le_cut (x : X) (t : ℝ) : strictCut x t ≤ cut x t :=
  iSup₂_le fun _ h => antitone_cut x h.le

theorem antitone_strictCut (x : X) : Antitone (strictCut x) :=
  fun _ _ hst => iSup₂_le fun _ hu => cut_le_strictCut x (hst.trans_lt hu)

theorem strictCut_mono (h : x ≤ y) (t : ℝ) : strictCut x t ≤ strictCut y t :=
  iSup₂_mono fun _ _ => cut_mono h _

theorem strictCut_iSup (x : X) (t : ℝ) : strictCut x t = ⨆ s > t, strictCut x s := by
  refine le_antisymm (iSup₂_le fun u hu => ?_) (iSup₂_le fun _ h => antitone_strictCut x h.le)
  obtain ⟨s, hs, hs'⟩ := exists_between hu
  exact le_iSup₂_of_le s hs (cut_le_strictCut x hs')

theorem tendsto_cut_right (x : X) (t : ℝ) :
    Tendsto (cut x) (𝓝[>] t) (𝓝 (strictCut x t)) := by
  rw [← tendsto_comp_coe_Ioi_atBot]
  have := tendsto_atBot_iSup (f := fun s : Ioi t => cut x s) (fun _ _ h => antitone_cut x h)
  rwa [iSup_subtype] at this

theorem tendsto_cut_left (x : X) (t : ℝ) :
    Tendsto (cut x) (𝓝[<] t) (𝓝 (cut x t)) :=
  (cut_left x t).mono Iio_subset_Iic_self

theorem cut_eq_iInf_strictCut (x : X) (t : ℝ) : cut x t = ⨅ s < t, strictCut x s := by
  refine le_antisymm (le_iInf₂ fun s h => cut_le_strictCut x h)
    (ge_of_tendsto (tendsto_cut_left x t) ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact iInf₂_le_of_le s hs (strictCut_le_cut x s)

theorem tendsto_strictCut_right (x : X) (t : ℝ) :
    Tendsto (strictCut x) (𝓝[>] t) (𝓝 (strictCut x t)) := by
  rw [strictCut_iSup x t, ← tendsto_comp_coe_Ioi_atBot]
  have := tendsto_atBot_iSup (f := fun s : Ioi t => strictCut x s)
    (fun _ _ h => antitone_strictCut x h)
  rwa [iSup_subtype] at this

theorem tendsto_strictCut_left (x : X) (t : ℝ) :
    Tendsto (strictCut x) (𝓝[<] t) (𝓝 (cut x t)) := by
  rw [cut_eq_iInf_strictCut x t, ← tendsto_comp_coe_Iio_atTop]
  have := tendsto_atTop_iInf (f := fun s : Iio t => strictCut x s)
    (fun _ _ h => antitone_strictCut x h)
  rwa [iInf_subtype] at this

theorem strictCut_eq_cut_iff_continuousAt :
    strictCut x t = cut x t ↔ ContinuousAt (cut x) t := by
  refine ⟨fun h => ?_, fun h =>
    tendsto_nhds_unique (tendsto_cut_right x t) h.continuousWithinAt⟩
  rw [continuousAt_iff_continuous_left_right]
  exact ⟨cut_left x t, continuousWithinAt_Ioi_iff_Ici.mp
    (show Tendsto (cut x) _ (𝓝 (cut x t)) from h ▸ tendsto_cut_right x t)⟩

theorem le_iff_strictCut : x ≤ y ↔ ∀ t, strictCut x t ≤ strictCut y t := by
  refine ⟨strictCut_mono, fun h => le_iff_cut.mpr fun t => ?_⟩
  rw [cut_eq_iInf_strictCut, cut_eq_iInf_strictCut]
  exact iInf₂_mono (fun s _ => h s)

theorem strictCut_ext (h : ∀ t, strictCut x t = strictCut y t) : x = y :=
  le_antisymm (le_iff_strictCut.mpr fun t => (h t).le)
    (le_iff_strictCut.mpr fun t => (h t).ge)

theorem strictCut_eq_bot : strictCut x t = ⊥ ↔ x ≤ anchor t := by
  rw [le_anchor_iff, strictCut, iSup_eq_bot]
  simp only [iSup_eq_bot]

theorem strictCut_anchor (s t : ℝ) :
    strictCut (anchor s : X) t = if t < s then ⊤ else ⊥ := by
  split
  next h =>
    apply top_unique
    simpa [cut_anchor] using cut_le_strictCut (anchor s : X) h
  next h =>
    exact strictCut_eq_bot.mpr (monotone_shift 0 (le_of_not_gt h))

theorem strictCut_zero (t : ℝ) :
    strictCut (0 : X) t = if t < 0 then ⊤ else ⊥ := by
  rw [← anchor_zero (X := X), strictCut_anchor]

theorem strictCut_ind (U : Obj X) (t : ℝ) :
    strictCut (ind U) t = if t < 0 then ⊤ else if t < 1 then U else ⊥ := by
  split
  next h =>
    apply top_unique
    simpa [cut_ind] using cut_le_strictCut (ind U) h
  next h =>
    have he (s : ℝ) (hs : t < s) :
        cut (ind U) s = if s ≤ 1 then U else ⊥ := by
      rw [cut_ind, ite_eq_right ((le_of_not_gt h).trans_lt hs).not_ge]
    split
    next ht =>
      apply le_antisymm (iSup₂_le fun s hs => ?_)
      · simpa only [cut_ind_one, strictCut] using cut_le_strictCut (ind U) ht
      · rw [he s hs]
        split <;> [exact le_rfl; exact bot_le]
    next ht =>
      apply bot_unique (iSup₂_le fun s hs => ?_)
      rw [he s hs, ite_eq_right ((le_of_not_gt ht).trans_lt hs).not_ge]

theorem strictCut_shift (x : X) (s t : ℝ) :
    strictCut (shift x s) t = strictCut x (t - s) := by
  apply le_antisymm
  · refine iSup₂_le fun u hu => ?_
    rw [cut_shift]
    exact cut_le_strictCut x (by simpa using hu)
  · refine iSup₂_le fun u hu => ?_
    simpa only [cut_shift, add_sub_cancel_right] using
      cut_le_strictCut (shift x s) (sub_lt_iff_lt_add.mp hu)

theorem strictCut_dil (hs : 0 < s) (x : X) (t : ℝ) :
    strictCut (dil s x) t = strictCut x (t / s) := by
  apply le_antisymm
  · refine iSup₂_le fun u hu => ?_
    rw [cut_dil hs]
    exact cut_le_strictCut x ((div_lt_div_iff_of_pos_right hs).mpr hu)
  · refine iSup₂_le fun u hu => ?_
    simpa only [cut_dil hs, mul_div_cancel_right₀ _ hs.ne'] using
      cut_le_strictCut (dil s x) ((div_lt_iff₀ hs).mp hu)

variable [CutTheory X]

theorem strictCut_sup (x y : X) (t : ℝ) :
    strictCut (x ⊔ y) t = strictCut x t ⊔ strictCut y t :=
  tendsto_nhds_unique (tendsto_cut_right _ t)
    (((tendsto_cut_right x t).sup_nhds (tendsto_cut_right y t)).congr
      (fun u => (cut_sup x y u).symm))

theorem strictCut_inf (x y : X) (t : ℝ) :
    strictCut (x ⊓ y) t = strictCut x t ⊓ strictCut y t :=
  tendsto_nhds_unique (tendsto_cut_right _ t)
    (((tendsto_cut_right x t).inf_nhds (tendsto_cut_right y t)).congr
      (fun u => (cut_inf x y u).symm))

theorem strictCut_clip (x : X) (a b t : ℝ) :
    strictCut (clip x a b) t =
      if t < a then ⊤ else if t < b then strictCut x t else ⊥ := by
  rw [clip, strictCut_sup, strictCut_inf, strictCut_anchor, strictCut_anchor]
  split_ifs <;> simp

variable {Y : Type*} [Flags Y]

omit [CutTheory X] in
theorem len_strictCut_eq_iff (x : X) (y : Y) :
    (∀ t, len (strictCut x t) = len (strictCut y t)) ↔
    ∀ t, len (cut x t) = len (cut y t) :=
  ⟨fun h t => tendsto_nhds_unique ((tendsto_strictCut_left x t).len.congr h)
      (tendsto_strictCut_left y t).len,
   fun h t => tendsto_nhds_unique ((tendsto_cut_right x t).len.congr h)
      (tendsto_cut_right y t).len⟩

variable [CutTheory Y]

theorem len_eq_of_strictCut {x : X} {y : Y}
    (h : ∀ t, len (strictCut x t) = len (strictCut y t)) :
    len x = len y := by
  replace h := (len_strictCut_eq_iff x y).mp h
  have ht : total (Obj X) = total (Obj Y) :=
    tendsto_nhds_unique ((tendsto_cut_bot x).len.congr h) (tendsto_cut_bot y).len
  rw [len_eq_cut x, len_eq_cut y]
  simp_rw [tailLen, ht, h]

open MeasureTheory
variable [LawTheory X] [LawTheory Y]

theorem displ_strictCut (x : X) (t : ℝ) :
    (displ 0 x).real (Ioi t) = len (strictCut x t) := by
  have e : (⋃ s : Ioi t, Ici (s : ℝ)) = Ioi t := by
    ext z
    simp only [mem_iUnion, mem_Ioi, mem_Ici]
    exact ⟨fun ⟨s, hs⟩ => lt_of_lt_of_le (show t < (s : ℝ) from s.property) hs,
      fun hz => ⟨⟨z, hz⟩, le_refl z⟩⟩
  have he : Tendsto (fun s => (displ 0 x) (Ici s)) (𝓝[>] t) (𝓝 ((displ 0 x) (Ioi t))) := by
    rw [← tendsto_comp_coe_Ioi_atBot, ← congrArg (displ 0 x) e]
    exact tendsto_measure_iUnion_atBot (μ := displ 0 x) (s := fun z : Ioi t => Ici (z : ℝ))
      (fun _ _ h => Ici_subset_Ici.mpr h)
  have ht : Tendsto (fun s => (displ 0 x).real (Ici s)) (𝓝[>] t)
      (𝓝 ((displ 0 x).real (Ioi t))) := (ENNReal.tendsto_toReal (by finiteness)).comp he
  exact tendsto_nhds_unique (ht.congr (tail_displ x)) (tendsto_cut_right x t).len

theorem len_strictCut_eq_iff_displ (x : X) (y : Y) :
    (∀ t, len (strictCut x t) = len (strictCut y t)) ↔
    displ 0 x = displ 0 y := by
  simp_rw [len_strictCut_eq_iff, ← tail_displ]
  constructor
  · intro h
    refine Measure.ext_of_Ici _ _ fun t => ?_
    rw [← ofReal_measureReal, ← ofReal_measureReal (μ := displ 0 y), h t]
  · intro h t
    rw [h]

theorem len_strictCut_eq_iff_gap [StrikeAPI] (x : X) (y : Y) :
    (∀ t, len (strictCut x t) = len (strictCut y t)) ↔
    ∀ t, gap x (anchor t) = gap y (anchor t) := by
  rw [len_strictCut_eq_iff_displ]
  change _ ↔ ∀ t, call 0 x t = call 0 y t
  constructor
  · intro h t
    rw [← displ_call, ← displ_call, h]
  · intro h
    exact displ_unique (displ_int ..) fun t => (h t).trans (displ_call ..).symm

end OAI.NumberTheory.BSD.RADCOM
