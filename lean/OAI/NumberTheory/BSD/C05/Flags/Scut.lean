module

public import OAI.NumberTheory.BSD.C05.Flags.More

import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Strict upper levels
-/

public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory Filter Set
open scoped Topology

variable {X Y : Type*} [Flags X] [Flags Y] {L M : Type*} [RankLat L] [RankLat M]

namespace OAI.NumberTheory.BSD

variable {s t : ℝ} {x y : X}

lemma scut_le_cut (x : X) (t : ℝ) : scut x t ≤ cut x t :=
  iSup₂_le fun _ h => antitone_cut x h.le

lemma cut_le_scut (x : X) (h : s < t) : cut x t ≤ scut x s :=
  le_iSup₂_of_le t h le_rfl

lemma antitone_scut (x : X) : Antitone (scut x) :=
  fun _ _ h => iSup₂_le fun _ ht => cut_le_scut x (h.trans_lt ht)

lemma cut_eq_iInf_scut (x : X) (t : ℝ) : cut x t = ⨅ s < t, scut x s :=
  le_antisymm (le_iInf₂ fun _ h => cut_le_scut x h)
    (le_cut_of_forall_lt fun s h => iInf₂_le_of_le s h (scut_le_cut x s))

lemma scut_mono (h : x ≤ y) (t : ℝ) : scut x t ≤ scut y t :=
  iSup₂_le fun s hs => (cut_mono h s).trans (cut_le_scut y hs)

lemma le_iff_scut : x ≤ y ↔ ∀ t, scut x t ≤ scut y t :=
  ⟨scut_mono, fun h => le_iff_cut.mpr fun _ => le_cut_of_forall_lt fun s hs =>
    (cut_le_scut x hs).trans ((h s).trans (scut_le_cut y s))⟩

lemma scut_ext (h : ∀ t, scut x t = scut y t) : x = y :=
  le_antisymm (le_iff_scut.mpr fun t => (h t).le) (le_iff_scut.mpr fun t => (h t).ge)

lemma tendsto_nhdsGT_biSup {f : ℝ → L} (hf : Antitone f) (t : ℝ) :
    Tendsto f (𝓝[>] t) (𝓝 (⨆ s > t, f s)) := by
  rw [← map_coe_Ioi_atBot t, tendsto_map'_iff]
  have h := tendsto_atBot_iSup (f := (f ∘ (↑) : Ioi t → L)) (fun _ _ h => hf h)
  simpa [Function.comp_def, iSup_subtype] using h

lemma tendsto_nhdsLT_biInf {f : ℝ → L} (hf : Antitone f) (t : ℝ) :
    Tendsto f (𝓝[<] t) (𝓝 (⨅ s < t, f s)) := by
  rw [← map_coe_Iio_atTop t, tendsto_map'_iff]
  have h := tendsto_atTop_iInf (f := (f ∘ (↑) : Iio t → L)) (fun _ _ h => hf h)
  simpa [Function.comp_def, iInf_subtype] using h

lemma tendsto_cut_right (x : X) (t : ℝ) : Tendsto (cut x) (𝓝[>] t) (𝓝 (scut x t)) :=
  tendsto_nhdsGT_biSup (antitone_cut x) t

lemma tendsto_scut_left (x : X) (t : ℝ) : Tendsto (scut x) (𝓝[<] t) (𝓝 (cut x t)) := by
  rw [cut_eq_iInf_scut]
  exact tendsto_nhdsLT_biInf (antitone_scut x) t

lemma scut_eq_iSup (x : X) (t : ℝ) : scut x t = ⨆ s > t, scut x s := by
  refine le_antisymm (iSup₂_le fun s hs => ?_) (iSup₂_le fun _ h => antitone_scut x h.le)
  obtain ⟨u, hu, hu'⟩ := exists_between hs
  exact le_iSup₂_of_le u hu (cut_le_scut x hu')

lemma scut_right (x : X) (t : ℝ) : ContinuousWithinAt (scut x) (Ici t) t := by
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, scut_eq_iSup]
  exact tendsto_nhdsGT_biSup (antitone_scut x) t

lemma scut_eq_cut_iff : scut x t = cut x t ↔ ContinuousAt (cut x) t := by
  refine ⟨fun h => continuousAt_iff_continuous_left'_right'.mpr
    ⟨(cut_left x t).mono Iio_subset_Iic_self, ?_⟩,
    fun h => tendsto_nhds_unique (tendsto_cut_right x t) h.continuousWithinAt⟩
  rw [ContinuousWithinAt, ← h]
  exact tendsto_cut_right x t

lemma scut_ae (x : X) : scut x =ᵐ[volume] cut x := by
  filter_upwards [(countable_cut x).ae_notMem volume] with t ht
  exact scut_eq_cut_iff.mpr (not_not.mp ht)

lemma scut_mem_closure (x : X) (t : ℝ) : scut x t ∈ closure (range (cut x)) :=
  isClosed_closure.mem_of_tendsto (tendsto_cut_right x t)
    (Eventually.of_forall fun _ => subset_closure (mem_range_self _))

lemma range_scut (hx : Simple x) : range (scut x) = range (cut x) := by
  have h : range (scut x) ⊆ range (cut x) :=
    range_subset_iff.mpr fun t => hx.finite.isClosed.closure_subset (scut_mem_closure x t)
  exact h.antisymm (range_subset_iff.mpr fun t => (hx.finite.subset h).isClosed.mem_of_tendsto
    (tendsto_scut_left x t) (Eventually.of_forall fun _ => mem_range_self _))

lemma scut_inf (x y : X) (t : ℝ) : scut (x ⊓ y) t = scut x t ⊓ scut y t :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_cut_right _ _)
    ((tendsto_cut_right x t).inf_nhds (tendsto_cut_right y t)) (Eventually.of_forall (cut_inf x y))

lemma scut_sup (x y : X) (t : ℝ) : scut (x ⊔ y) t = scut x t ⊔ scut y t :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_cut_right _ _)
    ((tendsto_cut_right x t).sup_nhds (tendsto_cut_right y t)) (Eventually.of_forall (cut_sup x y))

lemma scut_anchor (s t : ℝ) : scut (anchor s : X) t = if t < s then ⊤ else ⊥ := by
  split
  · next h =>
      apply top_unique
      simpa [cut_anchor] using cut_le_scut (anchor s : X) h
  · next h =>
      refine bot_unique (iSup₂_le fun u hu => ?_)
      rw [cut_anchor, ite_eq_right (not_le.mpr ((not_lt.mp h).trans_lt hu))]

lemma scut_zero (t : ℝ) : scut (0 : X) t = if t < 0 then ⊤ else ⊥ := by
  rw [← anchor_zero, scut_anchor]

lemma scut_ind (U : Obj X) (t : ℝ) :
    scut (ind U) t = if t < 0 then ⊤ else if t < 1 then U else ⊥ := by
  split
  · next h =>
      apply top_unique
      simpa [cut_ind] using cut_le_scut (ind U) h
  · next h =>
      split
      · next h' =>
          refine le_antisymm (iSup₂_le fun s hs => ?_) ?_
          · rw [cut_ind, ite_eq_right (not_le.mpr ((not_lt.mp h).trans_lt hs))]
            split
            · exact le_rfl
            · exact bot_le
          · simpa using cut_le_scut (ind U) h'
      · next h' =>
          refine bot_unique (iSup₂_le fun u hu => ?_)
          rw [cut_ind, ite_eq_right (not_le.mpr ((not_lt.mp h).trans_lt hu)),
            ite_eq_right (not_le.mpr ((not_lt.mp h').trans_lt hu))]

lemma scut_shift (x : X) (s t : ℝ) : scut (shift x s) t = scut x (t - s) := by
  apply le_antisymm
  · refine iSup₂_le fun u hu => ?_
    rw [cut_shift]
    exact cut_le_scut x (by linarith)
  · refine iSup₂_le fun u hu => ?_
    simpa [cut_shift] using cut_le_scut (shift x s) (show t < u + s by linarith)

lemma scut_dil (hs : 0 < s) (x : X) (t : ℝ) : scut (dil s x) t = scut x (t / s) := by
  apply le_antisymm
  · refine iSup₂_le fun u hu => ?_
    rw [cut_dil hs]
    exact cut_le_scut x ((div_lt_div_iff_of_pos_right hs).mpr hu)
  · refine iSup₂_le fun u hu => ?_
    simpa [cut_dil hs, hs.ne'] using cut_le_scut (dil s x) ((div_lt_iff₀ hs).mp hu)

lemma scut_cadd (x y : X) (t : ℝ) :
    scut (cadd x y) t = ⨆ a, ⨆ b, ⨆ (_ : t < a + b), cut x a ⊓ cut y b := by
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    obtain ⟨u, hu, hu'⟩ := exists_between hs
    exact (cut_cadd_le x y hu').trans (iSup_le fun a => le_iSup₂_of_le a (u - a)
      (le_iSup_of_le (by linarith : t < a + (u - a)) le_rfl))
  · exact iSup₂_le fun a b => iSup_le fun h =>
      (inf_le_cut_cadd x y a b).trans (cut_le_scut _ h)

lemma scut_cadd' (x y : X) (t : ℝ) :
    scut (cadd x y) t = ⨆ a, scut x a ⊓ scut y (t - a) := by
  apply le_antisymm
  · rw [scut_cadd]
    refine iSup₂_le fun a b => iSup_le fun h => ?_
    obtain ⟨u, hu, hu'⟩ := exists_between (show t - b < a by linarith)
    exact le_iSup_of_le u (inf_le_inf (cut_le_scut x hu') (cut_le_scut y (by linarith)))
  · refine iSup_le fun a => le_of_tendsto
      ((tendsto_cut_right x a).inf_nhds tendsto_const_nhds) ?_
    refine mem_of_superset self_mem_nhdsWithin fun u (hu : a < u) => ?_
    exact (inf_le_inf le_rfl (scut_le_cut y _)).trans
      ((inf_le_cut_cadd x y u (t - a)).trans (cut_le_scut _ (by linarith)))

end OAI.NumberTheory.BSD

open OAI.NumberTheory.BSD

lemma OAI.NumberTheory.ShaFiniteness.Push.scut_push {c : ℝ} {f : Obj X → Obj Y} (p : Push c f) (x : X) (t : ℝ) :
    scut (push f x : Y) t = f (scut x t) :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_cut_right _ _)
    ((p.continuous.tendsto _).comp (tendsto_cut_right x t))
    (Eventually.of_forall (p.cut_push x))

lemma OAI.NumberTheory.ShaFiniteness.Push.scut_pushF {c : ℝ} {f : L → M} (p : Push c f) (x : F L) (t : ℝ) :
    scut (pushF f x) t = f (scut x t) :=
  p.scut_push (Y := F M) x t
