module

public import OAI.NumberTheory.BSD.C04.Down.Rep
public import OAI.NumberTheory.BSD.C05.Flags.More
import Mathlib.Topology.Order.AtTopBotIxx
import OAI.NumberTheory.ShaFiniteness.Flags.CutAdd

/-!
# Down-set representations: flags

For arbitrary decreasing scores (negatives clamped on forming flags), we
prove the pointwise calculus and integral formulas.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.C04
variable {ι : Type} {h : ℝ} {a : ι → ℝ}

lemma ageBox_nonneg {x} (hx : x ∈ ageBox h a) : 0 ≤ x := by
  rw [mem_ageBox] at hx
  exact ⟨hx.1.1.le, fun i ↦ (hx.2 i).1.le⟩

namespace DownRep
variable [Fintype ι] {L : Type*} [RankLat L] (D : DownRep h a L)
  {f g : Age ι → ℝ} {t : ℝ}

lemma cut_flag (hf : Antitone f) (t : ℝ) :
    Flags.cut (D.flag f) t = if t ≤ 0 then ⊤ else D.cut (Age.atLeast f t) := by
  let G (s : ℝ) : L := if s ≤ 0 then ⊤ else D.cut (Age.atLeast f s)
  have hG : Antitone G := by
    intro s t e
    rcases le_or_gt s 0 with hs|hs
    · simp [G,hs]
    simp only [G, hs.not_ge, (hs.trans_le e).not_ge, ↓reduceIte]
    exact D.cut_mono fun _ hx ↦ (Age.mem_atLeast hf).mpr (e.trans ((Age.mem_atLeast hf).mp hx))
  refine congrFun (cut_assemble (X := F L)
    (isFil_bounded (X := F L) G hG ?_ 0 (max (f 0) 0) (fun _ ht ↦ ite_eq_left ht) ?_)) t
  · intro t
    have e : (⨅ s : Iio t, G s) = G t := by
      refine le_antisymm ?_ (le_iInf fun s ↦ hG s.property.le)
      rcases le_or_gt t 0 with ht|ht
      · simp [G,ht]
      have : Nonempty (Ioo 0 t) := (nonempty_Ioo.mpr ht).to_subtype
      calc
        _ ≤ ⨅ s : Ioo 0 t, D.cut (Age.atLeast f s) :=
          le_iInf fun s ↦ iInf_le_of_le ⟨s,s.property.2⟩ (le_of_eq (ite_eq_right s.property.1.not_ge))
        _ ≤ G t := by
          rw [← D.cut_iInf]
          unfold G
          rw [ite_eq_right ht.not_ge]
          apply D.cut_le
          intro x _ hx
          rw [Age.mem_atLeast hf]
          by_contra! hn
          obtain ⟨s, hs, hs'⟩ := exists_between (max_lt hn ht)
          simp only [LowerSet.mem_iInf_iff, Age.mem_atLeast hf] at hx
          exact (not_le_of_gt (max_lt_iff.mp hs).1)
            (hx ⟨s, (max_lt_iff.mp hs).2, hs'⟩)
    rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, ← e]
    exact (tendsto_comp_coe_Iio_atTop (.of_dense _)).mp (tendsto_atTop_iInf (fun _ _ h => hG h))
  · intro t ht
    obtain ⟨ht,hp⟩ := max_lt_iff.mp ht
    unfold G
    rw [ite_eq_right hp.not_ge]
    change _ = (⊥ : L)
    rw [← D.cut_bot]
    exact D.cut_eq fun x hx ↦ by
      simp [Age.mem_atLeast hf, (hf (ageBox_nonneg hx)).trans_lt ht]

lemma cut_flag_pos (hf : Antitone f) (ht : 0 < t) :
    Flags.cut (D.flag f) t = D.cut (Age.atLeast f t) := by
  rw [D.cut_flag hf, ite_eq_right ht.not_ge]

lemma scut_flag (hf : Antitone f) (ht : 0 ≤ t) :
    scut (D.flag f) t = D.cut (Age.above f t) := by
  have he : Age.above f t = ⨆ s, ⨆ (_ : t < s), Age.atLeast f s := by
    ext x
    change x ∈ Age.above f t ↔ x ∈ (⨆ s, ⨆ (_ : t < s), Age.atLeast f s)
    simp only [LowerSet.mem_iSup_iff, Age.mem_above hf, Age.mem_atLeast hf]
    exact ⟨fun h ↦ ⟨_,h,le_rfl⟩, by rintro ⟨s,h,h'⟩; exact h.trans_le h'⟩
  simp_rw [he, D.cut_iSup]
  exact iSup_congr fun s ↦ iSup_congr fun hs ↦ D.cut_flag_pos hf (ht.trans_lt hs)

lemma flag_nonneg (hf : Antitone f) : 0 ≤ D.flag f := by
  rw [← anchor_zero, anchor_le_iff, D.cut_flag hf, ite_eq_left le_rfl]

lemma flag_cap (hf : Antitone f) (ht : 0 ≤ t) (h : ∀ x ∈ ageBox h a, f x ≤ t) :
    InCap 0 t (D.flag f) := by
  refine ⟨by simpa using D.flag_nonneg hf, le_anchor_iff.mpr fun s hs ↦ ?_⟩
  rw [D.cut_flag_pos hf (ht.trans_lt hs)]
  change _ = (⊥ : L)
  rw [← D.cut_bot]
  exact D.cut_eq fun x hx ↦ by simp [Age.mem_atLeast hf, (h x hx).trans_lt hs]

lemma flag_le (hf : Antitone f) (hg : Antitone g)
    (h : ∀ x ∈ ageBox h a, f x ≤ g x) : D.flag f ≤ D.flag g := by
  refine le_iff_cut.mpr fun s ↦ ?_
  rw [D.cut_flag hf, D.cut_flag hg]
  split
  · exact le_rfl
  · apply D.cut_le
    intro x hx
    rw [Age.mem_atLeast hf, Age.mem_atLeast hg]
    exact fun hy ↦ hy.trans (h x hx)

lemma flag_congr (hf : Antitone f) (hg : Antitone g)
    (h : ∀ x ∈ ageBox h a, f x = g x) : D.flag f = D.flag g :=
  le_antisymm (D.flag_le hf hg fun x hx ↦ (h x hx).le)
    (D.flag_le hg hf fun x hx ↦ (h x hx).ge)

lemma flag_posPart (hf : Antitone f) : D.flag (fun x ↦ max (f x) 0) = D.flag f := by
  refine cut_ext fun t ↦ ?_
  have hg : Antitone (fun x ↦ max (f x) 0) := hf.sup antitone_const
  rw [D.cut_flag hg, D.cut_flag hf]
  split
  · rfl
  · exact D.cut_eq fun x _ ↦ by rw [Age.mem_atLeast hg, Age.mem_atLeast hf]; simp [‹¬ _›]

lemma flag_const_zero : D.flag (fun _ ↦ 0) = 0 := by
  have hc := D.flag_cap (f := fun _ ↦ 0) antitone_const le_rfl (fun _ _ ↦ le_rfl)
  simpa using le_antisymm hc.2 hc.1

lemma dil_flag (hf : Antitone f) (ht : 0 ≤ t) :
    dil t (D.flag f) = D.flag (fun x ↦ t * f x) := by
  rcases ht.eq_or_lt with e|h
  · simp [← e, flag_const_zero]
  have hg : Antitone (fun x ↦ t * f x) :=
    fun _ _ hx ↦ mul_le_mul_of_nonneg_left (hf hx) ht
  refine cut_ext fun s ↦ ?_
  simp only [cut_dil h, D.cut_flag hf, D.cut_flag hg, div_le_iff₀' h, mul_zero]
  split
  · rfl
  · exact D.cut_eq fun x _ ↦ by rw [Age.mem_atLeast hf, Age.mem_atLeast hg, div_le_iff₀' h]

lemma shift_flag (hf : Antitone f) (ht : t ≤ 0) :
    shift (D.flag f) t ⊔ 0 = D.flag (fun x ↦ f x + t) := by
  have hg : Antitone (fun x ↦ f x + t) := hf.add antitone_const
  refine cut_ext fun s ↦ ?_
  rw [CutTheory.cut_sup, cut_zero, D.cut_flag hg]
  split
  · rw [sup_top_eq]
  · rename_i hs
    rw [sup_bot_eq, cut_shift, D.cut_flag_pos hf (sub_pos.mpr (ht.trans_lt (not_le.mp hs)))]
    exact D.cut_eq fun x _ ↦ by rw [Age.mem_atLeast hf, Age.mem_atLeast hg, sub_le_iff_le_add]

lemma sup_flag (hf : Antitone f) (hg : Antitone g) :
    D.flag f ⊔ D.flag g = D.flag (fun x ↦ max (f x) (g x)) := by
  have hh : Antitone (fun x ↦ max (f x) (g x)) := hf.sup hg
  refine cut_ext fun s ↦ ?_
  rw [CutTheory.cut_sup, D.cut_flag hf, D.cut_flag hg, D.cut_flag hh]
  split
  · exact sup_idem _
  · change (D.cut _ : L) ⊔ D.cut _ = D.cut _
    rw [← D.cut_sup]
    exact D.cut_eq fun x _ ↦ by
      simp [Age.mem_atLeast hf, Age.mem_atLeast hg, Age.mem_atLeast hh]

lemma inf_flag (hf : Antitone f) (hg : Antitone g) :
    D.flag f ⊓ D.flag g = D.flag (fun x ↦ min (f x) (g x)) := by
  have hh : Antitone (fun x ↦ min (f x) (g x)) := hf.inf hg
  refine cut_ext fun s ↦ ?_
  rw [CutTheory.cut_inf, D.cut_flag hf, D.cut_flag hg, D.cut_flag hh]
  split
  · exact inf_idem _
  · change (D.cut _ : L) ⊓ D.cut _ = D.cut _
    rw [← D.cut_inf]
    exact D.cut_eq fun x _ ↦ by
      simp [Age.mem_atLeast hf, Age.mem_atLeast hg, Age.mem_atLeast hh]

lemma flag_displ (hf : Antitone f) (hf' : ∀ x, 0 ≤ f x) :
    displ 0 (D.flag f) =
      ENNReal.ofReal (len (D.cut ⊤)) • (ageMeasure h a).map f +
      ENNReal.ofReal (total L - len (D.cut ⊤)) • Measure.dirac 0 := by
  refine Measure.ext_of_Ici _ _ fun t ↦ ?_
  have hm := age_aemeasurable_of_antitone (h := h) (a := a) hf
  have he : f ⁻¹' Ici t = (Age.atLeast f t : Set (Age ι)) :=
    Set.ext fun _ ↦ (Age.mem_atLeast hf).symm
  rw [← ofReal_measureReal (measure_ne_top _ _), tail_displ,
    Measure.add_apply, Measure.smul_apply,
    Measure.map_apply_of_aemeasurable hm measurableSet_Ici, he,
    Measure.smul_apply, smul_eq_mul, smul_eq_mul, Measure.dirac_apply,
    ← ofReal_measureReal (measure_ne_top (ageMeasure h a) _),
    ← ENNReal.ofReal_mul (len_nonneg _), ← D.len_cut, D.cut_flag hf]
  split
  · rename_i ht
    have : Age.atLeast f t = ⊤ :=
      top_unique fun x _ ↦ (Age.mem_atLeast hf).mpr (ht.trans (hf' x))
    rw [indicator_of_mem (show 0 ∈ Ici t from ht), Pi.one_apply, mul_one,
      ← ENNReal.ofReal_add (len_nonneg _) (sub_nonneg.mpr (len_le_total _)),
      this, add_sub_cancel]
    rfl
  · rename_i ht
    rw [indicator_of_notMem (show 0 ∉ Ici t from ht), mul_zero, add_zero]

private lemma flag_integral (hf : Antitone f) (hf' : ∀ x, 0 ≤ f x)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : g 0 = 0)
    (hi : Integrable g (displ 0 (D.flag f))) :
    (∫ t, g t ∂displ 0 (D.flag f)) = len (D.cut ⊤) * ∫ x, g (f x) ∂ageMeasure h a := by
  rw [D.flag_displ hf hf'] at hi ⊢
  rw [integrable_add_measure] at hi
  rw [integral_add_measure hi.1 hi.2, integral_smul_measure, integral_smul_measure,
    integral_dirac, hg0, smul_zero, add_zero,
    integral_map (age_aemeasurable_of_antitone hf) hg.aestronglyMeasurable,
    smul_eq_mul, ENNReal.toReal_ofReal (len_nonneg _)]

lemma len_flag (hf : Antitone f) (hf' : ∀ x, 0 ≤ f x) :
    len (D.flag f) = len (D.cut ⊤) * ∫ x, f x ∂ageMeasure h a := by
  simpa [displ_mean] using D.flag_integral hf hf' continuous_id' rfl (displ_int ..)

lemma size_sq_flag (hf : Antitone f) (hf' : ∀ x, 0 ≤ f x) :
    size (D.flag f) ^ 2 = len (D.cut ⊤) * ∫ x, f x ^ 2 ∂ageMeasure h a := by
  rw [← tight_iff_second.mp (bt_tight _)]
  exact D.flag_integral hf hf' (continuous_id'.pow 2) (by norm_num) (displ_sq ..)

lemma cut_flag_ge (hf : Antitone f) (t : ℝ) :
    D.cut (Age.atLeast f t) ≤ Flags.cut (D.flag f) t := by
  rw [D.cut_flag hf]; split
  · exact le_top
  · exact le_rfl

lemma cadd_flag (hf : Antitone f) (hg : Antitone g)
    (hf' : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x) :
    cadd (D.flag f) (D.flag g) = D.flag (fun x ↦ f x + g x) := by
  have ha : Antitone (fun x ↦ f x + g x) := hf.add hg
  symm
  refine eq_of_len_eq (le_iff_cut.mpr fun t ↦ ?_) ?_
  · have hl (s : ℝ) :
        Flags.cut (D.flag f) s ⊓ Flags.cut (D.flag g) (t-s) ≤
        Flags.cut (cadd (D.flag f) (D.flag g)) t := by
      simpa using inf_le_cut_cadd (D.flag f) (D.flag g) s (t-s)
    rw [D.cut_flag ha]
    split
    · simpa [D.cut_flag hf, D.cut_flag hg, ‹t ≤ 0›] using hl 0
    · have he : Age.atLeast (fun x ↦ f x + g x) t ≤
          ⨆ s, Age.atLeast f s ⊓ Age.atLeast g (t-s) := by
        intro x hx
        apply LowerSet.mem_iSup_iff.mpr
        exact ⟨f x, (Age.mem_atLeast hf).mpr le_rfl, (Age.mem_atLeast hg).mpr
          (sub_le_iff_le_add'.mpr ((Age.mem_atLeast ha).mp hx))⟩
      refine le_trans (D.cut_mono he) ?_
      rw [D.cut_iSup]
      refine iSup_le fun s ↦ ?_
      rw [D.cut_inf]
      exact le_trans (inf_le_inf (D.cut_flag_ge hf _) (D.cut_flag_ge hg _)) (hl s)
  · rw [len_cadd, D.len_flag ha (fun _ ↦ add_nonneg (hf' _) (hg' _)), D.len_flag hf hf',
      D.len_flag hg hg', integral_add (age_integrable_of_antitone hf)
        (age_integrable_of_antitone hg), mul_add]

lemma pair_flag (hf : Antitone f) (hg : Antitone g)
    (hf' : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x) :
    pair (D.flag f) (D.flag g) = len (D.cut ⊤) * ∫ x, f x * g x ∂ageMeasure h a := by
  have hi : Integrable (fun x ↦ f x ^ 2) (ageMeasure h a) :=
    age_integrable_of_antitone fun _ _ e ↦ pow_le_pow_left₀ (hf' _) (hf e) 2
  have hj : Integrable (fun x ↦ g x ^ 2) (ageMeasure h a) :=
    age_integrable_of_antitone fun _ _ e ↦ pow_le_pow_left₀ (hg' _) (hg e) 2
  have hk : Integrable (fun x ↦ f x * g x) (ageMeasure h a) :=
    age_integrable_of_antitone fun _ _ e ↦ mul_le_mul (hf e) (hg e) (hg' _) (hf' _)
  have ha : Antitone (fun x ↦ f x + g x) := hf.add hg
  have he := size_sq_cadd (D.flag f) (D.flag g)
  have hh (x) : (f x + g x) ^ 2 = f x ^ 2 + g x ^ 2 + 2 * (f x * g x) := by ring
  rw [D.cadd_flag hf hg hf' hg', D.size_sq_flag ha (fun _ ↦ add_nonneg (hf' _) (hg' _)),
    D.size_sq_flag hf hf', D.size_sq_flag hg hg', funext hh, integral_add (f := fun x ↦ _ + _) (hi.add hj)
      (hk.const_mul 2), integral_const_mul, integral_add hi hj] at he
  linarith only [he]

/-! ## Profiles -/

lemma profile_nonneg (t : ℝ) (β : ι → ℝ) : 0 ≤ D.profile t β :=
  D.flag_nonneg (profileScore_antitone t β)

lemma profile_cap (t : ℝ) (β : ι → ℝ) : InCap 0 (max t 0) (D.profile t β) :=
  D.flag_cap (profileScore_antitone ..) (le_max_right ..) fun x hx ↦ by
    refine (profileScore_antitone t β (ageBox_nonneg hx)).trans ?_
    simp [profileScore]

lemma len_profile (t : ℝ) (β : ι → ℝ) :
    len (D.profile t β) =
      len (D.cut ⊤) * ∫ x, profileScore t β x ∂ageMeasure h a :=
  D.len_flag (profileScore_antitone ..) (profileScore_nonneg t β)

end DownRep

variable [Fintype ι]

lemma mem_profileSupport {t : ℝ} {β : ι → ℝ} {x : Age ι} :
    x ∈ profileSupport t β ↔ x.1 + ∑ i, max (β i) 0 * x.2 i < t := by
  rw [profileSupport, Age.mem_above (profileScore_antitone ..), profileScore]
  simp [add_comm, lt_sub_iff_add_lt]

lemma profileSupport_mono (β : ι → ℝ) : Monotone (fun t ↦ profileSupport t β) :=
  fun _ _ e _ hx ↦ mem_profileSupport.mpr ((mem_profileSupport.mp hx).trans_le e)

lemma above_profileScore (t : ℝ) (β : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Age.above (profileScore t β) s = profileSupport (t-s) β := by
  ext x
  simp only [SetLike.mem_coe, Age.mem_above (profileScore_antitone ..),
    mem_profileSupport, profileScore, lt_max_iff, not_lt.mpr hs, or_false]
  constructor <;> intro <;> linarith

lemma atLeast_profileScore (t : ℝ) (β : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ x ∂ageMeasure h a,
      x ∈ Age.atLeast (profileScore t β) s ↔ x ∈ profileSupport (t-s) β := by
  filter_upwards [Age.corners_cover h a (Age.atLeast (profileScore t β) s)] with x hx
  rw [mem_profileSupport]
  constructor
  · intro hm
    obtain ⟨n,z,hz,hxz⟩ := hx hm
    have he := (Age.corners_spec hz).2
    rw [Age.mem_atLeast (profileScore_antitone ..), profileScore, le_max_iff] at he
    obtain ⟨h1,h2⟩ := Age.mem_rect.mp hxz
    refine lt_of_lt_of_le (add_lt_add_of_lt_of_le h1 (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (h2 i).le (le_max_right _ _))) ?_
    linarith only [he.resolve_right hs.not_ge]
  · rw [Age.mem_atLeast (profileScore_antitone ..), profileScore, le_max_iff]
    intro ht
    left
    linarith only [ht]

namespace DownRep
variable {L : Type*} [RankLat L] (D : DownRep h a L)

lemma cut_profile (t : ℝ) (β : ι → ℝ) {s : ℝ} (hs : 0 < s) :
    Flags.cut (D.profile t β) s = D.cut (profileSupport (t-s) β) := by
  rw [profile, D.cut_flag_pos (profileScore_antitone ..) hs]
  exact D.cut_eq_ae (atLeast_profileScore t β hs)

lemma scut_profile (t : ℝ) (β : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    scut (D.profile t β) s = D.cut (profileSupport (t-s) β) := by
  rw [profile, D.scut_flag (profileScore_antitone ..) hs, above_profileScore _ _ hs]

lemma scut_profile_zero (t : ℝ) (β : ι → ℝ) :
    scut (D.profile t β) 0 = D.cut (profileSupport t β) := by
  simpa using D.scut_profile t β (le_refl 0)

end DownRep
end OAI.NumberTheory.BSD.C04
