module

public import OAI.Analysis.AsymptoticField.ValuationHistory.Prim
public import OAI.Analysis.AsymptoticField.ValuationHistory.Retime
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Interval
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.Hyperfinite.Basic

/-!
# Primitive control

* How history primitives behave under cuts and retiming.
* API for `IILe`, bounding the primitive on a hypertime interval.
* The majorant estimates: `norm_ii_mono`, `norm_ii_le_max`.
* Taylor increment criterion `PrimOn.of_taylor`.
* The integration-by-parts estimate `IILe.variation`.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

public section

namespace ValuationHistory.MCad
open Set Hyper

variable [Scale] {X : Type} {E : ℕ → Type} [Model X E]
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]

section
variable {a b r : Hyper ℝ}

lemma ii_retime (ha : a.Moderate) (hr : r.Moderate) (h : 0 ≤ r)
    (x y : 𝓡) (f : MCad X) :
    r.col • ii x y (retime a r f) =
      ii (a.col + r.col * x) (a.col + r.col * y) f := by
  have hx := represents_reprSeq x
  have hy := represents_reprSeq y
  have hf := represents_reprSeq f
  apply (hr.rep.smul (represents_ii hx hy
    (Rep.retime hf (a := a) (r := r) a.mk_seq r.mk_seq))).eq_of_eq
    (represents_ii (ha.rep.add (hr.rep.mul hx)) (ha.rep.add (hr.rep.mul hy)) hf)
  have : Ev i, 0 ≤ r.seq i := by transfer i [h]; exact h
  refine this.mono fun i hi => ?_
  simp only [Cad.retime_apply, max_eq_left hi]
  exact intervalIntegral.smul_integral_comp_add_mul _ _ _

private lemma ii_before_one (ha : a.Moderate) (x : 𝓡) (f : MCad X) :
    ii a.col x (before a f) = ii a.col (min x a.col) f := by
  obtain ⟨t, ht⟩ := exists_projectsTo x
  rw [← ht.col]
  rcases le_total t a with h | h
  · rw [min_eq_left (ht.moderate.col_le ha h)]
    refine ii_congr_hyper ha ht.moderate fun s hs => ?_
    rw [uIoo_of_ge h] at hs
    rw [before_apply, ite_eq_left hs.2]
  · rw [min_eq_right (ha.col_le ht.moderate h), ii_self, ← map_zero (ii a.col t.col)]
    refine ii_congr_hyper ha ht.moderate fun s hs => ?_
    rw [uIoo_of_le h] at hs
    rw [before_apply, ite_eq_right hs.1.not_gt, zero_apply]

private lemma ii_fromTime_one (ha : a.Moderate) (x : 𝓡) (f : MCad X) :
    ii a.col x (fromTime a f) = ii a.col (max x a.col) f := by
  change ii a.col x (f - before a f) = _
  rw [map_sub, ii_before_one ha]
  rcases le_total x a.col with h | h
  · rw [min_eq_left h, max_eq_right h, sub_self, ii_self]
  · rw [min_eq_right h, max_eq_left h, ii_self, sub_zero]

lemma ii_before (ha : a.Moderate) (x y : 𝓡) (f : MCad X) :
    ii x y (before a f) = ii (min x a.col) (min y a.col) f := by
  rw [← ii_sub a.col, ii_before_one ha, ii_before_one ha, ii_sub]

lemma ii_fromTime (ha : a.Moderate) (x y : 𝓡) (f : MCad X) :
    ii x y (fromTime a f) = ii (max x a.col) (max y a.col) f := by
  rw [← ii_sub a.col, ii_fromTime_one ha, ii_fromTime_one ha, ii_sub]

lemma ii_segment (ha : a.Moderate) (hb : b.Moderate) (x y : 𝓡) (f : MCad X) :
    ii x y (segment a b f) =
      ii (min (max x a.col) b.col) (min (max y a.col) b.col) f := by
  rw [segment, ContinuousLinearMap.comp_apply, ii_fromTime ha, ii_before hb]

namespace IILe
variable {c d : Hyper ℝ} {f g : MCad X} {C D : ℝ}

section
omit [ModelNorm X E]

lemma nonneg (hf : IILe a b f C) : 0 ≤ C :=
  (norm_nonneg _).trans (hf _ left_mem_uIcc)

lemma mono (hf : IILe a b f C) (h : C ≤ D) : IILe a b f D :=
  fun t ht => (hf t ht).trans h

lemma zero (h : 0 ≤ C) : IILe a b (0 : MCad X) C := by
  simp [IILe, h]

lemma neg (hf : IILe a b f C) : IILe a b (-f) C := by
  intro t ht
  rw [map_neg, norm_neg]
  exact hf t ht

lemma smul (hf : IILe a b f C) (r : 𝓡) : IILe a b (r • f) (‖r‖ * C) := by
  intro t ht
  rw [map_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (hf t ht) (norm_nonneg _)

lemma closed (a b : Hyper ℝ) (C : ℝ) : IsClosed {f : MCad X | IILe a b f C} := by
  simp only [IILe, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (ii _ _).continuous.norm continuous_const

end

lemma add (hf : IILe a b f C) (hg : IILe a b g C) : IILe a b (f + g) C := by
  intro t ht
  rw [map_add]
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  exact um_add (hf t ht) (hg t ht)

lemma sub (hf : IILe a b f C) (hg : IILe a b g C) : IILe a b (f - g) C := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma ii_le (hf : IILe a b f C) (hc : c ∈ uIcc a b) (hd : d ∈ uIcc a b) :
    ‖ii c.col d.col f‖ ≤ C := by
  rw [← ii_sub a.col]
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  exact um_sub (hf _ hd) (hf _ hc)

lemma restrict (hf : IILe a b f C) (hc : c ∈ uIcc a b) (hd : d ∈ uIcc a b) :
    IILe c d f C :=
  fun _ ht => hf.ii_le hc (uIcc_subset_uIcc hc hd ht)

lemma symm (hf : IILe a b f C) : IILe b a f C :=
  hf.restrict right_mem_uIcc left_mem_uIcc

lemma trans (hf : IILe a b f C) (hf' : IILe b c f C) : IILe a c f C := by
  intro t ht
  rcases (show t ∈ uIcc a b ∪ uIcc b c from uIcc_subset_uIcc_union_uIcc ht) with ht | ht
  · exact hf t ht
  rw [← ii_add _ b.col]
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  exact um_add (hf _ right_mem_uIcc) (hf' t ht)

lemma congr (hf : IILe a b f C) (ha : a.Moderate) (hb : b.Moderate)
    (h : EqOn f g (uIoo a b)) : IILe a b g C := by
  intro t ht
  rw [← ii_congr_hyper ha (ha.of_mem_uIcc hb ht)
    (h.mono (Ioo_subset_Ioo (le_min (min_le_left ..) ht.1) (max_le (le_max_left ..) ht.2)))]
  exact hf t ht

lemma ii_col (hf : IILe a b f C) (ha : a.Moderate) (hb : b.Moderate)
    {x y : 𝓡} (hx : x ∈ uIcc a.col b.col) (hy : y ∈ uIcc a.col b.col) :
    ‖ii x y f‖ ≤ C := by
  rw [← ha.image_col_uIcc hb] at hx hy
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  exact hf.ii_le hs ht

lemma segment_all (hf : IILe a b f C) (ha : a.Moderate) (hb : b.Moderate)
    (x y : 𝓡) : ‖ii x y (segment a b f)‖ ≤ C := by
  rw [ii_segment ha hb]
  have hu (z : 𝓡) : min (max z a.col) b.col ∈ uIcc a.col b.col :=
    ⟨le_min ((min_le_left ..).trans (le_max_right ..)) (min_le_right ..),
      (min_le_right ..).trans (le_max_right ..)⟩
  exact hf.ii_col ha hb (hu _) (hu _)

lemma prim_norm_le (hf : IILe a b f C) (ha : a.Moderate) (hb : b.Moderate) :
    ‖prim a.col b.col f‖ ≤ C :=
  norm_le fun _ => by
    rw [prim_apply]
    exact hf.ii_col ha hb left_mem_uIcc (clipCol_mem ..)

lemma of_bound (ha : a.Moderate) (hb : b.Moderate) (hC : 0 ≤ C)
    (hf : ∀ t ∈ uIoo a b, ‖f t‖ ≤ C) :
    IILe a b f (‖b.col - a.col‖ * C) := by
  intro t ht
  apply (norm_ii_le_of_hyper ha (ha.of_mem_uIcc hb ht) (fun s hs =>
    hf s (Ioo_subset_Ioo (le_min (min_le_left ..) ht.1) (max_le (le_max_left ..) ht.2) hs))).trans
  apply mul_le_mul_of_nonneg_right _ hC
  exact col_step (ha.col_mem_uIcc hb ht)

lemma of_slow (ha : a.Slow) (hb : b.Slow) (hf : ‖f‖ ≤ C) : IILe a b f C := by
  have hC := (norm_nonneg _).trans hf
  refine (of_bound ha.moderate hb.moderate hC
    (fun t _ => (f.norm_apply_le t).trans hf)).mono ?_
  apply mul_le_of_le_one_left hC
  rw [← hb.moderate.col_sub ha.moderate]
  exact (hb.sub ha).norm_col

end IILe

section Majorant
variable (ha : a.Moderate) (hb : b.Moderate)

include ha hb

lemma cmag_ii_le_eq (hab : a ≤ b) (f : MCad X) (g : MCad 𝓡)
    (hg : ∀ t ∈ Ioo a b, cmag (f t) = g t) :
    cmag (ii a.col b.col f) ≤ ii a.col b.col g := by
  let G (i) := (reprSeq f i).map norm continuous_norm
  let g' : MCad 𝓡 := lift G
  have hG (t : RepresentativeSequence ℝ) : Represents (fun i => G i (t i)) (cmag (f (mk t))) :=
    (Rep.atMk (represents_reprSeq f) t).cmag
  have hr : Represents G g' := represents_lift (poly_iff.mpr fun t => (hG t).poly)
  have e : ii a.col b.col g' = ii a.col b.col g := by
    apply ii_congr_hyper ha hb
    rw [uIoo_of_le hab]
    intro t ht
    exact (lift_apply (fun t => cmag (f t)) hG t).trans (hg _ ht)
  rw [← e]
  have h : Ev i, a.seq i ≤ b.seq i := by transfer i [hab]; exact hab
  exact (represents_ii ha.rep hb.rep (represents_reprSeq f)).cmag.le (represents_ii ha.rep hb.rep hr)
    (h.mono fun _ h => intervalIntegral.norm_integral_le_integral_norm h)

lemma ii_nonneg (hab : a ≤ b) (f : MCad 𝓡) (hf : ∀ t ∈ Ioo a b, 0 ≤ f t) :
    0 ≤ ii a.col b.col f :=
  (cmag_nonneg _).trans (cmag_ii_le_eq ha hb hab f f
    (fun t ht => by rw [cmag_real, abs_of_nonneg (hf t ht)]))

lemma ii_mono (hab : a ≤ b) (f g : MCad 𝓡) (h : ∀ t ∈ Ioo a b, f t ≤ g t) :
    ii a.col b.col f ≤ ii a.col b.col g := by
  rw [← sub_nonneg, ← map_sub]
  exact ii_nonneg ha hb hab _ fun t ht => by rw [sub_apply]; exact sub_nonneg.mpr (h _ ht)

/-- Routine transfer of the classical vector majorant estimate, in ordered `𝓡`. -/
lemma cmag_ii_le (hab : a ≤ b) (f : MCad X) (g : MCad 𝓡)
    (hg : ∀ t ∈ Ioo a b, cmag (f t) ≤ g t) :
    cmag (ii a.col b.col f) ≤ ii a.col b.col g := by
  let g' : MCad 𝓡 := lift fun i => (reprSeq f i).map norm continuous_norm
  have he (t) : g' t = cmag (f t) :=
    lift_apply (fun t => cmag (f t)) (fun u => (Rep.atMk (represents_reprSeq f) u).cmag) t
  exact (cmag_ii_le_eq ha hb hab f g' (fun _ _ => (he _).symm)).trans
    (ii_mono ha hb hab _ _ fun _ h => (he _).trans_le (hg _ h))

-- To get the valuation version, enlarge g by N^ε so the valuation comparison
-- implies the magnitude comparison, then send ε ↓ 0 in the real inequalities.
private lemma norm_ii_mono_aux (hab : a ≤ b) (f : MCad X) (g : MCad 𝓡)
    (hg : ∀ t ∈ uIoo a b, 0 ≤ g t)
    (hf : ∀ t ∈ uIoo a b, ‖f t‖ ≤ ‖g t‖) :
    ‖ii a.col b.col f‖ ≤ ‖ii a.col b.col g‖ := by
  open Filter Topology in
  have hd : Tendsto (fun ε : ℝ => Real.exp ε * ‖ii a.col b.col g‖)
      (𝓝[>] 0) (𝓝 ‖ii a.col b.col g‖) := by
    simpa using! ((Real.continuous_exp.mul continuous_const :
      Continuous (fun ε => Real.exp ε * ‖ii a.col b.col g‖)).continuousWithinAt
      (x := 0) (s := Ioi 0)).tendsto
  refine ge_of_tendsto hd (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  change 0 < ε at hε
  rw [← norm_cpowN, ← norm_smul, ← map_smul]
  refine norm_mono_cmag (cmag_ii_le ha hb hab f _ fun t ht => ?_)
  rw [← uIoo_of_le hab] at ht
  rw [smul_apply, smul_eq_mul]
  by_cases h : g t = 0
  · rw [h, mul_zero]
    have : f t = 0 := by simpa [h] using hf t ht
    simp [this]
  by_contra! hlt
  have hn := norm_mono (mul_nonneg (cpowN_pos ε).le (hg _ ht)) hlt.le
  rw [norm_mul, norm_cpowN, norm_cmag] at hn
  exact ((lt_mul_of_one_lt_left (norm_pos_iff.mpr h) (Real.one_lt_exp_iff.mpr hε)).not_ge)
    (hn.trans (hf _ ht))

/-- Majorant estimate in valuation norm. Note *positivity* of the majorant. -/
lemma norm_ii_mono (f : MCad X) (g : MCad 𝓡)
    (hg : ∀ t ∈ uIoo a b, 0 ≤ g t)
    (hf : ∀ t ∈ uIoo a b, ‖f t‖ ≤ ‖g t‖) :
    ‖ii a.col b.col f‖ ≤ ‖ii a.col b.col g‖ := by
  rcases le_total a b with h | h
  · exact norm_ii_mono_aux ha hb h _ _ hg hf
  · rw [ii_symm, ii_symm _ _ g, norm_neg, norm_neg]
    rw [uIoo_comm] at hg hf
    exact norm_ii_mono_aux hb ha h _ _ hg hf

lemma norm_ii_le_max (f : MCad X) (g : MCad 𝓡) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hg : ∀ t ∈ uIoo a b, 0 ≤ g t)
    (hf : ∀ t ∈ uIoo a b, ‖f t‖ ≤ max C (D * ‖g t‖)) :
    ‖ii a.col b.col f‖ ≤ max (C * ‖b.col - a.col‖) (D * ‖ii a.col b.col g‖) := by
  obtain ⟨x, hx, rfl⟩ := exists_col_nonneg hC
  obtain ⟨y, hy, rfl⟩ := exists_col_nonneg hD
  apply le_trans (norm_ii_mono ha hb f (const x + y • g)
    (fun t ht => by simpa using add_nonneg hx (mul_nonneg hy (hg _ ht))) ?_)
  · rw [map_add, map_smul, ii_const]
    apply (IsUltrametricDist.norm_add_le_max ..).trans
    rw [norm_smul, norm_smul, mul_comm]
  · intro t ht
    apply (hf t ht).trans
    rw [add_apply, const_apply, smul_apply, smul_eq_mul, ← norm_mul]
    exact max_le (norm_mono hx (le_add_of_nonneg_right (mul_nonneg hy (hg _ ht))))
      (norm_mono (mul_nonneg hy (hg _ ht)) (le_add_of_nonneg_left hx))

end Majorant

end

open scoped FastCol

/-- Criterion using Taylor increments. -/
theorem PrimOn.of_taylor [∀ i, CompleteSpace (E i)]
    {f g : MCad X} {s : Set (Hyper ℝ)} (hs : s.OrdConnected)
    (hm : ∀ t ∈ s, t.Moderate) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ s, ∀ u ∈ s,
      ‖f u - f t - (u.col - t.col) • g t‖ ≤ C * ‖u.col - t.col‖ ^ 2) :
    PrimOn f g s := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  -- The Taylor hypothesis almost implies g Lipschitz.
  -- This suffices to replace g(t) Δt by ∫ g up to quadratic error.
  have lip {t u : Hyper ℝ} (ht : t ∈ s) (hu : u ∈ s) (hne : u.col ≠ t.col) :
      ‖g u - g t‖ ≤ C * ‖u.col - t.col‖ := by
    have ht' := h u hu t ht
    rw [← neg_sub u.col, norm_neg, neg_smul] at ht'
    have h' := um_add (h t ht u hu) ht'
    have he (x y a b : X) : y - x - a + (x - y - -b) = b - a := by abel
    rw [he, ← smul_sub, norm_smul, sq, ← mul_assoc, mul_comm (_ * _)] at h'
    exact le_of_mul_le_mul_left h' (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  refine of_quadratic hs hm C fun t ht u hu => ?_
  rcases eq_or_ne u.col t.col with he | hne
  · simpa only [he, sub_self, zero_smul, ii_self] using h t ht u hu
  have hslope : ‖ii t.col u.col (MCad.const (g t) - g)‖ ≤ C * ‖u.col - t.col‖ ^ 2 := by
    rw [sq, ← mul_assoc, mul_comm (_ * _)]
    refine norm_ii_le_of_hyper (hm t ht) (hm u hu) (fun r hr => ?_)
    rw [sub_apply, const_apply, norm_sub_rev]
    have hr' : r ∈ uIcc t u := ⟨hr.1.le, hr.2.le⟩
    have hr₁ := hs.uIcc_subset ht hu hr'
    rcases eq_or_ne r.col t.col with he | he
    · rw [← sub_add_sub_cancel (g r) (g u)]
      refine um_add ?_ (lip ht hu hne)
      rw [norm_sub_rev]
      simpa only [he] using lip hr₁ hu (he.symm ▸ hne)
    · exact (lip ht hr₁ he).trans (mul_le_mul_of_nonneg_left
        (col_step ((hm t ht).col_mem_uIcc (hm u hu) hr')) hC)
  rw [map_sub, ii_const] at hslope
  have hz := um_add (h t ht u hu) hslope
  rwa [sub_add_sub_cancel] at hz

variable [∀ i, CompleteSpace (E i)]
variable {Y : Type} {F : ℕ → Type} [Model Y F]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y F] [∀ i, CompleteSpace (F i)]

omit [∀ i, CompleteSpace (F i)] in
/-- `IILe`: no need to check the upper endpoint. -/
theorem iico {a b : Hyper ℝ} (ha : a.Moderate) (hb : b.Moderate)
    (hab : a ≤ b) {g : MCad Y} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ t ∈ Ico a b, ‖ii a.col t.col g‖ ≤ D) :
    IILe a b g D := by
  intro t ht
  rw [uIcc_of_le hab] at ht
  rcases ht.2.lt_or_eq with lt | rfl
  · exact h t ⟨ht.1, lt⟩
  rcases (ha.col_le hb hab).eq_or_lt with e | e
  · rwa [e, ii_self, norm_zero]
  obtain ⟨u, hu, e⟩ := ha.represents.exists_Ico hb.represents e (right_mem_Icc.mpr e.le)
  rw [← e]
  exact h u hu

variable {a b : Hyper ℝ}
variable {f : MCad X} {g : MCad Y} {A : Hyper ℝ → X →L[𝓡] Y}

/-- Primitive through a Lipschitz family of internal linear maps.
We ask for joint NI only of application (not NI of a map to a space of operators).
Summary: if g ≈ A f, primitive control of f leads to primitive control of g,
even when ‖f‖ itself is large. -/
theorem IILe.variation {D : ℝ} (hf : IILe a b f D)
    (ha : a.Moderate) (hb : b.Moderate) (hab : a ≤ b)
    {K L E₀ : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hE : 0 ≤ E₀)
    (hA : NearlyInternalOn (fun p => A p.1 p.2) (Ico a b ×ˢ univ))
    (hi : ∀ t ∈ Ico a b, ILinear (A t))
    (hk : ∀ t ∈ Ico a b, ‖A t‖ ≤ K)
    (hl : ∀ t ∈ Ico a b, ∀ u ∈ Ico a b, ‖A u - A t‖ ≤ L * ‖u.col - t.col‖)
    (he : ∀ t ∈ Ico a b, ‖g t - A t (f t)‖ ≤ E₀) :
    IILe a b g (max (K * D) (max (L * D) E₀ * ‖b.col - a.col‖)) := by
  let R := max (L * D) E₀
  have hR : 0 ≤ R := hE.trans (le_max_right ..)
  -- Subtract off G (the "boundary term") of size ≤ K * D.
  -- Show H (what's left) is Lipschitz with rate R.
  let G (u : Hyper ℝ) := A u (ii a.col u.col f)
  let H (u : Hyper ℝ) := ii a.col u.col g - G u
  have md {u} (hu : u ∈ Ico a b) : Moderate u := ha.between hb hu.1 hu.2.le
  have nz := NearlyInternalOn.hcol NearlyInternalOn.id fun _ ht => md ht
  have nG : NearlyInternalOn G (Ico a b) :=
    hA.comp (NearlyInternalOn.id.prod (niOn_ii (.const _) nz (.const _))) (fun _ ht => ⟨ht, trivial⟩)
  have nH : NearlyInternalOn H (Ico a b) := (niOn_ii (.const _) nz (.const _)).sub nG
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  refine iico ha hb hab (le_max_of_le_right (mul_nonneg hR (norm_nonneg _))) fun v hv => ?_
  have hs : Icc a v ⊆ Ico a b := fun _ ht => ⟨ht.1, ht.2.trans_lt hv.2⟩
  have sub : Ico a b ⊆ uIcc a b := Ico_subset_Icc_self.trans Icc_subset_uIcc
  have dd {t} (ht : t ∈ Ico a b) := hf t (sub ht)
  suffices lip : ‖H v - H a‖ ≤ R * ‖v.col - a.col‖ by
    have e : H a = 0 := by simp [H, G]
    rw [e, sub_zero] at lip
    rw [← add_sub_cancel (G v) (ii a.col v.col g)]
    refine um_add' ?_ ?_
    · exact ((A v).le_opNorm _).trans (mul_le_mul (hk v hv) (dd hv) (norm_nonneg _) hK)
    · exact lip.trans (mul_le_mul_of_nonneg_left
        (col_step (ha.col_mem_uIcc hb (sub hv))) hR)
  -- For this, can allow O(Δt²) in the increment estimate (constants here
  -- may involve ‖f‖). Freeze A at t; pull A(t) through the integral; the
  -- (A(z) - A(t)) (f z) in the integrand costs only quadratic error.
  refine NearlyInternalOn.hyper_lip (nH.mono hs) ha (md hv) hv.1 hR (L * ‖f‖) fun t ht u hu => ?_
  replace ht := hs ht
  replace hu := hs hu
  obtain ⟨w, hw, hw'⟩ := exists_map_ii (hi t ht) f
  have eq : H u - H t =
      ii t.col u.col (g - w) + (A t - A u) (ii a.col u.col f) := by
    unfold H G
    rw [sub_sub_sub_comm, ii_sub, map_sub, hw', ← ii_sub a.col t.col u.col f, map_sub,
      _root_.sub_apply]
    abel
  rw [eq]
  apply um_add
  · rw [mul_comm]
    apply norm_ii_le_of_hyper (md ht) (md hu)
    intro z hz
    have hz₀ : z ∈ uIcc t u := ⟨hz.1.le, hz.2.le⟩
    have hz' := ordConnected_Ico.uIcc_subset ht hu hz₀
    rw [sub_apply, hw, ← sub_add_sub_cancel (g z) (A z (f z)),
      ← _root_.sub_apply]
    refine um_add ((he z hz').trans (le_max_of_le_left (le_max_right ..))) ?_
    refine ((A z - A t).le_of_opNorm_le_of_le (hl t ht z hz') (f.norm_apply_le _)).trans ?_
    rw [mul_right_comm]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (col_step ((md ht).col_mem_uIcc (md hu) hz₀)) (mul_nonneg hL (norm_nonneg _)))
  · have h := hl t ht u hu
    rw [norm_sub_rev] at h
    refine ((A t - A u).le_of_opNorm_le_of_le h (dd hu)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_left ..)) (norm_nonneg _)

end ValuationHistory.MCad

end

end OAI.Analysis.AsymptoticField
