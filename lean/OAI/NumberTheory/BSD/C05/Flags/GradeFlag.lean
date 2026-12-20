module

public import OAI.NumberTheory.BSD.C05.Flags.Grading
public import OAI.NumberTheory.BSD.C05.Flags.LatPi
public import OAI.NumberTheory.BSD.C05.Flags.Joint

public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory Filter
open scoped Topology unitInterval

namespace OAI.NumberTheory.BSD

section

variable {X Y : Type*} [Flags X] [Flags Y]

lemma joint_eq_of_len_inf {x x' : X} {y y' : Y}
    (h : ∀ s t, len (cut x s ⊓ cut x' t) = len (cut y s ⊓ cut y' t)) :
    joint x x' = joint y y' :=
  eq_joint fun s t => by rw [joint_tail', h]

lemma pair_eq_of_len_inf {x x' : X} {y y' : Y}
    (h : ∀ s t, len (cut x s ⊓ cut x' t) = len (cut y s ⊓ cut y' t)) :
    pair x x' = pair y y' := by
  rw [← integral_mul_joint, ← integral_mul_joint, joint_eq_of_len_inf h]

lemma pair_ind_sub_of_len_inf {x : X} {y : Y} {a c : Obj X} {b : Obj Y}
    (h : ∀ t, len (cut y t ⊓ b) = len (cut x t ⊓ c) - len (cut x t ⊓ a)) :
    pair y (ind b) = pair x (ind c) - pair x (ind a) := by
  have h' := tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_cut_bot y).inf_nhds (tendsto_const_nhds (x := b))).len
    ((((tendsto_cut_bot x).inf_nhds (tendsto_const_nhds (x := c))).len).sub
      ((tendsto_cut_bot x).inf_nhds (tendsto_const_nhds (x := a))).len)
    (Eventually.of_forall h)
  rw [← integral_layer_pair, ← integral_layer_pair, ← integral_layer_pair,
    ← integral_sub (integrable_layer_pair ..) (integrable_layer_pair ..)]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [layer, pair_ind, h, h']
  split <;> ring

end

namespace Grading

variable {L : Type*} [RankLat L] (g : Grading L) {x y : F L} {u v : F g.Gr}

lemma cut_gradeF (x : F L) (t : ℝ) :
    cut (g.gradeF x) t = g.grade (cut x t) :=
  g.push_grade.cut_pushF x t

lemma gradeF_mono : Monotone g.gradeF :=
  g.push_grade.pushF_mono

@[simp]
lemma gradeF_zero : g.gradeF 0 = 0 :=
  g.push_grade.pushF_zero

lemma gradeF_anchor (s : ℝ) : g.gradeF (anchor s) = anchor s :=
  g.push_grade.pushF_anchor s

lemma gradeF_indic (a : L) : g.gradeF (indic a) = indic (g.grade a) :=
  g.push_grade.pushF_ind a

lemma gradeF_shift (x : F L) (s : ℝ) : g.gradeF (shift x s) = shift (g.gradeF x) s :=
  g.push_grade.pushF_shift x s

lemma gradeF_dil (s : ℝ) (x : F L) : g.gradeF (dil s x) = dil s (g.gradeF x) :=
  g.push_grade.pushF_dil s x

lemma marginal_gradeF (x : F L) : displ 0 (g.gradeF x) = displ 0 x := by
  rw [gradeF, g.grade_grade.marginal_pushF, ENNReal.ofReal_one, one_smul]

@[simp]
lemma len_gradeF (x : F L) : len (g.gradeF x) = len x := by
  rw [gradeF, g.grade_grade.len_pushF, one_mul]

@[simp]
lemma size_gradeF (x : F L) : size (g.gradeF x) = size x := by
  rw [← sq_eq_sq₀ (size_nonneg _) (size_nonneg _), gradeF, g.grade_grade.size_pushF_sq,
    one_mul]

lemma le_pair_gradeF (x y : F L) : pair x y ≤ pair (g.gradeF x) (g.gradeF y) :=
  (one_mul _).symm.le.trans (g.grade_grade.le_pair_pushF x y)

lemma dist_gradeF_le (x y : F L) : dist (g.gradeF x) (g.gradeF y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  exact (g.push_grade.dist_pushF_sq_le x y).trans_eq (one_mul _)

lemma gap_gradeF_le (x y : F L) : gap (g.gradeF x) (g.gradeF y) ≤ gap x y :=
  (g.push_grade.gap_pushF_le x y).trans_eq (one_mul _)

lemma d1_gradeF_le (x y : F L) : d1 (g.gradeF x) (g.gradeF y) ≤ d1 x y :=
  (g.push_grade.d1_pushF_le x y).trans_eq (one_mul _)

@[fun_prop]
lemma continuous_gradeF : Continuous g.gradeF :=
  g.push_grade.continuous_pushF

lemma simple_gradeF_iff : Simple (g.gradeF x) ↔ Simple x := by
  refine ⟨fun hx => ?_, fun hx => hx.pushF g.push_grade⟩
  obtain ⟨s, hs⟩ := hx.finite_displ
  rw [g.marginal_gradeF] at hs
  exact Simple.of_finite_displ s.finite_toSet hs

lemma pair_get_gradeF_indic (x : F L) {i : g.I} (a : g.Cell i) :
    pair (WProd.get (g.gradeF x) i) (indic a) =
      pair x (indic (a : L)) - pair x (indic (g.lo i)) := by
  apply pair_ind_sub_of_len_inf
  intro t
  rw [WProd.cut_get, cut_gradeF]
  exact g.len_grade_inf_cell ..

lemma len_get_gradeF (x : F L) (i : g.I) :
    len (WProd.get (g.gradeF x) i) =
      pair x (indic (g.hi i)) - pair x (indic (g.lo i)) := by
  have h := g.pair_get_gradeF_indic x (⊤ : g.Cell i)
  rw [show indic (⊤ : g.Cell i) = anchor 1 from ind_top, pair_anchor, one_mul] at h
  exact h

lemma orderedF_gradeF_iff : g.OrderedF (g.gradeF x) ↔ g.AlignedF x := by
  simp only [OrderedF, cut_gradeF, ordered_grade_iff, AlignedF]

lemma alignedF_iff (x : F L) : g.AlignedF x ↔ Lives g.alignedLattice x :=
  Iff.rfl

lemma isClosed_alignedF : IsClosed {x | g.AlignedF x} :=
  lives_closed_F g.alignedLattice

lemma alignedF_zero : g.AlignedF 0 :=
  (g.alignedF_iff _).mpr (lives_zero _)

lemma alignedF_anchor (a : ℝ) : g.AlignedF (anchor a) :=
  (g.alignedF_iff _).mpr (lives_anchor _ a)

lemma alignedF_indic (a : L) : g.AlignedF (indic a) ↔ g.Aligned a := by
  rw [alignedF_iff, lives_indic]; rfl

namespace AlignedF

variable {g} {x y : F L}

lemma lives (h : g.AlignedF x) : Lives g.alignedLattice x := h

lemma shift (h : g.AlignedF x) (s : ℝ) : g.AlignedF (shift x s) :=
  h.lives.shift s

lemma dil (h : g.AlignedF x) (s : ℝ) : g.AlignedF (dil s x) :=
  h.lives.dil s

lemma inf (hx : g.AlignedF x) (hy : g.AlignedF y) : g.AlignedF (x ⊓ y) :=
  hx.lives.inf hy.lives

lemma sup (hx : g.AlignedF x) (hy : g.AlignedF y) : g.AlignedF (x ⊔ y) :=
  hx.lives.sup hy.lives

lemma cadd (hx : g.AlignedF x) (hy : g.AlignedF y) : g.AlignedF (cadd x y) :=
  hx.lives.cadd hy.lives

lemma chord (hx : g.AlignedF x) (hy : g.AlignedF y) (t : I) : g.AlignedF (chord x y t) :=
  hx.lives.chord hy.lives t

end AlignedF

lemma orderedF_iff (x : F g.Gr) : g.OrderedF x ↔ Lives g.orderedLattice x :=
  Iff.rfl

lemma isClosed_orderedF : IsClosed {x | g.OrderedF x} :=
  lives_closed_F g.orderedLattice

lemma orderedF_zero : g.OrderedF 0 :=
  (g.orderedF_iff _).mpr (lives_zero _)

lemma orderedF_anchor (a : ℝ) : g.OrderedF (anchor a) :=
  (g.orderedF_iff _).mpr (lives_anchor _ a)

lemma orderedF_indic (a : g.Gr) : g.OrderedF (indic a) ↔ g.Ordered a := by
  rw [orderedF_iff, lives_indic]; rfl

namespace OrderedF

variable {g} {x y : F g.Gr}

lemma lives (h : g.OrderedF x) : Lives g.orderedLattice x := h

lemma shift (h : g.OrderedF x) (s : ℝ) : g.OrderedF (shift x s) :=
  h.lives.shift s

lemma dil (h : g.OrderedF x) (s : ℝ) : g.OrderedF (dil s x) :=
  h.lives.dil s

lemma inf (hx : g.OrderedF x) (hy : g.OrderedF y) : g.OrderedF (x ⊓ y) :=
  hx.lives.inf hy.lives

lemma sup (hx : g.OrderedF x) (hy : g.OrderedF y) : g.OrderedF (x ⊔ y) :=
  hx.lives.sup hy.lives

lemma cadd (hx : g.OrderedF x) (hy : g.OrderedF y) : g.OrderedF (cadd x y) :=
  hx.lives.cadd hy.lives

lemma chord (hx : g.OrderedF x) (hy : g.OrderedF y) (t : I) : g.OrderedF (chord x y t) :=
  hx.lives.chord hy.lives t

end OrderedF

lemma gradeF_inf (x : F L) (hy : g.AlignedF y) :
    g.gradeF (x ⊓ y) = g.gradeF x ⊓ g.gradeF y := by
  refine cut_ext fun t => ?_
  rw [cut_gradeF, cut_inf, g.grade_inf _ (hy t), cut_inf, cut_gradeF, cut_gradeF]

lemma gradeF_sup (x : F L) (hy : g.AlignedF y) :
    g.gradeF (x ⊔ y) = g.gradeF x ⊔ g.gradeF y := by
  refine cut_ext fun t => ?_
  rw [cut_gradeF, cut_sup, g.grade_sup _ (hy t), cut_sup, cut_gradeF, cut_gradeF]

lemma joint_gradeF (x : F L) (hy : g.AlignedF y) :
    joint (g.gradeF x) (g.gradeF y) = joint x y := by
  apply joint_eq_of_len_inf
  intro s t
  rw [cut_gradeF, cut_gradeF, ← g.grade_inf _ (hy t), len_grade]

lemma pair_gradeF (x : F L) (hy : g.AlignedF y) :
    pair (g.gradeF x) (g.gradeF y) = pair x y := by
  rw [← integral_mul_joint, g.joint_gradeF x hy, integral_mul_joint]

lemma gap_gradeF (x : F L) (hy : g.AlignedF y) :
    gap (g.gradeF x) (g.gradeF y) = gap x y := by
  rw [gap, ← g.gradeF_inf x hy, len_gradeF, len_gradeF, gap]

lemma gap_gradeF_left (hx : g.AlignedF x) (y : F L) :
    gap (g.gradeF x) (g.gradeF y) = gap x y := by
  rw [gap, inf_comm, ← g.gradeF_inf y hx, len_gradeF, len_gradeF, gap, inf_comm]

lemma dist_gradeF (x : F L) (hy : g.AlignedF y) :
    dist (g.gradeF x) (g.gradeF y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq,
    size_gradeF, size_gradeF, g.pair_gradeF x hy, ← dist_sq_eq]

lemma gradeF_eq_iff (hy : g.AlignedF y) :
    g.gradeF x = g.gradeF y ↔ x = y := by
  rw [← dist_eq_zero, g.dist_gradeF x hy, dist_eq_zero]

lemma gradeF_chord (x : F L) (hy : g.AlignedF y) (t : I) :
    g.gradeF (chord x y t) = chord (g.gradeF x) (g.gradeF y) t := by
  apply g.push_grade.pushF_chord
  change dist (g.gradeF x) (g.gradeF y) ^ 2 = _
  rw [g.dist_gradeF x hy, one_mul]

lemma gradeF_cadd (x : F L) (hy : g.AlignedF y) :
    g.gradeF (cadd x y) = cadd (g.gradeF x) (g.gradeF y) := by
  rw [cadd_eq, gradeF_dil, g.gradeF_chord x hy, cadd_eq]

lemma cut_concatF (hu : g.OrderedF u) (t : ℝ) :
    cut (g.concatF u) t = g.concat (cut u t) := by
  have h : IsFil (fun s => g.concat (cut u s)) := by
    refine ⟨g.concat_mono.comp_antitone (antitone_cut u), fun s => ?_, ?_⟩
    · rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
      refine (tendsto_iff_dist_tendsto_zero.mp (cut_left u s)).congr' ?_
      exact Eventually.of_forall fun r => (g.dist_concat (hu r) (hu s)).symm
    · refine (isFil_cut u).tail.congr (Eventually.of_forall fun s => ?_)
      change (1 + |s|) * (len (cut u s) - if s ≤ 0 then total g.Gr else 0) =
        (1 + |s|) * (len (g.concat (cut u s)) - if s ≤ 0 then total L else 0)
      rw [total_gr, g.len_concat (hu s)]
  exact congrFun (cut_assemble (X := F L) h) t

lemma alignedF_concatF (hu : g.OrderedF u) : g.AlignedF (g.concatF u) := by
  intro t
  rw [g.cut_concatF hu]
  exact g.aligned_concat _

lemma gradeF_concatF (hu : g.OrderedF u) : g.gradeF (g.concatF u) = u := by
  refine cut_ext fun t => ?_
  rw [cut_gradeF, g.cut_concatF hu, g.grade_concat (hu t)]

lemma concatF_gradeF (hx : g.AlignedF x) : g.concatF (g.gradeF x) = x :=
  (g.gradeF_eq_iff hx).mp (g.gradeF_concatF (g.orderedF_gradeF_iff.mpr hx))

lemma len_concatF (hu : g.OrderedF u) : len (g.concatF u) = len u := by
  rw [← g.len_gradeF, g.gradeF_concatF hu]

lemma size_concatF (hu : g.OrderedF u) : size (g.concatF u) = size u := by
  rw [← g.size_gradeF, g.gradeF_concatF hu]

lemma simple_concatF (hu : g.OrderedF u) : Simple (g.concatF u) ↔ Simple u := by
  rw [← g.simple_gradeF_iff, g.gradeF_concatF hu]

lemma pair_concatF_right (x : F L) (hu : g.OrderedF u) :
    pair x (g.concatF u) = pair (g.gradeF x) u := by
  rw [← g.pair_gradeF x (g.alignedF_concatF hu), g.gradeF_concatF hu]

lemma pair_concatF (hu : g.OrderedF u) (hv : g.OrderedF v) :
    pair (g.concatF u) (g.concatF v) = pair u v := by
  rw [g.pair_concatF_right _ hv, g.gradeF_concatF hu]

lemma gap_concatF_right (x : F L) (hu : g.OrderedF u) :
    gap x (g.concatF u) = gap (g.gradeF x) u := by
  rw [← g.gap_gradeF x (g.alignedF_concatF hu), g.gradeF_concatF hu]

lemma gap_concatF (hu : g.OrderedF u) (hv : g.OrderedF v) :
    gap (g.concatF u) (g.concatF v) = gap u v := by
  rw [g.gap_concatF_right _ hv, g.gradeF_concatF hu]

lemma dist_concatF_right (x : F L) (hu : g.OrderedF u) :
    dist x (g.concatF u) = dist (g.gradeF x) u := by
  rw [← g.dist_gradeF x (g.alignedF_concatF hu), g.gradeF_concatF hu]

lemma dist_concatF (hu : g.OrderedF u) (hv : g.OrderedF v) :
    dist (g.concatF u) (g.concatF v) = dist u v := by
  rw [g.dist_concatF_right _ hv, g.gradeF_concatF hu]

lemma joint_concatF_right (x : F L) (hu : g.OrderedF u) :
    joint x (g.concatF u) = joint (g.gradeF x) u := by
  rw [← g.joint_gradeF x (g.alignedF_concatF hu), g.gradeF_concatF hu]

lemma joint_concatF (hu : g.OrderedF u) (hv : g.OrderedF v) :
    joint (g.concatF u) (g.concatF v) = joint u v := by
  rw [g.joint_concatF_right _ hv, g.gradeF_concatF hu]

lemma concatF_le_iff (hu : g.OrderedF u) (hv : g.OrderedF v) :
    g.concatF u ≤ g.concatF v ↔ u ≤ v := by
  rw [← gap_eq_zero, g.gap_concatF hu hv, gap_eq_zero]

lemma orderedF_of_separated
    (h : ∀ i j, i < j → ∃ a, anchor a ≤ WProd.get u i ∧ WProd.get u j ≤ anchor a) :
    g.OrderedF u := by
  intro t i j hij
  obtain ⟨a, hi, hj⟩ := h i j hij
  rw [← WProd.cut_get, ← WProd.cut_get]
  rcases le_or_gt t a with h|h
  · exact .inl (anchor_le_iff.mp ((anchor_mono h).trans hi))
  · exact .inr (le_anchor_iff.mp hj t h)

lemma orderedF_central {s : g.I → ℝ} (hs : Antitone s) :
    g.OrderedF (LatPi.central s) := by
  refine g.orderedF_of_separated fun i j hij => ?_
  rw [LatPi.get_central, LatPi.get_central]
  exact ⟨_, le_rfl, anchor_mono (hs hij.le)⟩

lemma OrderedF.slide {g : Grading L} {u : F g.Gr} (hu : g.OrderedF u)
    {s : g.I → ℝ} (hs : Antitone s) : g.OrderedF (LatPi.slide s u) :=
  hu.cadd (g.orderedF_central hs)

lemma alignedF_single (x : F L) : (single L).AlignedF x :=
  fun _ => aligned_single _

lemma orderedF_single (u : F (single L).Gr) : (single L).OrderedF u :=
  fun _ => ordered_single _

lemma pushF_singleIso (x : F L) : pushF (singleIso L) x = (single L).gradeF x := rfl

lemma pushF_singleIso_symm (u : F (single L).Gr) :
    pushF (singleIso L).symm u = (single L).concatF u := rfl

end Grading

end OAI.NumberTheory.BSD

end
end

/-!
# Flags on a grading

Assigning scores to a grading. For antitone scores, the result grades to
the corresponding tuple of constant flags. Finite formulas for spread,
pairing, etc. Every simple flag has such a presentation.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory Filter Set
open scoped Topology unitInterval

namespace OAI.NumberTheory.BSD.Grading

variable {L : Type*} [RankLat L] (g : Grading L) {x : F L} {s r : g.I → ℝ}

lemma iSup_hi : ⨆ i, g.hi i = ⊤ := by
  apply top_unique
  rcases g.vertex_top with h|⟨i, h⟩
  · rw [h]; exact bot_le
  · rw [h]; exact le_iSup _ i

lemma cut_flag (s : g.I → ℝ) (t : ℝ) :
    cut (g.flag s) t = ⨆ i, ⨆ (_ : t ≤ s i), g.hi i := by
  refine congrFun (cut_assemble (X := F L) ?_) t
  obtain ⟨a, ha⟩ := (finite_range s).bddBelow
  obtain ⟨b, hb⟩ := (finite_range s).bddAbove
  refine isFil_bounded _ ?_ ?_ a b ?_ ?_
  · intro t u h
    exact iSup₂_le fun i hi => le_iSup₂_of_le i (h.trans hi) le_rfl
  · intro t
    have h : ∀ᶠ u in 𝓝[≤] t, ∀ i, (u ≤ s i) = (t ≤ s i) := by
      rw [eventually_all]
      intro i
      rcases le_or_gt t (s i) with h|h
      · filter_upwards [self_mem_nhdsWithin] with u (hu : u ≤ t)
        simp [h, hu.trans h]
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with u (hu : s i < u)
        simp [h.not_ge, hu.not_ge]
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with u hu
    simp_rw [hu]
  · intro t ht
    refine top_unique ?_
    rw [← g.iSup_hi]
    exact iSup_le fun i => le_iSup₂_of_le i (ht.trans (ha (mem_range_self i))) le_rfl
  · intro t ht
    exact bot_unique (iSup₂_le fun i hi =>
      (ht.not_ge (hi.trans (hb (mem_range_self i)))).elim)

lemma flag_mono : Monotone g.flag := by
  intro s r h
  refine le_iff_cut.mpr fun t => ?_
  rw [cut_flag, cut_flag]
  exact iSup₂_le fun i hi => le_iSup₂_of_le i (hi.trans (h i)) le_rfl

lemma vertex_cut_flag (s : g.I → ℝ) (t : ℝ) : g.Vertex (cut (g.flag s) t) := by
  rw [cut_flag, ← mem_vertexLattice]
  exact g.vertexLattice.iSup_mem fun i => g.vertexLattice.iSup_mem fun _ => g.vertex_hi i

lemma alignedF_flag (s : g.I → ℝ) : g.AlignedF (g.flag s) :=
  fun t => (g.vertex_cut_flag s t).aligned

lemma simple_of_vertex_cut (h : ∀ t, g.Vertex (cut x t)) : Simple x :=
  g.finite_vertex.subset (range_subset_iff.mpr h)

lemma simple_flag (s : g.I → ℝ) : Simple (g.flag s) :=
  g.simple_of_vertex_cut (g.vertex_cut_flag s)

lemma hi_le_cut_flag {i : g.I} {t : ℝ} (h : t ≤ s i) :
    g.hi i ≤ cut (g.flag s) t := by
  rw [cut_flag]
  exact le_iSup₂_of_le i h le_rfl

lemma cut_flag_le_lo (hs : Antitone s) {i : g.I} {t : ℝ} (h : s i < t) :
    cut (g.flag s) t ≤ g.lo i := by
  rw [cut_flag]
  exact iSup₂_le fun j hj => g.before (lt_of_not_ge fun hij => h.not_ge (hj.trans (hs hij)))

lemma gradeF_flag (hs : Antitone s) :
    g.gradeF (g.flag s) = LatPi.central s := by
  refine cut_ext fun t => ?_
  rw [cut_gradeF]
  refine WProd.ext fun i => ?_
  rw [LatPi.cut_central]
  split
  · exact g.grade_of_ge (g.hi_le_cut_flag ‹_›)
  · exact g.grade_of_le (g.cut_flag_le_lo hs (not_le.mp ‹_›))

lemma concatF_central (hs : Antitone s) :
    g.concatF (LatPi.central s) = g.flag s := by
  rw [← g.gradeF_flag hs, g.concatF_gradeF (g.alignedF_flag s)]

lemma len_flag (hs : Antitone s) :
    len (g.flag s) = ∑ i, total (g.Cell i) * s i := by
  rw [← g.len_gradeF, g.gradeF_flag hs, LatPi.len_central]

lemma size_flag_sq (hs : Antitone s) :
    size (g.flag s) ^ 2 = ∑ i, total (g.Cell i) * s i ^ 2 := by
  rw [← g.size_gradeF, g.gradeF_flag hs, LatPi.size_central_sq]

lemma pair_flag (x : F L) (hs : Antitone s) :
    pair x (g.flag s) = ∑ i, s i * len (WProd.get (g.gradeF x) i) := by
  rw [← g.pair_gradeF x (g.alignedF_flag s), g.gradeF_flag hs, LatPi.pair_central]

lemma flag_const (a : ℝ) : g.flag (fun _ => a) = anchor a := by
  refine (g.gradeF_eq_iff (g.alignedF_anchor a)).mp ?_
  rw [g.gradeF_flag antitone_const, LatPi.central_const, g.gradeF_anchor]

@[simp]
lemma flag_zero : g.flag 0 = 0 :=
  (g.flag_const 0).trans anchor_zero

lemma flag_shift (s : g.I → ℝ) (a : ℝ) :
    g.flag (fun i => s i + a) = shift (g.flag s) a := by
  refine cut_ext fun t => ?_
  simp only [cut_flag, cut_shift, sub_le_iff_le_add]

lemma flag_smul (s : g.I → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    g.flag (a • s) = dil a (g.flag s) := by
  obtain rfl | ha := ha.eq_or_lt
  · rw [zero_smul, flag_zero, dil_zero_left]
  refine cut_ext fun t => ?_
  simp only [cut_dil ha, cut_flag, Pi.smul_apply, smul_eq_mul, div_le_iff₀' ha]

lemma flag_add (hs : Antitone s) (hr : Antitone r) :
    g.flag (s + r) = cadd (g.flag s) (g.flag r) := by
  symm
  apply (g.gradeF_eq_iff (g.alignedF_flag _)).mp
  rw [g.gradeF_cadd _ (g.alignedF_flag _), g.gradeF_flag hs, g.gradeF_flag hr,
    g.gradeF_flag (show Antitone (s+r) from hs.add hr), LatPi.central_add]

private lemma flag_le_dist (s r : g.I → ℝ) :
    g.flag s ≤ shift (g.flag r) (dist s r) := by
  rw [← g.flag_shift]
  refine g.flag_mono fun i => ?_
  have h := dist_le_pi_dist s r i
  rw [Real.dist_eq] at h
  linarith [le_abs_self (s i - r i)]

lemma dist_flag_le (s r : g.I → ℝ) :
    dist (g.flag s) (g.flag r) ≤ √(total L) * dist s r := by
  rw [← dist_inf_sup]
  apply le_trans (dist_mono_left (inf_le_left.trans le_sup_left)
    (z := shift (g.flag s ⊓ g.flag r) (dist s r)) ?_)
  · rw [dist_comm, dist_to_shift, rate_F, abs_of_nonneg dist_nonneg]
  rw [shift_inf]
  refine sup_le (le_inf (le_shift _ dist_nonneg) (g.flag_le_dist ..))
    (le_inf ?_ (le_shift _ dist_nonneg))
  rw [dist_comm]
  exact g.flag_le_dist ..

lemma continuous_flag : Continuous g.flag :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, Real.sqrt_nonneg _⟩) g.dist_flag_le).continuous

private lemma stripe (s c : ℝ) :
    let f := fun t => (if t ≤ s then c else 0) - (if t ≤ 0 then c else 0)
    Integrable f ∧ (∫ t, f t) = s * c := by
  intro f
  rcases le_total 0 s with h|h
  · have e : f = (Ioc 0 s).indicator (fun _ => c) := by
      ext t
      simp only [f, indicator_apply, mem_Ioc]
      split_ifs <;> grind
    rw [e, integrable_indicator_iff measurableSet_Ioc, integral_indicator measurableSet_Ioc,
      setIntegral_const]
    exact ⟨integrableOn_const (hs := by simp), by simp [h]⟩
  · have e : f = (Ioc s 0).indicator (fun _ => -c) := by
      ext t
      simp only [f, indicator_apply, mem_Ioc]
      split_ifs <;> grind
    rw [e, integrable_indicator_iff measurableSet_Ioc, integral_indicator measurableSet_Ioc,
      setIntegral_const]
    exact ⟨integrableOn_const (hs := by simp), by simp [h]⟩

lemma eval_cut_flag (f : L → ℝ) (hs : Antitone s) (t : ℝ) :
    f (cut (g.flag s) t) - f ⊥ =
      ∑ i, if t ≤ s i then (f (g.hi i) - f (g.lo i)) else 0 := by
  have e := g.tele (fun a => f (a ⊓ cut (g.flag s) t))
  rw [top_inf_eq, bot_inf_eq] at e
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · next h =>
      have le := g.hi_le_cut_flag h
      rw [inf_eq_left.mpr le, inf_eq_left.mpr ((g.le i).trans le)]
  · next h =>
      have le := g.cut_flag_le_lo hs (not_le.mp h)
      rw [inf_eq_right.mpr le, inf_eq_right.mpr (le.trans (g.le i)), sub_self]

lemma spread_flag {f : L → ℝ} (hf : f ⊥ = 0) (hs : Antitone s) :
    spread f (g.flag s) = ∑ i, s i * (f (g.hi i) - f (g.lo i)) := by
  let d i := f (g.hi i) - f (g.lo i)
  have e : layer (X := F L) f (g.flag s) = fun t => ∑ i,
      ((if t ≤ s i then d i else 0) - (if t ≤ 0 then d i else 0)) := by
    ext t
    simp only [layer, Finset.sum_sub_distrib, d, ← g.eval_cut_flag f hs t, hf, sub_zero]
    by_cases h : t ≤ 0
    · simp only [ite_eq_left h, g.tele f, hf, sub_zero]
    · simp [h]
  rw [spread, e, integral_finsetSum _ (fun i _ => (stripe (s i) (d i)).1)]
  exact Finset.sum_congr rfl fun i _ => (stripe (s i) (d i)).2

lemma exists_flag_of_vertex (h : ∀ t, g.Vertex (cut x t)) :
    ∃ s, Antitone s ∧ g.flag s = x := by
  obtain ⟨a, b, hlo, hhi⟩ := (g.simple_of_vertex_cut h).capped
  let S (i : g.I) := {t | t ≤ b ∧ g.hi i ≤ cut x t}
  have ne i : (S i).Nonempty := by
    have e : cut x (min a b) = ⊤ := anchor_le_iff.mp ((anchor_mono (min_le_left ..)).trans hlo)
    exact ⟨min a b, min_le_right .., e.symm ▸ le_top⟩
  have bd i : BddAbove (S i) := ⟨b, fun _ h => h.1⟩
  refine ⟨fun i => sSup (S i), fun i j hij => csSup_le (ne j) fun t ht =>
    le_csSup (bd i) ⟨ht.1, (g.mono_hi hij).trans ht.2⟩, ?_⟩
  refine cut_ext fun t => ?_
  rw [cut_flag]
  apply le_antisymm
  · refine iSup₂_le fun i hi => le_cut_of_forall_lt fun u hu => ?_
    obtain ⟨v, hv, huv⟩ := exists_lt_of_lt_csSup (ne i) (hu.trans_le hi)
    exact hv.2.trans (antitone_cut x huv.le)
  · rcases lt_or_ge b t with ht|ht
    · rw [le_anchor_iff.mp hhi _ ht]
      exact bot_le
    rcases h t with e|⟨i, hi⟩
    · rw [e]; exact bot_le
    exact le_iSup₂_of_le i (le_csSup (bd i) ⟨ht, hi.ge⟩) hi.le

lemma exists_flag_iff :
    (∃ s, Antitone s ∧ g.flag s = x) ↔ ∀ t, g.Vertex (cut x t) := by
  refine ⟨?_, g.exists_flag_of_vertex⟩
  rintro ⟨s, -, rfl⟩
  exact g.vertex_cut_flag s

/-- Any finite chain including both endpoints has a grading with exactly those
vertices and no repeated steps. -/
lemma exists_grading {D : Set L} (hf : D.Finite) (hc : IsChain (· ≤ ·) D)
    (h₀ : ⊥ ∈ D) (h₁ : ⊤ ∈ D) :
    ∃ g : Grading L, (∀ i, g.lo i < g.hi i) ∧ ∀ a, g.Vertex a ↔ a ∈ D := by
  classical
  have := hf.fintype
  have : Nonempty D := ⟨⟨⊥, h₀⟩⟩
  let : LinearOrder D := hc.lt_of_le.linearOrder
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := D)).ne'
  let e := Fintype.orderIsoFinOfCardEq D hn
  let c := fun i => (e i : L)
  have mc : StrictMono c := fun _ _ h => e.strictMono h
  have c₀ : c 0 = ⊥ := by
    obtain ⟨i, hi⟩ := e.surjective ⟨_, h₀⟩
    exact bot_unique ((mc.monotone (Fin.zero_le i)).trans_eq (congrArg Subtype.val hi))
  have c₁ : c (Fin.last n) = ⊤ := by
    obtain ⟨i, hi⟩ := e.surjective ⟨_, h₁⟩
    exact top_unique ((congrArg Subtype.val hi).ge.trans (mc.monotone (Fin.le_last i)))
  refine ⟨ofVertices c mc.monotone c₀ c₁, ?_, ?_⟩
  · intro i
    change Fin n at i
    exact mc (show i.castSucc < i.succ from Nat.lt_succ_self _)
  · intro a
    rw [vertex_ofVertices]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).2
    · intro h
      obtain ⟨i, hi⟩ := e.surjective ⟨_, h⟩
      exact ⟨i, congrArg Subtype.val hi⟩

lemma _root_.OAI.NumberTheory.ShaFiniteness.Simple.exists_grading (hx : Simple x) :
    ∃ g : Grading L, (∀ i, g.lo i < g.hi i) ∧
      (∀ a, g.Vertex a ↔ a ∈ range (cut x)) ∧ ∃ s, Antitone s ∧ g.flag s = x := by
  obtain ⟨g, hg, hv⟩ := Grading.exists_grading hx.finite
    (antitone_cut x).isChain_range hx.bot_mem hx.top_mem
  exact ⟨g, hg, hv, g.exists_flag_of_vertex fun t => (hv _).mpr (mem_range_self t)⟩

end OAI.NumberTheory.BSD.Grading
