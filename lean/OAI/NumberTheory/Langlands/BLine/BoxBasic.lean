module

public import OAI.NumberTheory.Langlands.BLine.DiskBasic

/-! # Topology of boxes -/

@[expose] public section

noncomputable section

open Topology Filter Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K]

variable {x : BLine K} {d : Disk K}

namespace Box
variable (b : Box K)

theorem mem_set :
    x ∈ b.set ↔ x b.outer.c ≤ b.outer.r ∧ ∀ d ∈ b.holes, d.r ≤ x d.c := Iff.rfl

theorem mem_set_iff :
    x ∈ b.set ↔ x ∈ b.outer.closed ∧ ∀ d ∈ b.holes, x ∉ d.opened :=
  and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => not_lt.symm

theorem set_eq :
    b.set = b.outer.closed ∩ ⋂ d ∈ b.holes, d.openedᶜ := by
  ext x
  simp [mem_set_iff]

theorem isCompact : IsCompact b.set := by
  rw [set_eq]
  exact b.outer.compact_closed.inter_right (isClosed_iInter fun d =>
    isClosed_iInter fun _ => d.isOpen_opened.isClosed_compl)

theorem expand_mem (hx : x ∈ b.set) {r : ℝ} (hr : r ≤ b.outer.r) :
    x.expand r ∈ b.set :=
  ⟨max_le hx.1 hr, fun _ hd => (hx.2 _ hd).trans (le_max_left _ _)⟩

variable [IsUltrametricDist K]

theorem mem_bd : x ∈ b.bd ↔ x = b.outer.g ∨ ∃ d ∈ b.holes, d.g = x := by
  simp [bd]

theorem outer_mem : b.outer.g ∈ b.set :=
  ⟨b.outer.g_mem_closed, fun d hd => (b.inside d hd).2.trans (le_max_right _ _)⟩

theorem hole_mem (hd : d ∈ b.holes) : d.g ∈ b.set := by
  refine ⟨max_le_iff.mpr (b.inside _ hd), ?_⟩
  intro e he
  by_cases h : e = d
  · subst e
    exact d.g_c.ge
  · exact (b.sep _ he _ hd h).trans ((dist_comm _ _).trans_le (le_max_left _ _))

theorem bd_subset : (b.bd : Set _) ⊆ b.set := by
  intro x hx
  rcases b.mem_bd.mp hx with rfl | ⟨_, h, rfl⟩
  · exact b.outer_mem
  · exact b.hole_mem h

theorem frontier_set : frontier b.set = (b.bd : Set _) := by
  ext x
  constructor
  · intro hx
    have hx' := b.mem_set_iff.mp (b.isCompact.isClosed.frontier_subset hx)
    by_contra h
    have h' := not_or.mp (mt b.mem_bd.mpr h)
    apply hx.2
    rw [mem_interior_iff_mem_nhds]
    change ∀ᶠ y in 𝓝 x, y ∈ b.set
    simp only [mem_set_iff, eventually_and, eventually_all_finset]
    exact ⟨b.outer.closed_mem_nhds hx'.1 h'.1,
      fun d hd => d.compl_opened_mem_nhds (hx'.2 d hd)
        (fun e => h'.2 ⟨_, hd, e.symm⟩)⟩
  · intro hx
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure (b.bd_subset hx), ?_⟩
    rcases b.mem_bd.mp hx with rfl | ⟨d, hd, rfl⟩
    · apply closure_mono _ b.outer.g_mem_closure_not_closed
      exact fun _ hy h => hy h.1
    · apply closure_mono _ d.g_mem_closure_opened
      exact fun _ hy h => (b.mem_set_iff.mp h).2 _ hd hy

theorem interior_set : interior b.set = b.set \ (b.bd : Set _) := by
  rw [← frontier_set]
  exact (self_sdiff_frontier _).symm

theorem isConnected : IsConnected b.set := by
  refine ⟨⟨_, b.outer_mem⟩, isPreconnected_of_forall b.outer.g fun y hy => ?_⟩
  exact ⟨y.expand '' Icc 0 b.outer.r,
    image_subset_iff.mpr (fun _ hr => b.expand_mem hy hr.2),
    ⟨_, right_mem_Icc.mpr b.outer.pos.le, expand_gauss hy.1⟩,
    ⟨_, left_mem_Icc.mpr b.outer.pos.le, y.expand_zero⟩,
    isPreconnected_Icc.image _ y.continuous_expand.continuousOn⟩

theorem pt_mem_interior {a : K} (h : pt a ∈ b.set) : pt a ∈ interior b.set := by
  have h' (d : Disk K) : pt a ≠ d.g := by
    intro e
    have h1 := le_max_right (dist d.c a) d.r
    change d.r ≤ d.g a at h1
    rw [← e, pt_apply, dist_self] at h1
    exact d.pos.not_ge h1
  rw [interior_set]
  exact ⟨h, mt b.mem_bd.mp (not_or.mpr ⟨h' _, fun ⟨_, _, e⟩ => h' _ e.symm⟩)⟩

end Box

/-- Arbitrary finite holes: discard duplicates and redundant holes. -/
theorem Box.exists_of_holes (d : Disk K) (s : Finset (Disk K))
    (h : ∀ e ∈ s, dist e.c d.c ≤ d.r ∧ e.r ≤ d.r) :
    ∃ b : Box K, b.outer = d ∧ b.holes ⊆ s ∧
      b.set = {x | x d.c ≤ d.r ∧ ∀ e ∈ s, e.r ≤ x e.c} := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : ∀ e ∈ s, ∀ f ∈ s, e ≠ f → e.r ≤ dist e.c f.c
    · exact ⟨⟨d, s, h, hs⟩, rfl, Finset.Subset.refl _, rfl⟩
    obtain ⟨e, he, f, hf, hne, hsub⟩ :
        ∃ e ∈ s, ∃ f ∈ s, f ≠ e ∧ e.opened ⊆ f.opened := by
      push Not at hs
      obtain ⟨e, he, f, hf, hne, hlt⟩ := hs
      rcases le_total f.r e.r with hf'|he'
      · exact ⟨_, hf, _, he, hne, Disk.opened_subset ((dist_comm _ _).trans_lt hlt) hf'⟩
      · exact ⟨_, he, _, hf, hne.symm, Disk.opened_subset (hlt.trans_le he') he'⟩
    have sub := Finset.erase_ssubset he
    obtain ⟨b, bo, bh, be⟩ := ih _ sub (fun _ hg => h _ (sub.1 hg))
    refine ⟨b, bo, bh.trans sub.1, ?_⟩
    rw [be]
    ext x
    simp only [mem_ofPred_eq]
    refine ⟨fun ⟨hx, hx'⟩ => ⟨hx, fun g hg => ?_⟩,
      fun ⟨hx, hx'⟩ => ⟨hx, fun g hg => hx' _ (sub.1 hg)⟩⟩
    by_cases hge : g = e
    · subst g
      exact not_lt.mp (mt (@hsub x) (not_lt.mpr (hx' _ (Finset.mem_erase.mpr ⟨hne, hf⟩))))
    · exact hx' _ (Finset.mem_erase.mpr ⟨hge, hg⟩)

/-- Either the region described is empty, or it is a box. -/
theorem Box.exists_of_nonempty (d : Disk K) (s : Finset (Disk K))
    (h : (d.closed ∩ ⋂ e ∈ s, e.openedᶜ).Nonempty) :
    ∃ b : Box K, b.outer = d ∧ b.holes ⊆ s ∧
      b.set = d.closed ∩ ⋂ e ∈ s, e.openedᶜ := by
  classical
  obtain ⟨x, hx, hx'⟩ := h
  let t := s.filter fun e => e.Inside d
  obtain ⟨b, bo, bh, be⟩ := Box.exists_of_holes d t (fun _ hg => (Finset.mem_filter.mp hg).2)
  refine ⟨b, bo, bh.trans (Finset.filter_subset _ _), ?_⟩
  rw [be]
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff]
  constructor
  · rintro ⟨hy, hy'⟩
    refine ⟨hy, fun e he he' => ?_⟩
    have h := Disk.inside_of_inter_opened (d := d) hy he' hx (mem_iInter₂.mp hx' _ he)
    exact (hy' _ (Finset.mem_filter.mpr ⟨he, h⟩)).not_gt he'
  · exact fun ⟨hy, hy'⟩ => ⟨hy, fun _ he => not_lt.mp (hy' _ ((Finset.mem_filter.mp he).1))⟩

@[simp] theorem Disk.box_set (d : Disk K) : d.box.set = d.closed := by
  simp [Box.set_eq, Disk.box]

@[simp] theorem Disk.box_bd [IsUltrametricDist K] (d : Disk K) : d.box.bd = {d.g} := by
  simp [Box.bd, Disk.box]

theorem Box.exists_inter_opened_compl (b : Box K) (d : Disk K)
    (h : (b.set ∩ d.openedᶜ).Nonempty) :
    ∃ e : Box K, e.set = b.set ∩ d.openedᶜ := by
  classical
  have eq : b.outer.closed ∩ ⋂ e ∈ insert d b.holes, e.openedᶜ = b.set ∩ d.openedᶜ := by
    rw [b.set_eq, inter_assoc]
    congr 1
    ext x
    simp [and_comm]
  obtain ⟨e, _, _, he⟩ := Box.exists_of_nonempty _ _ (eq.symm ▸ h)
  exact ⟨e, he.trans eq⟩

theorem Box.exists_inter (b c : Box K)
    (h : (b.set ∩ c.set).Nonempty) :
    ∃ e : Box K, e.set = b.set ∩ c.set := by
  classical
  obtain ⟨x, hx⟩ := h
  obtain ⟨d, hd⟩ : ∃ d : Disk K, d.closed = b.outer.closed ∩ c.outer.closed := by
    rcases le_total b.outer.r c.outer.r with h|h
    · exact ⟨_, (inter_eq_left.mpr (Disk.inside_of_inter
        (show x ∈ b.outer.closed from hx.1.1) hx.2.1 h).closed_subset).symm⟩
    · exact ⟨_, (inter_eq_right.mpr (Disk.inside_of_inter
        (show x ∈ c.outer.closed from hx.2.1) hx.1.1 h).closed_subset).symm⟩
  have eq : d.closed ∩ ⋂ e ∈ b.holes ∪ c.holes, e.openedᶜ = b.set ∩ c.set := by
    rw [hd, b.set_eq, c.set_eq]
    ext y
    simp [or_imp, forall_and, and_assoc, and_left_comm]
  obtain ⟨e, _, _, he⟩ := Box.exists_of_nonempty _ _ ⟨x, eq.symm ▸ hx⟩
  exact ⟨e, he.trans eq⟩

variable [IsAlgClosed K]

private theorem existsBoxHull {S U : Set (BLine K)} (h : S.Nonempty)
    (hcompact : IsCompact S)
    (hsep : ∀ y, y ∉ S → ∃ a, (∀ x ∈ S, x a < y a) ∨ (∀ x ∈ S, y a < x a))
    (hU : ∀ x ∈ S, U ∈ 𝓝 x) :
    ∃ b : Box K, S ⊆ interior b.set ∧ b.set ⊆ U := by
  have diskUpper (a : K) (s : ℝ) (hs : ∀ x ∈ S, x a < s) :
      ∃ d : Disk K, S ⊆ interior d.closed ∧ ∀ y ∈ d.closed, y a < s := by
    obtain ⟨x, hx, hmax⟩ := hcompact.exists_isMaxOn h (continuous_eval a).continuousOn
    obtain ⟨d, rfl, hd, hd'⟩ := Disk.exists_between a (x.nonneg _) (hs x hx)
    exact ⟨d, fun z hz => interior_maximal d.opened_subset_closed d.isOpen_opened
      ((hmax hz).trans_lt hd), fun y hy => lt_of_le_of_lt hy hd'⟩
  obtain ⟨b0, h0⟩ : ∃ b : Box K, S ⊆ interior b.set := by
    obtain ⟨x, -, hmax⟩ := hcompact.exists_isMaxOn h (continuous_eval 0).continuousOn
    obtain ⟨s, hs⟩ := exists_gt (x 0)
    obtain ⟨d, hd, -⟩ := diskUpper 0 s (fun _ hy => (hmax hy).trans_lt hs)
    exact ⟨d.box, by simpa using hd⟩
  let I := {b : Box K // S ⊆ interior b.set}
  let : Nonempty I := ⟨⟨_, h0⟩⟩
  let g (i : I) := i.1.set
  have dir : Directed (· ⊇ ·) g := by
    rintro ⟨b, hb⟩ ⟨c, hc⟩
    have hsub : S ⊆ interior (b.set ∩ c.set) := by
      rw [interior_inter]
      exact subset_inter hb hc
    obtain ⟨e, he⟩ := Box.exists_inter b c (h.mono (hsub.trans interior_subset))
    exact ⟨⟨_, he.symm ▸ hsub⟩, he.subset.trans inter_subset_left, he.subset.trans inter_subset_right⟩
  have eq : (⋂ i, g i) ⊆ S := by
    intro y hy
    by_contra hy'
    rcases hsep y hy' with ⟨a, ha|ha⟩
    · obtain ⟨d, hb, hc⟩ := diskUpper a _ ha
      have hy' : y ∈ d.box.set := mem_iInter.mp hy ⟨d.box, by simpa using hb⟩
      rw [Disk.box_set] at hy'
      exact lt_irrefl _ (hc y hy')
    · obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn h (continuous_eval a).continuousOn
      obtain ⟨d, rfl, hd, hd'⟩ := Disk.exists_between a (y.nonneg _) (ha x hx)
      have hs : S ⊆ interior (b0.set ∩ d.openedᶜ) := by
        rw [interior_inter]
        refine subset_inter h0 (Subset.trans (b := {z : BLine K | d.r < z d.c})
          (fun z hz => hd'.trans_le (hmin hz)) ?_)
        exact interior_maximal (fun z hz => (show d.r < z d.c from hz).not_gt)
          (isOpen_lt continuous_const (continuous_eval _))
      obtain ⟨e, he⟩ := Box.exists_inter_opened_compl b0 d (h.mono (hs.trans interior_subset))
      exact (he.subset (mem_iInter.mp hy ⟨e, he.symm ▸ hs⟩)).2 hd
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_isCompact dir (fun i => i.1.isCompact)
    (mem_nhdsSet_iff_forall.mpr fun x hx => hU x (eq hx))
  exact ⟨_, i.2, hi⟩

theorem exists_box {U : Set (BLine K)} (hU : U ∈ 𝓝 x) :
    ∃ b : Box K, x ∈ interior b.set ∧ b.set ⊆ U := by
  simp only [← singleton_subset_iff]
  refine existsBoxHull (singleton_nonempty x) isCompact_singleton ?_ (by simpa)
  intro y hy
  simp only [mem_singleton_iff, forall_eq]
  contrapose! hy
  exact ext fun a => le_antisymm (hy a).1 (hy a).2

theorem Box.exists_larger [IsUltrametricDist K] (b : Box K)
    {U : Set (BLine K)} (hU : ∀ x ∈ b.set, U ∈ 𝓝 x) :
    ∃ c : Box K, b.set ⊆ interior c.set ∧ c.set ⊆ U := by
  refine existsBoxHull b.isConnected.nonempty b.isCompact ?_ hU
  intro y hy
  by_cases h : y b.outer.c ≤ b.outer.r
  · have hh : ¬ ∀ d ∈ b.holes, d.r ≤ y d.c := fun h' => hy ⟨h, h'⟩
    push Not at hh
    obtain ⟨d, hd, h'⟩ := hh
    exact ⟨d.c, Or.inr fun x hx => h'.trans_le (hx.2 d hd)⟩
  · exact ⟨_, Or.inl fun x hx => hx.1.trans_lt (lt_of_not_ge h)⟩

variable [IsUltrametricDist K]

open Polynomial in
/-- Infinite residue field, in metric form. -/
theorem Disk.free_center (d : Disk K) (s : Finset K) :
    ∃ a : K, dist a d.c = d.r ∧ ∀ b ∈ s, dist a b = d.g b := by
  classical
  let t := insert d.c (s.filter fun b => dist d.c b ≤ d.r)
  have h0 : d.c ∈ t := Finset.mem_insert_self ..
  have ht : t.Nonempty := ⟨_, h0⟩
  have hle (b : K) (hb : b ∈ t) : dist d.c b ≤ d.r := by
    rcases Finset.mem_insert.mp hb with rfl | hb
    · simpa using d.pos.le
    · exact (Finset.mem_filter.mp hb).2
  let p : K[X] := ∏ b ∈ t, (X - C b)
  have hp : 0 < p.degree := by
    rw [show p = _ from rfl, degree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [degree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast ht.card_pos
  obtain ⟨z, hz⟩ := d.strict
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero K (p - C (z ^ t.card))
    (by rw [degree_sub_C hp]; exact hp.ne')
  have prod : ∏ b ∈ t, dist a b = ∏ _ ∈ t, d.r := by
    rw [map_sub, sub_eq_zero] at ha
    simpa [dist_eq_norm, p, norm_prod, hz] using congrArg norm ha
  have hc : dist a d.c ≤ d.r := by
    by_contra! h
    apply prod.not_gt
    apply Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => d.pos) _ ht
    intro b hb
    exact lt_of_not_ge fun h' => h.not_ge ((dist_triangle_max _ b _).trans
      (max_le h' ((dist_comm _ _).trans_le (hle _ hb))))
  have hle' (b : K) (hb : b ∈ t) : dist a b ≤ d.r :=
    (dist_triangle_max _ _ _).trans (max_le hc (hle _ hb))
  have heq (b : K) (hb : b ∈ t) : dist a b = d.r := by
    refine (hle' _ hb).eq_or_lt.resolve_right fun h => ?_
    have pos : 0 < ∏ b ∈ t, dist a b := by
      rw [prod]; exact Finset.prod_pos (fun _ _ => d.pos)
    have pos' (b : K) (hb : b ∈ t) : 0 < dist a b :=
      dist_nonneg.lt_of_ne (Ne.symm ((Finset.prod_ne_zero_iff.mp pos.ne') b hb))
    exact prod.not_lt (Finset.prod_lt_prod₀ pos' hle' ⟨b, hb, h⟩)
  refine ⟨a, heq _ h0, fun b hb => ?_⟩
  rw [d.g_apply]
  rcases le_or_gt (dist d.c b) d.r with h | h
  · rw [max_eq_right h, heq _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hb, h⟩))]
  · rw [max_eq_left h.le]
    exact eval_of_lt_dist (x := pt a) (hc.trans_lt h)

theorem Box.free (b : Box K) (d : Disk K) (h : d.g ∈ b.set)
    {U : Set (BLine K)} (hU : U ∈ 𝓝 d.g) :
    ∃ e : Disk K, e.g = d.g ∧ e.opened ⊆ interior b.set ∩ U := by
  classical
  obtain ⟨b', hb', hbU⟩ := exists_box hU
  have hm : d.g ∈ b.set ∩ b'.set := ⟨h, interior_subset hb'⟩
  obtain ⟨c, hc⟩ := b.exists_inter b' ⟨_, hm⟩
  have hg : d.g ∈ c.set := hc.symm ▸ hm
  let s := insert c.outer.c (c.holes.image Disk.c)
  obtain ⟨a, ha, hb⟩ := d.free_center s
  let e := { d with c := a }
  have sub : e.opened ⊆ c.set := by
    intro y hy
    have eq (b) (hb' : b ∈ s) : y b = d.g b := by
      rw [← hb b hb']
      apply eval_of_lt_dist
      rw [hb _ hb']
      exact lt_of_lt_of_le (show y a < d.r from hy) (le_max_right _ _)
    exact ⟨(eq _ (Finset.mem_insert_self ..)).trans_le hg.1,
      fun d hd => (hg.2 d hd).trans_eq (eq _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ hd))).symm⟩
  exact ⟨e, gauss_congr ha.le, subset_inter
    (interior_maximal (sub.trans (hc.subset.trans inter_subset_left)) e.isOpen_opened)
    (sub.trans ((hc.subset.trans inter_subset_right).trans hbU))⟩
theorem Box.subset_closure_interior (b : Box K) : b.set ⊆ closure (interior b.set) := by
  intro x hx
  by_cases h : x ∈ b.bd
  · obtain ⟨d, rfl⟩ : ∃ d : Disk K, x = d.g := by
      rcases b.mem_bd.mp h with h | ⟨_, _, h⟩
      · exact ⟨_, h⟩
      · exact ⟨_, h.symm⟩
    obtain ⟨e, he, he'⟩ := b.free _ hx univ_mem
    rw [← he]
    exact closure_mono (he'.trans inter_subset_left) e.g_mem_closure_opened
  · exact subset_closure (by rw [b.interior_set]; exact ⟨hx, h⟩)

end OAI.NumberTheory.Langlands.BLine
