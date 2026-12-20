module

public import OAI.NumberTheory.BSD.C04.Face.Lift

/-!
# Splitting faces

Join two faces along a rational embedding on the sum of the axes.
This includes as special cases rational isomorphisms and the simple
block operation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD

open Matrix

variable {ι κ σ τ R : Type*}

namespace QEmb

/-- Range of a rational embedding on covectors. -/
def space (e : QEmb ι κ) : Submodule ℚ (κ → ℚ) :=
  Submodule.span ℚ (Set.range e.mat.col)

lemma space_eq [Fintype ι] (e : QEmb ι κ) :
    e.space = LinearMap.range e.mat.mulVecLin :=
  (Matrix.range_mulVecLin _).symm

lemma disjoint_space [Finite ι] [Finite κ] (e : QEmb (ι ⊕ κ) σ) :
    Disjoint e.left.space e.right.space := by
  have hl : e.left.mat.col = e.mat.col ∘ Sum.inl :=
    funext fun i => funext fun j => e.mat_left_apply j i
  have hr : e.right.mat.col = e.mat.col ∘ Sum.inr :=
    funext fun i => funext fun j => e.mat_right_apply j i
  rw [space, space, hl, hr, Set.range_comp, Set.range_comp]
  apply e.indep.disjoint_span_image
  exact Set.disjoint_left.mpr (by rintro _ ⟨_,rfl⟩ ⟨_,h⟩; cases h)

end QEmb

variable [Finite ι] [Finite κ] [Finite σ] [Finite τ]

lemma Col.lift_mem_space (c : Col ι) (e : QEmb ι κ) :
    (c.lift e).vec ℚ ∈ e.space := by
  let := Fintype.ofFinite ι
  rw [e.space_eq, c.lift_vec_mem]
  exact ⟨_,rfl⟩

lemma Wall.push_mem_space (w : Wall ι) (e : QEmb ι κ) :
    (w.push e).col.vec ℚ ∈ e.space := by
  let := Fintype.ofFinite ι
  rw [e.space_eq, w.push_vec_mem]
  exact ⟨_,rfl⟩

lemma Col.mem_range_lift (e : QEmb ι κ) (c : Col κ) :
    (∃ d : Col ι, d.lift e = c) ↔ c.vec ℚ ∈ e.space := by
  constructor
  · rintro ⟨d,rfl⟩; exact d.lift_mem_space e
  let := Fintype.ofFinite ι
  rw [e.space_eq]
  rintro ⟨x,hx⟩
  have hn : x ≠ 0 := fun h => c.vec_ne_zero ℚ (hx.symm.trans (by rw [h, map_zero]))
  have hp := content_pos hn
  have he : (ofRat x hn).vec ℚ = (content x)⁻¹ • x :=
    (eq_inv_smul_iff₀ hp.ne').mpr (smul_ofRat x hn)
  refine ⟨_, ((ofRat x hn).lift_unique e (inv_pos.mpr hp) ?_).2⟩
  change e.mat.mulVecLin _ = _
  rw [he, map_smul, hx]

lemma Wall.mem_range_push (e : QEmb ι κ) (w : Wall κ) :
    w ∈ Set.range (Wall.pushEmb e) ↔ w.col.vec ℚ ∈ e.space := by
  constructor
  · rintro ⟨v,rfl⟩; exact v.push_mem_space e
  · intro h
    obtain ⟨c,hc⟩ := (Col.mem_range_lift e _).mpr h
    exact ⟨c.wall w.label, by rw [pushEmb_apply, push_wall, hc, wall_col]⟩

lemma Wall.push_notMem {e : QEmb ι σ} {d : QEmb κ σ} (w : Wall ι)
    (h : Disjoint e.space d.space) :
    w.push e ∉ Set.range (Wall.pushEmb d) :=
  fun hn => Col.vec_ne_zero _ _ <|
    Submodule.disjoint_def.mp h _ (w.push_mem_space e) ((Wall.mem_range_push ..).mp hn)

lemma QEmb.disjoint_range_push (s : QEmb (ι ⊕ κ) σ) :
    Disjoint (Set.range (Wall.pushEmb s.left)) (Set.range (Wall.pushEmb s.right)) :=
  Set.disjoint_left.mpr (by rintro _ ⟨w,rfl⟩; exact w.push_notMem s.disjoint_space)

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

lemma Face.mem_range_lift_iff (e : QEmb ι κ) (G : Face κ R) :
    (∃ F, lift F e = G) ↔ G.span ≤ e.space := by
  rw [mem_range_lift, span, Submodule.span_le, Set.image_subset_iff]
  exact forall_congr' fun w => imp_congr_right fun _ => Wall.mem_range_push e w

lemma Face.span_lift_le (F : Face ι R) (e : QEmb ι κ) :
    (F.lift e).span ≤ e.space := (Face.mem_range_lift_iff ..).mp ⟨_,rfl⟩

namespace QEmb

variable (s : QEmb (ι ⊕ κ) σ) (F : Face ι R) (G : Face κ R)

lemma disjoint_span :
    Disjoint (F.lift s.left).span (G.lift s.right).span :=
  s.disjoint_space.mono (F.span_lift_le _) (G.span_lift_le _)

/-- Join two faces via the embedding. -/
def joinFace : Face σ R :=
  (F.lift s.left).union (G.lift s.right) (s.disjoint_span F G)

lemma thick_joinFace :
    (s.joinFace F G).thick =
      WallExp.lift s.left F.thick + WallExp.lift s.right G.thick := rfl

lemma mem_support_joinFace {w} :
    w ∈ (s.joinFace F G).support ↔
      (∃ v ∈ F.support, v.push s.left = w) ∨ (∃ v ∈ G.support, v.push s.right = w) := by
  rw [joinFace, Face.mem_support_union, Face.mem_support_lift, Face.mem_support_lift]

lemma card_joinFace :
    (s.joinFace F G).support.card = F.support.card + G.support.card := by
  rw [joinFace, Face.card_union, Face.card_lift, Face.card_lift]

lemma subset_joinFace_left :
    (F.lift s.left).Subset (s.joinFace F G) := Face.subset_union_left _

lemma subset_joinFace_right :
    (G.lift s.right).Subset (s.joinFace F G) := Face.subset_union_right _

@[simp] lemma joinFace_bot :
    s.joinFace F (⊥ : Face κ R) = F.lift s.left := by
  apply Face.thick_injective
  rw [thick_joinFace, Face.thick_bot, map_zero, add_zero, Face.thick_lift]

@[simp] lemma bot_joinFace :
    s.joinFace (⊥ : Face ι R) G = G.lift s.right := by
  apply Face.thick_injective
  rw [thick_joinFace, Face.thick_bot, map_zero, zero_add, Face.thick_lift]

lemma joinFace_mono {F F' : Face ι R} {G G' : Face κ R}
    (f : F ≤ F') (g : G ≤ G') :
    s.joinFace F G ≤ s.joinFace F' G' :=
  Face.union_mono _ _ (Face.lift_mono _ f) (Face.lift_mono _ g)


@[simp] lemma joinFace_apply_left (w : Wall ι) :
    (s.joinFace F G).thick (w.push s.left) = F.thick w * w.ratio s.left := by
  rw [thick_joinFace, Finsupp.add_apply,
      WallExp.lift_of_notMem _ (w.push_notMem s.disjoint_space), add_zero, WallExp.lift_apply]

@[simp] lemma push_mem_support_joinFace_left (w : Wall ι) :
    w.push s.left ∈ (s.joinFace F G).support ↔ w ∈ F.support := by
  rw [Face.mem_support, joinFace_apply_left,
      mul_ne_zero_iff_right (w.ratio_cast_pos s.left).ne', Face.mem_support]

@[simp] lemma transverse_joinFace_left (c : Col ι) :
    (s.joinFace F G).Transverse (c.lift s.left) ↔ F.Transverse c := by
  rw [joinFace, Face.transverse_union_left _ (F.span_lift_le s.left)
      (s.disjoint_space.mono_right (G.span_lift_le s.right)) (c.lift_mem_space s.left),
      Face.transverse_lift]

@[simp] lemma free_joinFace_left (w : Wall ι) :
    (s.joinFace F G).Free (w.push s.left) ↔ F.Free w := by
  rw [Face.Free, Face.Free, Face.transverse_of_parallel (w.col_push_parallel s.left),
      transverse_joinFace_left]

lemma joinFace_add_left (w : Wall ι) (t : R) :
    s.joinFace (F.add w t) G =
      (s.joinFace F G).add (w.push s.left) (t * w.ratio s.left) := by
  by_cases hw : F.Free w
  · rcases le_total 0 t with ht | ht
    · apply Face.thick_injective
      rw [((free_joinFace_left s F G w).mpr hw).thick_add
            (mul_nonneg ht (w.ratio_cast_pos s.left).le),
          thick_joinFace, thick_joinFace, hw.thick_add ht, map_add, WallExp.lift_single,
          add_right_comm]
    · rw [Face.add_of_nonpos _ _ ht, Face.add_of_nonpos _ _
          (mul_nonpos_of_nonpos_of_nonneg ht (w.ratio_cast_pos s.left).le)]
  · rw [Face.add_of_not_free hw,
        Face.add_of_not_free ((free_joinFace_left s F G w).not.mpr hw)]

lemma joinFace_erase_left (w : Wall ι) :
    s.joinFace (F.erase w) G = (s.joinFace F G).erase (w.push s.left) := by
  ext v
  by_cases hv : v = w.push s.left
  · rw [hv, joinFace_apply_left, Face.erase_self, Face.erase_self, zero_mul]
  · rw [Face.erase_of_ne _ hv, joinFace, joinFace, Face.union_apply, Face.union_apply,
        Face.lift_erase, Face.erase_of_ne _ hv]

@[simp] lemma joinFace_apply_right (w : Wall κ) :
    (s.joinFace F G).thick (w.push s.right) = G.thick w * w.ratio s.right := by
  rw [thick_joinFace, Finsupp.add_apply,
      WallExp.lift_of_notMem _ (w.push_notMem s.disjoint_space.symm), zero_add, WallExp.lift_apply]

@[simp] lemma push_mem_support_joinFace_right (w : Wall κ) :
    w.push s.right ∈ (s.joinFace F G).support ↔ w ∈ G.support := by
  rw [Face.mem_support, joinFace_apply_right,
      mul_ne_zero_iff_right (w.ratio_cast_pos s.right).ne', Face.mem_support]

@[simp] lemma transverse_joinFace_right (c : Col κ) :
    (s.joinFace F G).Transverse (c.lift s.right) ↔ G.Transverse c := by
  rw [joinFace, Face.union_comm, Face.transverse_union_left _ (G.span_lift_le s.right)
      (s.disjoint_space.symm.mono_right (F.span_lift_le s.left)) (c.lift_mem_space s.right),
      Face.transverse_lift]

@[simp] lemma free_joinFace_right (w : Wall κ) :
    (s.joinFace F G).Free (w.push s.right) ↔ G.Free w := by
  rw [Face.Free, Face.Free, Face.transverse_of_parallel (w.col_push_parallel s.right),
      transverse_joinFace_right]

lemma joinFace_add_right (w : Wall κ) (t : R) :
    s.joinFace F (G.add w t) =
      (s.joinFace F G).add (w.push s.right) (t * w.ratio s.right) := by
  by_cases hw : G.Free w
  · rcases le_total 0 t with ht | ht
    · apply Face.thick_injective
      rw [((free_joinFace_right s F G w).mpr hw).thick_add
            (mul_nonneg ht (w.ratio_cast_pos s.right).le),
          thick_joinFace, thick_joinFace, hw.thick_add ht, map_add, WallExp.lift_single,
          add_assoc]
    · rw [Face.add_of_nonpos _ _ ht, Face.add_of_nonpos _ _
          (mul_nonpos_of_nonpos_of_nonneg ht (w.ratio_cast_pos s.right).le)]
  · rw [Face.add_of_not_free hw,
        Face.add_of_not_free ((free_joinFace_right s F G w).not.mpr hw)]

lemma joinFace_erase_right (w : Wall κ) :
    s.joinFace F (G.erase w) = (s.joinFace F G).erase (w.push s.right) := by
  ext v
  by_cases hv : v = w.push s.right
  · rw [hv, joinFace_apply_right, Face.erase_self, Face.erase_self, zero_mul]
  · rw [Face.erase_of_ne _ hv, joinFace, joinFace, Face.union_apply, Face.union_apply,
        Face.lift_erase, Face.erase_of_ne _ hv]


lemma lift_joinFace (d : QEmb σ τ) :
    (s.joinFace F G).lift d = (d.comp s).joinFace F G := by
  apply Face.thick_injective
  rw [Face.thick_lift, thick_joinFace, map_add, WallExp.lift_lift, WallExp.lift_lift,
      thick_joinFace, comp_left, comp_right]

lemma joinFace_inj {F F' : Face ι R} {G G' : Face κ R} :
    s.joinFace F G = s.joinFace F' G' ↔ F = F' ∧ G = G' := by
  constructor
  · intro h
    constructor
    · ext w
      apply mul_right_cancel₀ (w.ratio_cast_pos s.left).ne'
      rw [← s.joinFace_apply_left F G, h, s.joinFace_apply_left F' G']
    · ext w
      apply mul_right_cancel₀ (w.ratio_cast_pos s.right).ne'
      rw [← s.joinFace_apply_right F G, h, s.joinFace_apply_right F' G']
  · rintro ⟨rfl,rfl⟩; rfl

end QEmb

@[simp] lemma QIso.dim_joinFace (s : QIso (ι ⊕ κ) σ) (F : Face ι R) (G : Face κ R) :
    (s.joinFace F G).dim = F.dim + G.dim := by
  have h := (s.joinFace F G).dim_add_card
  rw [QEmb.card_joinFace, Nat.card_congr s.card.some.symm, Nat.card_sum] at h
  have := F.dim_add_card
  have := G.dim_add_card
  omega

namespace Face

variable (F : Face ι R) (G : Face κ R)

/-- Direct sum. -/
def block : Face (ι ⊕ κ) R := (QEmb.id _).joinFace F G

lemma lift_block (s : QEmb (ι ⊕ κ) σ) :
    (F.block G).lift s = s.joinFace F G := by simp [block, QEmb.lift_joinFace]

@[simp] lemma dim_block : (F.block G).dim = F.dim + G.dim :=
  (QIso.id _).dim_joinFace F G

lemma block_mono {F F' : Face ι R} {G G' : Face κ R}
    (f : F ≤ F') (g : G ≤ G') :
    F.block G ≤ F'.block G' :=
  QEmb.joinFace_mono _ f g

lemma thick_block :
    (F.block G).thick = WallExp.pad .inl F.thick + WallExp.pad .inr G.thick := by
  simp [block, QEmb.thick_joinFace, QEmb.left, QEmb.right, WallExp.lift_pad]

@[simp] lemma block_bot :
    F.block (⊥ : Face κ R) = F.pad .inl := by simp [block, QEmb.left, pad]

@[simp] lemma bot_block :
    (⊥ : Face ι R).block G = G.pad .inr := by simp [block, QEmb.right, pad]

lemma mem_support_block {w} :
    w ∈ (F.block G).support ↔
      (∃ v ∈ F.support, v.pad .inl = w) ∨ (∃ v ∈ G.support, v.pad .inr = w) := by
  simp [block, QEmb.mem_support_joinFace, QEmb.left, QEmb.right, Wall.push_pad]

@[simp] lemma block_apply_left (w : Wall ι) :
    (F.block G).thick (w.pad .inl) = F.thick w := by
  simpa [block, QEmb.left, Wall.push_pad] using (QEmb.id _).joinFace_apply_left F G w

@[simp] lemma transverse_block_left (c : Col ι) :
    (F.block G).Transverse (c.pad .inl) ↔ F.Transverse c := by
  simpa [block, QEmb.left, Col.lift_pad] using (QEmb.id _).transverse_joinFace_left F G c

@[simp] lemma free_block_left (w : Wall ι) :
    (F.block G).Free (w.pad .inl) ↔ F.Free w := by
  simpa [block, QEmb.left, Wall.push_pad] using (QEmb.id _).free_joinFace_left F G w

lemma block_add_left (w : Wall ι) (t : R) :
    (F.add w t).block G = (F.block G).add (w.pad .inl) t := by
  simpa [block, QEmb.left, Wall.push_pad] using (QEmb.id _).joinFace_add_left F G w t

@[simp] lemma block_apply_right (w : Wall κ) :
    (F.block G).thick (w.pad .inr) = G.thick w := by
  simpa [block, QEmb.right, Wall.push_pad] using (QEmb.id _).joinFace_apply_right F G w

@[simp] lemma transverse_block_right (c : Col κ) :
    (F.block G).Transverse (c.pad .inr) ↔ G.Transverse c := by
  simpa [block, QEmb.right, Col.lift_pad] using (QEmb.id _).transverse_joinFace_right F G c

@[simp] lemma free_block_right (w : Wall κ) :
    (F.block G).Free (w.pad .inr) ↔ G.Free w := by
  simpa [block, QEmb.right, Wall.push_pad] using (QEmb.id _).free_joinFace_right F G w

lemma block_add_right (w : Wall κ) (t : R) :
    F.block (G.add w t) = (F.block G).add (w.pad .inr) t := by
  simpa [block, QEmb.right, Wall.push_pad] using (QEmb.id _).joinFace_add_right F G w t

end Face

end OAI.NumberTheory.BSD
