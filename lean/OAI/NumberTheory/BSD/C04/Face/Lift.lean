module

public import OAI.NumberTheory.BSD.C04.Face.Union
public import OAI.NumberTheory.BSD.C05.QEmb.Exp

/-!
# Transport faces along rational embeddings

The transport acts on normals just as on columns; on thicknesses we
include the usual ratio factor. In particular, padding preserves
thicknesses.

This is geometry, not a claim of equivariance under GL for tensor
wall systems.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD

open Matrix Submodule

variable {ι κ σ R : Type*}

section Span
variable [Fintype ι] [Finite κ]

lemma Col.lift_vec_mem (c : Col ι) (e : QEmb ι κ) (P : Submodule ℚ (κ → ℚ)) :
    (c.lift e).vec ℚ ∈ P ↔ e.mat.mulVecLin (c.vec ℚ) ∈ P := by
  change _ ↔ e.mat *ᵥ c.vec ℚ ∈ P
  rw [c.mat_mulVec_vec, P.smul_mem_iff (c.factor_pos e).ne']

lemma Wall.push_vec_mem (w : Wall ι) (e : QEmb ι κ) (P : Submodule ℚ (κ → ℚ)) :
    (w.push e).col.vec ℚ ∈ P ↔ e.mat.mulVecLin (w.col.vec ℚ) ∈ P := by
  rw [← Col.lift_vec_mem]
  rcases w.col_push_parallel e with h|h <;> rw [h]
  simp

omit [Finite κ] in
lemma QEmb.mulVec_mem_map (e : QEmb ι κ) (v : ι → ℚ) (P : Submodule ℚ (ι → ℚ)) :
    e.mat.mulVecLin v ∈ P.map e.mat.mulVecLin ↔ v ∈ P := by
  refine ⟨?_, fun hv => ⟨_, hv, rfl⟩⟩
  rintro ⟨u, hu, he⟩
  rwa [← e.mat_injective he]

lemma Wall.span_push (e : QEmb ι κ) (s : Set (Wall ι)) :
    span ℚ ((fun w => w.col.vec ℚ) '' (Wall.pushEmb e '' s)) =
      (span ℚ ((fun w => w.col.vec ℚ) '' s)).map e.mat.mulVecLin := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact (w.push_vec_mem ..).mpr ⟨_, subset_span ⟨w, hw, rfl⟩, rfl⟩
  · rw [map_le_iff_le_comap, span_le]
    rintro _ ⟨w, hw, rfl⟩
    change e.mat.mulVecLin _ ∈ span _ _
    apply (w.push_vec_mem ..).mp
    exact subset_span ⟨_, ⟨w, hw, rfl⟩, rfl⟩

end Span

lemma Wall.indep_push [Finite ι] [Finite κ] (e : QEmb ι κ) (s : Set (Wall ι)) :
    LinearIndepOn ℚ (fun w => w.col.vec ℚ) (Wall.pushEmb e '' s) ↔
      LinearIndepOn ℚ (fun w => w.col.vec ℚ) s := by
  let := Fintype.ofFinite ι
  rw [linearIndepOn_iff_notMem_span, Set.forall_mem_image,
      linearIndepOn_iff_notMem_span]
  refine forall_congr' fun w => imp_congr_right fun _ => not_congr ?_
  have he := Set.image_sdiff (Wall.pushEmb e).injective s {w}
  rw [Set.image_singleton] at he
  rw [← he, Wall.span_push, Wall.pushEmb_apply, Wall.push_vec_mem, e.mulVec_mem_map]

namespace Face

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

section
variable [Finite ι] [Finite κ] [Finite σ]

/-- Lift along a rational embedding. -/
def lift (F : Face ι R) (e : QEmb ι κ) : Face κ R where
  thick := WallExp.lift e F.thick
  nonneg := (WallExp.lift_nonneg ..).mpr F.nonneg
  indep := by
    rw [WallExp.support_lift, Finset.coe_map, Wall.indep_push]
    exact F.indep

lemma thick_lift (F : Face ι R) (e : QEmb ι κ) :
    (F.lift e).thick = WallExp.lift e F.thick := rfl

@[simp] lemma lift_apply (F : Face ι R) (e : QEmb ι κ) (w : Wall ι) :
    (F.lift e).thick (w.push e) = F.thick w * w.ratio e :=
  WallExp.lift_apply ..

lemma support_lift (F : Face ι R) (e : QEmb ι κ) :
    (F.lift e).support = F.support.map (Wall.pushEmb e) :=
  WallExp.support_lift ..

lemma mem_support_lift {F : Face ι R} {e : QEmb ι κ} {v} :
    v ∈ (F.lift e).support ↔ ∃ w ∈ F.support, w.push e = v := by
  rw [support_lift, Finset.mem_map]; rfl

@[simp] lemma push_mem_support_lift {F : Face ι R} (e : QEmb ι κ) (w : Wall ι) :
    w.push e ∈ (F.lift e).support ↔ w ∈ F.support := by simp [mem_support_lift]

lemma card_lift (F : Face ι R) (e : QEmb ι κ) :
    (F.lift e).support.card = F.support.card := by rw [support_lift, Finset.card_map]


@[simp] lemma dim_lift_iso (F : Face ι R) (e : QIso ι κ) :
    (F.lift e.toQEmb).dim = F.dim := by
  rw [dim, card_lift, dim, Nat.card_congr e.card.some.symm]

@[simp] lemma lift_bot (e : QEmb ι κ) :
    (⊥ : Face ι R).lift e = ⊥ :=
  thick_injective (map_zero (WallExp.lift e))

@[simp] lemma lift_id (F : Face ι R) : F.lift (.id _) = F :=
  thick_injective (WallExp.lift_id _)

lemma lift_lift (F : Face ι R) (e : QEmb ι κ) (d : QEmb κ σ) :
    (F.lift e).lift d = F.lift (d.comp e) :=
  thick_injective (WallExp.lift_lift ..)

lemma lift_injective (e : QEmb ι κ) :
    Function.Injective (fun F : Face ι R => F.lift e) :=
  fun _ _ h => thick_injective (WallExp.lift_injective e (congrArg thick h))

lemma Subset.lift {F G : Face ι R} (h : F.Subset G) (e : QEmb ι κ) :
    (F.lift e).Subset (G.lift e) := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := mem_support_lift.mp hv
  rw [lift_apply, lift_apply, h w hw]

lemma lift_mono (e : QEmb ι κ) {F G : Face ι R} (h : F ≤ G) :
    F.lift e ≤ G.lift e := by
  constructor
  · rw [support_lift, support_lift]
    exact Finset.map_subset_map.mpr h.1
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_support_lift.mp hv
    rw [lift_apply, lift_apply, mul_le_mul_iff_left₀ (w.ratio_cast_pos e)]
    exact h.2 w hw

end

lemma span_lift [Fintype ι] [Finite κ] (F : Face ι R) (e : QEmb ι κ) :
    (F.lift e).span = F.span.map e.mat.mulVecLin := by
  rw [span, span, support_lift, Finset.coe_map, Wall.span_push]

variable [Finite ι] [Finite κ] [Finite σ]

@[simp] lemma transverse_lift (F : Face ι R) (e : QEmb ι κ) (c : Col ι) :
    (F.lift e).Transverse (c.lift e) ↔ F.Transverse c := by
  let := Fintype.ofFinite ι
  rw [Transverse, Transverse, span_lift, Col.lift_vec_mem, QEmb.mulVec_mem_map]

@[simp] lemma free_lift (F : Face ι R) (e : QEmb ι κ) (w : Wall ι) :
    (F.lift e).Free (w.push e) ↔ F.Free w := by
  rw [Free, Free, transverse_of_parallel (w.col_push_parallel e), transverse_lift]


lemma lift_of_notMem (F : Face ι R) {e : QEmb ι κ} {v}
    (h : v ∉ Set.range (Wall.pushEmb e)) : (F.lift e).thick v = 0 :=
  WallExp.lift_of_notMem _ h

lemma lift_add (F : Face ι R) (w : Wall ι) (s : R) (e : QEmb ι κ) :
    (F.add w s).lift e = (F.lift e).add (w.push e) (s * w.ratio e) := by
  by_cases hw : F.Free w
  · rcases le_total 0 s with hs | hs
    · apply thick_injective
      rw [((free_lift ..).mpr hw).thick_add (mul_nonneg hs (w.ratio_cast_pos e).le),
          thick_lift, hw.thick_add hs, map_add, WallExp.lift_single, thick_lift]
    · rw [add_of_nonpos _ _ hs,
        add_of_nonpos _ _ (mul_nonpos_of_nonpos_of_nonneg hs (w.ratio_cast_pos e).le)]
  · rw [add_of_not_free hw, add_of_not_free ((free_lift ..).not.mpr hw)]

lemma lift_erase (F : Face ι R) (w : Wall ι) (e : QEmb ι κ) :
    (F.erase w).lift e = (F.lift e).erase (w.push e) := by
  ext v
  by_cases hvw : v = w.push e
  · rw [hvw, erase_self, lift_apply, erase_self, zero_mul]
  rw [erase_of_ne _ hvw]
  by_cases hv : v ∈ Set.range (Wall.pushEmb e)
  · obtain ⟨v,rfl⟩ := hv
    rw [Wall.pushEmb_apply, lift_apply, lift_apply,
        erase_of_ne _ (show v ≠ w from by rintro rfl; exact hvw rfl)]
  · rw [lift_of_notMem _ hv, lift_of_notMem _ hv]

lemma lift_disjoint {F G : Face ι R} (h : Disjoint F.span G.span) (e : QEmb ι κ) :
    Disjoint (F.lift e).span (G.lift e).span := by
  let := Fintype.ofFinite ι
  rw [span_lift, span_lift]
  exact Submodule.disjoint_map e.mat_injective h

lemma lift_union {F G : Face ι R} (h : Disjoint F.span G.span) (e : QEmb ι κ) :
    (F.union G h).lift e = (F.lift e).union (G.lift e) (lift_disjoint h e) :=
  thick_injective (map_add (WallExp.lift e) F.thick G.thick)

lemma mem_range_lift (e : QEmb ι κ) (G : Face κ R) :
    (∃ F, lift F e = G) ↔ ∀ v ∈ G.support, v ∈ Set.range (Wall.pushEmb e) := by
  constructor
  · rintro ⟨F,rfl⟩ v hv
    obtain ⟨w,_,rfl⟩ := mem_support_lift.mp hv
    exact ⟨w,rfl⟩
  induction G using Face.induction with
  | empty => exact fun _ => ⟨⊥,lift_bot e⟩
  | append G v s ih hv hs =>
    intro h
    obtain ⟨F,rfl⟩ := ih fun w hw => h w ((hv.mem_support_add hs).mpr (.inr hw))
    obtain ⟨w,rfl⟩ := h v ((hv.mem_support_add hs).mpr (.inl rfl))
    refine ⟨F.add w (s / w.ratio e), ?_⟩
    rw [lift_add, div_mul_cancel₀ _ (w.ratio_cast_pos e).ne']
    rfl

/-- Padding. -/
def pad (F : Face ι R) (i : ι ↪ κ) : Face κ R := F.lift (.pad i)

lemma lift_pad (F : Face ι R) (i : ι ↪ κ) : F.lift (.pad i) = F.pad i := rfl

lemma thick_pad (F : Face ι R) (i : ι ↪ κ) :
    (F.pad i).thick = WallExp.pad i F.thick := WallExp.lift_pad ..

@[simp] lemma pad_apply (F : Face ι R) (i : ι ↪ κ) (w : Wall ι) :
    (F.pad i).thick (w.pad i) = F.thick w := by rw [thick_pad, WallExp.pad_apply]

lemma support_pad (F : Face ι R) (i : ι ↪ κ) :
    (F.pad i).support = F.support.map (Wall.padEmb i) := by
  have he : Wall.pushEmb (.pad i) = Wall.padEmb i :=
    Function.Embedding.ext fun w => w.push_pad i
  rw [pad, support_lift, he]

lemma mem_support_pad {F : Face ι R} {i : ι ↪ κ} {v} :
    v ∈ (F.pad i).support ↔ ∃ w ∈ F.support, w.pad i = v := by
  rw [support_pad, Finset.mem_map]; rfl

@[simp] lemma pad_mem_support_pad (F : Face ι R) (i : ι ↪ κ) (w : Wall ι) :
    w.pad i ∈ (F.pad i).support ↔ w ∈ F.support := by
  rw [mem_support, pad_apply, mem_support]

lemma card_pad (F : Face ι R) (i : ι ↪ κ) :
    (F.pad i).support.card = F.support.card := card_lift ..

@[simp] lemma pad_bot (i : ι ↪ κ) : (⊥ : Face ι R).pad i = ⊥ := lift_bot _

@[simp] lemma pad_refl (F : Face ι R) : F.pad (.refl _) = F := lift_id _

lemma pad_pad (F : Face ι R) (i : ι ↪ κ) (j : κ ↪ σ) :
    (F.pad i).pad j = F.pad (i.trans j) := by simp [pad, lift_lift, QEmb.pad_trans]

lemma pad_injective (i : ι ↪ κ) :
    Function.Injective (fun F : Face ι R => F.pad i) := lift_injective _

lemma Subset.pad {F G : Face ι R} (h : F.Subset G) (i : ι ↪ κ) :
    (F.pad i).Subset (G.pad i) := h.lift _

lemma pad_mono (i : ι ↪ κ) {F G : Face ι R} (h : F ≤ G) :
    F.pad i ≤ G.pad i := lift_mono _ h

@[simp] lemma transverse_pad (F : Face ι R) (i : ι ↪ κ) (c : Col ι) :
    (F.pad i).Transverse (c.pad i) ↔ F.Transverse c := by
  rw [pad, ← c.lift_pad, transverse_lift]

@[simp] lemma free_pad (F : Face ι R) (i : ι ↪ κ) (w : Wall ι) :
    (F.pad i).Free (w.pad i) ↔ F.Free w := by rw [pad, ← w.push_pad, free_lift]

lemma pad_of_notMem (F : Face ι R) {i : ι ↪ κ} {v}
    (h : v ∉ Set.range (Wall.padEmb i)) : (F.pad i).thick v = 0 := by
  rw [thick_pad]; exact WallExp.pad_of_notMem _ h

lemma pad_add (F : Face ι R) (w : Wall ι) (s : R) (i : ι ↪ κ) :
    (F.add w s).pad i = (F.pad i).add (w.pad i) s := by
  simp [pad, lift_add, Wall.push_pad]

lemma pad_erase (F : Face ι R) (w : Wall ι) (i : ι ↪ κ) :
    (F.erase w).pad i = (F.pad i).erase (w.pad i) := by
  simp [pad, lift_erase, Wall.push_pad]

lemma pad_disjoint {F G : Face ι R} (h : Disjoint F.span G.span) (i : ι ↪ κ) :
    Disjoint (F.pad i).span (G.pad i).span := lift_disjoint h _

lemma pad_union {F G : Face ι R} (h : Disjoint F.span G.span) (i : ι ↪ κ) :
    (F.union G h).pad i = (F.pad i).union (G.pad i) (pad_disjoint h i) :=
  lift_union h _

lemma mem_range_pad (i : ι ↪ κ) (G : Face κ R) :
    (∃ F, pad F i = G) ↔ ∀ v ∈ G.support, v ∈ Set.range (Wall.padEmb i) := by
  rw [← Function.Embedding.ext (show ∀ w, Wall.pushEmb (.pad i) w = Wall.padEmb i w from
    fun w => w.push_pad i)]
  exact mem_range_lift _ _

end Face
end OAI.NumberTheory.BSD
