module

public import OAI.NumberTheory.BSD.C04.Face.Basic

/-!
# Union of faces on disjoint linear spans

If two faces have disjoint normal spans, we can put together their
collections of walls.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.Face

variable {ι R : Type*}

lemma support_disjoint [Zero R] [LE R] {F G : Face ι R}
    (h : Disjoint F.span G.span) :
    Disjoint F.support G.support :=
  Finset.disjoint_left.mpr fun w hw hw' => w.col.vec_ne_zero ℚ
    (Submodule.disjoint_def.mp h _ (col_mem_span hw) (col_mem_span hw'))

variable [AddCommMonoid R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- The union of faces with disjoint normal spans. -/
def union (F G : Face ι R) (h : Disjoint F.span G.span) : Face ι R where
  thick := F.thick + G.thick
  nonneg w := add_nonneg (F.nonneg w) (G.nonneg w)
  indep := by
    classical
    rw [Finsupp.support_add_eq (support_disjoint h), Finset.coe_union]
    exact F.indep.union G.indep h

lemma thick_union (F G : Face ι R) (h : Disjoint F.span G.span) :
    (F.union G h).thick = F.thick + G.thick := rfl

lemma union_apply (F G : Face ι R) (h : Disjoint F.span G.span) (w) :
    (F.union G h).thick w = F.thick w + G.thick w := rfl

variable {F G : Face ι R} (h : Disjoint F.span G.span)

lemma support_union [DecidableEq (Wall ι)] :
    (F.union G h).support = F.support ∪ G.support :=
  Finsupp.support_add_eq (support_disjoint h)

lemma mem_support_union {w} :
    w ∈ (F.union G h).support ↔ w ∈ F.support ∨ w ∈ G.support := by
  classical
  rw [support_union, Finset.mem_union]

lemma card_union :
    (F.union G h).support.card = F.support.card + G.support.card := by
  classical
  rw [support_union, Finset.card_union_of_disjoint (support_disjoint h)]

lemma dim_union [Finite ι] :
    (F.union G h).dim + G.support.card = F.dim := by
  have := (F.union G h).dim_add_card
  have := F.dim_add_card
  have := card_union h
  omega

lemma span_union :
    (F.union G h).span = F.span ⊔ G.span := by
  classical
  rw [span, support_union, Finset.coe_union, Set.image_union, Submodule.span_union]; rfl

lemma union_comm : F.union G h = G.union F h.symm :=
  thick_injective (add_comm ..)

@[simp] lemma union_bot (F : Face ι R) :
    F.union ⊥ (by simp) = F := thick_injective (_root_.add_zero ..)

@[simp] lemma bot_union (G : Face ι R) :
    (⊥ : Face ι R).union G (by simp) = G := thick_injective (zero_add ..)

lemma subset_union_left : F.Subset (F.union G h) := by
  intro w hw
  have hn : w ∉ G.support := Finset.disjoint_left.mp (support_disjoint h) hw
  rw [union_apply, thick_zero hn, _root_.add_zero]

lemma subset_union_right : G.Subset (F.union G h) := by
  rw [union_comm]; exact subset_union_left _

lemma union_subset {E : Face ι R} (f : F.Subset E) (g : G.Subset E) :
    (F.union G h).Subset E := by
  intro w hw
  rcases (mem_support_union h).mp hw with hw | hw
  · rw [subset_union_left h w hw, f w hw]
  · rw [subset_union_right h w hw, g w hw]

lemma le_union_left : F ≤ F.union G h := (subset_union_left h).le
lemma le_union_right : G ≤ F.union G h := (subset_union_right h).le

lemma union_le {E : Face ι R} (f : F ≤ E) (g : G ≤ E) :
    F.union G h ≤ E := by
  constructor
  · intro w hw
    rcases (mem_support_union h).mp hw with hw | hw
    · exact f.1 hw
    · exact g.1 hw
  · intro w hw
    rcases (mem_support_union h).mp hw with hw | hw
    · rw [subset_union_left h w hw]; exact f.2 w hw
    · rw [subset_union_right h w hw]; exact g.2 w hw

lemma union_mono {F' G' : Face ι R} (h' : Disjoint F'.span G'.span)
    (f : F ≤ F') (g : G ≤ G') :
    F.union G h ≤ F'.union G' h' :=
  union_le h (f.trans (le_union_left h')) (g.trans (le_union_right h'))

lemma transverse_union_left {P : Submodule ℚ (ι → ℚ)} (hf : F.span ≤ P)
    (hg : Disjoint P G.span) {c : Col ι} (hc : c.vec ℚ ∈ P) :
    (F.union G h).Transverse c ↔ F.Transverse c := by
  refine ⟨transverse_mono (subset_union_left h).support, fun ht hn => ht ?_⟩
  rw [span_union] at hn
  obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hn
  have hP : z ∈ P := by
    rw [← add_sub_cancel_left y z, he]
    exact P.sub_mem hc (hf hy)
  rw [← he, Submodule.disjoint_def.mp hg _ hP hz, _root_.add_zero]
  exact hy

lemma erase_union_left {w} (hw : w ∉ G.support) :
    (F.union G h).erase w =
      (F.erase w).union G (h.mono_left (span_mono (erase_subset F w).support)) := by
  ext v
  by_cases hv : v = w
  · rw [hv, erase_self, union_apply, erase_self, thick_zero hw, zero_add]
  · rw [erase_of_ne _ hv, union_apply, union_apply, erase_of_ne _ hv]

omit [IsOrderedAddMonoid R] in
lemma Free.thick_add {F : Face ι R} {w} (hw : F.Free w) {s} (hs : 0 ≤ s) :
    (F.add w s).thick = F.thick + Finsupp.single w s := by
  classical
  ext v
  rw [Finsupp.add_apply, hw.add_apply hs, Finsupp.single_apply]
  by_cases hv : v = w
  · subst v; simp [hw.thick_zero]
  · simp [hv, Ne.symm hv]

lemma add_union_left {w} (hw : (F.union G h).Free w) (s : R)
    (h' : Disjoint (F.add w s).span G.span) :
    (F.union G h).add w s = (F.add w s).union G h' := by
  apply thick_injective
  rw [thick_union]
  rcases le_total 0 s with hs | hs
  · rw [hw.thick_add hs, thick_union,
      (free_mono (subset_union_left h).support hw).thick_add hs, add_right_comm]
  · rw [add_of_nonpos _ _ hs, add_of_nonpos _ _ hs, thick_union]

end OAI.NumberTheory.BSD.Face
