module

public import OAI.NumberTheory.Langlands.AG.CarrierAPI
public import OAI.NumberTheory.Langlands.AG.EulerOn
public import OAI.NumberTheory.Langlands.AG.Op.RightFactor

public import OAI.NumberTheory.Langlands.AG.ZerosTensor
public import OAI.NumberTheory.Langlands.AG.BundTensor

/-!
# Euler classes landing on chosen carriers

Independent of a closed subset parameter: specify just the section and
the morphism modelling a valid support.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space locus

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [CycleAPI k]
    {X Y Z T : Space k} {f : Y ⟶ X} {S U : Set X.Pt}

namespace Carries

omit [CycleAPI k] in
lemma tighten (h : Carries f S) (hU : IsClosed U)
    (hu : U ⊆ S) (m : ∀ y, ptMap f y ∈ U) : Carries f U := by
  have sq : IsPullback (𝟙 Y) (locus.lift f m) h.map (sub hu) := by
    refine IsPullback.mk' ((Category.id_comp _).trans rfl) ?_ ?_
    · intro _ a b e _
      exact (cancel_mono (𝟙 Y)).mp e
    · intro _ a b e
      exact ⟨a,Category.comp_id _,(cancel_mono (incl U)).mp
        (by exact ((Category.assoc ..).trans <|
          show a ≫ h.map ≫ incl S = b ≫ sub hu ≫ incl S by
            rw [← Category.assoc,e,Category.assoc]))⟩
  exact ⟨hU,m,h.bequiv.base sq⟩

lemma post_injective (h : Carries f S) :
    Function.Injective (fun α : Op f => α.post h.map h.map_incl) :=
  (Op.post_bijective (locus.proper h.closed).rep h.bequiv h.map_incl).1

omit [CycleAPI k] in
lemma map_pb (h : Carries f S)
    {g : Z ⟶ X} {i : T ⟶ Y} {j : T ⟶ Z} (p : IsPullback i j f g) :
    IsPullback i (h.base p).map h.map (preMap g S) :=
  .of_bot p ((cancel_mono (incl S)).mp
    ((Category.assoc ..).trans (p.w.trans (by
      rw [Category.assoc,(locus.pb g S).w.symm, ← Category.assoc,(h.base p).map_incl]))))
    (locus.pb g S).flip

end Carries

variable [Orientation k] {E F : QC X} {r : ℕ}

/-- Euler class landing on a carrier. This is specified whenever there
is a closed subset containing the zeros, carried by the map `f`. -/
def eulerAt (s : E.Sec) (f : Y ⟶ X) : Op f :=
  Classical.epsilon fun α => ∃ S, s.zeroSet ⊆ S ∧ ∃ h : Carries f S,
    α.post h.map h.map_incl = eulerOn s S

variable [FlatAPI k]

section
variable [TotalChowAPI k]

private lemma equal_on_subset (he : E.HasRank r) (s : E.Sec)
    (hs : Carries f S) (hu : Carries f U) (hz : s.zeroSet ⊆ S)
    (h : S ⊆ U) (α : Op f) :
    α.post hs.map hs.map_incl = eulerOn s S ↔ α.post hu.map hu.map_incl = eulerOn s U := by
  have push (β : Op f) (hβ : β.post hs.map hs.map_incl = eulerOn s S) :
      β.post hu.map hu.map_incl = eulerOn s U := by
    rw [← eulerOn_sub he s hs.closed hu.closed hz h, ← hβ]
    exact (Op.post_post _ hs.bequiv.proper (proper_sub hs.closed h) (proper hu.closed).rep
      hs.map_incl (sub_incl h) rfl).symm
  refine ⟨push α, fun ha => ?_⟩
  obtain ⟨β,hβ⟩ := (Op.post_bijective (proper hs.closed).rep hs.bequiv hs.map_incl).2 (eulerOn s S)
  exact (hu.post_injective ((push β hβ).trans ha.symm)) ▸ hβ

lemma eulerAt_map (he : E.HasRank r) (s : E.Sec)
    (hs : Carries f S) (hz : s.zeroSet ⊆ S) :
    (eulerAt s f).post hs.map hs.map_incl = eulerOn s S := by
  have : ∃ U, s.zeroSet ⊆ U ∧ ∃ h : Carries f U,
      (eulerAt s f).post h.map h.map_incl = eulerOn s U := by
    unfold eulerAt
    obtain ⟨β,hβ⟩ := (Op.post_bijective (proper hs.closed).rep hs.bequiv hs.map_incl).2 (eulerOn s S)
    exact Classical.epsilon_spec (p := fun α => ∃ U, s.zeroSet ⊆ U ∧ ∃ h : Carries f U,
      α.post h.map h.map_incl = eulerOn s U) ⟨β,S,hz,hs,hβ⟩
  obtain ⟨U,hz',hu,heq⟩ := this
  have hb := hs.tighten (hs.closed.inter hu.closed) Set.inter_subset_left
    (fun y => ⟨hs.mem y,hu.mem y⟩)
  rw [← equal_on_subset he s hb hs (Set.subset_inter hz hz') Set.inter_subset_left,
    equal_on_subset he s hb hu (Set.subset_inter hz hz') Set.inter_subset_right]
  exact heq

lemma eulerAt_eq (he : E.HasRank r) (s : E.Sec)
    (hs : Carries f S) (hz : s.zeroSet ⊆ S) :
    eulerAt s f = (eulerOn s S).thenAs hs.bequiv.op hs.map_incl := by
  rw [← eulerAt_map he s hs hz, Op.post_thenEquiv (proper hs.closed).rep]

lemma eulerAt_degree (he : E.HasRank r) (s : E.Sec)
    (hs : Carries f S) (hz : s.zeroSet ⊆ S) : (eulerAt s f).HasDegree r := by
  rw [eulerAt_eq he s hs hz]
  simpa only [add_zero] using (eulerOn_degree he s S).thenAs hs.bequiv.op_degree hs.map_incl

lemma eulerAt_base (he : E.HasRank r) (s : E.Sec)
    (hs : Carries f S) (hz : s.zeroSet ⊆ S)
    {g : Z ⟶ X} {i : T ⟶ Y} {j : T ⟶ Z} (p : IsPullback i j f g) :
    (eulerAt s f).base p = eulerAt (s.pull g) j := by
  have hz' : (s.pull g).zeroSet ⊆ ptMap g ⁻¹' S := by
    rw [s.zeroSet_pull]
    exact Set.preimage_mono hz
  apply (hs.base p).post_injective
  dsimp only
  rw [eulerAt_map (he.pull g) _ _ hz',
    ← Op.post_base _ (e := hs.map_incl) hs.bequiv.proper (proper hs.closed).rep
      (locus.pb g S).flip (hs.map_pb p),
    eulerAt_map he s hs hz,eulerOn_base he s g hs.closed hz]

lemma eulerAt_post (he : E.HasRank r) (s : E.Sec)
    (hs : Carries f S) (hz : s.zeroSet ⊆ S)
    {g : Z ⟶ X} (hu : Carries g U) (hz' : s.zeroSet ⊆ U)
    (i : Y ⟶ Z) (e : i ≫ g = f) :
    (eulerAt s f).post i e = eulerAt s g := by
  subst f
  have hb := hs.tighten (hs.closed.inter hu.closed) Set.inter_subset_left
    (fun y => ⟨hs.mem y,by rw [ptMap_comp]; exact hu.mem _⟩)
  apply hu.post_injective
  dsimp only
  rw [eulerAt_map he s hu hz',
    ← eulerOn_sub he s hb.closed hu.closed (Set.subset_inter hz hz') Set.inter_subset_right,
    ← eulerAt_map he s hb (Set.subset_inter hz hz')]
  exact (Op.post_post _ (.of_comp hs.proper hu.rep) hu.bequiv.proper (proper hu.closed).rep
    rfl hu.map_incl rfl).trans
    (Op.post_post _ hb.bequiv.proper (proper_sub hb.closed Set.inter_subset_right)
      (proper hu.closed).rep hb.map_incl (sub_incl _) rfl).symm

lemma eulerAt_incl (he : E.HasRank r) (s : E.Sec)
    (hs : IsClosed S) (hz : s.zeroSet ⊆ S) :
    eulerAt s (incl S) = eulerOn s S :=
  (Op.post_id _ (proper hs).rep).symm.trans (eulerAt_map he s (.of_closed hs) hz)

variable [EulerOnAPI k]

lemma eulerAt_iso (he : E.HasRank r) (hf : F.HasRank r) (s : E.Sec)
    (hs : Carries f S) (hz : s.zeroSet ⊆ S) (e : E ≅ F) :
    eulerAt (s.map e.hom) f = eulerAt s f := by
  rw [eulerAt_eq he s hs hz, eulerAt_eq hf _ hs (by rw [s.zeroSet_iso]; exact hz),
    eulerOn_iso _ he s hs.closed]

lemma eulerAt_tensor (he : E.HasRank 1) (hf : F.HasRank 1) (s : E.Sec) (t : F.Sec)
    (hs : Carries f S) (hz : s.zeroSet ⊆ S) (ht : t.zeroSet ⊆ S) :
    eulerAt (s.tensor t) f = eulerAt s f + eulerAt t f := by
  have : (s.tensor t).zeroSet ⊆ S := by
    rw [s.zeroSet_tensor]
    exact Set.union_subset hz ht
  apply hs.post_injective
  dsimp only
  rw [eulerAt_map (he.tensor hf) _ hs this, eulerOn_tensor he hf s t hs.closed hz ht,
    ← eulerAt_map he s hs hz, ← eulerAt_map hf t hs ht]
  exact (map_add (Op.postₗ _ _) _ _).symm

end

lemma eulerAt_top [EulerAPI k] (he : E.HasRank r) (s : E.Sec)
    (hs : Carries f S) (hz : s.zeroSet ⊆ S) :
    (eulerAt s f).post f (Category.comp_id _) = chern E r := by
  rw [← eulerOn_top he s hs.closed hz, ← eulerAt_map he s hs hz]
  exact (Op.post_post _ hs.bequiv.proper (proper hs.closed) (.id _) hs.map_incl
    (Category.comp_id _) rfl).symm

end OAI.NumberTheory.Langlands.AG
