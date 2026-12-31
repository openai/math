module

public import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Shortcuts for subspaces on subsets -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

noncomputable section

variable {k : Type} [CommRing k] {X Y Z : Space k}

/-- The space on a subset. -/
abbrev Cut (U : Set X.Pt) : Space k := (X.onSet U).space

namespace Cut

/-- Inclusion. -/
abbrev ι (U : Set X.Pt) : Cut U ⟶ X := (X.onSet U).ι

lemma range_ι (U : Set X.Pt) : Set.range (ptMap (ι U)) = U := range_ptMap_onSet U

lemma mem (U : Set X.Pt) (p : (Cut U).Pt) : ptMap (ι U) p ∈ U := by
  exact (Set.ext_iff.mp (range_ι U) _).mp (Set.mem_range_self _)

lemma openImm_ι {U : Set X.Pt} (h : IsOpen U) : OpenImm (ι U) := openImm_onSet h

lemma compactSpace_iff {U : Set X.Pt} (h : IsOpen U) :
    CompactSpace (Cut U).Pt ↔ IsCompact U := by
  rw [← isCompact_univ_iff, (openImm_ι h).pt.isEmbedding.isCompact_iff,
    Set.image_univ, range_ι]

/-- Restricted map. -/
def map {U : Set X.Pt} {V : Set Y.Pt} (f : X ⟶ Y) (h : Set.MapsTo (ptMap f) U V) :
    Cut U ⟶ Cut V :=
  (X.onSet U).restrict _ f fun hx p => h (hx p)

lemma map_ι {U : Set X.Pt} {V : Set Y.Pt} (f : X ⟶ Y)
    (h : Set.MapsTo (ptMap f) U V) : map f h ≫ ι V = ι U ≫ f := rfl

/-- Inclusion between subsets. -/
def inc {U V : Set X.Pt} (h : U ⊆ V) : Cut U ⟶ Cut V :=
  map (𝟙 X) (fun _ hp => by rw [ptMap_id]; exact h hp)

lemma inc_ι {U V : Set X.Pt} (h : U ⊆ V) : inc h ≫ ι V = ι U := rfl

lemma openImm_inc {U V : Set X.Pt} (hU : IsOpen U) (h : U ⊆ V) :
    OpenImm (inc h) :=
  OpenImm.of_comp (g := ι V) (openImm_ι hU)

/-- Map from a preimage. -/
def pre (f : X ⟶ Y) (V : Set Y.Pt) :
    Cut (ptMap f ⁻¹' V) ⟶ Cut V :=
  map f (fun _ h => h)

lemma pre_ι (f : X ⟶ Y) (V : Set Y.Pt) :
    pre f V ≫ ι V = ι _ ≫ f := rfl

lemma pb_pre (f : X ⟶ Y) (V : Set Y.Pt) :
    IsPullback (ι _) (pre f V) f (ι V) :=
  (Y.onSet V).isPullback_preimage f

lemma pb_map {U : Set X.Pt} {V : Set Y.Pt} (f : X ⟶ Y)
    (h : Set.MapsTo (ptMap f) U V) (e : U = ptMap f ⁻¹' V) :
    IsPullback (ι U) (map f h) f (ι V) := by
  subst U
  exact pb_pre ..

lemma pb_inter (U V : Set X.Pt) :
    IsPullback (inc (Set.inter_subset_left (s := U) (t := V)))
      (inc Set.inter_subset_right) (ι U) (ι V) := by
  refine .mk' rfl ?_ ?_
  · intro Z f g h _
    exact (cancel_mono (ι (U ∩ V))).mp (congrArg (· ≫ ι U) h)
  · intro Z f g e
    have h : ∀ {A} (z : Z A), (X.onSet (U ∩ V)).mem ((f ≫ ι U).app z) := by
      intro A z p
      exact ⟨(f.app z).property p, by rw [e]; exact (g.app z).property p⟩
    exact ⟨(X.onSet (U ∩ V)).lift _ h, rfl, (cancel_mono (ι V)).mp e⟩

lemma range_inc {U V : Set X.Pt} (h : U ⊆ V) :
    Set.range (ptMap (inc h)) = ptMap (ι V) ⁻¹' U := by
  rw [← Set.preimage_image_eq (Set.range (ptMap (inc h))) (injective_ptMap (ι V)), ← Set.range_comp,
    ← ptMap_comp',
    inc_ι, range_ι]

/-- Unrestrict. -/
def ofUniv (X : Space k) : X ⟶ Cut (Set.univ : Set X.Pt) :=
  (X.onSet _).lift (𝟙 X) (fun _ _ => trivial)

lemma ofUniv_ι (X : Space k) : ofUniv X ≫ ι _ = 𝟙 X := rfl

lemma ι_ofUniv (X : Space k) : ι _ ≫ ofUniv X = 𝟙 _ := rfl

end Cut

end

end OAI.NumberTheory.Langlands.AG
