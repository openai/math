module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Span
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rename

/-!
# Reduction to single-leaf shrinks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat

omit [Group G] in
section

/-- A single shrink at a leaf, with all other data unchanged. -/
structure Single (A B : Aster ι G) (i : ι) : Prop where
  leaf : A.Leaf i
  le : B.wind ≤ A.wind
  eq : A.setWind i (B.wind i) = B

namespace Single

variable {A B : Aster ι G} {i : ι}

lemma setWind (hi : A.Leaf i) {u} (k : u ≤ A.wind i) :
    Single A (A.setWind i u) i where
  leaf := hi
  eq := by rw [A.setWind_wind_self]
  le j := by
    obtain rfl | n := eq_or_ne j i
    · simpa
    · rw [A.setWind_wind_of_ne n]

lemma face (h : Single A B i) : A.face = B.face :=
  by simpa using congrArg Aster.face h.eq

lemma root (h : Single A B i) : A.root = B.root :=
  by simpa using congrArg Aster.root h.eq

lemma shrink_eq (h : Single A B i) : A.shrink B.wind {i} = B := by
  classical
  refine Eq.trans ?_ h.eq
  refine Aster.ext rfl rfl ?_
  funext j
  rw [A.shrink_wind]
  obtain rfl | n := eq_or_ne j i
  · simp
  · rw [A.setWind_wind_of_ne n, _root_.ite_eq_right (by simpa)]

def cube (h : Single A B i) (ha : p A) (hb : p B) : Shrinking p {i} where
  base := A
  w := B.wind
  leaf j hj := by rw [Finset.mem_singleton.mp hj]; exact h.leaf
  le := h.le
  good s hs := by
    rcases Finset.subset_singleton_iff.mp hs with rfl | rfl
    · simpa
    · rw [h.shrink_eq]; exact hb

lemma restrict [Group G] (h : Single A B i) : A ≤ B :=
  Aster.le_root h.face.le h.root (fun j _ => h.le j)

end Single

lemma Aster.setWind_setWind (A : Aster ι G) (i u v) :
    (A.setWind i u).setWind i v = A.setWind i v := by
  classical
  simp [setWind]

namespace BinaryCut
variable (c : BinaryCut ι G)

lemma single_toLeft : Single c.parent c.left c.i := .setWind c.leaf c.u_le

lemma single_toRight : Single c.parent c.right c.i := .setWind c.leaf c.v_le

lemma single_leftMeet : Single c.left c.meet c.i := by
  unfold meet
  rw [← c.parent.setWind_setWind c.i c.u]
  refine .setWind (by exact c.leaf) ?_
  simpa [left] using c.both_u

lemma single_rightMeet : Single c.right c.meet c.i := by
  unfold meet
  rw [← c.parent.setWind_setWind c.i c.v]
  refine .setWind (by exact c.leaf) ?_
  simpa [right] using c.both_v

end BinaryCut

end

/-- Reduce one-step shrink conclusions to the arrow of a singleton cube. -/
lemma Single.by_cube {A B : Subtype p} {i} (h : Single A.val B.val i)
    (P : ∀ ⦃A B : Subtype p⦄, (A ⟶ B) → Prop)
    (k : ∀ (e : Shrinking p {i}),
      P (e.stars.map (homOfLE (show
          (⟨∅, Finset.empty_subset _⟩ : Subsets {i}) ≤ ⟨{i},le_rfl⟩
          from Finset.empty_subset _)))) (f : A ⟶ B) :
    P f := by
  have aux : ∀ {A' B' : Subtype p} {g : A' ⟶ B'}, P g → A' = A → B' = B → P f := by
    rintro _ _ g m rfl rfl
    rwa [Subsingleton.elim f g]
  exact aux (k (h.cube A.property B.property)) (Subtype.ext (A.val.shrink_empty _))
    (Subtype.ext h.shrink_eq)

lemma Habitat.by_single (hp : Habitat b p)
    (P : ∀ ⦃A B : Subtype p⦄, (A ⟶ B) → Prop)
    (comp : ∀ ⦃A B C⦄ (f : A ⟶ B) (g : B ⟶ C), P f → P g → P (f ≫ g))
    (empty : ∀ ⦃A B⦄ (f : A ⟶ B), B.val.mask = ∅ → P f)
    (iso : ∀ ⦃A B⦄ (f : A ⟶ B), B ≤ A → P f)
    (single : ∀ ⦃A B⦄ (f : A ⟶ B) (i), Single A.val B.val i → P f) :
    ∀ ⦃A B⦄ (f : A ⟶ B), A.val.face = B.val.face → A.val.root = B.val.root → P f := by
  classical
  intro A B f a r
  rcases Set.eq_empty_or_nonempty B.val.mask with z | n
  · exact empty f z
  let leaves := B.val.face.erase B.val.root
  suffices ∀ s : Finset ι, s ⊆ leaves →
      ∀ ⦃A⦄ (f : A ⟶ B), A.val.face = B.val.face → A.val.root = B.val.root →
      (∀ i ∈ leaves, i ∉ s → A.val.wind i = B.val.wind i) → P f from
    this leaves le_rfl f a r (fun i hi k => (k hi).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ A f a r e
    exact iso f (Aster.le_root a.ge r.symm (fun i h =>
      (e i (Finset.mem_erase.mpr ⟨h.2,h.1⟩) (by simp)).le))
  | @insert i s hi ih =>
    intro hs A f a r e
    have leaf : A.val.Leaf i := by
      obtain ⟨u,v⟩ := Finset.mem_erase.mp (hs (Finset.mem_insert_self i _))
      exact ⟨a.symm ▸ v,r.symm ▸ u⟩
    have w {j} := Aster.wind_le_of_le (leOfHom f) r n (i:=j)
    let M : Subtype p :=
      ⟨_, hp.down A.property leaf ((hp.valid _ B.property).2 i) (w leaf)⟩
    have h : Single A.val M.val i := .setWind leaf (w leaf)
    have g : M ≤ B := Aster.le_root (show M.val.face = _ from a).le r (by
      intro j hj
      change _ ≤ (A.val.setWind _ _).wind _
      obtain rfl | ne := eq_or_ne j i
      · simp
      · rw [A.val.setWind_wind_of_ne ne]
        exact w hj)
    rw [Subsingleton.elim f ((homOfLE h.restrict : A ⟶ M) ≫ homOfLE g)]
    refine comp _ _ (single _ i h)
      (ih ((Finset.subset_insert ..).trans hs) _ a r ?_)
    intro j hj nj
    change (A.val.setWind _ _).wind _ = _
    obtain rfl | ne := eq_or_ne j i
    · simp
    · rw [A.val.setWind_wind_of_ne ne]
      exact e j hj (by simp [ne,nj])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
