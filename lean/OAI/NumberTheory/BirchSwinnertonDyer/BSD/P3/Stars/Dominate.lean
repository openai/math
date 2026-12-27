module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Stencil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Splitting

/-!
# Common refinements and cofinality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open Filter

variable {J K : Finset ι}

namespace Mesh

def Bounded (M : Mesh J G) (R H : ℝ) : Prop :=
  ∀ s, (M.star s).Bounded R H

lemma eventually_bounded {M : Mesh J G} (hm : M.Within b.Valid) :
    ∀ᶠ R in atTop, M.Bounded R R :=
  eventually_all.mpr (fun s => (hm s).eventually_bounded)

/-- Covers all bounded tests on the mesh's faces. -/
def Dominant (M : Mesh J G) (R H : ℝ) : Prop :=
  ∀ s : FaceIx J, ∀ A : Aster ι G, s.val ⊆ A.face →
    A.Bounded R H → M.star s ≤ A

lemma Dominant.le {M N : Mesh J G} {R H} (h : M.Dominant R H) (k : N.Bounded R H) :
    M ≤ N :=
  fun s => h s _ (N.face s).ge (k s)

lemma Dominant.arrow {R H} {A B : Sample p}
    (h : A.test.val.Dominant R H) (k : B.test.val.Bounded R H) (l : B.block ⊆ A.block) :
    A ≤ B :=
  Sample.ofArrow ⟨l,fun s => h _ _ (B.test.val.face s).ge (k s)⟩

end Mesh

namespace Tests

lemma exists_dominant (hj : (↑J : Set ι) ⊆ b.axes) (R H : ℝ) :
    ∃ M : Tests b.Valid J, M.val.Dominant R H := by
  let S : Stencil := ⟨|R|+1,|H|+1, by positivity, by positivity⟩
  let root (s : FaceIx J) : s.val := ⟨_,s.property.2.choose_spec⟩
  have leR : R ≤ S.r := (le_abs_self _).trans (lt_add_one _).le
  have leH : H ≤ S.h := (le_abs_self _).trans (lt_add_one _).le
  exact ⟨⟨S.mesh G le_rfl root, S.mesh_valid le_rfl root hj⟩,
    fun s A l h => S.mesh_dominates le_rfl root s l (h.mono leR leH)⟩

lemma nonempty (hj : (↑J : Set ι) ⊆ b.axes) : Nonempty (Tests b.Valid J) :=
  (exists_dominant hj 0 0).nonempty

instance : IsCodirectedOrder (Tests b.Valid J) := by
  constructor
  intro M N
  obtain ⟨R,h,k⟩ := ((Mesh.eventually_bounded M.property).and
    (Mesh.eventually_bounded N.property)).exists
  obtain ⟨A,a⟩ := exists_dominant M.axes R R
  exact ⟨A,a.le h,a.le k⟩

lemma isCofiltered (hj : (↑J : Set ι) ⊆ b.axes) : IsCofiltered (Tests b.Valid J) := by
  have := nonempty hj; infer_instance

end Tests

namespace Sample

lemma eventually_bounded (A : Sample b.Valid) : ∀ᶠ R in atTop, A.test.val.Bounded R R :=
  Mesh.eventually_bounded A.test.property

lemma common (hj : (↑J : Set ι) ⊆ b.axes)
    (A B : Sample b.Valid) (ha : A.block ⊆ J) (hb : B.block ⊆ J) :
    ∃ M : Tests b.Valid J, M.sample ≤ A ∧ M.sample ≤ B := by
  obtain ⟨R,h,k⟩ := (A.eventually_bounded.and B.eventually_bounded).exists
  obtain ⟨M,m⟩ := Tests.exists_dominant hj R R
  exact ⟨M,m.arrow h ha,m.arrow k hb⟩

instance : IsCodirectedOrder (Sample b.Valid) := by
  classical
  constructor
  intro A B
  have axes : (↑(A.block ∪ B.block) : Set ι) ⊆ b.axes := by
    rw [Finset.coe_union]
    exact Set.union_subset A.axes B.axes
  obtain ⟨M,h,k⟩ := common axes A B Finset.subset_union_left Finset.subset_union_right
  exact ⟨_,h,k⟩

instance : Nonempty (Sample b.Valid) := by
  obtain ⟨M⟩ := Tests.nonempty (b:=b) (J:=∅) (by simp)
  exact ⟨M.sample⟩

end Sample

/-- Enlarging the palette or the set of axes does not cost persistence
through the full collection of tests on the original block. -/
lemma Persistent.of_enlarge (h : b.Valid ≤ b'.Valid)
    {Y : Sample b'.Valid ⥤ C} {A : Sample b.Valid}
    {T} {f : T ⟶ Y.obj (A.relax h)}
    (k : Persistent (Sample.enlarge h ⋙ Y) (A:=A) f) :
    Persistent Y f := by
  intro W a wa
  obtain ⟨R,hW⟩ := W.eventually_bounded.exists
  obtain ⟨M,m⟩ := Tests.exists_dominant A.axes R R
  let d : M.sample.relax h ⟶ W := homOfLE (m.arrow hW wa)
  have le : M.sample ≤ A :=
    Sample.ofArrow ⟨le_rfl,(Sample.arrow (d ≫ a).le).le⟩
  obtain ⟨r,e⟩ := k M.sample (homOfLE le) le_rfl
  refine ⟨r ≫ Y.map d, ?_⟩
  exact (Category.assoc ..).trans ((Y.map_comp d a) ▸ e)

/-- Stars on one fixed face. -/
abbrev OnFace (p : Aster ι G → Prop) (s : Finset ι) :=
  {A : Subtype p // A.val.face = s}

/-- Stars on one fixed face with one fixed root. -/
abbrev OnRoot (p : Aster ι G → Prop) (s : Finset ι) (i : ι) :=
  {A : Subtype p // A.val.face = s ∧ A.val.root = i}

variable {s : Finset ι} {i : ι}

lemma OnRoot.exists_dominant (hs : (↑s : Set ι) ⊆ b.axes) (hi : i ∈ s) (R H : ℝ) :
    ∃ A : OnRoot b.Valid s i, ∀ B : Aster ι G, s ⊆ B.face →
      B.Bounded R H → A.1.1 ≤ B := by
  let S : Stencil := ⟨|R|+1,|H|+1, by positivity, by positivity⟩
  refine ⟨⟨⟨S.star G s i hi,S.valid hs⟩,rfl,rfl⟩, fun B h k => ⟨h, ?_⟩⟩
  intro x hx
  obtain ⟨t,l⟩ := k x hx
  exact S.fits (fun j hj => hx.1 j (h hj))
    ((t.sub h).mono ((le_abs_self _).trans (lt_add_one _).le))
    ((l.sub h).mono ((le_abs_self _).trans (lt_add_one _).le))

lemma OnRoot.cofiltered (hs : (↑s : Set ι) ⊆ b.axes) (hi : i ∈ s) :
    IsCofiltered (OnRoot b.Valid s i) := by
  have : IsCodirectedOrder (OnRoot b.Valid s i) := by
    constructor
    intro A B
    obtain ⟨R,a,c⟩ := (A.1.2.eventually_bounded.and B.1.2.eventually_bounded).exists
    obtain ⟨W,k⟩ := OnRoot.exists_dominant hs hi R R
    exact ⟨W,k _ A.2.1.ge a,k _ B.2.1.ge c⟩
  have := (OnRoot.exists_dominant hs hi 0 0).nonempty
  infer_instance

lemma OnFace.cofiltered (hs : (↑s : Set ι) ⊆ b.axes) (hne : s.Nonempty) :
    IsCofiltered (OnFace b.Valid s) := by
  obtain ⟨i,hi⟩ := hne
  have : IsCodirectedOrder (OnFace b.Valid s) := by
    constructor
    intro A B
    obtain ⟨R,a,c⟩ := (A.1.2.eventually_bounded.and B.1.2.eventually_bounded).exists
    obtain ⟨W,k⟩ := OnRoot.exists_dominant hs hi R R
    exact ⟨⟨W.1,W.2.1⟩,k _ A.2.ge a,k _ B.2.ge c⟩
  obtain ⟨W,_⟩ := OnRoot.exists_dominant hs hi 0 0
  have : Nonempty (OnFace b.Valid s) := ⟨⟨W.1,W.2.1⟩⟩
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
