module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror.Optic

/-!
# A compression interface

Suppose that in some propagator object `X`, the individual entries are
presented within copies of `W`. Combining the coordinates we obtain
a compressed object presented by a rapid list. For this application
we assume the depth discrepancy is at most one.

Static arrows in the positive category in these coordinates
are compared to their originals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror
open CategoryTheory P3.Vol BSD.Bound Depth SharedCat CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] {W : C}

namespace Panel

/-- Sparse propagation criterion for a depth disparity of at most one.
It's enough to check weight on a graph covering the support. -/
lemma bound {X Y : DSeq C} (F : Mat X Y) {J : Type} (x : J → X.ι) (y : J → Y.ι)
    (near : ∀ j, (X.d (x j) : ℝ) ≤ Y.d (y j) + (1 : ℝ))
    (cover : ∀ a b, F b a ≠ 0 → ∃ j, x j = a ∧ y j = b)
    (h : Weight (fun j => ell (X.d (x j)) + ell (Y.d (y j))) (fun _ => 0)
      (fun j => F (y j) (x j))) :
    PBound .basic F := by
  refine ⟨.const .., .const .., .const .., ?_⟩
  refine WSys.Good.of_support (fun j => ⟨(),x j,y j⟩) ?_ ?_
  · rintro ⟨_,a,b⟩ hne
    obtain ⟨j,rfl,rfl⟩ := cover a b hne
    exact ⟨j,rfl⟩
  · simp only [Entry.param, abs_zero, zero_add]
    refine h.of_le_add (.const _ 1) ?_
    intro j
    rw [Label.phi_basic, ← sub_eq_neg_add, sub_nonneg]
    exact max_le (by linarith [near j]) zero_le_one

open Classical in
/-- A single-position entry. -/
def slot {J : Type} {m : J → Type*} [(i : J) → Zero (m i)] {k : J} (v : m k) (i : J) : m i :=
  if h : k = i then h ▸ v else 0

lemma slot_eq {J : Type} {m : J → Type*} [(i : J) → Zero (m i)] {k : J} (v : m k) :
    slot v k = v := dite_eq_left rfl

lemma slot_ne {J : Type} {m : J → Type*} [(i : J) → Zero (m i)] {k i : J}
    (h : k ≠ i) (v : m k) : slot v i = 0 := dite_eq_right h

def Complete {X : DSeq C} {J : Type} (ι : J → X.ι)
    (f : ∀ j, W ⟶ X.obj (ι j)) (g : ∀ j, X.obj (ι j) ⟶ W) : Prop :=
  ∀ i, (∑' j, slot (m := fun k => X.obj k ⟶ X.obj k) (g j ≫ f j) i) = 𝟙 (X.obj i)

lemma completeSigma {X : DSeq C} {J : X.ι → Type} [∀ i, Fintype (J i)]
    {f : ∀ j : Σ i, J i, W ⟶ X.obj j.1} {g : ∀ j : Σ i, J i, X.obj j.1 ⟶ W}
    (h : ∀ i, ∑ j, g ⟨i,j⟩ ≫ f ⟨i,j⟩ = 𝟙 (X.obj i)) :
    Complete (X := X) Sigma.fst f g := by
  intro i
  rw [← (sigma_mk_injective (i := i)).tsum_eq, tsum_fintype]
  · simpa only [slot_eq] using h i
  · rintro ⟨k,j⟩ hne
    have e : k = i := by_contra fun ne => hne (slot_ne ne _)
    subst e
    exact ⟨_,rfl⟩

end Panel

structure Panel (W : C) (l : RList) (X : DSeq C) where
  index : l → X.ι
  near (j : l) : |((l.d j:ℤ):ℝ) - X.d (index j)| ≤ 1
  put (j : l) : W ⟶ X.obj (index j)
  get (j : l) : X.obj (index j) ⟶ W
  complete : Panel.Complete index put get
  wput : Weight (fun j => ell (X.d (index j))) (fun _ => 0) put
  wget : Weight (fun j => ell (X.d (index j))) (fun _ => 0) get

variable {X Y : DSeq C}

namespace Panel

variable {l m : RList} (x : Panel W l X) (y : Panel W m Y)

def matPut : Mat (l.pSeq W) X :=
  Mat.of fun i j => slot (m := fun k => W ⟶ X.obj k) (x.put j) i

def matGet : Mat X (l.pSeq W) :=
  Mat.of fun j i => slot (m := fun k => X.obj k ⟶ W) (x.get j) i

lemma put_eq (j) : x.matPut (x.index j) j = x.put j := dite_eq_left rfl

lemma get_eq (j) : x.matGet j (x.index j) = x.get j := dite_eq_left rfl

lemma put_ne {j i} (h : x.index j ≠ i) : x.matPut i j = 0 := dite_eq_right h

lemma get_ne {j i} (h : x.index j ≠ i) : x.matGet j i = 0 := dite_eq_right h

lemma bound_put : PBound .basic x.matPut := by
  refine bound _ id x.index (fun j => ?_) (fun a b h => ⟨a,rfl,?_⟩) ?_
  · exact (sub_le_iff_le_add'.mp (abs_le.mp (x.near j)).2)
  · exact by_contra fun ne => h (x.put_ne ne)
  · refine (x.wput.mono ((Poly.refl _).of_le' fun _ => ?_)).congr (fun j => (x.put_eq j).symm)
    rw [abs_of_nonneg (ell_nonneg _)]
    exact le_add_of_nonneg_left (ell_nonneg _)

lemma bound_get : PBound .basic x.matGet := by
  refine bound _ x.index id (fun j => ?_) (fun a b h => ⟨b,?_,rfl⟩) ?_
  · exact (neg_le_sub_iff_le_add.mp (abs_le.mp (x.near j)).1)
  · exact by_contra fun ne => h (x.get_ne ne)
  · refine (x.wget.mono ((Poly.refl _).of_le' fun _ => ?_)).congr (fun j => (x.get_eq j).symm)
    rw [abs_of_nonneg (ell_nonneg _)]
    exact le_add_of_nonneg_right (ell_nonneg _)

def openUp : (l.pSeq W).prop ⟶ X.prop :=
  ⟨x.matPut, x.bound_put.isPropagator⟩

def pack : X.prop ⟶ (l.pSeq W).prop :=
  ⟨x.matGet, x.bound_get.isPropagator⟩

lemma total : x.pack ≫ x.openUp = 𝟙 _ := by
  apply MatSystem.hom_ext
  change x.matGet.comp x.matPut = Mat.id _
  refine Mat.ext fun k i => ?_
  rw [Mat.comp_apply]
  by_cases e : k = i
  · subst k
    rw [Mat.id_self, ← x.complete i]
    apply tsum_congr
    intro j
    by_cases e : x.index j = i
    · subst i
      rw [slot_eq, get_eq, put_eq]
    · rw [x.get_ne e, zero_comp, slot_ne e]
  · rw [Mat.id_ne e]
    refine Eq.trans (tsum_congr (g := fun _ => 0) ?_) tsum_zero
    intro j
    by_cases g : x.index j = i
    · rw [x.put_ne (fun h => e (h.symm.trans g)), comp_zero]
    · rw [x.get_ne g, zero_comp]

lemma entry (f : X.prop ⟶ Y.prop) (k : m) (j : l) :
    (x.openUp ≫ f ≫ y.pack).mat k j =
      x.put j ≫ f.mat (y.index k) (x.index j) ≫ y.get k := by
  change (x.matPut.comp (f.mat.comp y.matGet)) k j = _
  rw [Mat.comp_apply, tsum_eq_single (x.index j)]
  · rw [put_eq, Mat.comp_apply, tsum_eq_single (y.index k)]
    · rw [get_eq]
    · intro a ha; rw [y.get_ne ha.symm, comp_zero]
  · intro a ha; rw [x.put_ne ha.symm, zero_comp]

end Panel

variable [Linear ℝ C] [CostLinear ℝ C]
variable {b : PBase W Unit} {A B : PCat b}

namespace Panel

abbrev immerse (C : Type*) [Category* C] [Preadditive C] [CostCat C]
    [Linear ℝ C] [CostLinear ℝ C] :
    PropCat C ⥤ EntCat C :=
  PMCat.static _ ⋙ PMCat.entire _

section

variable {D : Type*} [Category* D] [Preadditive D] [FDel D] {P : FKar D} {z : D}

def karIso (k : P.X ⟶ z) (j : z ⟶ P.X) (p : k ≫ j = P.p) (i : j ≫ k = 𝟙 z) :
    P ≅ (FKar.of D).obj z where
  hom := FKar.mkHom k
    (by erw [← p, Category.assoc, i, Category.comp_id]) (Category.comp_id _)
  inv := FKar.mkHom j (Category.id_comp _)
    (by erw [← p, ← Category.assoc, i, Category.id_comp])
  hom_inv_id := FKar.hom_ext p
  inv_hom_id := FKar.hom_ext i

end

variable (x : Panel W (A.l ()) X) (y : Panel W (B.l ()) Y)

def Carved (f : A ⟶ B) (g : X.prop ⟶ Y.prop) : Prop :=
  ((PCat.evalEntire b ()).map f).f = (immerse C).map (x.openUp ≫ g ≫ y.pack)

lemma carved (f : A ⟶ B) (g : X.prop ⟶ Y.prop) (hf : f.Static)
    (h : ∀ k j, f.floor () k j =
      x.put j ≫ g.mat (y.index k) (x.index j) ≫ y.get k) :
    x.Carved y f g := by
  apply MatSystem.hom_ext
  apply Mat.ext
  change ∀ (k : B.l ()) (j : A.l ()), f.mat () k j =
    Formal.constRingHom W ((x.openUp ≫ g ≫ y.pack).mat k j)
  intro k j
  rw [x.entry, hf]
  exact congrArg (Formal.constRingHom W) (h k j)

/-- If identity is in the panel, build the comparison. -/
def optic (h : x.Carved x (𝟙 A) (𝟙 _)) : Optic A X.prop := by
  refine karIso (z := (immerse C).obj X.prop) ((immerse C).map x.openUp)
    ((immerse C).map x.pack) ?_ ?_
  · unfold Carved at h
    rw [Category.id_comp, CategoryTheory.Functor.map_id, Functor.map_comp] at h
    exact h.symm
  · erw [← Functor.map_comp, x.total, CategoryTheory.Functor.map_id]

theorem reads {hx : x.Carved x (𝟙 A) (𝟙 _)} {hy : y.Carved y (𝟙 B) (𝟙 _)}
    {f : A ⟶ B} {g : X.prop ⟶ Y.prop} (h : x.Carved y f g) :
    (x.optic hx).Reads (y.optic hy) f g := by
  apply (Optic.reads_iff ..).mpr
  apply FKar.hom_ext
  change ((PCat.evalEntire b ()).map f).f ≫ (immerse C).map y.openUp =
    (immerse C).map x.openUp ≫ (immerse C).map g
  erw [h, ← Functor.map_comp, ← Functor.map_comp, Category.assoc,
    Category.assoc, y.total, Category.comp_id]

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Mirror
