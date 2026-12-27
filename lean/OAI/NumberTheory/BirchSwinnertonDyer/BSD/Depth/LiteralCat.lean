module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.BSDDepthGeom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Biproduct

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.Depth

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  {X Y Z W : DSeq C} {A B D : C}


variable {I R : Type*} [Semiring R] [Linear R C]
variable {F F' : Mat X Y} {G : Mat Y Z} {H : Mat Z W}
variable {k l m : ℤ} {d e : ℝ}

namespace Mat

/-- Carries inputs of depth ≥ k to outputs of depth ≥ l. -/
def Allows (F : Mat X Y) (k l : ℤ) : Prop :=
  ∀ ⦃y x⦄, F y x ≠ 0 → k ≤ X.d x → l ≤ Y.d y

/-- Literal tail conditions on a depth matrix. -/
structure Literal (F : Mat X Y) : Prop where
  fwd (k : ℤ) : ∃ l, F.Allows k l
  bwd (l : ℤ) : ∃ k, F.Allows k l

/-- Bounded depth loss. -/
def Drop (F : Mat X Y) (d : ℝ) : Prop :=
  ∀ ⦃y x⦄, F y x ≠ 0 → (X.d x : ℝ) - Y.d y ≤ d

namespace Allows

theorem mono (h : F.Allows k l) {k' l'} (hk : k ≤ k') (hl : l' ≤ l) :
    F.Allows k' l' :=
  fun _ _ e i => hl.trans (h e (hk.trans i))

theorem zero : Allows (0 : Mat X Y) k l :=
  fun _ _ e => (e rfl).elim

theorem of_zero (h : ∀ y x, k ≤ X.d x → Y.d y < l → F y x = 0) : F.Allows k l :=
  fun y x e i => le_of_not_gt fun j => e (h y x i j)

theorem eq_zero (h : F.Allows k l) {y x} (i : k ≤ X.d x) (j : Y.d y < l) : F y x = 0 :=
  by_contra fun e => j.not_ge (h e i)

theorem add (h : F.Allows k l) (h' : F'.Allows k l) : (F + F').Allows k l :=
  of_zero (fun _ _ i j => by simp [h.eq_zero i j, h'.eq_zero i j])

theorem neg (h : F.Allows k l) : (-F).Allows k l :=
  of_zero (fun _ _ i j => by simp [h.eq_zero i j])

theorem smul (h : F.Allows k l) (a : R) : (a • F).Allows k l :=
  of_zero (fun _ _ i j => by simp [h.eq_zero i j])

theorem comp [∀ a b : C, TopologicalSpace (a ⟶ b)]
    (h : F.Allows k l) (h' : G.Allows l m) : (F.comp G).Allows k m := by
  intro y x e i
  obtain ⟨_,e,g⟩ := exists_of_comp_ne_zero e
  exact h' g (h e i)

end Allows

namespace Drop

theorem mono (h : F.Drop d) (de : d ≤ e) : F.Drop e :=
  fun _ _ h' => (h h').trans de

theorem allows (h : F.Drop d) (e : (l : ℝ) ≤ k - d) : F.Allows k l := by
  intro y x g i
  have t : (k : ℝ) ≤ X.d x := by exact_mod_cast i
  exact_mod_cast show (l : ℝ) ≤ Y.d y by linarith [h g]

theorem literal (h : F.Drop d) : F.Literal where
  fwd _ := ⟨_, h.allows (Int.floor_le _)⟩
  bwd _ := ⟨_, h.allows (le_sub_iff_add_le.mpr (Int.le_ceil _))⟩

theorem zero : Drop (0 : Mat X Y) d := fun _ _ e => (e rfl).elim

theorem add (h : F.Drop d) (h' : F'.Drop d) : (F + F').Drop d := by
  intro y x g
  by_cases a : F y x = 0
  · apply h'
    simpa [a] using g
  exact h a

theorem neg (h : F.Drop d) : (-F).Drop d := fun _ _ e => h (by simpa using e)

theorem comp [∀ a b : C, TopologicalSpace (a ⟶ b)]
    (h : F.Drop d) (h' : G.Drop e) : (F.comp G).Drop (d + e) := by
  intro y x g
  obtain ⟨_,a,b⟩ := exists_of_comp_ne_zero g
  linarith [h a, h' b]

end Drop

@[simp] theorem drop_zero_iff : F.Drop 0 ↔ F.Nondec := by
  simp [Drop, Nondec]

theorem Nondec.drop (h : F.Nondec) : F.Drop 0 := drop_zero_iff.mpr h

theorem LevelId.nondec (h : F.LevelId) : F.Nondec :=
  fun _ _ e => ((h _ _).resolve_left e).1.le

theorem LevelId.literal (h : F.LevelId) : F.Literal :=
  h.nondec.drop.literal

namespace Literal

theorem id : Literal (Mat.id X) := (levelId_id X).literal

theorem zero : Literal (0 : Mat X Y) := Nondec.zero.drop.literal

theorem add (h : F.Literal) (h' : F'.Literal) : (F + F').Literal where
  fwd k := by
    obtain ⟨_,a⟩ := h.fwd k
    obtain ⟨_,b⟩ := h'.fwd k
    exact ⟨_, (a.mono le_rfl (min_le_left ..)).add (b.mono le_rfl (min_le_right ..))⟩
  bwd l := by
    obtain ⟨_,a⟩ := h.bwd l
    obtain ⟨_,b⟩ := h'.bwd l
    exact ⟨_, (a.mono (le_max_left ..) le_rfl).add (b.mono (le_max_right ..) le_rfl)⟩

theorem neg (h : F.Literal) : (-F).Literal :=
  ⟨fun k => (h.fwd k).imp fun _ => Allows.neg, fun l => (h.bwd l).imp fun _ => Allows.neg⟩

theorem smul (h : F.Literal) (r : R) : (r • F).Literal :=
  ⟨fun k => (h.fwd k).imp fun _ a => a.smul r, fun l => (h.bwd l).imp fun _ a => a.smul r⟩

theorem vanish (h : F.Literal) (h' : G.Literal) (z x) :
    ∃ s : Finset Y.ι, ∀ y ∉ s, F y x ≫ G z y = 0 := by
  obtain ⟨k,a⟩ := h.fwd (X.d x)
  obtain ⟨l,b⟩ := h'.bwd (Z.d z + 1)
  obtain ⟨s,hs⟩ := Nondec.exists_span Y.toShape k l
  refine ⟨s, fun y hy => ?_⟩
  by_cases e : F y x = 0
  · simp [e]
  have i : l ≤ Y.d y := le_of_not_gt fun g => hy (hs y (a e le_rfl) g.le)
  rw [b.eq_zero i (lt_add_one _), Limits.comp_zero]

variable [∀ a b : C, TopologicalSpace (a ⟶ b)]

theorem comp (h : F.Literal) (h' : G.Literal) : (F.comp G).Literal where
  fwd k := by
    obtain ⟨_,a⟩ := h.fwd k
    exact (h'.fwd _).imp fun _ => a.comp
  bwd l := by
    obtain ⟨_,b⟩ := h'.bwd l
    exact (h.bwd _).imp fun _ a => a.comp b

theorem pair (h : F.Literal) (h' : G.Literal) : F.Pair G := by
  intro z x
  obtain ⟨_,hs⟩ := h.vanish h' z x
  exact (hasSum_sum_of_ne_finset_zero hs).summable

theorem triple (h : F.Literal) (h' : G.Literal) (h'' : H.Literal) :
    F.Triple G H := by
  intro w x
  obtain ⟨k,a⟩ := h.fwd (X.d x)
  obtain ⟨l,b⟩ := h'.fwd k
  obtain ⟨l',c⟩ := h''.bwd (W.d w + 1)
  obtain ⟨k',d⟩ := h'.bwd l'
  obtain ⟨s,hs⟩ := Nondec.exists_span Y.toShape k k'
  obtain ⟨t,ht⟩ := Nondec.exists_span Z.toShape l l'
  refine (hasSum_sum_of_ne_finset_zero (s := s ×ˢ t) ?_).summable
  rintro ⟨y,z⟩ e
  by_cases f : F y x = 0
  · simp [f]
  by_cases g : G z y = 0
  · simp [g]
  by_cases i : l' ≤ Z.d z
  · simp [c.eq_zero i (lt_add_one (W.d w))]
  have j := a f le_rfl
  exact (e (Finset.mem_product.mpr ⟨hs _ j (le_of_not_ge fun h => i (d g h)),
    ht _ (b g j) (le_of_not_ge i)⟩)).elim

end Literal
end Mat

namespace DSeq

/-- Morphisms of depth sequences: matrices satisfying literal tail conditions.
With Hausdorff topological Hom in the base category, these give a preadditive
category via the standard `tsum` composition (here always a finite sum). -/
structure Hom (X Y : DSeq C) where
  mat : Mat X Y
  literal : mat.Literal

instance : Quiver (DSeq C) where
  Hom := Hom

instance : CoeFun (X ⟶ Y) (fun _ => ∀ (i : Y.ι) (j : X.ι), X.obj j ⟶ Y.obj i) :=
  ⟨fun f => f.mat⟩

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.mat = g.mat) : f = g := by
  cases f; cases g; cases h; rfl

@[simp] theorem mat_mk (F : Mat X Y) (h : Mat.Literal F) :
    (⟨F,h⟩ : X ⟶ Y).mat = F := rfl

theorem hom_ext' {f g : X ⟶ Y} (h : ∀ y x, f y x = g y x) : f = g :=
  hom_ext (Mat.ext h)

theorem ent_congr {f g : X ⟶ Y} (h : f = g) (y x) : f y x = g y x := h ▸ rfl


variable [∀ a b : C, TopologicalSpace (a ⟶ b)]

theorem Hom.pair (f : X ⟶ Y) (g : Y ⟶ Z) : f.mat.Pair g.mat :=
  Mat.Literal.pair f.literal g.literal

theorem Hom.triple (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) : f.mat.Triple g.mat h.mat :=
  Mat.Literal.triple f.literal g.literal h.literal

variable [IsTopCat C]

instance : Category (DSeq C) where
  id X := ⟨Mat.id X, Mat.Literal.id⟩
  comp f g := ⟨_, Mat.Literal.comp f.literal g.literal⟩
  id_comp f := hom_ext (Mat.id_comp f.mat)
  comp_id f := hom_ext (Mat.comp_id f.mat)
  assoc f g h := by
    exact hom_ext ((f.triple g h).assoc (f.pair g) (g.pair h))

@[simp] theorem mat_id : (𝟙 X : X ⟶ X).mat = Mat.id X := rfl

theorem mat_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).mat = f.mat.comp g.mat := rfl

theorem Hom.hasSum (f : X ⟶ Y) (g : Y ⟶ Z) (i j) :
    HasSum (fun k => f k j ≫ g i k) ((f ≫ g) i j) :=
  (f.pair g).hasComp i j

def litSubgroup (X Y : DSeq C) : AddSubgroup (Mat X Y) where
  carrier := {F | Mat.Literal F}
  zero_mem' := Mat.Literal.zero
  add_mem' := Mat.Literal.add
  neg_mem' := Mat.Literal.neg

section

local instance homGroup : AddCommGroup (X ⟶ Y) := by
  letI : Zero (X ⟶ Y) := ⟨⟨_, Mat.Literal.zero⟩⟩
  letI : Add (X ⟶ Y) := ⟨fun f g => ⟨_, Mat.Literal.add f.literal g.literal⟩⟩
  letI : Neg (X ⟶ Y) := ⟨fun f => ⟨_, Mat.Literal.neg f.literal⟩⟩
  let G := litSubgroup X Y
  letI : Sub (X ⟶ Y) := ⟨fun f g => ⟨_, G.sub_mem f.literal g.literal⟩⟩
  letI : SMul ℕ (X ⟶ Y) := ⟨fun n f => ⟨_, G.nsmul_mem f.literal n⟩⟩
  letI : SMul ℤ (X ⟶ Y) := ⟨fun n f => ⟨_, G.zsmul_mem f.literal n⟩⟩
  exact Function.Injective.addCommGroup Hom.mat (fun {_ _} => hom_ext)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Preadditive (DSeq C) where
  add_comp _ _ _ f f' g := by
    exact hom_ext (Mat.add_comp (f.pair g) (f'.pair g))
  comp_add _ _ _ f g g' := by
    exact hom_ext (Mat.comp_add (f.pair g) (f.pair g'))

end

@[simp] theorem mat_zero : (0 : X ⟶ Y).mat = 0 := rfl

@[simp] theorem mat_add (f g : X ⟶ Y) : (f + g).mat = f.mat + g.mat := rfl

@[simp] theorem mat_neg (f : X ⟶ Y) : (-f).mat = -f.mat := rfl

@[simp] theorem mat_sub (f g : X ⟶ Y) : (f - g).mat = f.mat - g.mat := rfl

def matAddHom : (X ⟶ Y) →+ Mat X Y where
  toFun := Hom.mat
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem matAddHom_apply (f : X ⟶ Y) : matAddHom f = f.mat := rfl

@[simp] theorem mat_sum {I : Type*} (s : Finset I) (f : I → (X ⟶ Y)) :
    (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat :=
  map_sum matAddHom _ _

@[simp] theorem mat_nsmul (n : ℕ) (f : X ⟶ Y) : (n • f).mat = n • f.mat := rfl

@[simp] theorem mat_zsmul (n : ℤ) (f : X ⟶ Y) : (n • f).mat = n • f.mat := rfl

section

local instance homModule : Module R (X ⟶ Y) := by
  letI : SMul R (X ⟶ Y) := ⟨fun r f => ⟨_, Mat.Literal.smul f.literal r⟩⟩
  exact Function.Injective.module R matAddHom (fun {_ _} => hom_ext) (fun _ _ => rfl)

instance (priority := 900) : Linear R (DSeq C) where
  smul_comp _ _ _ r f g := by
    exact hom_ext (Mat.smul_comp r (f.pair g))
  comp_smul _ _ _ f r g := by
    exact hom_ext (Mat.comp_smul r (f.pair g))

end

@[simp] theorem mat_smul (r : R) (f : X ⟶ Y) : (r • f).mat = r • f.mat := rfl


theorem comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (z x) :
    (f ≫ g) z x = ∑' y, f y x ≫ g z y := rfl

theorem exists_of_comp_ne_zero {f : X ⟶ Y} {g : Y ⟶ Z} {z x} (h : (f ≫ g) z x ≠ 0) :
    ∃ y, f y x ≠ 0 ∧ g z y ≠ 0 :=
  Mat.exists_of_comp_ne_zero h

theorem comp_eq_single (f : X ⟶ Y) (g : Y ⟶ Z) {z x} (y)
    (h : ∀ y' ≠ y, f y' x ≫ g z y' = 0) :
    (f ≫ g) z x = f y x ≫ g z y :=
  tsum_eq_single y h

variable {f f' : X ⟶ Y} {g : Y ⟶ Z}

namespace Hom

abbrev Allows (f : X ⟶ Y) := f.mat.Allows

abbrev Drop (f : X ⟶ Y) := f.mat.Drop

abbrev LevelId (f : X ⟶ Y) := f.mat.LevelId

namespace Allows

theorem zero : (0 : X ⟶ Y).Allows k l := Mat.Allows.zero

theorem id : (𝟙 X : X ⟶ X).Allows k k :=
  (Mat.Nondec.id X).drop.allows (by simp)

theorem add (h : f.Allows k l) (h' : f'.Allows k l) : (f + f').Allows k l :=
  Mat.Allows.add h h'

theorem neg (h : f.Allows k l) : (-f).Allows k l := Mat.Allows.neg h

theorem sub (h : f.Allows k l) (h' : f'.Allows k l) : (f - f').Allows k l := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem sum (s : Finset I) {p : I → (X ⟶ Y)} (h : ∀ i ∈ s, (p i).Allows k l) :
    (∑ i ∈ s, p i).Allows k l :=
  Finset.sum_induction _ (Allows · k l) (fun _ _ => add) zero h

theorem comp (h : f.Allows k l) (h' : g.Allows l m) : (f ≫ g).Allows k m :=
  Mat.Allows.comp h h'

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem mono (h : f.Allows k l) {k' l'} (i : k ≤ k') (j : l' ≤ l) : f.Allows k' l' :=
  Mat.Allows.mono h i j

end Allows

namespace Drop

theorem zero : (0 : X ⟶ Y).Drop d := Mat.Drop.zero

theorem id : (𝟙 X : X ⟶ X).Drop 0 := (Mat.Nondec.id X).drop

theorem add (h : f.Drop d) (h' : f'.Drop d) : (f + f').Drop d :=
  Mat.Drop.add h h'

theorem neg (h : f.Drop d) : (-f).Drop d := Mat.Drop.neg h

theorem sub (h : f.Drop d) (h' : f'.Drop d) : (f - f').Drop d := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem sum (s : Finset I) {p : I → (X ⟶ Y)} (h : ∀ i ∈ s, (p i).Drop d) :
    (∑ i ∈ s, p i).Drop d :=
  Finset.sum_induction _ (Drop · d) (fun _ _ => add) zero h

theorem comp (h : f.Drop d) (h' : g.Drop e) : (f ≫ g).Drop (d + e) :=
  Mat.Drop.comp h h'

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem mono (h : f.Drop d) (i : d ≤ e) : f.Drop e :=
  Mat.Drop.mono h i

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem allows (h : f.Drop d) (e : (l : ℝ) ≤ k - d) : f.Allows k l :=
  Mat.Drop.allows h e

end Drop

omit [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C] in
theorem LevelId.drop (h : f.LevelId) : f.Drop 0 := (Mat.LevelId.nondec h).drop

end Hom

end DSeq
end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
