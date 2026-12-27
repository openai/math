module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer.Squash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CompareWeights

/-!
# Literal arrows

Importing arrows from DSeq into Panel. Both categories calculate
with the same matrices, but have different hom conditions.
For equations between these imported arrows, transfer to DSeq via
`lit_ext` then `simp only [comp_mat, enter_mat, ← DSeq.mat_comp]`
(optionally `mask_lit` etc.). For equations between dot arrows,
can instead use `Hom.cell_ext`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Depth P3.Vol CategoryTheory Real
open scoped ENNReal

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {I : Type} {T : Profile I}

namespace Panel

/-- A family of DSeq maps satisfies the Panel criterion. -/
def Called (T : Profile I) {A B : I → DSeq C} (f : ∀ i, A i ⟶ B i) : Prop :=
  ∃ l, PWt T l (fun _ => 0) (fun i => (f i).mat)

variable {X Y Z : Panel C T}

/-- Import literal matrices. -/
def enter (f : ∀ i, X.seq i ⟶ Y.seq i) (h : Called T f) : X ⟶ Y :=
  mkHom _ h.choose_spec

theorem enter_mat (f : ∀ i, X.seq i ⟶ Y.seq i) (h : Called T f) (i) :
    (enter f h).mat i = (f i).mat := rfl

theorem lit_ext {f g : X ⟶ Y} (h : ∀ i, f.mat i = g.mat i) : f = g :=
  ext fun i => MatSystem.hom_ext (h i)

theorem mask_lit (p : X.IndexPred) (i) :
    (X.mask p).mat i = ((X.seq i).mask (p i)).mat := by
  rw [mask_mat]
  refine Mat.ext (fun y x => ?_)
  by_cases px : p i x
  · rw [DSeq.mask_apply _ _ _ px]
    obtain rfl|h := eq_or_ne y x
    · simp [px]
    · simp [h]
  · rw [DSeq.mask_apply_zero _ _ _ px]
    obtain rfl|h := eq_or_ne y x
    · simp [px]
    · simp [h]

theorem pref_lit (k : I → ℤ) (i) :
    (X.pref k).mat i = ((X.seq i).mask ((X.seq i).lt (k i))).mat := mask_lit ..

theorem tail_lit (k : I → ℤ) (i) :
    (X.tail k).mat i = ((X.seq i).mask ((X.seq i).ge (k i))).mat := mask_lit ..

theorem id_lit (X : Panel C T) (i) :
    Hom.mat (𝟙 X) i = DSeq.Hom.mat (𝟙 (X.seq i)) := rfl

theorem zero_lit (i) :
    (0 : X ⟶ Y).mat i = (0 : X.seq i ⟶ Y.seq i).mat := rfl

omit [CostCat C] in theorem lit_eq {A B : DSeq C} (f g : A ⟶ B) :
    f.mat = g.mat ↔ f = g := ⟨DSeq.hom_ext, by rintro rfl; rfl⟩

theorem sum_mat {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (i) :
    (∑ a ∈ s, f a).mat i = ∑ a ∈ s, (f a).mat i := by
  rw [Hom.mat,sum_atI,MatSystem.mat_sum]

theorem dotMap_lit {A B : I → C} (f : ∀ i, A i ⟶ B i)
    (h : Weight T (fun _ => 0) f) (i) :
    (dotMap f h).mat i = (DSeq.coreMap (f i)).mat := rfl

abbrev CTame (T : Profile I) {A B : I → DSeq C} (f : ∀ i, A i ⟶ B i) :=
  DSeq.Tame (tameSys C) T f

theorem called_drop {A B : I → DSeq C} {f : ∀ i, A i ⟶ B i} (h : CTame T f)
    {m : I → ℝ} (hm : Moderate T m) (d : ∀ i, (f i).Drop (m i)) :
    Called T f :=
  ⟨_,pw_of_drop h.source.format h.target.format h.entries hm
    (fun i _ _ e => (sub_le_iff_le_add').mp (d i e))⟩

theorem called_left {A : I → C} {B : I → DSeq C} {f : ∀ i, DSeq.core (A i) ⟶ B i}
    (h : CTame T f) : Called T f := by
  obtain ⟨m,hm,d⟩ := h.proper.fwd (.const _ (0:ℤ))
  refine called_drop h hm.neg (fun i y x e => ?_)
  change (↑(0:ℤ):ℝ) - _ ≤ _
  simpa using d i e le_rfl

theorem called_right {A : I → DSeq C} {B : I → C} {f : ∀ i, A i ⟶ DSeq.core (B i)}
    (h : CTame T f) : Called T f := by
  obtain ⟨m,hm,d⟩ := h.proper.bwd (.const _ (1:ℤ))
  refine called_drop h hm (fun i y x e => ?_)
  change _ - (↑(0:ℤ):ℝ) ≤ _
  simpa using (lt_of_not_ge fun v => not_le_of_gt zero_lt_one (d i e v)).le

theorem called_level (f : ∀ i, X.seq i ⟶ Y.seq i) (h : ∀ i, (f i).LevelId) :
    Called T f :=
  ⟨_,DWt.of_partial_id X.format Y.format (.const T Label.basic)
    (fun i y x => (h i y x).imp_right (fun ⟨hd,he⟩ => ⟨by simp [hd],he⟩))⟩

/-! ## Diagonal sums -/

variable {J : I → Type} [∀ i, Finite (J i)]
variable (S R : Panel C (T.reindex (Sigma.fst (β := J))))
variable (hc : Moderate T (fun i => Nat.card (J i)))

abbrev parts (i : I) (j : J i) := S.seq ⟨i,j⟩

abbrev sigma (hc : Moderate T (fun i => Nat.card (J i))) :=
  of T (fun i => .sigma (S.parts i)) (Format.sigma S.format hc)

abbrev select (j : ∀ i, J i) : Panel C T :=
  (pull (fun i => ⟨i,j i⟩)).obj S

def wire (j : ∀ i, J i) : S.select j ⟶ S.sigma hc :=
  enter (fun i => DSeq.σι (S.parts i) (j i))
    (by apply called_level (X := S.select j) (Y := S.sigma hc); intro i; exact Mat.levelId_inj (S.parts i) (j i))

def tap (j : ∀ i, J i) : S.sigma hc ⟶ S.select j :=
  enter (fun i => DSeq.σπ (S.parts i) (j i))
    (by apply called_level (Y := S.select j) (X := S.sigma hc); intro i; exact Mat.levelId_proj (S.parts i) (j i))

variable {S R} {l : I → Label} {w : I → ℝ} (hl : Regular T l)

abbrev common (l : I → Label) (w : I → ℝ) (f : S ⟶ R) :=
  PWt (fun p => T p.1) (fun p => l p.1) (fun p => w p.1) f.mat

include hc hl in
theorem blocks {f : S ⟶ R} (hf : common l w f) :
    PWt T l w (fun i => Mat.blocks (fun j => f.mat ⟨i,j⟩)) := by
  refine ⟨(S.sigma hc).format,(R.sigma hc).format,hl,?_⟩
  refine WSys.Good.of_support (fun e : MEntry S.seq R.seq =>
    ⟨e.i.1, ⟨e.i.2,e.x⟩, ⟨e.i.2,e.y⟩⟩) ?_ ?_
  · rintro ⟨i,⟨j,x⟩,⟨k,y⟩⟩ ne
    obtain rfl|h := eq_or_ne k j
    · exact ⟨⟨⟨i,k⟩,x,y⟩,rfl⟩
    · exact False.elim (ne (Mat.blocks_ne _ h))
  · exact hf.entries.congr (fun _ => by symm; exact Mat.blocks_self ..)


def Common (f : S ⟶ R) : Prop :=
  ∃ l, Regular T l ∧ common l 0 f

variable {f : S ⟶ R} (hf : Common f)

def diag : S.sigma hc ⟶ R.sigma hc :=
  mkHom _ (blocks hc hf.choose_spec.1 hf.choose_spec.2)

include hl in
theorem diag_weight (h : common l w f) : PWt T l w (diag hc hf).mat :=
  blocks hc hl h

theorem diag_mat (i) :
    (diag hc hf).mat i = Mat.blocks (fun j => f.mat ⟨i,j⟩) := rfl

theorem diag_support {i y x} (h : (diag hc hf).mat i y x ≠ 0) :
    y.1 = x.1 :=
  by_contra fun n => h (by rw [diag_mat]; exact Mat.blocks_ne _ n)

variable (j : ∀ i, J i)

theorem wire_mat (i) : (S.wire hc j).mat i = Mat.inj (S.parts i) (j i) := rfl
theorem tap_mat (i) : (S.tap hc j).mat i = Mat.proj (S.parts i) (j i) := rfl

abbrev chooseMap (f : S ⟶ R) : S.select j ⟶ R.select j :=
  (pull (fun i => ⟨i,j i⟩)).map f

@[reassoc]
theorem wire_diag :
    S.wire hc j ≫ diag hc hf = chooseMap j f ≫ R.wire hc j := by
  refine mat_ext (fun i y x => ?_)
  rw [comp_mat,wire_mat,diag_mat,comp_mat,wire_mat,Mat.inj_comp_apply]
  obtain ⟨k,y⟩ := y
  obtain rfl|h := eq_or_ne k (j i)
  · rw [Mat.blocks_self]
    symm
    exact Mat.comp_inj_apply (R.parts i) (j i) (f.mat ⟨_,_⟩) y x
  · rw [Mat.blocks_ne _ h]
    symm
    exact Mat.comp_inj_apply_ne (R.parts i) _ _ _ h

@[reassoc]
theorem diag_tap :
    diag hc hf ≫ R.tap hc j = S.tap hc j ≫ chooseMap j f := by
  refine mat_ext (fun i y x => ?_)
  rw [comp_mat,tap_mat,diag_mat,comp_mat,tap_mat,Mat.comp_proj_apply]
  obtain ⟨k,x⟩ := x
  obtain rfl|h := eq_or_ne k (j i)
  · rw [Mat.blocks_self]
    symm
    exact Mat.proj_comp_apply (S.parts i) (j i) (f.mat ⟨_,_⟩) y x
  · rw [Mat.blocks_ne _ h.symm]
    symm
    exact Mat.proj_comp_apply_ne (S.parts i) _ _ _ h

theorem wire_ext {f g : S.sigma hc ⟶ X}
    (hne : ∀ i, Nonempty (J i))
    (h : ∀ j, S.wire hc j ≫ f = S.wire hc j ≫ g) : f = g := by
  classical
  refine mat_ext (fun i y x => ?_)
  obtain ⟨j,x⟩ := x
  obtain ⟨k,rfl⟩ : ∃ k : ∀ i, J i, k i = j :=
    ⟨Function.update (fun i => (hne i).some) i j, Function.update_self ..⟩
  have e := congrArg (fun a => Hom.mat a i y x) (h k)
  rw [comp_mat,wire_mat,Mat.inj_comp_apply,comp_mat,wire_mat,Mat.inj_comp_apply] at e
  exact e

theorem diag_comm (hne : ∀ i, Nonempty (J i))
    {s : S.sigma hc ⟶ X} {r : R.sigma hc ⟶ Y} {g : X ⟶ Y}
    (h : ∀ j, chooseMap j f ≫ R.wire hc j ≫ r = S.wire hc j ≫ s ≫ g) :
    diag hc hf ≫ r = s ≫ g := by
  apply wire_ext _ hne
  intro j
  rw [wire_diag_assoc,h]

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Transfer
