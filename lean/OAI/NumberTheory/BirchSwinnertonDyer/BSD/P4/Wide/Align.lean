module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Splitting.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.CoordsConstruction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4.Wide

universe w u
variable {C : Type u} [Category.{w} C] [Preadditive C]

/-!
## Another split three-by-three calculation

Rows are split; columns are complexes (for applications). A split left
column lets us make row splittings compatible with vertical maps.
If also right column splits, now middle splits (direct sum).
We only need the bottom two rows for the epic variant.
-/

namespace Splitting
open Preadditive

variable {A₁ A₂ A₃ B₁ B₂ B₃ D₁ D₂ D₃ : C}
variable {i₁ : A₁ ⟶ B₁} {i₂ : A₂ ⟶ B₂} {i₃ : A₃ ⟶ B₃}
variable {p₁ : B₁ ⟶ D₁} {p₂ : B₂ ⟶ D₂} {p₃ : B₃ ⟶ D₃}
variable {a : A₁ ⟶ A₂} {b : B₁ ⟶ B₂} {d : D₁ ⟶ D₂}
variable {m : A₂ ⟶ A₃} {n : B₂ ⟶ B₃} {q : D₂ ⟶ D₃}

structure Aligned (t : Splitting i₁ p₁) (u : Splitting i₂ p₂)
    (a : A₁ ⟶ A₂) (b : B₁ ⟶ B₂) (d : D₁ ⟶ D₂) : Prop where
  i : i₁ ≫ b = a ≫ i₂
  p : p₁ ≫ d = b ≫ p₂
  r : t.r ≫ a = b ≫ u.r

attribute [reassoc] Aligned.i Aligned.p Aligned.r

@[reassoc]
theorem Aligned.s {t : Splitting i₁ p₁} {u : Splitting i₂ p₂} (h : t.Aligned u a b d) :
    t.s ≫ b = d ≫ u.s := by
  have := u.into (t.s ≫ b)
  rwa [Category.assoc, Category.assoc, ← h.r_assoc, t.s_r_assoc, Limits.zero_comp, zero_add,
    ← h.p_assoc, t.s_p_assoc, eq_comm] at this

variable (t : Splitting i₁ p₁) (u : Splitting i₂ p₂) (v : Splitting i₃ p₃)

/-- Replace retraction, correcting section. -/
def correct (R : B₁ ⟶ A₁) (h : i₁ ≫ R = 𝟙 A₁) : Splitting i₁ p₁ where
  r := R
  s := t.s - t.s ≫ R ≫ i₁
  zero := t.zero
  i_r := h
  s_p := by simp [sub_comp,t.zero,t.s_p]
  total := by
    have := t.out (R ≫ i₁)
    rw [reassoc_of% h] at this
    rw [comp_sub, ← t.total]
    rw [← add_sub_assoc, sub_eq_iff_eq_add, add_right_comm (t.r ≫ i₁), this]

/-- Correct middle row by lifting discrepancy via section from left column. -/
def align₂ (F : SplitEpi m) (hm : i₂ ≫ n = m ≫ i₃) : Splitting i₂ p₂ :=
  u.correct (u.r + (n ≫ v.r - u.r ≫ m) ≫ F.section_) <| by
    rw [comp_add, u.i_r, ← Category.assoc, comp_sub, reassoc_of% hm, v.i_r, Category.comp_id,
      u.i_r_assoc, sub_self, Limits.zero_comp, add_zero]

lemma aligned₂ (F : SplitEpi m) (hm : i₂ ≫ n = m ≫ i₃) (hq : p₂ ≫ q = n ≫ p₃) :
    (align₂ u v F hm).Aligned v m n q := by
  refine ⟨hm, hq, ?_⟩
  change (u.r + (_ - _) ≫ F.section_) ≫ m = _
  rw [add_comp, Category.assoc, F.id, Category.comp_id]
  abel

/-- Correct top row. As in `align₂`, correct the retraction using the left
column’s contraction. This leaves the bottom retraction unchanged.
See `aligned₁` for compatibility of the two corrected splittings. -/
def align₁ (F : Splitting a m) (ha : i₁ ≫ b = a ≫ i₂) : Splitting i₁ p₁ :=
  t.correct (b ≫ u.r ≫ F.r) (by rw [reassoc_of% ha, u.i_r_assoc, F.i_r])

lemma aligned₁ (F : Splitting a m) (hz : b ≫ n = 0)
    (ha : i₁ ≫ b = a ≫ i₂) (hm : i₂ ≫ n = m ≫ i₃) (hd : p₁ ≫ d = b ≫ p₂) :
    (align₁ t u F ha).Aligned (align₂ u v F.right hm) a b d := by
  refine ⟨ha, hd, ?_⟩
  change (b ≫ u.r ≫ F.r) ≫ _ = b ≫ (u.r + (_ - _) ≫ F.s)
  rw [comp_add, ← Category.assoc b (_ - _), comp_sub, reassoc_of% hz,
    Limits.zero_comp, zero_sub, neg_comp, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  simpa only [Category.assoc] using F.into (b ≫ u.r)

variable {t u v}

def Aligned.middleEpic (h : u.Aligned v m n q) (F : SplitEpi m) (G : SplitEpi q) : SplitEpi n where
  section_ := v.r ≫ F.section_ ≫ i₂ + p₃ ≫ G.section_ ≫ u.s
  id := by simp [add_comp,h.i,h.s,F.id_assoc,G.id_assoc,v.total]

def Aligned.middle (ha : t.Aligned u a b d) (hm : u.Aligned v m n q)
    (F : Splitting a m) (G : Splitting d q) : Splitting b n where
  s := (hm.middleEpic F.right G.right).section_
  r := u.r ≫ F.r ≫ i₁ + p₂ ≫ G.r ≫ t.s
  zero := by
    rw [← t.out (b ≫ n)]
    simp [ha.i_assoc,hm.i,F.zero_assoc,ha.s_assoc,hm.s,G.zero_assoc]
  s_p := SplitEpi.id _
  i_r := by rw [comp_add, ← ha.r_assoc, ← ha.p_assoc, F.i_r_assoc, G.i_r_assoc, t.total]
  total := by
    change _ + n ≫ (v.r ≫ F.s ≫ i₂ + _ ≫ G.s ≫ u.s) = _
    simp only [add_comp,comp_add,Category.assoc,ha.i,ha.s,← hm.r_assoc,← hm.p_assoc]
    rw [add_add_add_comm, ← comp_add, ← comp_add, F.out, G.out, u.total]

@[reassoc]
lemma Aligned.middleEpic_p (h : u.Aligned v m n q) (F : SplitEpi m) (G : SplitEpi q) :
    (h.middleEpic F G).section_ ≫ p₂ = p₃ ≫ G.section_ := by
  simp [middleEpic,add_comp,u.zero,u.s_p]

@[reassoc]
lemma Aligned.middle_r_p (ha : t.Aligned u a b d) (hm : u.Aligned v m n q)
    (F : Splitting a m) (G : Splitting d q) :
    (ha.middle hm F G).r ≫ p₁ = p₂ ≫ G.r := by simp [middle,add_comp,t.zero,t.s_p]

end Splitting

/-! ## Aligned frames give diagonal maps of Laurent lists -/

namespace Band
open BSD.Bound BSD.Depth BSD.Depth.DSeq
variable {X Y : Band C} {f : X ⟶ Y}

namespace Hom.Fits

abbrev same (h : f.Fits 1) (k l : ℝ) : X.B k l ⟶ Y.B k l := f.app (h.refl k) (h.refl l)

@[reassoc] lemma tr_same (h : f.Fits 1) {k k' l l' : ℝ} (a : k' ≤ k) (b : l' ≤ l) :
    X.tr a b ≫ h.same _ _ = h.same _ _ ≫ Y.tr a b := by rw [same,same,tr_app,app_tr]

def Follows (h : f.Fits 1) (F : X.Frame) (G : Y.Frame) : Prop :=
  ∀ {k l m : ℝ} (a : k ≤ l) (b : l ≤ m),
    (F.split a b).Aligned (G.split a b) (h.same l m) (h.same k m) (h.same k l)

abbrev unit (h : f.Fits 1) (i : ℤ) : X.LA.obj i ⟶ Y.LA.obj i := h.same _ _

namespace Follows
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Tree
variable {h : f.Fits 1} {F : X.Frame} {G : Y.Frame} (s : h.Follows F G)
include s

lemma extend_same {a x m b : ℝ} (u : a ≤ x) (v : x ≤ m) (w : m ≤ b) :
    extend F u v w ≫ h.same x b = h.same x m ≫ extend G u v w := by
  simp only [extend, Category.assoc]
  rw [(s u (v.trans w)).r, (s (u.trans v) w).s_assoc, tr_same_assoc]

@[reassoc] lemma liftUp_same (i : ℤ) (n : ℕ) :
    liftUp F i n ≫ h.same _ _ = h.unit i ≫ liftUp G i n := by
  induction n with
  | zero => erw [liftUp,liftUp,Category.id_comp,Category.comp_id]
  | succ n ih => rw [liftUp,liftUp,Category.assoc,forward,s.extend_same,reassoc_of% ih]; rfl

@[reassoc] lemma vector_same (i l : ℤ) :
    vector F i l ≫ h.same _ _ = h.unit i ≫ vector G i l := by
  rw [vector,vector,Category.assoc,tr_same,s.liftUp_same_assoc]

lemma insert_same (k l i : ℤ) :
    Tree.insert F k l i ≫ h.same _ _ = h.unit i ≫ Tree.insert G k l i := by
  unfold Tree.insert
  split
  · rw [Category.assoc,tr_same,s.vector_same_assoc]
  · simp

variable [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]

lemma laurent_eq :
    f.laurent (coordinates F) (coordinates G) = diag h.unit := by
  have hd : DSeq.Hom.Drop (diag h.unit : X.LA ⟶ Y.LA) 0 := diag_drop _
  apply ιCore_ext; intro (i : ℤ)
  have hi := ιCore_allows (X:=X.LA) i
  refine (coordinates G).proj_ext (hi.comp ((h.refl i).laurent ..))
    (hi.comp (hd.allows (by simp))) fun l => ?_
  rw [Category.assoc, f.col_laurent_proj _ _ (h.refl i) (h.refl l) hi,
    ιCore_diag]
  change _ ≫ project _ _ _ ≫ coreMap (h.same _ _) = _ ≫ project _ _ _
  rw [ι_project_assoc, Category.assoc, ι_project, coreMap_comp, coreMap_comp, s.insert_same]

end Follows
end Hom.Fits
end Band

end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
