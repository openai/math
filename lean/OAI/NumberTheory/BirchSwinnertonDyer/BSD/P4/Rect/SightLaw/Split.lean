module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Tiles
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Splitting projections

For a quotient of a plate, descent of the little idempotents
“restrict to any subplate; pad by zero” can be tested just on cuts
by half-spaces. Apply to the quotient `skim` to an interval step.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

noncomputable section

namespace BSD.P4.Rect

namespace SightLaw

variable {p : Cfg} {C : Type*} [Category* C] [Preadditive C]
  {X : Sight p C} (h : SightLaw X)
  {A B D E : Plate}

private lemma lr_set (A : Plate) {i} (hi : i ∈ A.face) (c) :
    Disjoint (A.left i c).set (A.right i c).set := by
  rw [A.left_set hi, A.right_set hi]
  exact Set.disjoint_left.mpr fun u l r => not_lt.mpr r.2 (show u i < c from l.2)

lemma act_inset_add (A : Plate) {i} (hi : i ∈ A.face) (c) :
    X.act (A.le_left i c) ≫ h.inset (A.le_left i c) rfl +
      X.act (A.le_right i c) ≫ h.inset (A.le_right i c) rfl = 𝟙 _ := by
  apply (h.cell_split A i hi c).joint
  · rw [Preadditive.add_comp, Category.id_comp, Category.assoc, h.inset_act,
      Category.comp_id, Category.assoc, h.inset_act_off _ _ _ (lr_set A hi c).symm, comp_zero,
      add_zero]
  · rw [Preadditive.add_comp, Category.id_comp, Category.assoc,
      h.inset_act_off _ _ _ (lr_set A hi c), comp_zero, zero_add, Category.assoc, h.inset_act,
      Category.comp_id]

private abbrev flag (ab : A ≤ B) (e : A.face = B.face) :=
  X.act ab ≫ h.inset ab e

private lemma flag_self (A : Plate) : h.flag (le_refl A) rfl = 𝟙 _ := by
  rw [flag, h.act_id, Category.id_comp, h.inset_id]

private lemma flag_mul (ab : A ≤ B) (e : A.face = B.face) (ad : A ≤ D)
    (e' : A.face = D.face) (be : B ≤ E) (de : D ≤ E) (e'' : A.face = E.face)
    (meet : E.set = B.set ∩ D.set) :
    h.flag ab e ≫ h.flag ad e' = h.flag (ab.trans be) e'' := by
  rw [flag, flag, flag, Category.assoc, h.inset_act_inter_assoc ab e ad de
    (e'.symm.trans e'') be meet, h.inset_inset, ← Category.assoc, h.act_act]

private lemma flag_set (ab : A ≤ B) (e : A.face = B.face) (ad : A ≤ D)
    (e' : A.face = D.face) (eq : B.set = D.set) :
    h.flag ab e = h.flag ad e' := by
  unfold flag
  apply h.joint (.boundary e.ge)
  intro Z az _ l g
  rw [Category.assoc, Category.assoc]
  rcases g with bz | dis
  · have dz : D ≤ Z := Plate.le_of_set (e' ▸ az.1) l (eq ▸ Plate.set_anti bz)
    rw [h.inset_act_on _ _ _ bz, h.inset_act_on _ _ _ dz, h.act_act, h.act_act]
  · rw [h.inset_act_off _ _ _ dis, h.inset_act_off _ _ _ (eq ▸ dis), comp_zero, comp_zero]

variable {Z : C} (q : X.cell A ⟶ Z)

/-- Test just a left-hand projector at an arbitrary cut.
Its effectiveness is specified on the two half-plates. -/
def CutTest : Prop :=
  ∀ (i) (_ : i ∈ A.face) (c), ∃ (p : X.cell A ⟶ X.cell A) (k : Z ⟶ Z),
    q ≫ k = p ≫ q ∧
    p ≫ X.act (A.le_left i c) = X.act (A.le_left i c) ∧
    p ≫ X.act (A.le_right i c) = 0

private def Keeps (ab : A ≤ B) (e : A.face = B.face) : Prop :=
  ∃ k, q ≫ k = h.flag ab e ≫ q

private lemma keeps_mul (ab : A ≤ B) (e : A.face = B.face) (ad : A ≤ D)
    (e' : A.face = D.face) (be : B ≤ E) (de : D ≤ E) (e'' : A.face = E.face)
    (meet : E.set = B.set ∩ D.set)
    (u : h.Keeps q ab e) (v : h.Keeps q ad e') :
    h.Keeps q (ab.trans be) e'' := by
  obtain ⟨k, hk⟩ := u
  obtain ⟨j, hj⟩ := v
  exact ⟨k ≫ j, by rw [← Category.assoc, hk, Category.assoc, hj, ← Category.assoc,
    h.flag_mul ab e ad e' be de e'' meet]⟩

private lemma keeps_cut (t : CutTest q) (ab : A ≤ B) (e : A.face = B.face)
    (u : h.Keeps q ab e) {i} (hi : i ∈ A.face) (c) :
    h.Keeps q (ab.trans (B.le_left i c)) e ∧ h.Keeps q (ab.trans (B.le_right i c)) e := by
  obtain ⟨p, k, hk, l, r⟩ := t i hi c
  have pe : p = h.flag (A.le_left i c) rfl := by
    apply (h.cell_split A _ hi c).joint
    · rw [l, flag, Category.assoc, h.inset_act, Category.comp_id]
    · rw [r, flag, Category.assoc, h.inset_act_off _ _ _ (lr_set A hi c), comp_zero]
  rw [pe] at hk
  constructor
  · refine h.keeps_mul q ab e (A.le_left i c) rfl (B.le_left i c) (Plate.left_le_left ab hi c)
      e ?_ u ⟨k, hk⟩
    rw [A.left_set hi, B.left_set (ab.1 hi), ← Set.inter_assoc,
      Set.inter_eq_self_of_subset_left (Plate.set_anti ab)]
  · refine h.keeps_mul q ab e (A.le_right i c) rfl (B.le_right i c) (Plate.right_le_right ab hi c)
      e ?_ u ⟨𝟙 _ - k, ?_⟩
    · rw [A.right_set hi, B.right_set (ab.1 hi), ← Set.inter_assoc,
        Set.inter_eq_self_of_subset_left (Plate.set_anti ab)]
    · rw [Preadditive.comp_sub, Category.comp_id, hk, sub_eq_iff_eq_add',
        ← Preadditive.add_comp, flag, flag, h.act_inset_add _ hi _, Category.id_comp]

private lemma keeps_many (t : CutTest q) (B : Plate) (s : Finset ℝ) (hs : s ⊆ A.face) :
    ∃ (D : Plate) (ad : A ≤ D) (e : A.face = D.face), h.Keeps q ad e ∧
      D.set = A.set ∩ {x | ∀ i ∈ s, x i ∈ (B.slab i).set} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨A, le_rfl, rfl, ⟨𝟙 _, by rw [Category.comp_id, h.flag_self, Category.id_comp]⟩,
      by simp⟩
  | @insert i s _ ih =>
    obtain ⟨hi, hs⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨D, ad, e, u, eq⟩ := ih hs
    have v := (h.keeps_cut q t ad e u hi (B.slab i).lo).2
    have w := (h.keeps_cut q t _ _ v hi (B.slab i).hi).1
    refine ⟨_, _, _, w, ?_⟩
    rw [(D.right i _).left_set (ad.1 hi), D.right_set (ad.1 hi), eq]
    ext x
    simp only [Set.mem_inter_iff, _root_.Set.mem_ofPred_eq, Finset.forall_mem_insert]
    constructor
    · exact fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, ⟨c, d⟩, b⟩
    · exact fun ⟨a, ⟨c, d⟩, b⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩

lemma cut_test_split (t : CutTest q) (ab : A ≤ B) (e : A.face = B.face) :
    ∃ k, q ≫ k = X.act ab ≫ h.inset ab e ≫ q := by
  obtain ⟨D, ad, e', ⟨k, hk⟩, eq⟩ := h.keeps_many q t B B.face e.ge
  have d : D.set = B.set := eq.trans (Set.inter_eq_self_of_subset_right (Plate.set_anti ab))
  rw [h.flag_set ad e' ab e d] at hk
  exact ⟨k, hk.trans (Category.assoc ..)⟩

lemma map_inset {C' : Type*} [Category* C'] [Preadditive C']
    (F : C ⥤ C') [F.PreservesZeroMorphisms]
    (k : SightLaw (X.post F)) (ab : A ≤ B) (e : A.face = B.face) :
    F.map (h.inset ab e) = k.inset ab e := by
  apply k.joint_boundary ab e
  · rw [k.inset_act]
    exact (F.map_comp _ _).symm.trans ((congrArg F.map (h.inset_act ab e)).trans (F.map_id _))
  · intro D ad _ d
    rw [k.inset_act_off _ _ _ d]
    exact (F.map_comp _ _).symm.trans ((congrArg F.map (h.inset_act_off ab e ad d)).trans
      (F.map_zero _ _))

end SightLaw

end BSD.P4.Rect

end
end OAI.NumberTheory.BirchSwinnertonDyer
