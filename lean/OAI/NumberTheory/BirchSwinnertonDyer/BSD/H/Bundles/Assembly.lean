module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Refs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Ready
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic

/-!
# Homogeneous to heterogeneous: specification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open H2
open _root_.CategoryTheory CategoryTheory MonoidalCategory

variable {P : Places} {R : Rig} (S : HSystem P R)
open SharedCat Limits Opposite Functor.Monoidal

/-- Generation by noninteracting sums and subquotients. -/
def SplitGenerates {G : Type} [SmallCategory G] [Abelian G] (E : Rᵒᵖ ⥤ G) : Prop :=
  ∀ p : G → Prop,
    (∀ A : R, p (E.obj (op A))) →
    (∀ {X Y Z : G} (s : SumFrame X Y Z),
      (∀ u : Subobject Z, u.MapsTo (s.fst ≫ s.inl) u) → p X → p Y → p Z) →
    (∀ {X Y Z : G} (i : Y ⟶ X) (q : Y ⟶ Z), Mono i → Epi q → p X → p Z) →
    ∀ X, p X

/-- The output of the assembly theorem. Heterogeneous rig in primal orientation,
with an actual tensor category realizing the cuts, and decorated scheme ready for
extension. On the homogeneous arrays, cuts are identified exactly. -/
structure Assembly where
  C : Type
  [catC : SmallCategory C]
  [preadd : Preadditive C]
  [sums : HasBinaryBiproducts C]
  [monC : MonoidalCategory C]
  [symC : SymmetricCategory C]
  [monAdd : MonoidalPreadditive C]

  ι : Rᵒᵖ ⥤ C
  [addι : ι.Additive]
  [braidι : ι.Braided]

  G : Type
  [catG : SmallCategory G]
  [ab : Abelian G]
  [lenG : Length G]
  [complete : Length.Complete G]
  [monG : MonoidalCategory G]
  [symG : SymmetricCategory G]
  [tex : TensorExact G]
  [mult : Length.Multiplicative G]

  F : C ⥤ G
  [addF : F.Additive]
  [braidF : F.Braided]
  generates : SplitGenerates (ι ⋙ F)

  D : Decoration C
  s : Scheme D F
  ready : Ready s
  mark {A} : Refs S A → D.Mark (ι.obj (op A))
  mark_zero (A : R) : mark (0 : Refs S A) = ready.base _
  shear {A B} (z : Refs S A) (w : Refs S B) (f : A ⟶ B) (h : (Refs.pred S).carry z f w) :
    D.Structural (D.add (mark z) (mark w)) (D.add (mark z) (mark w))
      (Biprod.unipotentLower (ι.map f.op))
  tensor {A B} (z : Refs S A) (w : Refs S B) :
    D.Structural (D.mul (mark z) (mark w)) (mark (z.ten w)) (μIso ι (op A) (op B))
  unit : D.Structural D.one (mark (0 : Refs S (𝟙_ R))) (εIso ι)

  cut {A} : Inds (S.gen.pt A) ≃ Subobject (F.obj (ι.obj (op A)))
  carry_iff {A B} (x : Inds (S.gen.pt A)) (f : A ⟶ B) (y : Inds (S.gen.pt B)) :
    Raw.Carry x.val f y.val ↔ (cut y).MapsTo (F.map (ι.map f.op)) (cut x)
  size_cut {A} (x : Inds (S.gen.pt A)) :
    size (cut x) = wt A * (1 - vol x.val)
  cut_left {A} (x : Inds (S.gen.pt A)) (B : R)
      (y : Inds (S.gen.pt (A ⊗ B))) (e : y.val = x.val ⊗ₛ 0) :
    cut y = (leftCut F (ι.obj (op B)) (cut x)).push
      (F.map (μIso ι (op A) (op B)).hom)
  cut_right (A : R) {B} (x : Inds (S.gen.pt B))
      (y : Inds (S.gen.pt (A ⊗ B))) (e : y.val = 0 ⊗ₛ x.val) :
    cut y = (rightCut F (ι.obj (op A)) (cut x)).push
      (F.map (μIso ι (op A) (op B)).hom)

  rat_cut {A} (z : Refs S A) (x : Inds (S.gen.pt A)) :
    (s.degree (mark z)).Rat (cut x) ↔ S.h x.val ≠ ⊤
  degree_cut {A} (z : Refs S A) (x : Inds (S.gen.pt A)) {r : ℝ} (hx : S.h x.val = ↑r) :
    s.degree (mark z) (cut x) =
      ↑(wt A * (-r + z.charge x.val - z.volume))

namespace Assembly

attribute [instance] catC preadd sums monC symC monAdd addι braidι catG ab lenG complete monG
  symG tex mult addF braidF

variable {S} (a : Assembly S) {A B : R}

/-- Realization of the homogeneous arrays in primal orientation. -/
abbrev E : Rᵒᵖ ⥤ a.G := a.ι ⋙ a.F

lemma cut_le_cut (x y : Inds (S.gen.pt A)) :
    a.cut x ≤ a.cut y ↔ y.val ≤ x.val := by
  rw [← Raw.carry_id, a.carry_iff y _ x]
  rw [op_id, a.ι.map_id, a.F.map_id, Subobject.MapsTo.id_iff]

lemma cut_zero (x : Inds (S.gen.pt A)) (e : x.val = 0) : a.cut x = ⊤ := by
  refine eq_top_iff.mpr ?_
  obtain ⟨y, hy⟩ := (a.cut (A := A)).surjective ⊤
  rw [← hy, cut_le_cut, e]
  exact y.isInd.nonneg

lemma cut_one (x : Inds (S.gen.pt A)) (e : x.val = shift 1 0) : a.cut x = ⊥ := by
  refine eq_bot_iff.mpr ?_
  obtain ⟨y, hy⟩ := (a.cut (A := A)).surjective ⊥
  rw [← hy, cut_le_cut, e]
  exact y.isInd.le

lemma cut_inf (x y z : Inds (S.gen.pt A)) (e : z.val = x.val ⊓ y.val) :
    a.cut z = a.cut x ⊔ a.cut y := by
  apply eq_of_forall_ge_iff
  intro u
  obtain ⟨w,rfl⟩ := a.cut.surjective u
  rw [sup_le_iff, cut_le_cut, cut_le_cut, cut_le_cut, e, le_inf_iff]

lemma cut_sup (x y z : Inds (S.gen.pt A)) (e : z.val = x.val ⊔ y.val) :
    a.cut z = a.cut x ⊓ a.cut y := by
  apply eq_of_forall_le_iff
  intro u
  obtain ⟨w,rfl⟩ := a.cut.surjective u
  rw [le_inf_iff, cut_le_cut, cut_le_cut, cut_le_cut, e, sup_le_iff]

lemma cut_act (i : A ≅ B) (x : Inds (S.gen.pt A)) (y : Inds (S.gen.pt B))
    (e : y.val = i ◃ x.val) :
    a.cut y = (a.cut x).push (a.F.map (a.ι.map i.inv.op)) := by
  have hh : (a.cut y).MapsTo (a.F.map (a.ι.map i.hom.op)) (a.cut x) :=
    (a.carry_iff ..).mp (by rw [e]; exact (Raw.trans ..).hom)
  apply le_antisymm
  · refine le_trans ?_ (Subobject.push_mono _ hh.push_le)
    rw [← Subobject.push_comp, ← a.F.map_comp, ← a.ι.map_comp, ← op_comp,
      i.inv_hom_id, op_id, a.ι.map_id, a.F.map_id, Subobject.push_id]
  · exact ((a.carry_iff y i.inv x).mp (by rw [e]; exact (Raw.trans ..).inv)).push_le

lemma cut_blk {T : R} (d : SumFrame A B T) (x : Inds (S.gen.pt A))
    (y : Inds (S.gen.pt B)) (z : Inds (S.gen.pt T)) (e : z.val = d⟬x.val, y.val⟭) :
    a.cut z = (a.cut x).push (a.F.map (a.ι.map d.fst.op)) ⊔
      (a.cut y).push (a.F.map (a.ι.map d.snd.op)) := by
  have h : S.gen.pred.Split d x.val y.val z.val := e.symm ▸ Raw.split ..
  refine le_antisymm ?_ (sup_le ((a.carry_iff z d.fst x).mp h.fst).push_le
    ((a.carry_iff z d.snd y).mp h.snd).push_le)
  rw [← Subobject.MapsTo.id_iff, ← a.F.map_id, ← a.ι.map_id, ← op_id, ← d.total, op_add,
    a.ι.map_add, a.F.map_add, op_comp, op_comp, a.ι.map_comp, a.ι.map_comp,
    a.F.map_comp, a.F.map_comp]
  exact (((a.carry_iff ..).mp h.inl).comp (show Subobject.MapsTo .. from le_sup_left)).add
    (((a.carry_iff ..).mp h.inr).comp (show Subobject.MapsTo .. from le_sup_right))

private lemma zero_ind : IsInd (0 : S.gen.pt A) :=
  ⟨le_rfl, le_shift_self zero_le_one _, by simp⟩

lemma len_F (A : R) : len (a.F.obj (a.ι.obj (op A))) = wt A := by
  let x : Inds (S.gen.pt A) := ⟨0, zero_ind⟩
  have hx : x.val = 0 := rfl
  rw [← size_top, ← a.cut_zero x hx, size_cut, hx, vol_zero, sub_zero, mul_one]

lemma degree_top (z : Refs S A) :
    a.s.degree (a.mark z) ⊤ = ↑(wt A * -z.volume) := by
  let x : Inds (S.gen.pt A) := ⟨0, zero_ind⟩
  have hx : x.val = 0 := rfl
  rw [← a.cut_zero x hx, a.degree_cut (r := 0), hx, Refs.charge_zero]
  · simp
  · rw [hx, HSystem.h_zero, WithTop.coe_zero]

lemma degree_zero (x : Inds (S.gen.pt A)) {r : ℝ} (hx : S.h x.val = ↑r) :
    a.s.degree (a.mark 0) (a.cut x) = ↑(wt A * -r) := by
  rw [degree_cut _ _ _ hx]
  simp

lemma degree_vs_zero (z : Refs S A) (x : Inds (S.gen.pt A)) :
    a.s.degree (a.mark z) (a.cut x) = a.s.degree (a.mark 0) (a.cut x) +
      ↑(wt A * (z.charge x.val - z.volume)) := by
  cases e : S.h x.val with
  | top =>
    have h (u : Refs S A) : a.s.degree (a.mark u) (a.cut x) = ⊥ :=
      not_ne_iff.mp (fun hu => (a.rat_cut u x).mp hu e)
    simp only [h, WithBot.bot_add]
  | coe r =>
    rw [a.degree_cut z x e, a.degree_zero x e, ← WithBot.coe_add]
    congr 1
    ring

end Assembly

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
