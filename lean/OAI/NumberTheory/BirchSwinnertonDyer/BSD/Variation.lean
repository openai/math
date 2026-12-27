module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Joint.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Ready
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthBasic
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Variation bound for degrees

* Increasing a mark can only increase degree *increments*. This
  follows using supermodularity for one pair of cuts, a split cut
  and its shear-translate; we see their intersection and sum via
  elementary predicate calculus.
* Given two marks, the first tensored with a suitable unit-mark is
  below the second (using the right unitor). It follows via the
  rectangle formula that the change in increments is bounded,
  even after tensoring in *any* other mark.
* Also here we give the decoration of a seed and scheme of a display
  (matching `Env` terminology).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

namespace BSD

namespace H2.Pred

variable {C : Type} [SmallCategory C] [Preadditive C]
  {X Y Z : C} {V : C → Type} [∀ A, PartialOrder (V A)] {P : Pred V}

lemma Split.shear {s : SumFrame X Y Z} {x y z} (h : P.Split s x y z)
    {f : X ⟶ Y} (k : P.carry x f y) :
    P.Trans z (s.shearIso f) z :=
  ⟨P.add (P.id z) (P.comp h.fst (P.comp k h.inr)),
    P.sub (P.id z) (P.comp h.fst (P.comp k h.inr))⟩

private lemma shear_lub {s : SumFrame X X Z} {x y a b a'} (le : y ≤ x)
    (h : P.Split s x y a) (t : P.Trans a (s.shearIso (𝟙 X)) a')
    (k : P.Split s x x b) (u : V Z) :
    b ≤ u ↔ a ≤ u ∧ a' ≤ u := by
  rw [← P.carry_id, ← P.carry_id, ← P.carry_id, t.carry_from,
    k.carry_from,h.carry_from,h.carry_from]
  simp only [Category.comp_id,SumFrame.inl_shearIso_hom,
    SumFrame.inr_shearIso_hom,Category.id_comp]
  constructor
  · rintro ⟨l,r⟩
    exact ⟨⟨l,P.left le r⟩,P.add l r,P.left le r⟩
  · rintro ⟨⟨l,_⟩,p,_⟩
    exact ⟨l,by simpa using P.sub p l⟩

private lemma shear_glb {s : SumFrame X X Z} {x y a b a'} (le : y ≤ x)
    (h : P.Split s x y a) (t : P.Trans a (s.shearIso (𝟙 X)) a')
    (k : P.Split s y y b) (u : V Z) :
    u ≤ b ↔ u ≤ a ∧ u ≤ a' := by
  rw [← P.carry_id, ← P.carry_id, ← P.carry_id, t.carry_into,
    k.carry_into,h.carry_into,h.carry_into]
  simp only [Category.id_comp,SumFrame.shearIso_inv_fst,
    SumFrame.shearIso_inv_snd,Category.comp_id]
  constructor
  · rintro ⟨l,r⟩
    exact ⟨⟨P.right l le,r⟩,P.right l le,P.sub r l⟩
  · rintro ⟨⟨_,r⟩,_,p⟩
    exact ⟨by simpa using P.sub r p,r⟩

end H2.Pred

namespace H.Bundles.Joint
open H2 SharedCat Opposite

variable {P : Places} {R : Rig} {S : HSystem P R} {p : Seed S}
  (g : Display p) {X Y Z : p.C} {A B : Rᵒᵖ}

namespace Display

lemma increment_mono {x y : p.Mark X} (h : x ≤ y) {a b} (le : a ≤ b)
    (ha : (g.deg x).Rat a) (hb : (g.deg x).Rat b) :
    (g.deg x).val b - (g.deg x).val a ≤ (g.deg y).val b - (g.deg y).val a := by
  let s := (BinSum.std X X).fixed
  obtain ⟨z,hz⟩ := p.flex.split s x y
  have u := hz.shear (p.m.carry_id.mpr h)
  obtain ⟨aa,haa⟩ := g.taut.exists_split s a a
  obtain ⟨ba,hba⟩ := g.taut.exists_split s b a
  obtain ⟨bb,hbb⟩ := g.taut.exists_split s b b
  obtain ⟨t,q⟩ : ∃ t, g.Pcut.Trans ba (s.shearIso (𝟙 X)) t := ⟨_,g.taut.trans_iff.mpr rfl⟩
  have hinf : ba ⊓ t = aa := eq_of_forall_le_iff (fun c =>
    le_inf_iff.trans (Pred.shear_glb (P := g.Pcut) le hba q haa c).symm)
  have hsup : ba ⊔ t = bb := eq_of_forall_ge_iff (fun c =>
    sup_le_iff.trans (Pred.shear_lub (P := g.Pcut) le hba q hbb c).symm)
  have d := (g.deg z).supermodular ba t
  rw [hinf,hsup,g.deg_trans u q,g.deg_split hz hba,g.deg_split hz haa,g.deg_split hz hbb,
    ← ha.coe,← hb.coe,← ((g.rat_iff x y a).mp ha).coe,
    ← ((g.rat_iff x y b).mp hb).coe] at d
  simp only [← WithBot.coe_add,WithBot.coe_le_coe] at d
  linarith

end Display

namespace Seed
open Functor.Monoidal _root_.Filter Filter

variable (p)

private lemma eventually_shift (X : p.C) (x y : p.Mark X) :
    ∀ᶠ v : M S (𝟙_ Rᵒᵖ) in atBot, ∀ u,
      p.m.carry u (εIso p.J).hom (p.mark.app v) →
      p.m.carry (p.mt.mul x u) (ρ_ X).hom y := by
  revert X
  refine p.induct _ ?_ ?_
  · intro A x y
    obtain ⟨z,rfl⟩ := p.mark.app.surjective x
    obtain ⟨w,rfl⟩ := p.mark.app.surjective y
    obtain ⟨v,h⟩ := Refs.exists_le_ten z w
    have c : (Mpred S).carry ((Mtensor S).mul z v) (ρ_ A).hom w :=
      (Refs.pred S).left h (Refs.trans (ρ_ A.unop) _).inv
    filter_upwards [eventually_le_atBot (α := M S (𝟙_ Rᵒᵖ)) v] with r hr
    intro u hu
    rw [Functor.LaxMonoidal.right_unitality]
    exact p.m.comp (p.mt.carry_left _
      (p.m.right hu (p.mark.app.monotone hr)))
      (p.m.comp (p.mt_spec.mul z v).hom ((p.mark.carry ..).mpr c))
  · intro _ _ _ s m _ l r x y
    obtain ⟨a,b,hx⟩ := m x
    obtain ⟨c,d,hy⟩ := m y
    filter_upwards [l a c,r b d] with v hl hr
    intro u hu
    rw [(p.mt.right hx u).carry_from, SumFrame.right_inl, SumFrame.right_inr,
      rightUnitor_naturality,rightUnitor_naturality]
    exact ⟨p.m.comp (hl u hu) hy.inl,p.m.comp (hr u hu) hy.inr⟩

lemma exists_shift {X : p.C} (x y : p.Mark X) :
    ∃ u, p.m.carry (p.mt.mul x u) (ρ_ X).hom y := by
  obtain ⟨v,h⟩ := (p.eventually_shift _ x y).exists
  obtain ⟨u,hu⟩ := p.flex.trans (εIso p.J).symm (p.mark.app v)
  exact ⟨u,h u hu.inv⟩

lemma pref_shift {H X : p.C} (z : p.Mark H) {x y : p.Mark X} {u}
    (h : p.m.carry (p.mt.mul x u) (ρ_ X).hom y) :
    p.m.carry (p.mt.mul (p.mt.mul z x) u) (ρ_ _).hom (p.mt.mul z y) := by
  have k := p.m.comp (p.mt.assoc z x u).hom (p.mt.carry_left z h)
  rwa [whiskerLeft_rightUnitor,Iso.hom_inv_id_assoc] at k

end Seed

namespace Display

private lemma val_shift {x t : p.Mark X} {u : p.Mark (𝟙_ _)}
    (h : p.m.Trans (p.mt.mul x u) (ρ_ _) t) {a} (ha : (g.deg x).Rat a) :
    (g.deg t).val a = (g.deg x).val a + size a * (g.deg u).val ⊤ := by
  have cell := ((g.pair ..).cell ha (g.deg u).rat_top).rect
  have top : g.right X (Y := 𝟙_ _) ⊤ = ⊤ := (g.pair ..).top
  have e : g.Pcut.Trans (g.left (𝟙_ _) a) (ρ_ _) a := by
    simpa only [tensor_one,left] using g.tensor.unit a
  rw [top, inf_top_eq,size_top,g.len_unit,mul_one,← g.deg_trans h e] at cell
  rw [Degree.val,cell]
  rfl

lemma increment_le {x y : p.Mark X} {u}
    (h : p.m.carry (p.mt.mul x u) (ρ_ X).hom y)
    {a b} (le : a ≤ b) (ha : (g.deg x).Rat a) (hb : (g.deg x).Rat b) :
    (g.deg x).val b - (g.deg x).val a - ((g.deg y).val b - (g.deg y).val a)
      ≤ -(g.deg u).val ⊤ * (size b - size a) := by
  obtain ⟨t,k⟩ := p.flex.trans (ρ_ _) (p.mt.mul x u)
  have m : t ≤ y := by simpa using p.m.comp k.inv h
  have i := g.increment_mono m le ((g.rat_iff x t _).mp ha) ((g.rat_iff x t _).mp hb)
  rw [g.val_shift k ha,g.val_shift k hb] at i
  linarith

lemma variation (x y : p.Mark X) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ H (z : p.Mark H),
      (g.deg (p.mt.mul z x)).CostLe (g.deg (p.mt.mul z y)) c := by
  obtain ⟨u,h⟩ := p.exists_shift x y
  obtain ⟨v,k⟩ := p.exists_shift y x
  refine ⟨max 0 (max (-(g.deg u).val ⊤) (-(g.deg v).val ⊤)), le_max_left ..,
    fun H z => ⟨g.rat_iff _ _,?_⟩⟩
  intro a b le ha hb
  have dn := sub_nonneg.mpr (size_mono le)
  rw [abs_le',neg_sub]
  constructor
  · exact (g.increment_le (p.pref_shift z h) le ha hb).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left ..)) dn)
  · exact (g.increment_le (p.pref_shift z k) le ((g.rat_iff ..).mp ha) ((g.rat_iff ..).mp hb)).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right ..)) dn)

end Display

/-! ## The decoration and scheme -/

namespace Seed

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

variable (p)

def plus {X Y : p.C} (x : p.Mark X) (y : p.Mark Y) : p.Mark (X ⊞ Y) :=
  (p.flex.split (BinSum.std X Y).fixed x y).choose

variable {X Y Z : p.C}

lemma sp (x : p.Mark X) (y : p.Mark Y) :
    p.m.Split (BinSum.std X Y).fixed x y (p.plus x y) :=
  (p.flex.split _ _ _).choose_spec

lemma lift (x : p.Mark X) {y : p.Mark Y} {z : p.Mark Z} {i}
    (h : p.m.Trans y i z) :
    p.m.Trans (p.plus x y) (biprod.mapIso (Iso.refl _) i) (p.plus x z) := by
  have e := (p.sp _ _).trans (p.sp _ _) (p.m.trans_refl x) h
  rw [SumFrame.mapIso_eq (g := biprod.mapIso (Iso.refl _) i)] at e
  · exact e
  · simp [BinSum.std]
  · simp [BinSum.std]

lemma comm (x : p.Mark X) (y : p.Mark Y) :
    p.m.Trans (p.plus x y) (biprod.braiding _ _) (p.plus y x) := by
  have e := (p.sp x y).trans (p.sp y x).swap (p.m.trans_refl x) (p.m.trans_refl y)
  rw [SumFrame.mapIso_eq (g := biprod.braiding _ _)] at e
  · exact e
  · ext <;> simp [BinSum.std,SumFrame.swap]
  · ext <;> simp [BinSum.std,SumFrame.swap]

lemma assoc (x : p.Mark X) (y : p.Mark Y) (z : p.Mark Z) :
    p.m.Trans (p.plus (p.plus x y) z) (biprod.associator _ _ _) (p.plus x (p.plus y z)) := by
  constructor <;>
    simp only [(p.sp _ _).carry_from,(p.sp _ _).carry_into] <;>
    simp [BinSum.std]

lemma lower {x : p.Mark X} {y : p.Mark Y} {f} (h : p.m.carry y f x) :
    p.m.Trans (p.plus x y) (Biprod.unipotentLower f) (p.plus x y) := by
  constructor <;>
    simp only [(p.sp _ _).carry_from,(p.sp _ _).carry_into] <;>
    simp [BinSum.std,h]

lemma upper {x : p.Mark X} {y : p.Mark Y} {f} (h : p.m.carry x f y) :
    p.m.Trans (p.plus x y) (Biprod.unipotentUpper f) (p.plus x y) := by
  constructor <;>
    simp only [(p.sp _ _).carry_from,(p.sp _ _).carry_into] <;>
    simp [BinSum.std,h]

lemma distrib (x : p.Mark X) (y : p.Mark Y) (z : p.Mark Z) :
    p.m.Trans (p.mt.mul (p.plus x y) z) ((tensorRight Z).mapBiprod X Y)
      (p.plus (p.mt.mul x z) (p.mt.mul y z)) := by
  have e := (p.mt.right (p.sp x y) z).trans (p.sp _ _) (p.m.trans_refl _) (p.m.trans_refl _)
  erw [SumFrame.mapIso_eq (g := (tensorRight Z).mapBiprod X Y)] at e
  · exact e
  · erw [← Iso.eq_comp_inv, Iso.refl_hom, Category.id_comp, Functor.mapBiprod_inv]
    symm; exact biprod.inl_desc ..
  · erw [← Iso.eq_comp_inv, Iso.refl_hom, Category.id_comp, Functor.mapBiprod_inv]
    symm; exact biprod.inr_desc ..

lemma distrib_left (z : p.Mark Z) (x : p.Mark X) (y : p.Mark Y) :
    p.m.Trans (p.mt.mul z (p.plus x y)) ((tensorLeft Z).mapBiprod X Y)
      (p.plus (p.mt.mul z x) (p.mt.mul z y)) := by
  have e := (p.mt.left z (p.sp x y)).trans (p.sp _ _) (p.m.trans_refl _) (p.m.trans_refl _)
  erw [SumFrame.mapIso_eq (g := (tensorLeft Z).mapBiprod X Y)] at e
  · exact e
  · erw [← Iso.eq_comp_inv, Iso.refl_hom, Category.id_comp, Functor.mapBiprod_inv]
    symm; exact biprod.inl_desc ..
  · erw [← Iso.eq_comp_inv, Iso.refl_hom, Category.id_comp, Functor.mapBiprod_inv]
    symm; exact biprod.inr_desc ..

def decor : Decoration p.C where
  Mark := p.Mark
  add := p.plus
  mul := p.mt.mul
  one := p.mt.one
  Structural x y i := p.m.Trans x i y
  refl := p.m.trans_refl
  lift := p.lift
  comm := p.comm
  assoc := p.assoc
  shear x := p.upper (p.m.id x)
  left := p.mt.unit'
  right := p.mt.unit
  braid := p.mt.braid
  alpha := p.mt.assoc
  distrib := p.distrib

end Seed

namespace Display

def scheme : Scheme p.decor g.F where
  degree := g.deg
  sum x y _ _ :=
    g.deg_split (p.sp x y) (g.taut.split_iff.mpr rfl)
  invariant h _ := g.deg_trans h (g.taut.trans_iff.mpr rfl)

lemma graph (f : X ⟶ Y) :
    (g.deg (p.zero _)).Rat (graphCut g.F (g.F.map f)) := by
  let s : SumFrame X Y (X ⊞ Y) := (BinSum.std X Y).fixed
  let t := s.changePt (s.shearIso f)
  have k : g.Pcut.Split t ⊤ ⊥ (graphCut g.F (g.F.map f)) := by
    apply g.taut.split_iff.mpr
    change graphCut .. = (⊤ : Subobject _).push (g.F.map t.inl) ⊔
      (⊥ : Subobject _).push (g.F.map t.inr)
    rw [Subobject.push_bot,sup_bot_eq,Subobject.push_top]
    rw [SumFrame.changePt_inl,SumFrame.inl_shearIso_hom,g.F.map_add,g.F.map_comp]
    rfl
  exact (g.rat_split (p.split_zero t) k).mpr ⟨Degree.rat_top _,Degree.rat_bot _⟩

end Display
end H.Bundles.Joint
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
