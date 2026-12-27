module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Joint.Primal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Pred.Chart

/-!
# Seed for heterogeneous assembly
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory

namespace BSD.H.Bundles.Joint

open H2 SharedCat Opposite

variable {P : Places} {R : Rig} (S : HSystem P R)

/-- A larger rig, with two kinds of predicates: cuts and marks.
Both extend their homogeneous counterparts, including tensor.
There is a size on cuts, and a degree for a mark and a cut.

No laws tying size/degree to tensor are required at this stage.
We have an induction principle: everything builds from homogeneous
objects by *clear* sums (both kinds of predicates completely split). -/
structure Seed where
  C : Type
  [cat : SmallCategory C]
  [add : Preadditive C]
  [sums : HasBinaryBiproducts C]
  [mon : MonoidalCategory C]
  [sym : SymmetricCategory C]
  [madd : MonoidalPreadditive C]
  J : Rᵒᵖ ⥤ C
  [Jadd : J.Additive]
  [Jbraid : J.Braided]

  Mark : C → Type
  [order (X) : PartialOrder (Mark X)]
  m : Pred Mark
  mark : Pred.Extends (Mpred S) m J
  flex : m.Flexible
  mt : m.Tensor
  mt_spec : mark.Compat (Mtensor S) mt
  zero (X) : Mark X
  carry_zero {X Y} (f : X ⟶ Y) : m.carry (zero X) f (zero Y)
  zero_spec (A) : mark.app 0 = zero (J.obj A)

  Cut : C → Type
  [po (X) : PartialOrder (Cut X)]
  [bounded (X) : BoundedOrder (Cut X)]
  k : Pred Cut
  cut : Pred.Extends (Kpred S) k J
  kflex : k.Flexible
  kt : k.Tensor
  kt_spec : cut.Compat (Ktensor S) kt

  rk {X} : Cut X → ℝ
  ranked : k.Ranked rk
  rk_spec {A} (x : K S A) : rk (cut.app x) = mass x

  d : Weight m k (WithBot ℝ)
  d_spec {A} (z : M S A) (x : K S A) :
    d.w (mark.app z) (cut.app x) = (primalWeight S).w z x

  induct (p : C → Prop) :
    (∀ A, p (J.obj A)) →
    (∀ {X Y Z} (s : SumFrame X Y Z), m.Clear s → k.Clear s → p X → p Y → p Z) →
    ∀ X, p X

attribute [instance] Seed.cat Seed.add Seed.sums Seed.mon Seed.sym Seed.madd
  Seed.Jadd Seed.Jbraid Seed.order Seed.po Seed.bounded

theorem seed : Nonempty (Seed S) := by
  let d := primalHue R
  let u := Mpred S
  let v := Kpred S
  have fu := Column.flexible d u (Mflex S)
  have fv := Column.flexible d v (Kflex S)
  obtain ⟨mt,mh⟩ := (Column.promotion_generates d u (Mflex S)).tensor fu (Mtensor S)
  obtain ⟨kt,kh⟩ := (Column.promotion_generates d v (Kflex S)).tensor fv (Ktensor S)
  exact ⟨{
    C := Column d
    J := Column.j d
    Mark := Column.points d (M S)
    m := Column.pred d u
    mark := Column.promotion d u
    flex := fu
    mt := mt
    mt_spec := mh
    zero := Column.sectionOf d (fun _ => (0 : M S _))
    carry_zero := Column.section_carry d (fun _ => Refs.carry_zero _)
    zero_spec := Column.section_single d u _
    Cut := Column.points d (K S)
    k := Column.pred d v
    cut := Column.promotion d v
    kflex := fv
    kt := kt
    kt_spec := kh
    rk := Column.mass d mass
    ranked := Column.ranked d (Kranked S)
    rk_spec := Column.mass_single d v
    d := Column.weight d (primalWeight S)
    d_spec := Column.pay_single d (primalWeight S)
    induct p a b := Column.induction p a
      (fun s h => b s (h.clear _ (Mflex S) _) (h.clear _ (Kflex S) _)) }⟩

variable {S} (p : Seed S)

/-- A category displaying all cuts of the seed. -/
structure Display where
  G : Type
  [cat : SmallCategory G]
  [ab : Abelian G]
  [length : Length G]
  F : p.C ⥤ G
  [additive : F.Additive]
  chart : p.k.Chart F
  sz {X} (x : p.Cut X) : size (chart.sub x) = p.rk x
  generates (Y : G) :
    ∃ (X : p.C) (Z : G) (i : Z ⟶ F.obj X) (q : Z ⟶ Y), Mono i ∧ Epi q

attribute [instance] Display.cat Display.ab Display.length Display.additive

lemma Seed.display : Nonempty (Display p) := by
  let : Nonempty p.C := ⟨𝟙_ _⟩
  have sums : p.k.Sums := by
    intro X Y x y
    let s : SumFrame X Y (X ⊞ Y) := (BinSum.std X Y).fixed
    exact ⟨_,s,p.kflex.split s x y⟩
  obtain ⟨z⟩ := p.ranked.realize sums
  exact ⟨{ G := z.C
           F := z.F
           chart := z.chart
           sz := z.size_sub
           generates := z.generates }⟩

namespace Display

open Functor.Monoidal

variable {p} (g : Display p) {X Y Z : p.C} {A B : Rᵒᵖ}

/-- Use predicate notation also for actual cuts (MapsTo). -/
abbrev Pcut := Pred.subobject g.F

abbrev taut := Pred.subobjectChart g.F

lemma sub_carry {x : p.Cut X} {y : p.Cut Y} {f} :
    g.Pcut.carry (g.chart.sub x) f (g.chart.sub y) ↔ p.k.carry x f y :=
  g.chart.mapsTo_iff

lemma sub_trans {x : p.Cut X} {y : p.Cut Y} {i : X ≅ Y} :
    g.Pcut.Trans (g.chart.sub x) i (g.chart.sub y) ↔ p.k.Trans x i y :=
  (g.taut.trans_iff).trans (g.chart.trans_iff.symm)

lemma sub_split {x : p.Cut X} {y : p.Cut Y} {z : p.Cut Z} {s} :
    g.Pcut.Split s (g.chart.sub x) (g.chart.sub y) (g.chart.sub z) ↔ p.k.Split s x y z :=
  (g.taut.split_iff).trans (g.chart.split_iff.symm)

lemma induct (r : p.C → Prop) (a : ∀ A, r (p.J.obj A))
    (b : ∀ {X Y Z} (s : SumFrame X Y Z), p.m.Clear s → g.Pcut.Clear s → r X → r Y → r Z) :
    ∀ X, r X := by
  refine p.induct r a (fun s m k => b s m ?_)
  intro c
  obtain ⟨z,rfl⟩ := g.chart.sub.surjective c
  obtain ⟨_,_,h⟩ := k z
  exact ⟨_,_,g.sub_split.mpr h⟩

def mul (a : Subobject (g.F.obj X)) (b : Subobject (g.F.obj Y)) :
    Subobject (g.F.obj (X ⊗ Y)) :=
  g.chart.sub (p.kt.mul (g.chart.sub.symm a) (g.chart.sub.symm b))

lemma mul_of_sub (x : p.Cut X) (y : p.Cut Y) :
    g.mul (g.chart.sub x) (g.chart.sub y) = g.chart.sub (p.kt.mul x y) := by simp [mul]

def tensor : g.Pcut.Tensor where
  mul := g.mul
  carry {X Y X' Y' x x' y y'} := by
    obtain ⟨_,rfl⟩ := g.chart.sub.surjective x
    obtain ⟨_,rfl⟩ := g.chart.sub.surjective x'
    obtain ⟨_,rfl⟩ := g.chart.sub.surjective y
    obtain ⟨_,rfl⟩ := g.chart.sub.surjective y'
    simp only [sub_carry,mul_of_sub]; exact p.kt.carry
  one := g.chart.sub p.kt.one
  unit x := by
    obtain ⟨_,rfl⟩ := g.chart.sub.surjective x
    rw [mul_of_sub,sub_trans]
    exact p.kt.unit _
  assoc x y z := by
    obtain ⟨_,rfl⟩ := g.chart.sub.surjective x
    obtain ⟨_,rfl⟩ := g.chart.sub.surjective y
    obtain ⟨_,rfl⟩ := g.chart.sub.surjective z
    rw [mul_of_sub,mul_of_sub,mul_of_sub,mul_of_sub,sub_trans]
    exact p.kt.assoc ..
  braid x y := by
    obtain ⟨_,rfl⟩ := g.chart.sub.surjective x
    obtain ⟨_,rfl⟩ := g.chart.sub.surjective y
    rw [mul_of_sub,mul_of_sub,sub_trans]
    exact p.kt.braid ..

def cut : K S A ≃o Subobject (g.F.obj (p.J.obj A)) :=
  p.cut.app.trans g.chart.sub

lemma cut_def (x : K S A) : g.cut x = g.chart.sub (p.cut.app x) := rfl

lemma cut_carry {x : K S A} {y : K S B} {f} :
    g.Pcut.carry (g.cut x) (p.J.map f) (g.cut y) ↔ (Kpred S).carry x f y :=
  g.sub_carry.trans (p.cut.carry ..)

lemma size_cut (x : K S A) : size (g.cut x) = mass x :=
  (g.sz _).trans (p.rk_spec x)

lemma cut_mul (x : K S A) (y : K S B) :
    g.Pcut.Trans (g.tensor.mul (g.cut x) (g.cut y)) (μIso p.J A B)
      (g.cut ((Ktensor S).mul x y)) := by
  change g.Pcut.Trans (g.mul _ _) _ _
  rw [cut_def,cut_def,cut_def,mul_of_sub,sub_trans]
  exact p.kt_spec.mul x y

lemma tensor_one : g.tensor.one = ⊤ := by
  have h : g.Pcut.Trans g.tensor.one (εIso p.J) (g.cut ⊤) :=
    g.sub_trans.mpr p.kt_spec.unit
  rw [map_top] at h
  exact h.symm.unique ⟨Subobject.MapsTo.top ..,Subobject.MapsTo.top ..⟩

def left (Y : p.C) (a : Subobject (g.F.obj X)) : Subobject (g.F.obj (X ⊗ Y)) :=
  g.tensor.mul a ⊤

def right (X : p.C) (b : Subobject (g.F.obj Y)) : Subobject (g.F.obj (X ⊗ Y)) :=
  g.tensor.mul ⊤ b

lemma cut_left (B : Rᵒᵖ) (x : K S A) :
    g.Pcut.Trans (g.left (p.J.obj B) (g.cut x)) (μIso p.J A B) (g.cut (L B x)) := by
  simpa [left,L] using g.cut_mul x (⊤ : K S B)

lemma cut_right (A : Rᵒᵖ) (y : K S B) :
    g.Pcut.Trans (g.right (p.J.obj A) (g.cut y)) (μIso p.J A B) (g.cut (Rgt A y)) := by
  simpa [right,Rgt] using g.cut_mul (⊤ : K S A) y

def raw (z : p.Mark X) (a : Subobject (g.F.obj X)) : WithBot ℝ :=
  p.d.w z (g.chart.sub.symm a)

lemma raw_sub (z : p.Mark X) (x : p.Cut X) :
    g.raw z (g.chart.sub x) = p.d.w z x := by simp [raw]

lemma raw_trans {i : X ≅ Y} {z w a b} (h : p.m.Trans z i w) (k : g.Pcut.Trans a i b) :
    g.raw w b = g.raw z a :=
  p.d.trans h (g.sub_trans.mp (by simpa))

lemma raw_split {s : SumFrame X Y Z} {x y z a b c}
    (h : p.m.Split s x y z) (k : g.Pcut.Split s a b c) :
    g.raw z c = g.raw x a + g.raw y b :=
  p.d.split h (g.sub_split.mp (by simpa))

lemma raw_cut (z : M S A) (x : K S A) :
    g.raw (p.mark.app z) (g.cut x) = primalDegree z x :=
  (g.raw_sub ..).trans (p.d_spec ..)

end Display
end BSD.H.Bundles.Joint

end OAI.NumberTheory.BirchSwinnertonDyer
