module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Leaf
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Basic

/-! Greenhouses: abstract gardens and reading criterion. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications

open scoped Ac

variable {T A B C : Type} [SmallCategory T] [SmallCategory A] [SmallCategory B] [SmallCategory C]
variable {G : Graph} (p : G.Obj → T → Prop) (v : G.Obj) (ok : T → Prop)

def grow (F : C ⥤ T ⥤ A) (x : G.Rep C)
    {Z} (u : x.obj v ⟶ Z) : (Garden p v ok).Rep A :=
  ((Roll.full ((plantOne x v u).post F)).strip _).pre (plantStrip p v ok)

def sow (R : Roll G T B) {Y : T → B} (k : ∀ t, R.obj v t ⟶ Y t) :
    (Garden p v ok).Rep B :=
  plant (water p v ok) (R.strip p) (fun t => k t.1)

variable {v ok}

theorem bloom (F : C ⥤ T ⥤ A) (D : B ⥤ A)
    {x : G.Rep C} {Z} {u : x.obj v ⟶ Z}
    {R : Roll G T B} {Y : T → B} {k : ∀ t, R.obj v t ⟶ Y t}
    (i : grow R.live v ok F x u ≅ (sow R.live v ok R k).post D) :
    ∃ sq : (R.post D).Frame (x.post F), ∀ t (h : R.live v t), ok t →
      Align ((F.map u).app t) (D.map (k t)) ((sq.vertex v).iso t h) := by
  let sq : (R.post D).Frame (x.post F) := {
    vertex := fun a => {
      iso := fun t h => Graph.Rep.isoAt i (.inl ⟨a,t,h⟩)
      naturality := fun f h k => i.hom.naturality (.base (.map (h := h) (k := k) f)) }
    naturality := fun e _ h k => i.hom.naturality (.base (.stroke (h := h) (k := k) e)) }
  refine ⟨sq, fun t h a => ?_⟩
  let b : Bud R.live v ok := ⟨t,h,a⟩
  exact ⟨Graph.Rep.isoAt i (.inr b), i.hom.naturality (.bud b)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
