module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Cable
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.ReseedAPI
import OAI.NumberTheory.Langlands.Price.RCost
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Reading a Quick bow in a smaller workspace
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bow

open _root_.CategoryTheory Detect.Signal LatticeModifications.Sweep

variable {C D : TriCat.{0}} {F : C ⥤ D} {a : Bow C} {b : Bow D}

/-- Compatibility on sources and on the arrow pointwise. -/
@[expose] public def Along (a : Bow C) (b : Bow D) (F : C ⥤ D) : Prop :=
  ∃ i : a.A ⋙ F ≅ F ⋙ b.A, ∀ X,
    ∃ j : F.obj (a.T.obj X) ≅ b.T.obj (F.obj X),
    F.map (a.β.app X) ≫ j.hom = i.hom.app X ≫ b.β.app (F.obj X)

public lemma Along.base (h : a.Along b F) (X : C) :
    IsoArrow (F.map (a.β.app X)) (b.β.app (F.obj X)) := by
  obtain ⟨i, t⟩ := h
  exact ⟨i.app X, t X⟩

private lemma square (h : a.Along b F)
    {X Y : C} {X' Y' : D} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (e : IsoArrow (F.map f) f') :
    IsoArrow (F.map (a.A.map f ≫ a.β.app Y)) (b.A.map f' ≫ b.β.app Y') := by
  obtain ⟨u, v, g⟩ := e
  obtain ⟨i, t⟩ := h
  obtain ⟨j, k⟩ := t Y
  refine ⟨i.app X ≪≫ b.A.mapIso u, j ≪≫ b.T.mapIso v, ?_⟩
  let p (X : C) : F.obj (a.A.obj X) ⟶ b.A.obj (F.obj X) := i.hom.app X
  change F.map _ ≫ j.hom = p Y ≫ b.β.app _ at k
  have n : F.map (a.A.map f) ≫ p _ = p _ ≫ b.A.map (F.map f) :=
    i.hom.naturality f
  change F.map (a.A.map f ≫ _) ≫ j.hom ≫ b.T.map v.hom = (p X ≫ b.A.map u.hom) ≫ _
  rw [F.map_comp, Category.assoc, ← Category.assoc _ j.hom, k, Category.assoc,
    ← b.β.naturality, ← Category.assoc, n, Category.assoc,
    ← Category.assoc _ (b.A.map v.hom), ← b.A.map_comp, g, b.A.map_comp]
  simp only [Category.assoc]

public lemma Along.path (h : a.Along b F) (X : C) (n : ℕ) :
    IsoArrow (F.map ((a^n).β.app X)) ((b^n).β.app (F.obj X)) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    refine ⟨Iso.refl _, Iso.refl _, ?_⟩
    change F.map (𝟙 X) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [F.map_id]
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_beta, mul_beta]
    exact square h ih

public lemma Along.quick {P : Price C} {Q : Price D} {η g : ℝ} {k : ℕ} {y : D → ℝ}
    (h : a.Along b F) (d : P.Display Q F) (q : Quick Q b η g k y) :
    Quick P a η g k (y ∘ F.obj) where
  charge := fun _ _ _ t => q.charge (t.map d.exact)
  unit X := (q.unit _).trans_eq (d.mass X)
  drift X := by
    obtain ⟨_, j, _⟩ := h.base X
    rw [Function.comp_apply, q.charge.iso j, ← d.mass]
    exact q.drift _
  signal n np nk p X x := by
    obtain ⟨_, _, e⟩ := h.path X n
    rw [← d.rk, ← Q.rk_square _ e, ← d.mass]
    exact q.signal _ np nk ⟨d.ge_iff.mpr x.1, d.low x.2⟩
