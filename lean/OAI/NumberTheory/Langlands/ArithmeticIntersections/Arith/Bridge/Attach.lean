module

public import OAI.NumberTheory.Langlands.PadSignal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Turn

/-! How to transport bridges by padding -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {H R S : Arith} {W : Ac} [Tensor W]
    {F : TFun W H.B} {G : TFun W R.B}
    {I : Type} {U : UFrame I} {p : Passage U (fun _ => R) S}
    {m n k : I → AddMap H R}
    {M : ∀ i, (m i).Mover F G} {K : ∀ i, (k i).Mover F G}
    (t : ∀ i, AddMap.Pairing (M i) (n i) (K i))
    {A A' B : I → H.Bundle} {X X' Y : S.B}
    (a : Bridge p (fun i => (m i).bundle (A i)) X)
    (a' : Bridge p (fun i => (m i).bundle (A' i)) X')
    (b : Bridge p (fun i => (n i).bundle (B i)) Y)

namespace Bridge

open CategoryTheory.Langlands

def attach :
    Bridge p (fun i => (k i).bundle ((A i).tensor (B i))) (X ⊗ₒ Y) :=
  (Turn.pull (a.tensor b) (fun i => (t i).iso (A i) (B i))).choose

theorem attach_turn :
    (a.attach t b).Turn (a.tensor b) (fun i => (t i).iso (A i) (B i)) (.refl _) :=
  (Turn.pull ..).choose_spec

variable [LiftRules p]


theorem attach_lifts (r : ∀ i, RelA (A i).gen (A' i).gen) {f : Mor X X'}
    (h : a.Lifts a' (fun i => (m i).g.relMap (r i)) f) :
    (a.attach t b).Lifts (a'.attach t b)
      (fun i => (k i).g.relMap ((tRight (B i).gen).relMap (r i))) (f ▷ₐ Y) := by
  refine (a.attach_turn t b).back (a'.attach_turn t b) (x := f ▷ₐ Y) (h.right b)
    (fun i => ?_) ?_
  · erw [(t i).map_iso, (t i).map_iso]
    exact (t i).right _ _
  · change f ▷ₐ Y = aid _ ≫ₐ f ▷ₐ Y ≫ₐ aid _
    simp

theorem attach_signal {P : I → W} {Z : S.B} (c : Bridge p (fun i => G (P i)) Z)
    (r : ∀ i, let T := ((A i).tensor (F.bundle (P i))).gen; RelA T T)
    {f : Mor (X ⊗ₒ Z) (X ⊗ₒ Z)}
    (h : (a.tensor c).Lifts (a.tensor c)
      (fun i => (M i).rotate (A i) (A i) (P i) (P i) (r i)) f)
    {g : Mor ((X ⊗ₒ Y) ⊗ₒ Z) ((X ⊗ₒ Y) ⊗ₒ Z)}
    (hg : g = (tSwapRight X Y Z).hom ≫ₐ f ▷ₐ Y ≫ₐ (tSwapRight X Y Z).inv) :
    ((a.attach t b).tensor c).Lifts ((a.attach t b).tensor c)
      (fun i => (K i).rotate ((A i).tensor (B i)) ((A i).tensor (B i)) (P i) (P i)
        (AddMap.padSignal (A i) (B i) (F.bundle (P i)) (r i))) g := by
  have he := ((a.attach_turn t b).tensor (.refl c)).trans (.swap a b c)
  have e : (IsoA.refl (X ⊗ₒ Y)).tensor (.refl Z) = IsoA.refl _ :=
    IsoA.ext (tMap_aid ..)
  erw [e, IsoA.refl_trans] at he
  exact he.back he (h.right b) (fun i => (t i).pad _ _ (P i) (r i)) hg

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
