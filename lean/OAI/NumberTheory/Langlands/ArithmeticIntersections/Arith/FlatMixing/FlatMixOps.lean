module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlatMixing.FlatMix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open Filter

variable {I : Type} {J : I → Type} {U : UFrame I} {V : ∀ i, UFrame (J i)}
  {R : ∀ i, J i → Arith} {T : I → Arith} {S : Arith}
  {p : ∀ i, Passage (V i) (R i) (T i)} {q : Passage U T S}
  {w : Passage (U.bind V) (fun ij => R ij.1 ij.2) S}

namespace FlatMixing

variable (h : FlatMixing p q w)
  {A A' : ∀ i j, (R i j).Bundle} {B B' : ∀ i, (T i).Bundle} {C C' : S.Bundle}

private theorem bridge_ext {D : ∀ i, (T i).Bundle} {X : S.Bundle} (a b : Bridge q D X)
    (h : a.mor b (fun _ => aid _) = aid _) : a = b := by
  have : a.comp b = IsoA.refl _ := IsoA.ext ((a.comp_hom b).trans h)
  simpa [this] using a.via_comp b

theorem bip (b : ∀ i, Bridge (p i) (A i) (B i)) (c : Bridge q B C)
    (b' : ∀ i, Bridge (p i) (A' i) (B' i)) (c' : Bridge q B' C') :
    h.bridge (fun i => (b i).bip (b' i)) (c.bip c') =
      ((h.bridge b c).bip (h.bridge b' c')) := by
  apply bridge_ext
  apply _root_.OAI.NumberTheory.Langlands.bip.ext_in
  · rw [Mor.aid_seq]
    conv_lhs => rhs; rw [← (h.bridge b c).mor_fst (h.bridge b' c')]
    rw [← Bridge.mor_seq]
    simp only [Mor.aid_seq]
    rw [h.mor (fun i => (b i).bip (b' i)) (c.bip c') b c (fun _ _ => _root_.OAI.NumberTheory.Langlands.bip.fst)]
    simp only [Bridge.mor_fst]
  · rw [Mor.aid_seq]
    conv_lhs => rhs; rw [← (h.bridge b c).mor_snd (h.bridge b' c')]
    rw [← Bridge.mor_seq]
    simp only [Mor.aid_seq]
    rw [h.mor (fun i => (b i).bip (b' i)) (c.bip c') b' c' (fun _ _ => _root_.OAI.NumberTheory.Langlands.bip.snd)]
    simp only [Bridge.mor_snd]

theorem recover (b : ∀ i, Bridge (p i) (A i) (B i)) (c : Bridge q B C)
    {X : ∀ i j, (A i j).Cut} {Y : ∀ i, (B i).Cut} {Z : C.Cut}
    (h₁ : ∀ i, (b i).Recover (X i) (Y i)) (h₂ : c.Recover Y Z) :
    (h.bridge b c).Recover (fun ij => X ij.1 ij.2) Z where
  cut := h.cut b c (fun i => (h₁ i).cut) h₂.cut
  rat := h₂.rat
  degree := by
    intro s hs
    apply (U.eventually_bind (T := V) (P := fun ij => (A ij.1 ij.2).d (X ij.1 ij.2) ∈ s)).mpr
    filter_upwards [h₂.degree.eventually (eventually_eventually_nhds.mpr hs)] with i hi
    exact (h₁ i).degree.eventually hi

theorem lifts [LiftRules q]
    (b : ∀ i, Bridge (p i) (A i) (B i)) (c : Bridge q B C)
    (b' : ∀ i, Bridge (p i) (A' i) (B' i)) (c' : Bridge q B' C')
    {r : ∀ i j, RelA (A i j).gen (A' i j).gen} (f : ∀ i, Mor (B i).obj (B' i).obj)
    (h₁ : ∀ i, (b i).Lifts (b' i) (r i) (f i)) :
    (h.bridge b c).Lifts (h.bridge b' c') (fun ij => r ij.1 ij.2) (c.mor c' f) := by
  constructor
  rw [← h.bip]
  exact h.recover _ _ (fun i => (h₁ i).recover) (c.lifts_mor c' f).recover

end FlatMixing

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
