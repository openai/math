module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlatMixing.FlatMix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.AFBasic

/-! # Composing diagonals on a flat pair -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlatMixing

open scoped Ac

variable {I : Type} {J : I → Type} {U : UFrame I} {V : ∀ i, UFrame (J i)}
  {R T S : Arith}
  {p : ∀ i, Passage (V i) (fun _ => R) T} {q : Passage U (fun _ => T) S}
  {w : Passage (U.bind V) (fun _ => R) S}
  (h : FlatMixing p q w)
  {m : Map R T} {n : Map T S}
  (d : ∀ i, Diagonal (p i) m) (e : Diagonal q n)

private theorem via_mor_left {B B' : ∀ _ : I, T.Bundle} {X Y Z : S.Bundle}
    (a : Bridge q B X) (b : Bridge q B' Y) (g : IsoA X.obj Z.obj)
    (f : ∀ i, Mor (B i).obj (B' i).obj) :
    g.hom ≫ₐ (a.via g).mor b f = a.mor b f := by
  have k := a.via_mor b g (.refl _) f
  simp only [Bridge.via_refl] at k
  rw [k]
  simp

private theorem via_step {A : R.Bundle} {B B' : T.Bundle} {C : S.Bundle}
    (b : ∀ i, Bridge (p i) (fun _ => A) B) (c : Bridge q (fun _ => B) C)
    (g : IsoA C.obj (n.bundle B).obj) (f : IsoA B.obj B'.obj)
    (hg : e.bridge B = c.via g) :
    h.bridge (fun i => (b i).via f) (e.bridge B') =
      (h.bridge b c).via (g.trans (n.c.iso f)) := by
  have hiso : (h.bridge b c).comp (h.bridge (fun i => (b i).via f) (e.bridge B')) =
      g.trans (n.c.iso f) := by
    apply IsoA.ext
    rw [Bridge.comp_hom, h.mor b c (fun i => (b i).via f) (e.bridge B') (fun _ _ => aid _)]
    simp only [← Bridge.comp_hom, Bridge.comp_via]
    show _ = g.hom ≫ₐ n.c.map f.hom
    rw [← e.mor B B' f.hom, hg, via_mor_left]
  rw [← hiso, Bridge.via_comp]

private def diagStep (A : R.Bundle) : Bridge w (fun _ => A) (n.bundle (m.bundle A)) :=
  h.bridge (fun i => (d i).bridge A) (e.bridge (m.bundle A))

private def diagBridge (A : R.Bundle) : Bridge w (fun _ => A) ((m.seq n).bundle A) :=
  ⟨(diagStep h d e A).ui, (diagStep h d e A).iso⟩

private theorem cut_step {A : ∀ _ : I, T.Bundle} {B : S.Bundle} (a : Bridge q A B)
    {X : ∀ i, (A i).Cut} {Y : B.Cut} (h : a.Cut X Y)
    {j : _} (hj : j = B.iso) :
    (⟨a.ui,a.iso⟩ : Bridge q A {B with iso := j}).Cut X Y := by
  subst j; exact h

private theorem iso_eq {A : ∀ _ : I, T.Bundle} {B : S.Bundle} {a b : Bridge q A B}
    (h : a = b) : a.iso.hom = b.iso.hom := by subst b; rfl

def diagonal : Diagonal w (m.seq n) where
  strong := (d (Classical.choice U.nonempty)).strong.seq e.strong
  bridge := diagBridge h d e
  cut A X := by
    have hc := h.cut _ _ (fun i => (d i).cut A X) (e.cut _ _)
    change (diagBridge h d e A).Cut (fun _ => X) ((m.g.seq n.g).sub X)
    rw [m.exactG.seq_sub]
    exact cut_step (diagStep h d e A) hc (m.seq_bundle_iso n.toAddMap A)
  mor A B f := by
    change (diagStep h d e A).mor (diagStep h d e B) (fun _ => f) = _
    unfold diagStep
    rw [h.mor _ _ _ _ (fun _ _ => f)]
    simp only [Diagonal.mor]
    rfl
  tensor A B := by
    apply Bridge.ext
    suffices diagStep h d e (A.tensor B) =
        ((diagStep h d e A).tensor (diagStep h d e B)).via ((m.seq n).tc.mul _ _) from
      (iso_eq this :)
    unfold diagStep
    simp_rw [Diagonal.tensor]
    rw [← h.tensor]
    exact via_step h e _ _ _ _ (e.tensor _ _)
  unit := by
    apply Bridge.ext
    suffices diagStep h d e R.unit = w.unit.via (m.seq n).tc.unit from
      (iso_eq this :)
    unfold diagStep
    simp_rw [Diagonal.unit]
    rw [← h.unit]
    exact via_step h e _ _ _ _ e.unit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlatMixing
