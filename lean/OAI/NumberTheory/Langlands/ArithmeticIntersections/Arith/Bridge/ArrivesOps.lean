module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Arrives
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S}
  {A B C D : ∀ i, (R i).Bundle} {X Y Z W : S.Bundle}
  {a : Bridge p A X} {b : Bridge p B Y} {c : Bridge p C Z} {d : Bridge p D W}

theorem arrives (a : Bridge p A X) (b : Bridge p B Y)
    (f : ∀ i, Mor (A i).inB (B i).inB) : a.Arrives b f (a.morB b f) := rfl

theorem arrives_aid (a : Bridge p A X) : a.Arrives a (fun _ => aid _) (aid _) :=
  a.mor_aid

theorem arrives_zero (a : Bridge p A X) (b : Bridge p B Y) :
    a.Arrives b (fun _ => 0) 0 := a.mor_zero b

namespace Arrives

variable {f : ∀ i, Mor (A i).inB (B i).inB} {g : Mor X.inB Y.inB}
  (h : a.Arrives b f g)
include h

theorem eq : a.morB b f = g := h

theorem eq_mor : a.mor b f = g := h

theorem unique {g'} (h' : a.Arrives b f g') : g = g' :=
  h.eq.symm.trans h'.eq

theorem of_eq {f'} (he : ∀ i, f' i = f i) : a.Arrives b f' g :=
  funext he ▸ h

theorem add {f' g'} (h' : a.Arrives b f' g') :
    a.Arrives b (fun i => f i + f' i) (g + g') := by
  rw [← h.eq, ← h'.eq]
  exact a.mor_add b f f'

theorem neg : a.Arrives b (fun i => -f i) (-g) := by
  rw [← h.eq]
  exact a.mor_neg b f

theorem seq {f' g'} (h' : b.Arrives c f' g') :
    a.Arrives c (fun i => f i ≫ₐ f' i) (g ≫ₐ g') := by
  rw [← h.eq, ← h'.eq]
  exact a.mor_seq b c f f'

theorem tensor {f' g'} (h' : c.Arrives d f' g') :
    (a.tensor c).Arrives (b.tensor d) (fun i => f i ⊗ₐ f' i) (g ⊗ₐ g') := by
  rw [← h.eq, ← h'.eq]
  exact a.mor_tMap c b d f f'

theorem lift {f' g'} (h' : a.Arrives c f' g') :
    a.Arrives (b.bip c) (fun i => bip.lift (f i) (f' i)) (bip.lift g g') := by
  rw [← h.eq, ← h'.eq]
  exact a.mor_lift b c f f'

theorem desc {f' g'} (h' : c.Arrives b f' g') :
    (a.bip c).Arrives b (fun i => bip.desc (f i) (f' i)) (bip.desc g g') := by
  rw [← h.eq, ← h'.eq]
  exact a.mor_desc c b f f'

theorem via (i : IsoA X.inB Z.inB) (j : IsoA Y.inB W.inB) :
    (a.via (S.obj.iso i) (B' := Z)).Arrives (b.via (S.obj.iso j) (B' := W)) f
      (i.inv ≫ₐ g ≫ₐ j.hom) := by
  rw [← h.eq]
  exact a.via_mor b (S.obj.iso i) (S.obj.iso j) f

end Arrives

@[expose] noncomputable def isoB (a : Bridge p A X) (b : Bridge p B Y)
    (i : ∀ k, IsoA (A k).inB (B k).inB) : IsoA X.inB Y.inB where
  hom := a.morB b (fun k => (i k).hom)
  inv := b.morB a (fun k => (i k).inv)
  hom_inv := ((a.arrives b _).seq (b.arrives a _)).unique
    (a.arrives_aid.of_eq (fun k => (i k).hom_inv))
  inv_hom := ((b.arrives a _).seq (a.arrives b _)).unique
    (b.arrives_aid.of_eq (fun k => (i k).inv_hom))

theorem Arrives.inv
    {i : ∀ k, IsoA (A k).inB (B k).inB} {j : IsoA X.inB Y.inB}
    (h : a.Arrives b (fun k => (i k).hom) j.hom) :
    b.Arrives a (fun k => (i k).inv) j.inv :=
  have e : a.isoB b i = j := IsoA.ext h.eq
  e ▸ b.arrives a _

theorem arrives_via (a : Bridge p A X) (i : IsoA X.inB Y.inB) :
    a.Arrives (a.via (S.obj.iso i) (B' := Y)) (fun _ => aid _) i.hom := by
  have e := (a.comp_hom (a.via (S.obj.iso i) (B' := Y))).symm
  rw [comp_via] at e
  exact e

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
