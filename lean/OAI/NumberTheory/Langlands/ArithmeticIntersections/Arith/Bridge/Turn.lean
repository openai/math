module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
public import OAI.NumberTheory.Langlands.RelChange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Arrives
public import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail

/-! Coordinate changes for padding arguments -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    {p : Passage U R S}
    {A B C D : ∀ i, (R i).B} {X Y Z W : S.B}
    {a : Bridge p A X} {b : Bridge p B Y} {c : Bridge p C Z} {d : Bridge p D W}

/-- The isomorphism travels through specified bridges. -/
def Turn (a : Bridge p A X) (b : Bridge p B Y) (e : ∀ i, IsoA (A i) (B i)) (f : IsoA X Y) : Prop :=
  a.Arrives b (fun i => (e i).hom) f.hom

namespace Turn

open CategoryTheory.Langlands

theorem refl (a : Bridge p A X) : a.Turn a (fun _ => .refl _) (.refl _) := a.arrives_aid

variable {e : ∀ i, IsoA (A i) (B i)} {f : IsoA X Y}

theorem trans {g k} (h : a.Turn b e f) (hg : b.Turn c g k) :
    a.Turn c (fun i => (e i).trans (g i)) (f.trans k) := Arrives.seq h hg

theorem tensor {g k} (h : a.Turn b e f) (hg : c.Turn d g k) :
    (a.tensor c).Turn (b.tensor d) (fun i => (e i).tensor (g i)) (f.tensor k) :=
  Arrives.tensor h hg

theorem braid (a : Bridge p A X) (b : Bridge p B Y) :
    (a.tensor b).Turn (b.tensor a) (fun _ => tBraid ..) (tBraid ..) :=
  a.mor_tBraid b

theorem assoc (a : Bridge p A X) (b : Bridge p B Y) (c : Bridge p C Z) :
    ((a.tensor b).tensor c).Turn (a.tensor (b.tensor c))
      (fun _ => tAssoc ..) (tAssoc ..) := a.mor_tAssoc b c

theorem swap (a : Bridge p A X) (b : Bridge p B Y) (c : Bridge p C Z) :
    ((a.tensor b).tensor c).Turn ((a.tensor c).tensor b)
      (fun _ => tSwapRight ..) (tSwapRight ..) :=
  ((braid a b).tensor (refl c)).trans ((assoc b a c).trans (braid b _))

theorem symm (h : a.Turn b e f) :
    b.Turn a (fun i => (e i).symm) f.symm := Arrives.inv h



set_option backward.isDefEq.respectTransparency.types false in
theorem pull (b : Bridge p B Y) (e : ∀ i, IsoA (A i) (B i)) :
    ∃ a : Bridge p A Y, a.Turn b e (.refl Y) := by
  let : ∀ i, Coherent (R i) := fun i => (p.reg_src i).coherent
  have h : UI U A := b.ui.of_iso (Filter.Eventually.of_forall fun i =>
    ⟨(R i).obj.iso (e i).symm⟩)
  let k := p.bridge h
  let f := k.isoB b e
  have h1 : k.Turn b e f := k.arrives b _
  let a : Bridge p A Y := k.via (S.obj.iso f)
  have h2 : k.Turn a (fun _ => .refl _) f := k.arrives_via f
  refine ⟨a, ?_⟩
  have h3 : a.Turn k (fun _ => .refl _) f.symm := h2.symm
  simpa only [IsoA.refl_trans, IsoA.symm_trans_self] using h3.trans h1

variable [LiftRules p]

theorem lifts (h : a.Turn b e f) :
    a.Lifts b (fun i => ((R i).gen.map (e i).hom).asRel) f.hom := by
  have hh := Arrives.eq_mor h
  rw [← hh]
  exact a.lifts_mor b _

theorem back (h : a.Turn b e f) {g k} (hg : c.Turn d g k)
    {r : ∀ i, RelA ((R i).gen (A i)) ((R i).gen (C i))}
    {x : Mor X Z} {s} {y : Mor Y W}
    (hs : b.Lifts d s y)
    (hr : ∀ i, (r i).byEnds ((R i).gen.map (e i).hom) ((R i).gen.map (g i).hom) = s i)
    (hx : x = f.hom ≫ₐ y ≫ₐ k.inv) :
    a.Lifts c r x := by
  rw [hx]
  refine (h.lifts.seq (hs.seq hg.symm.lifts)).congr (Filter.Eventually.of_forall fun i => ?_)
  let u := (R i).gen.iso (e i)
  let v := (R i).gen.iso (g i)
  rw [← hr, RelA.byEnds]
  change u.hom.asRel ≫ᵣ (u.hom.asRel.flip ≫ᵣ _ ≫ᵣ v.hom.asRel) ≫ᵣ v.inv.asRel = _
  rw [RelA.flip_asRel, RelA.seq_assoc, RelA.seq_assoc,
    ← RelA.seq_asRel, v.hom_inv, RelA.aid_asRel, RelA.seq_refl,
    ← RelA.seq_assoc, ← RelA.seq_asRel, u.hom_inv, RelA.aid_asRel, RelA.refl_seq]

end Turn
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
