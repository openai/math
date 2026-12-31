module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Sweep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flattening.Flatten
import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Token
import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Wake
import OAI.NumberTheory.Langlands.AF

/-! # Synchronization and flattening -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith
open scoped Ac

/-! ## Induced maps and synchronization -/

section

variable [RelAPI]

section

variable {I : Type} {U : UFrame I} {R S : I → Arith} {T T' : Arith}
variable {p : Passage U R T} {q : Passage U S T'}
variable {a : ∀ i, TMap (R i) (S i)} {m : TMap T T'}
variable (k : ByTerms p q a m)

/-- The termwise condition as a panel tour. -/
def ByTerms.tour (k : ByTerms p q a m) :
    Tour (platform p) (platform q) (fun i => bus (a i)) (bus m) where
  ride := k.ride
  rel h := k.rel h
  pair := by
    intro A X B Y C Z x y z f g h
    change (Bridge.tensor x y).mor z f = T.obj.map g at h
    change ((k.ride x).tensor (k.ride y)).mor (k.ride z)
        (fun i => ((a i).tc.mul _ _).hom ≫ₐ (a i).c.map ((R i).obj.map (f i))) =
      (m.tc.mul _ _).hom ≫ₐ m.c.map (T.obj.map g)
    erw [← k.tensor x y, ← h, ← k.mor, ← Bridge.mor_seq]
    rfl

end

public lemma Synchrony.complete : Synchrony where
  iso k _ _ l e := Token.matchLink k.tour l.tour (fun i => link (e i).some) (full_platform _)
  unit k e := Token.matchLink k.tour (.id _) (fun i =>
    (link (e i).some).trans (linkId _)) (full_platform _)
  seq k _ _ _ _ _ _ _ l s e := Token.matchLink (k.tour.seq l.tour) s.tour (fun i =>
    (linkSeq _ _).trans (link (e i).some)) (full_platform _)

end

/-! ## Compatibility of termwise maps with iterating unrestricted limits -/

section

variable {I : Type} {J : I → Type} {U : UFrame I} {L : ∀ i, UFrame (J i)}

section

variable {R : ∀ i, J i → Arith} {T : I → Arith} {V F : Arith}
variable {u : ∀ i, Passage (L i) (R i) (T i)}
variable {v : Passage U T V} {w : Passage (U.bind L) (rows R) F}
variable {m : Map V F}
variable (d : Flattening u v w m)
variable {A B C : ∀ ij, (rows R ij).B} {X Y Z : V.B}
local notation "D" => DoubleTicket (fun i => platform (u i)) (platform v)

private def carry (d : Flattening u v w m) (x : D A X) :
    BridgeP w A (m.bundleT X) :=
  d.bridge x.inr x.outer

set_option backward.isDefEq.respectTransparency.types false in
private lemma pair (x : D A X) (y : D B Y) (z : D C Z)
    {f : ∀ ij, fork (A ij) (B ij) (C ij)} {g : fork X Y Z}
    (h : (stack (fun i => platform (u i)) (platform v)).pair x y z f g) :
    wave (stitch (carry d x) (carry d y)) (carry d z) f =
      (bus m.toTMap).join X Y Z g := by
  obtain ⟨t,inr,outer⟩ := h
  change ∀ i, (Bridge.tensor (x.inr i) (y.inr i)).mor (z.inr i)
    (fun j => (R i j).obj.map (f ⟨i,j⟩)) = (T i).obj.map (t i) at inr
  change (Bridge.tensor x.outer y.outer).mor z.outer (fun i => (T i).obj.map (t i)) =
    V.obj.map g at outer
  have e := d.mor (fun i => Bridge.tensor (x.inr i) (y.inr i)) (Bridge.tensor x.outer y.outer)
    z.inr z.outer (fun i j => (R i j).obj.map (f ⟨i,j⟩))
  simp only [inr, outer, d.tensor] at e
  change ((carry d x).tensor (carry d y)).mor (carry d z) _ =
    (m.tc.mul ..).hom ≫ₐ m.c.map (V.obj.map g)
  rw [← e]
  simp only [Bridge.mor, Bridge.via_iso, IsoA.trans_inv, Mor.seq_assoc, IsoA.hom_inv_seq]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private lemma bip_iso (x : D A X) (y : D B Y) :
    (d.bridge (fun i => Bridge.bip (x.inr i) (y.inr i)) (Bridge.bip x.outer y.outer)).mor
      ((carry d x).bip (carry d y)) (fun _ => aid _) =
    (m.c.bipIso ..).hom := by
  have f := d.mor (fun i => Bridge.bip (x.inr i) (y.inr i))
    (Bridge.bip x.outer y.outer) x.inr x.outer (fun i j => bip.fst)
  have g := d.mor (fun i => Bridge.bip (x.inr i) (y.inr i))
    (Bridge.bip x.outer y.outer) y.inr y.outer (fun i j => bip.snd)
  simp only [Bridge.mor_fst, Bridge.mor_snd] at f g
  change _ = bip.lift (m.c.map bip.fst) (m.c.map bip.snd)
  rw [← f, ← g, ← Bridge.mor_lift]
  simp
  rfl

private lemma flatRel [RelAPI] (x : D A X) (y : D B Y)
    {r : ∀ ij, Wire (A ij) (B ij)} {s : Wire X Y}
    (h : (stack (fun i => platform (u i)) (platform v)).rel x y r s) :
    (carry d x).Rel (carry d y) r (m.g.relMap s) := by
  obtain ⟨t,inr,outer⟩ := h
  have c := d.cut (fun i => Bridge.bip (x.inr i) (y.inr i)) (Bridge.bip x.outer y.outer)
    (X := fun i j => (r ⟨i,j⟩).sb) (Y := fun i => (t i).sb) (Z := s.sb)
    (fun i => Bridge.Rel.cut (inr i)) (Bridge.Rel.cut outer)
  have k := push_cut _ _ (bip_iso d x y) c
  simp only [Bundle.map_aid, Mor.aid_push] at k
  constructor
  erw [image_sb m.toTMap X Y]
  exact k

private def down [RelAPI] (d : Flattening u v w m) :
    Tour (stack (fun i => platform (u i)) (platform v)) (platform w)
      (fun _ => .id _) (bus m.toTMap) where
  ride x := carry d x
  rel h := flatRel d _ _ h
  pair h := by
    simp only [Bus.id_join]
    exact pair d _ _ _ h

end

/-- Termwise maps on the iterated and combined limits intertwine up to
linked tensor isomorphism under flattening. -/
@[expose] public def Accord : Prop :=
  ∀
    {I : Type} {J : I → Type} {U : UFrame I} {L : ∀ i, UFrame (J i)}
    {R S : ∀ i, J i → Arith} {T T' : I → Arith} {V V' : Arith}
    {F F' : Arith}
    {u : ∀ i, Wide (L i) (R i) (T i)}
    {v : Wide U T V}
    {w : Passage (U.bind L) (fun x => R x.1 x.2) F}
    {m : Map V F}
    (_left : Flattening (fun i => (u i).pass) v.pass w m)
    {u' : ∀ i, Passage (L i) (S i) (T' i)}
    {v' : Passage U T' V'}
    {w' : Passage (U.bind L) (fun x => S x.1 x.2) F'}
    {n : Map V' F'}
    (_right : Flattening u' v' w' n)
    {a : ∀ i j, TMap (R i j) (S i j)}
    {b : ∀ i, TMap (T i) (T' i)}
    {c : TMap V V'} {d : TMap F F'}
    (_inner : ∀ i, ByTerms (u i).pass (u' i) (a i) (b i))
    (_outer : ByTerms v.pass v' b c)
    (_flat : ByTerms w w' (fun ij => a ij.1 ij.2) d),
    Nonempty
      (((bus m.toTMap).seq (bus d)).Link ((bus c).seq (bus n.toTMap)))

public lemma Accord.complete [RelAPI] : Accord := by
  intro I J U L R S T T' V V' F F' u v w m left u' v' w' n right a b c d inner outer flat
  refine Token.matchLink ((down left).seq flat.tour)
    ((stackTour (fun i => (inner i).tour) outer.tour).seq (down right)) ?_
    (full_stack _ _ (fun i => full_platform (u i)) (full_platform v))
  intro ij
  rw [Bus.id_seq, Bus.seq_id]
  exact .refl _

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence
