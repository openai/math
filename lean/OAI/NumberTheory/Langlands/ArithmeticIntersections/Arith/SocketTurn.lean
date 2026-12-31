module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Socket
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.RelA.RelABasic

/-! # Turning relations through sockets -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
variable {A B C D : ∀ i, (R i).Bundle} {X Y Z W : S.Bundle}

lemma Bundle.d_flip {T : Arith} (A B : T.Bundle) (r : RelA A.gen B.gen) :
    (B.bip A).d r.flip.sb = (A.bip B).d r.sb := by
  have h : (A.bip B).map (B.bip A) (bip.swap ..).hom = (bip.swap ..).hom := by
    change (A.bip B).map (B.bip A) (bip.lift bip.snd bip.fst) = bip.lift bip.snd bip.fst
    rw [Bundle.map_lift, Bundle.map_snd, Bundle.map_fst]
  rw [RelA.sb_flip, ← h]
  exact (A.bip B).d_push_sat _ (IsoA.hom_isIso _).satMono _

namespace Bridge

lemma Lifts.flip_aid [RelAPI] {a : Bridge p A X} {b : Bridge p B X} {r}
    (h : a.Lifts b r (aid _)) :
    b.Lifts a (fun i => (r i).flip) (aid _) := by
  have hh := h.rel.flip
  have e : (X.map X (aid _)).asRel.flip = (X.map X (aid _)).asRel := by
    rw [Bundle.map_aid]
    exact RelA.flip_asRel (.refl _)
  rw [e] at hh
  exact ⟨hh.cut,h.recover.rat,h.recover.degree.congr fun i => (Bundle.d_flip ..).symm⟩

lemma socket_change
    (b : Bridge p B X) {f : ∀ i, Mor (A i).obj (B i).obj} (hf : ∀ᶠ i in U.f, (f i).IsIso)
    (d : Bridge p D Y) {g : ∀ i, Mor (C i).obj (D i).obj} (hg : ∀ᶠ i in U.f, (g i).IsIso)
    {j : ∀ i, Mor (A i).obj (C i).obj} {k : ∀ i, Mor (B i).obj (D i).obj}
    (h : ∀ᶠ i in U.f, j i ≫ₐ g i = f i ≫ₐ k i) :
    (b.socket f hf).mor (d.socket g hg) j = b.mor d k := by
  have e := (b.socket f hf).mor_congr d h
  rw [mor_seq _ (d.socket g hg), mor_seq _ b, socket_mor, socket_mor, Mor.aid_seq,
    Mor.seq_aid] at e
  exact e

lemma socket_turn [RelAPI]
    (b : Bridge p B X) {f : ∀ i, Mor (A i).obj (B i).obj} (hf : ∀ᶠ i in U.f, (f i).IsIso)
    (d : Bridge p D Y) {g : ∀ i, Mor (C i).obj (D i).obj} (hg : ∀ᶠ i in U.f, (g i).IsIso)
    {r j} (h : (b.socket f hf).Lifts (d.socket g hg) r j) :
    b.Lifts d (fun i => ((A i).map (B i) (f i)).asRel.flip ≫ᵣ
      r i ≫ᵣ ((C i).map (D i) (g i)).asRel) j := by
  have l := (b.socket f hf).lifts_mor b f
  have m := (d.socket g hg).lifts_mor d g
  rw [socket_mor] at l m
  simpa using l.flip_aid.seq (h.seq m)

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
