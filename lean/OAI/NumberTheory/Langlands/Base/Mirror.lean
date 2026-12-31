module

public import OAI.NumberTheory.Langlands.Base.DualityAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirroring.MirrorPass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.Mirror.MirrorPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.ReversalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationAPI.ConjugationClosure
import OAI.NumberTheory.Langlands.Base.DualConjugation

/-!
# The bare-limit form of mirror transport
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith
open scoped Ac

private def identity {S T : Arith} (r : Reversal S T) :
    Conjugation r r (Map.id S).toTMap (Map.id T).toTMap where
  app _ := IsoA.refl _
  natural f := (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  unit := by
    change _ ≫ₐ r.g.map (aid _) ≫ₐ aid _ = aid _ ≫ₐ r.unit.hom
    rw [r.g.map_aid, Mor.seq_aid, Mor.seq_aid, Mor.aid_seq]
  mul X Y := by
    change (r.mul X Y).hom ≫ₐ r.g.map (aid _) ≫ₐ aid _ =
      aid _ ⊗ₐ aid _ ≫ₐ aid _ ≫ₐ (r.mul X Y).hom
    rw [r.g.map_aid, Mor.seq_aid, Mor.seq_aid, Mor.aid_seq, tMap_aid, Mor.aid_seq]
  fits A := by
    let B := r.bundle A
    change (r.bundle {A with iso := ((Map.id S).bundle A).iso}).Fits
      ({B with iso := ((Map.id T).bundle B).iso}) (IsoA.refl _)
    rw [Map.id_bundle_iso, Map.id_bundle_iso]
    exact Bundle.Fits.refl _

variable {I : Type} {U : UFrame I}
  {R R' : I → Arith} {S T L M : Arith}
  {j : Map S L} {k : Map T M}

public theorem bare_mirror (lim : ALim U R j)
    (r : ∀ i, Reversal (R' i) (R i)) (s : Reversal S T)
    (l : Reversal L M) (c : Conjugation s l j.toTMap k.toTMap) :
    ∃ lim' : ALim U R' k, Nonempty (lim.pass.Mirror lim'.pass r s) :=
  ⟨Mirroring.revLimit lim r c, ⟨Mirroring.mirror lim.pass r c (identity s)⟩⟩

public theorem exists_bare_mirror (lim : ALim U R j)
    (r : ∀ i, Reversal (R' i) (R i)) (s : Reversal S T) :
    ∃ M : Arith, ∃ k : Map T M, ∃ lim' : ALim U R' k,
      Nonempty (lim.pass.Mirror lim'.pass r s) := by
  have := ReversalAPI.proved
  have := ConjugationAPI.proved
  obtain ⟨_, ⟨l⟩⟩ := exists_reversal L
  obtain ⟨_, ⟨c⟩⟩ := ConjugationAPI.conjugate s l j
  exact ⟨_, _, bare_mirror lim r s l c⟩

public theorem wide_mirror (lim : ALim U R (Map.id S))
    (r : ∀ i, Reversal (R' i) (R i)) (s : Reversal S T) :
    ∃ lim' : ALim U R' (Map.id T), Nonempty (lim.pass.Mirror lim'.pass r s) :=
  bare_mirror lim r s s (identity s)

variable {A A' : I → Base} {B B' : Base}
  {r : ∀ i, Reversal (A i).R (A' i).R} {s : Reversal B.R B'.R}

/-- For either bare mirror above, relay data remain valid on dual bases. -/
public theorem relay_mirror
    {p : Passage U (fun i => (A i).R) B.R}
    {q : Passage U (fun i => (A' i).R) B'.R}
    (m : p.Mirror q (fun i => (r i).symm) s)
    (h : ∀ i, (A i).Dual (A' i) (r i)) (k : B.Dual B' s)
    (hp : ∃ b : Relay U A B, b.p = p) :
    ∃ b : Relay U A' B', b.p = q := by
  obtain ⟨b, rfl⟩ := hp
  refine ⟨⟨q, fun F v => m.place (fun i => ((h i).place F v).symm)
    (k.place F v) (b.place F v), ?_⟩, rfl⟩
  intro x
  rw [m.unit_eq, Bridge.via_mor, m.mor,
    funext (fun i => (h i).symm.scalar_rev x), b.scalar]
  exact k.scalar_rev x

end OAI.NumberTheory.Langlands.Base
