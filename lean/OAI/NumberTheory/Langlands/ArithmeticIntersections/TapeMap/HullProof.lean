module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.ViaSmall
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Capture
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.TokenExt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut

/-!
# Constructing the intermediate subsystem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open SetTheory.Langlands

open Arith Set Cardinal

/-- Inputs at a full hull carrying the prime family. -/
structure HullInput : Prop where
  ready {R : Arith} [Full R] [Trimmed R] (v : Nat.Primes → R.Place) :
    (∀ p, (v p).weight = 1) → (∀ p q, p ≠ q → (v p).Coprime (v q)) →
    Ambient R ∧ ∀ p, ∃ s : Specialization (v p), s.Good

variable {R S T : Arith} {P : PrimePlaces R} {Q : PrimePlaces S}

theorem HullInput.matches (H : HullInput) [Full T] [Trimmed T]
    (f : Map R T) (g : Map T S) (hf : f.Strong) (hg : g.Strong)
    (hm : (f.seq g).Matches P Q univ) :
    Ambient T ∧ ∃ J, f.Matches P J univ ∧ g.Matches J Q univ := by
  let v p := f.place (P.place p)
  have wt (p) : (v p).weight = 1 :=
    (f.weight_place _).trans (hm.source.weight (mem_univ p))
  have cp (p q) (h : p ≠ q) : (v p).Coprime (v q) :=
    (f.coprime_iff rfl rfl).mpr (hm.source.coprime trivial trivial h)
  obtain ⟨amb,hs⟩ := H.ready v wt cp
  choose s hs using hs
  let J : PrimePlaces T := ⟨v,s⟩
  have j : J.ValidOn univ := ⟨fun _ => wt _, fun _ _ => cp _ _, fun _ => hs _⟩
  exact ⟨amb, J, ⟨hf, hm.source, j, fun _ => rfl⟩,
    ⟨hg, j, hm.target, fun h => (f.seq_place g _).symm.trans (hm.eq h)⟩⟩

theorem hull_rat [Full S] [Full T] (g : Map T S) (hg : g.Strong)
    (A : T.Bundle) (B : S.Bundle) (i : IsoA (g.c A.obj) B.obj) (X : A.Cut) :
    B.Rational (g.subCmp A B i X) → A.Rational X := by
  rw [← Bundle.d_ne_bot, ← Bundle.d_ne_bot]
  have h : B.d (g.subCmp A B i X) = A.d X :=
    (Bundle.d_iso (g.bundle A) B i (g.g.sub X)).trans (hg.d A X)
  rw [h]
  exact id


theorem via_hull [HullAPI] (H : HullInput) [Full S] [Trimmed S]
    {Λ} (ec : R.EC Λ) (m : Map R S) (hm : m.Matches P Q univ)
    {L} {u : Tape Q L}
    {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]
    (l : u.Label G) (Z : Set S.C) (hz : Z.Countable) :
    Nonempty (ViaSmall m P l Z Λ) := by
  have hc := ec.large.continuum_lt.le
  have hi := aleph0_lt_continuum.le.trans hc
  let := hz.to_subtype
  let tok : Z → S.Token := fun x => .obj .c x.1
  let D := capture l ∪ range tok
  let := TopologicalSpace.metrizableSpaceMetric G
  have small := (capture_small l).union ((SmallIndex.countable Z).range tok)
  obtain ⟨T,full,tr,size,g,hg,inj,sub,lift⟩ :=
    HullAPI.hull S Λ hc ec.large.power_aleph0 (D ∪ range m.token)
      ((mk_union_le ..).trans ((add_le_add (small.card.trans hc)
        (mk_range_le.trans (ec.size.token hi))).trans (add_eq_self hi).le))
  obtain ⟨f,hf,t⟩ := lift m hm.strong (fun _ h => sub (Or.inr h))
  have e : f.seq g = m := Map.token_ext (fun x => (f.token_seq g x).trans (t x))
  subst m
  obtain ⟨amb,J,fl,gr⟩ := H.matches f g hf hg hm
  obtain ⟨data⟩ := capture_lift g inj l (fun _ h => sub (Or.inl (Or.inl h)))
  exact ⟨{
    T := T
    J := J
    trimmed := tr
    size := size
    left := f
    right := g
    hl := fl
    hr := gr
    iso := fun _ => IsoA.refl _
    sub := fun x hx => (g.obj_mem_range_iff .c x).mp
      (sub (Or.inl (Or.inr ⟨⟨x,hx⟩,rfl⟩)))
    data := data
    rat := hull_rat g hg
  }⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
