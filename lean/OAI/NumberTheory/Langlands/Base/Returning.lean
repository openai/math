module

public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridgeAPI.PlaceAPI
public import Mathlib.SetTheory.Cardinal.Continuum

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReturnFilter.ReturnPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceSeq
import OAI.NumberTheory.Langlands.AlgClosure.Countable
import OAI.NumberTheory.Langlands.LFieldCountable

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections Arith Cardinal Filter
open scoped Ac

variable {A B C : Base} {m : Map A.R B.R} {κ : Cardinal.{0}}

theorem Preserves.returning (h : A.Preserves B m) (F : ReturnFilter m κ) (hc : 𝔠 < κ) :
    ∀ᶠ r in F.l, B.Preserves A r.toMap := by
  have small (X : Type) [Countable X] : #X < κ :=
    mk_le_aleph0.trans_lt (aleph0_lt_continuum.trans hc)
  have pl : ∀ᶠ r in F.l, ∀ K w, r.place (B.place K w) = A.place K w :=
    (eventually_cardinal_forall (small LField)).mpr fun K =>
      (eventually_cardinal_forall (small (Place K))).mpr fun w =>
        F.place_eq (h.place ..) hc
  have nt : ∀ᶠ r in F.l, ∀ x, r.c.map (m.c.map (A.scalar x)) ≫ₐ r.backC _ =
      r.backC _ ≫ₐ A.scalar x :=
    (eventually_cardinal_forall (small _)).mpr (fun _ => F.naturalC _)
  filter_upwards [pl, nt, F.unitC] with r hp hn hu
  refine ⟨hp, fun x => ?_⟩
  let i := r.tc.unit.trans (r.c.iso m.tc.unit)
  have p : i.hom ≫ₐ r.backC _ = aid _ := by
    convert hu using 1
    exact Mor.seq_assoc ..

  have q : i.inv = r.backC _ := i.hom_isIso.cancel_left.mp (i.hom_inv.trans p.symm)
  rw [← h.scalar, AF.map_seq, AF.map_seq, Mor.seq_assoc, Mor.seq_assoc,
    ← Mor.seq_assoc]
  change i.hom ≫ₐ _ ≫ₐ i.inv = _
  rw [q, hn, ← Mor.seq_assoc, p, Mor.aid_seq]

theorem Preserves.seq {n : Map B.R C.R} (h : A.Preserves B m) (k : B.Preserves C n) :
    A.Preserves C (m.seq n) where
  place K w := by rw [Map.seq_place, h.place, k.place]
  scalar x := by
    rw [← k.scalar, ← h.scalar, n.c.map_seq, n.c.map_seq, Mor.seq_assoc,
      Mor.seq_assoc, ← Mor.seq_assoc n.tc.unit.hom]
    rfl


theorem preserves_id (A : Base) : A.Preserves A (Map.id _) where
  place K w := Map.id_place _
  scalar x := by
    change aid _ ≫ₐ A.scalar x ≫ₐ aid _ = _
    rw [Mor.aid_seq, Mor.seq_aid]

variable {I : Type} {U : UFrame I}

theorem Relay.preserves [PlaceBridgeAPI] (r : Relay U (fun _ => A) B)
    (d : Diagonal r.p m) : A.Preserves B m where
  place K w := d.place_iff.mp ⟨r.place K w⟩
  scalar x := (d.unit_mor _).symm.trans (r.scalar x)

theorem Preserves.relay_fields (h : A.Preserves B m)
    {p : Passage U (fun _ => A.R) B.R} (d : Diagonal p m) :
    (∀ K w, Nonempty (PlaceBridge p (fun _ => A.place K w) (B.place K w))) ∧
    ∀ x, p.unit.mor p.unit (fun _ => A.scalar x) = B.scalar x :=
  ⟨fun K w => d.place_iff.mpr (h.place K w), fun x => (d.unit_mor _).trans (h.scalar x)⟩

def Preserves.toRelay (h : A.Preserves B m)
    {p : Passage U (fun _ => A.R) B.R} (d : Diagonal p m) :
    Relay U (fun _ => A) B where
  p := p
  place K w := Classical.choice ((h.relay_fields d).1 K w)
  scalar := (h.relay_fields d).2

end OAI.NumberTheory.Langlands.Base
