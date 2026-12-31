module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Alignment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.LabelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.SlotProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction

/-!
# Phase under tape alignment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Alignment

open Arith
open scoped Ac

variable {R : Arith}
variable {P : PrimePlaces R} {L} {t u : Tape P L}
variable (x : Alignment t u) (ht : t.Valid) (hu : u.Valid)

include ht hu in
/-- Automatic compatibility on crossing windows. -/
theorem cross {p} (hp : p ∈ t.uses) {k B C a b} (h : Cross p k B C a b) (w) :
    t.cross p B C w a b ≫ₐ (P.reduce p a b).map (x.j C w).hom =
      (P.reduce p a b).map (x.j B w).hom ≫ₐ u.cross p B C w a b := by
  let F := P.reduce p a b
  have hp' := x.uses ▸ hp
  let y := max (max w 0) (B.age * logPrime p)
  have hy : 0 ≤ y := le_max_of_le_left (le_max_right ..)
  have high : t.cross p B C y a b ≫ₐ F.map (x.j C y).hom =
      F.map (x.j B y).hom ≫ₐ u.cross p B C y a b := by
    apply (ht.evR_epic hp (le_max_right ..) a b).cancel.mp
    unfold Tape.evR
    rw [← Mor.seq_assoc, ht.ev_cross hp h hy, ← F.map_seq,
        ← Mor.seq_assoc, ← F.map_seq, x.ev, x.ev, F.map_seq, F.map_seq,
        Mor.seq_assoc, hu.ev_cross hp' h hy]
  have le : w ≤ y := le_max_of_le_left (le_max_left ..)
  obtain ⟨q,hq,ne⟩ := ht.exists_other p
  apply (hu.radSR_iso hp' (x.uses ▸ hq) ne C le a b).monic.cancel.mp
  have rad (D) :
      F.map (x.j D w).hom ≫ₐ F.map (u.radS q D w y) =
        F.map (t.radS q D w y) ≫ₐ F.map (x.j D y).hom := by
    rw [← F.map_seq, ← F.map_seq, x.radS]
  unfold Tape.radSR
  rw [Mor.seq_assoc, rad,
    ← Mor.seq_assoc, ← ht.radS_cross hp hq h le,
    Mor.seq_assoc, high, ← Mor.seq_assoc, ← rad, Mor.seq_assoc,
    hu.radS_cross hp' (x.uses ▸ hq) h le, Mor.seq_assoc]

private def red (v : R.Place) : Reduct (Map.id R).toAddMap v v where
  iso _ _ := .refl _

private def mkChange (x : Alignment t u) (ht : t.Valid) (hu : u.Valid) :
    Change (Map.id R).toAddMap 1 t u where
  scales := (Map.id R).dilates
  uses := x.uses.symm
  mult := by rw [one_mul, x.mult]
  i := x.i
  j := x.j
  ev := x.ev _ _
  res := x.res _ _ _
  radT := x.radT _ _ _
  radS := x.radS _ _ _ _
  red _ := red _
  cross {p} hp {_ B C w a b} h := by
    let F := P.reduce p a b
    change t.cross p B C w a b ≫ₐ aid _ ≫ₐ F.map (x.j C w).hom =
      (aid _ ≫ₐ F.map (x.j B w).hom) ≫ₐ u.cross p B C w a b
    rw [Mor.aid_seq, Mor.aid_seq, x.cross ht hu hp h]

private theorem push_cmp (A D : R.Bundle) (i : IsoA A.obj D.obj) :
    (A.map D i.hom).push = (Map.id R).subCmp A D i := by
  funext X
  change _ = (((Map.id R).bundle A).iso.inv ≫ₐ R.η.map i.hom ≫ₐ D.iso.hom).push
    ((AF.id _).sub X)
  rw [AF.id_sub, Map.id_bundle_iso]
  rfl

variable {G : Type} [MeasurableSpace G] {l : t.Label G}

private theorem cells : (x.mkChange ht hu).Cells l (x.label l) :=
  fun B w _ _ => congrFun (push_cmp _ _ (x.j B w)) _

variable [Ambient R] [Group G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]

include ht hu in
theorem preserves (hl : l.Valid) :
    PreservesLabel l (x.label l) x.slot x.src := by
  have := slotInput
  let y := x.mkChange ht hu
  have h1 : x.slot = y.slot :=
    funext fun B => funext fun w => push_cmp _ _ (x.j B w)
  have h2 : x.src = y.src := funext fun w => push_cmp _ _ (x.i w)
  rw [h1,h2]
  exact y.preserves (x.cells ht hu) ht hu hl

include hu

theorem prePhase {m : PrimeMotion P G} (h : l.PrePhase m) :
    (x.label l).PrePhase m := by
  have := slotInput
  exact (x.mkChange h.tape hu).prePhase (x.cells h.tape hu) hu h h.motion rfl fun _ _ =>
    ⟨id, Function.surjective_id, fun _ _ _ => (one_mul _).symm, rfl⟩

theorem phase {m : PrimeMotion P G} (h : l.Phase m) :
    (x.label l).Phase m :=
  ⟨x.prePhase hu h.toPrePhase, h.horizon⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Alignment
