module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Change.Slots.Preserves
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.LabelLocal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Transport of the local phase law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open scoped Ac
open Arith

variable {R S : Arith} {m : AddMap R S} {r : ℝ}
variable {v : R.Place} {w : S.Place}

/-- Local length comparison. -/
def Reads (m : AddMap R S) (r : ℝ) (e : v.Eval) (e' : w.Eval) : Prop :=
  ∀ X, v.IsLocal X → e'.len (m.c X) = r * e.len X

namespace Reads

theorem tensorLeft (A : R.Bundle) (e : v.Eval) :
    Reads A.tensorLeft A.rank e e :=
  fun _ => e.len_tensor A

theorem subVia {e : v.Eval} {e' : w.Eval} (h : Reads m r e e')
    {a b : ℝ} {X : R.C} {Y : S.C}
    (i : IsoA (m.c (v.reduce a b X)) (w.reduce a b Y))
    (U : Sb (v.reduce a b X)) :
    e'.len (m.c.subVia i U).obj = r * e.len U.obj := by
  obtain ⟨j, _⟩ := m.exactC.carries_incl (i := i) (S := U) rfl
  rw [← h _ ((v.isLocal_reduce ..).of_monic U.incl_monic)]
  exact (e'.len_iso_aux ((w.isLocal_reduce ..).of_monic (Sb.incl_monic _)) j).symm

end Reads

namespace Change

mk_iff_of_inductive_prop OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.LocalAt OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.Change.local_iff

variable {P : PrimePlaces R} {Q : PrimePlaces S} {L}
variable {t : Tape P L} {u : Tape Q L} {x : Change m r t u}
variable {G : Type} [MeasurableSpace G] {l : t.Label G} {l' : u.Label G}

def CellsVisible (l : t.Label G) : Prop :=
  ∀ B y s, MeasurableSet s → (t.S B y).Visible (l.cell B y s)

theorem CellsVisible.of_dense [IsDense R] : CellsVisible l :=
  fun B y _ _ => IsDense.dense (t.S B y) _

namespace Cells

variable (c : x.Cells l l') (hv : CellsVisible l)
variable {p : Nat.Primes} (hp : p ∈ t.uses)
variable [(P.spec p).Good] [(Q.spec p).Good]

include c hv hp

theorem spCell (B y a b) {s} (hs : MeasurableSet s) :
    l'.spCell p B y a b s =
      m.c.subVia ((x.red hp).cmp a b (x.j B y)) (l.spCell p B y a b s) := by
  rw [Tape.Label.spCell, c B y s hs]
  exact x.scales.sp_subCmp (P.spec p) (Q.spec p) ((x.red hp).iso a b) _ _ _
    (hv B y s hs)

theorem localAt_iff [Group G] [MeasurableMul G] (k : P.Eval p → G)
    (g : Q.Eval p → P.Eval p) (hg : Function.Surjective g)
    (reads : ∀ e, Reads m r (g e) e) :
    l'.LocalAt p (fun e => k (g e)) ↔ l.LocalAt p k := by
  rw [local_iff, local_iff]
  refine and_congr ?_ ?_
  · refine forall_congr' fun B => forall_congr' fun y => forall_congr' fun a =>
      forall_congr' fun b => forall_congr' fun s => forall_congr' fun _ =>
      forall_congr' fun hs => ?_
    rw [c.spCell hv hp _ _ _ _ hs, c.spCell hv hp _ _ _ _ hs.compl,
      ← m.exactC.subVia_inf,
      ← m.c.subVia_bot ((x.red hp).cmp a b (x.j B y))]
    exact (x.scales.faithfulC.subVia_injective _).eq_iff
  · refine forall_congr' fun j => forall_congr' fun B => forall_congr' fun C =>
      forall_congr' fun y => forall_congr' fun a => forall_congr' fun b =>
      forall_congr' fun s => ?_
    rw [hg.forall]
    refine forall_congr' fun e => forall_congr' fun hx => forall_congr' fun hs => ?_
    dsimp only
    have ht : MeasurableSet ((· * k (g e) ^ j) ⁻¹' s) :=
      hs.preimage (measurable_id.mul_const _)
    rw [c.spCell hv hp _ _ _ _ ht, c.spCell hv hp _ _ _ _ hs,
      ← (x.cross hp hx).subVia_push m.exactC, ← m.exactC.subVia_sup,
      (reads e).subVia, (reads e).subVia]
    exact mul_right_inj' x.scales.pos.ne'

end Cells
end Change

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
