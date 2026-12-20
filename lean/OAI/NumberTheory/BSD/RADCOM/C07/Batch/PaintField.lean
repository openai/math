module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Rig
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Basic

/-!
# Palette laws on field pencil

From VMark event-cut theory applied on a common legal tail.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul
set_option linter.unusedSectionVars false

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}
  [FrameLaw] [Coh.MarkerAPI]

section Setup
variable (L D)

def tokens {C : Sheet} (K : Event → HMat ℕ → C.Cut) : Palette C Stone where
  atVar s := K (s.event L.B D)

abbrev fieldColors := tokens L D (L.eventKer D)

def fieldColorsAt (p : Nat.Primes) (d : ℝ) :=
  tokens L D fun e => (L.fieldPen D).spec (W.place p) d (L.eventKer D e)

end Setup

namespace Active
variable (h : k.Active L D)
include h

theorem field_valid (e : PosExpr Stone) :
    (stoneExpr L.B D e).Valid L.B (eyes D) := stoneExpr_valid e

variable {Λ : Type*}

theorem field_tail (e : PosExpr Stone) :
    L.fieldDom D ⊆
      (stoneExpr L.B D e).tail (fieldAxes L.v.y D) L.B (batchPair D : Pairing Λ) :=
  h.plays.stones_tail L.B e

theorem field_pd {u : HMat ℕ} (hu : u ∈ L.fieldDom D) :
    u.PD (fieldAxes L.v.y D) := pd_of_mem_dpHull hu

section Tokens
variable {C : Sheet} {K : Event → HMat ℕ → C.Cut} {F : Pen T C}
  (n : VMark.TailLattice (fieldAxes L.v.y D) L.B (batchPair D : Pairing Λ) F.full K)
include n

theorem read {u} (hu : u ∈ L.fieldDom D) (e : PosExpr Stone) :
    (tokens L D K).read F e u = K (stoneExpr L.B D e) u := by
  induction e with
  | var => rfl
  | top => exact (n.top (h.field_pd hu)).symm
  | bot => exact (n.bot (h.field_pd hu)).symm
  | inf a b x y =>
    rw [Palette.read_inf, Pi.sup_apply, x, y]
    exact (n.inf (h.field_valid a) (h.field_valid b) (h.field_tail (.inf a b) hu)).symm
  | sup a b x y =>
    rw [Palette.read_sup, Pi.inf_apply, x, y]
    exact (n.sup (h.field_valid a) (h.field_valid b) (h.field_tail (.sup a b) hu)).symm

theorem tokens_laws (hs : F.dom ⊆ L.fieldDom D)
    (hf : ∀ e, F.FlatCut (K (stoneExpr L.B D e))) : (tokens L D K).Laws F where
  flat e := (hf e).congr (fun _ hu => (h.read n (hs hu) e).symm)
  imp {e f} he _ hu := by
    rw [h.read n (hs hu), h.read n (hs hu)]
    exact n.anti (h.field_valid e) (h.field_valid f) (Palette.imp_bind he _) (h.field_pd (hs hu))

end Tokens

variable [VMark.PECTheory]

theorem pec : L.v.PECLaw L.v.y (legs D) 1 :=
  h.ready.toValid.pec k.good h.room

theorem eventCuts : L.v.EventCuts L.v.y (legs D) 1 (batchPair D) :=
  h.pec.events h.plays.batchPair_valid (batchPair_signed D)

theorem field_flat (e : PosExpr Stone) :
    (L.fieldPen D).gen.FlatCut (L.eventKer D (stoneExpr L.B D e)) :=
  (h.eventCuts.pec (h.field_valid e) L.w).flat.over (h.field_tail e)

theorem field_laws : (fieldColors L D).Laws (L.fieldPen D).gen :=
  h.tokens_laws (h.eventCuts.lattice L.B L.w) (Set.Subset.refl _) h.field_flat

theorem field_read {u} (hu : u ∈ L.fieldDom D) (e) :
    (fieldColors L D).read (L.fieldPen D).gen e u = L.eventKer D (stoneExpr L.B D e) u :=
  h.read (h.eventCuts.lattice L.B L.w) hu e

theorem eventKer_base {e : Event} (he : e.Valid L.B (eyes D)) :
    L.eventKer D e (L.fieldPt D) = (L.net D).event L.B (batchPair D) e :=
  h.eventCuts.dp he h.dp (scan_dp D) L.w

theorem field_var (s) :
    (fieldColors L D).atVar s (L.fieldPt D) =
      (L.net D).event L.B (batchPair D) (s.event L.B D) :=
  h.eventKer_base s.event_valid

variable {p : Nat.Primes} {d : ℝ} (hp : p ∈ P) (hd : 0 ≤ d)
include hp hd

theorem spec_pec : L.v.SpecPECLaw L.v.y (legs D) p d :=
  h.ready.toLocal.spec_pec k.good h.room hp hd

theorem field_lawsAt : (fieldColorsAt L D p d).Laws ((L.fieldPen D).red (W.place p) d) := by
  have n := h.spec_pec hp hd
  refine h.tokens_laws (n.lattice h.plays.batchPair_valid (batchPair_signed D) L.B L.w)
    (Set.Subset.refl _) (fun e => ?_)
  exact (n.event h.plays.batchPair_valid (batchPair_signed D) (h.field_valid e) L.w).flat.over
    (h.field_tail e)

theorem field_spec :
    (fieldColors L D).Spec (fieldColorsAt L D p d) (L.fieldPen D) (W.place p) d := by
  intro e u hu
  rw [h.field_read hu]
  exact (h.read (F := (L.fieldPen D).red _ _)
    ((h.spec_pec hp hd).lattice h.plays.batchPair_valid (batchPair_signed D) L.B L.w) hu e).symm

theorem field_varAt (s) :
    (fieldColorsAt L D p d).atVar s (L.fieldPt D) =
      ((L.desk D).locNet L.B L.w p d).event L.B (batchPair D) (s.event L.B D) :=
  h.eventCuts.spec_dp s.event_valid h.dp (scan_dp D) hp hd L.w

end Active
end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
