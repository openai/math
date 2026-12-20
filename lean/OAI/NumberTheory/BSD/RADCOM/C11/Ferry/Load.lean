module
public import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Chest
public import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Bridge
import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Window
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Tensor
import OAI.NumberTheory.BSD.RADCOM.C06.Label.Restrict
import OAI.NumberTheory.BSD.RADCOM.C11.World.Iso

/-!
# Load vertical chest from Stage E

Use unary and pair success windows. Labels restrict via
intertwining along the success summand inclusion. On pairs,
use frame domain specifically along the inclusion composed
with the canonical word tensor identification, so pair
carriers are literally the products after restriction.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet OAI.NumberTheory.HeckeWeil.AR

open Arr StageE C12 C11EC
open scoped Quaternion

variable {C : Sheet} [C.Tensor] [C.Length]
  {X : C.Ob} {a : ℕ} {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

local notation "J" => I ⊕ I
local notation "sp" => X.wordSplit (Equiv.refl J)
local notation "g" => Arr.inv sp

namespace Load

section
variable [C.Ranked] [C.Ab] (e : StageE X a I)

/-- Successful frame label with its Boolean flag dropped. -/
def label : Label e.carrier.End e.S.Val :=
  (e.U.sub e.success).snd

/-- Successful pair inclusion. -/
def both : C.Arr := g ⊚ e.incl * e.incl

def reduced : Label (e.carrier * e.carrier).End e.S.PairVal :=
  ((label e).tensor (label e)).pair e.rel

def forget : e.PairVal → e.S.PairVal :=
  Prod.map (Prod.map Prod.snd Prod.snd) id

omit [C.Ab] in
theorem measurable_forget : Measurable (forget e) :=
  (measurable_snd.prodMap measurable_snd).prodMap measurable_id

def yes : Set e.PairVal := Prod.fst ⁻¹' (e.good ×ˢ e.good)

theorem unary_window : Window e.U (label e) e.good Prod.snd e.incl := by
  refine ⟨e.measurableSet_good, measurable_snd, (X.word I).mono_incl _, ?_,
    (e.U.stable_cut e.good).incl.map measurable_snd⟩
  exact (X.word I).im_incl (e.U.cut_le_full _)

omit [C.Length] [DecidableEq I] [Nonempty I] [C.Ranked] [C.Ab]
theorem g_on : g :ₒ X.word I * X.word I ⟶ X.word J :=
  ⟨(src_inv _).trans (X.wordSplit_on _).tgt, (tgt_inv _).trans (X.wordSplit_on _).src⟩

theorem g_iso : (g).Iso :=
  (X.wordSplit_iso _).inv

end

variable [C.Complete] [C.Rectangle] [C.ProductLength] [C.Ab] [C.Biexact] [C.Linear KB]

section Pair

variable {w : Words X PProbe} {P : WordOps X} {e : StageE X a I} (he : e.Valid w P)

include he

omit [C.Biexact] in
set_option synthInstance.maxHeartbeats 80000 in
theorem comm_ambient : (e.U.snd.tensor e.U.snd).Commutes e.R := by
  unfold Label.snd
  rw [← Label.map_tensor _ _ measurable_snd measurable_snd]
  exact he.comm.symm.map_left _

set_option synthInstance.maxHeartbeats 80000 in
theorem comm : ((label e).tensor (label e)).Commutes e.rel := by
  have w₁ := unary_window e
  exact Label.commutes_of_mono (w₁.label.tensor w₁.label) he.intertwines
    (w₁.mono.mul w₁.mono) (comm_ambient he)

set_option synthInstance.maxHeartbeats 80000 in
theorem reduced_inter :
    (reduced e).Intertwines (e.joint.map (forget e)) (e.incl * e.incl) := by
  have w₁ := unary_window e
  rw [reduced, forget, joint,
    Label.map_prodMap_pair he.comm.symm (measurable_snd.prodMap measurable_snd) measurable_id,
    Label.map_id, Label.map_tensor _ _ measurable_snd measurable_snd]
  rw [← Label.snd]
  apply Label.intertwines_prod
  · rw [Label.fst_pair (comm he), Label.fst_pair (comm_ambient he)]
    exact w₁.label.tensor w₁.label
  · rw [Label.snd_pair (comm he), Label.snd_pair (comm_ambient he)]
    exact he.intertwines

set_option synthInstance.maxHeartbeats 80000 in
theorem pair_window : Window e.pair (reduced e) (yes e) (forget e) (both e) := by
  have hgood := e.measurableSet_good
  have hmerge : e.joint.Intertwines e.pair g :=
    e.joint.push_iso g_on g_iso
  have w₁ := unary_window e
  refine ⟨(hgood.prod hgood).preimage measurable_fst, measurable_forget e,
    ?_, ?_, (reduced_inter he).andThen (hmerge.map (measurable_forget e))⟩
  · exact g_iso.mono.comp (w₁.mono.mul w₁.mono)
      ((w₁.on.mul w₁.on).tgt.trans g_on.src.symm)
  · rw [both, im_comp, ← hmerge.map_cut_epi g_iso.epi, im_mul, w₁.im, joint, yes,
      ← Label.cut_map _ measurable_fst (hgood.prod hgood), ← Label.fst,
      Label.fst_pair he.comm.symm, Label.cut_tensor _ _ hgood hgood]

end Pair

variable {β : Beta}

def port (w : Plane β X) (P : WordOps X) (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] :
    Port (w.frameShell K) (X.word K) (mp (K × Fin 2)) where
  op := (P.point K).toOp
  q := w.frameShapes K
  base := (X.word K).familyBase

variable {w : Plane β X} {P : WordOps X}
variable (rich : P.Rich w.words)

include rich in
omit [C.Rectangle] [C.ProductLength] [C.Biexact] in
theorem marked {α : Type*} [MeasurableSpace α] {L : Label (X.word I).End α}
    (h : P.Adm w.words L) (p : I → PProbe) :
    (port w P I).Marked (w.frameChart p) L where
  valid := rich.robust p
  acts E :=
    ⟨h.integral p E, fun a =>
      congrArg Ob.Hom.arr (h.centralizes E a).eq.symm⟩

variable {e : StageE X a I} {b : w.PairBox I}

set_option maxHeartbeats 800000 in
/-- Load vertical chest from success windows. -/
public theorem loaded (rich : P.Rich w.words) (he : e.Valid w.words P) (hb : w.BoxLaws b) :
    ∃ c : Chest (w.frameShell I) (w.frameShell (I ⊕ I)) a I,
      c.Valid (w.unaryChart I) (w.pairChart I) b ∧
      ∀ z, Retracted (w.unaryChart I z) c.one.base (X.word I).familyBase := by
  have u := unary_window e
  have v := pair_window he
  let p := port w P I
  let q := port w P J
  have pu (z) : p.Marked (w.unaryChart I z) e.U := marked rich he.unary_adm _
  have qv (z z') : q.Marked (w.pairChart I z z') e.pair := marked rich he.pair_adm _
  obtain ⟨t, jt⟩ := u.exists_intertwines (pu 0)
  obtain ⟨s, js⟩ := v.exists_intertwines (qv 0 0)
  let j : p.op.Joins p.op q.op left right g :=
    (P.product (.refl J)).toJoins
  let c : Chest (w.frameShell I) (w.frameShell J) a I := {
    X := mp (I × Fin 2)
    marks := StageE.marks
    P := mp (J × Fin 2)
    left := left
    right := right
    W := e.carrier
    one := p.restrict e.incl t
    two := q.restrict (both e) s
    j := joinRestrict j jt js v.mono
    frames := e.S
    Y := label e
    R := e.rel
  }
  refine ⟨c, ?_, fun z => u.retracted (pu z) jt⟩
  refine {
    blank := hb.zero
    boxed := hb.boxed
    pos := ?_
    one := fun z => u.valid (pu z) jt
    two := fun z z' => v.valid (qv z z') js
    box := ?_
    gen := rich.generates (.refl J)
    cocycle := he.cocycle
    comm := comm he
    unary_acts := fun z => (u.marked (pu z) jt).acts
    pair_acts := fun z z' => (v.marked (qv z z') js).acts
    opt := ?_
    bound := ?_
  }
  · change 0 < e.carrier.rk
    rw [carrier, success, Ob.rk_sub (e.U.cut_le_full e.good)]
    exact he.pos
  · intro z z'
    have law := (qv z z').valid.law
    have box := (hb.boxed z z').tight (pu z).valid.law (pu z').valid.law law
      (u.tight (pu z) jt) (u.tight (pu z') jt)
    have inv := (hb.split z z').inv law
    have box' := inv.comp_mono law inv.iso.mono box
    exact box'.isom_src law (v.tight (qv z z') js) v.mono v.on.src
  · intro x r
    exact u.opt (pu 1) jt (unaryLine x) (e.measurableSet_high x r) r (he.high_opt x r).2
  · intro z z' x y H hH r h
    exact v.bound (qv z z') js (pairLine x y) hH r
      (he.pair_bound x y z z' H hH r h)

end Load
end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
