module

public import OAI.NumberTheory.Langlands.StageBand
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Page
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.ArrowBasic

/-!
# Peak/Pit from cap, slot, compareOp
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip

open FundamentalCurve Tower Level
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
variable {X : B.R.N}

variable [SecondCountableTopology T.K]

@[expose] public section

abbrev puff (C A : L.Funnel X) (z : L.Z) : Mor C.pit (A.turn z).slot :=
  enter C.arrow ≫ₐ (A.turn z).arrow

def blast (C A : L.Funnel X) (i : Cuff A.slot) : Page i.spool where
  base := C.pit
  slot z := (A.turn z).slot
  eval := C.puff A
  frame z :=
    let m := L.D.translate false z
    (m.g.iso i.wrap).trans (m.giso i.tag)

/-- Stable peak at this width. Slot frame can be chosen *after* padding,
provided we reserve room for the cap kernel as well. -/
def High (C A : L.Funnel X) (F U : Pattern L.Z) (Ω : Wires.Claim L.ground)
    (S : Set L.Z) (c : L.Z → ℝ) : Prop :=
  ∀ (Z : B.R.N), (L.wire Z).rank = 1 → ∀ (i : Cuff (A.pad Z).slot),
  Nonempty (Cuff (C.pad Z).pit) →
  let p := (C.pad Z).blast (A.pad Z) i
  (∀ z, (p.frame z).Strict) → p.Peak F U Ω S c

def Low (C A : L.Funnel X) (U : Pattern L.Z) (Ω : Wires.Claim L.ground) (r : ℝ) : Prop :=
  ∃ T : L.H.B, ∀ (Z : B.R.N), (L.wire Z).rank = 1 → ∀ (i : Cuff (A.pad Z).slot),
    Nonempty (Cuff (C.pad Z).pit) → Nonempty (Cuff (T ⊗ₒ (L.wire Z).inB)) →
      ((C.pad Z).blast (A.pad Z) i).Pit U Ω r

end

variable (C A : L.Funnel X) (j : Cuff C.pit) (i : Cuff A.slot)

abbrev puffOp (z : L.Z) : Mor j.spool.gen i.spool.gen :=
  C.rootIn j ≫ₐ (L.D.translate false z).arrow (A.pipe i)

set_option backward.isDefEq.respectTransparency.types false in
omit [SecondCountableTopology T.K] in
lemma plot_eq (z) : j.wrap.inv ≫ₐ (C.blast A i).plot z = puffOp C A j i z := by
  let m := L.D.translate false z
  let e := L.H.gen.map (enter C.arrow)
  change _ ≫ₐ L.H.gen.map (enter C.arrow ≫ₐ (A.turn z).arrow) ≫ₐ
      m.g.map i.wrap.hom ≫ₐ (m.giso i.tag).hom =
    (_ ≫ₐ e) ≫ₐ _ ≫ₐ m.g.map (A.ga ≫ₐ i.wrap.hom) ≫ₐ _
  have h : L.H.gen.map (A.turn z).arrow = (m.giso X).inv ≫ₐ m.g.map A.ga :=
    A.ga_send m
  erw [L.H.gen.map_seq,h,m.g.map_seq A.ga]
  change _ ≫ₐ (e ≫ₐ ((m.giso X).inv ≫ₐ m.g.map A.ga)) ≫ₐ _ = _
  simp only [Mor.seq_assoc]
  rfl

lemma lift_turn (z : L.Z) {Y Z : B.R.NG} (f : Mor (L.wire Y).gen (L.wire Z).gen) :
    L.liftArrow ((L.D.translate false z).arrow f) = L.wires.score.tr z (L.liftArrow f) := by
  change _ = L.arrowTr _ _
  rw [Level.arrowTr,L.down_liftArrow]

open scoped BenchKit
variable [L.BenchKit]

set_option backward.isDefEq.respectTransparency.types false in
lemma comp_eq (z) :
    L.compareOp (L.liftArrow (C.rootIn j)) (L.liftArrow (A.pipe i)) z 1 =
      j.spool.dispatch i.spool (puffOp C A j i) z := by
  erw [Level.compareOp,L.wires.score.tr_one ((L.strict_liftArrow
    _).mpr (C.rootIn_strict j)).rat,←lift_turn,← L.liftArrow_seq]
  exact (Spool.send_hard _ _ _).symm

open Wires Denoms Context

lemma admitted : L.denoms.Admits
    (L.compareOp (L.liftArrow (C.rootIn j)) (L.liftArrow (A.pipe i))) := by
  refine Admits.seq (dx := fun _ y => L.wires.score.tr y (L.liftArrow (C.rootIn j)))
    (dy := fun x _ => L.wires.score.tr x (L.liftArrow (A.pipe i))) ?_ ?_
  · exact (Background.unary (coord _ 1)
      ((L.strict_liftArrow _).mpr (C.rootIn_strict j))).congr (fun _ => by rw [eval_coord])
  · exact (Background.unary (coord _ 0)
      ((L.strict_liftArrow _).mpr (A.pipe_strict i))).congr (fun _ => by rw [eval_coord])

lemma posed : j.spool.posed i.spool (puffOp C A j i) =
    L.compareOp (L.liftArrow (C.rootIn j)) (L.liftArrow (A.pipe i)) :=
  (admitted ..).ext (comp_eq C A j i)

public lemma peak [L.Coffers] {F U : Pattern L.Z} {Ω : Claim L.ground} {S c}
    (hs : ∀ z, ((C.blast A i).frame z).Strict)
    (ht : L.ground.Tests L.wires.score.nu F
      (L.compareOp (L.liftArrow (C.rootIn j)) (L.liftArrow (A.pipe i))))
    (ha : ∀ x y, U (x/y) = 0 → L.wires.Capped (L.ground.D U x y) (Ω x y)
      (L.compareOp (L.liftArrow (C.rootIn j)) (L.liftArrow (A.pipe i)) x y))
    (hc : ∀ z, z ∉ S → L.transverse.Credit (C.puff A z) (c z)) :
    (C.blast A i).Peak F U Ω S c := by
  have pay (z) (hz : z ∉ S) (hu : U z = 0) : L.payoff (Ω z 1) = c z := by
    have k := ha z 1 (by simpa)
    rw [comp_eq, Spool.dispatch, ← plot_eq] at k
    have cash : L.transverse.Credit (C.puff A z) (L.payoff (Ω z 1)) :=
      Coffers.cash (X := j.spool) (i := j.wrap) j.ok (hs z) k (hc z hz).1
    exact cash.unique (hc z hz)
  refine ⟨hs,pay,j.spool,j.wrap.hom,puffOp C A j i,j.ok.hom,
    ⟨(admitted ..).rings ht (comp_eq C A j i),?_⟩,fun z => ?_⟩
  · rw [posed]
    exact awake ha
  erw [← plot_eq,j.wrap.hom_inv_seq]

set_option backward.isDefEq.respectTransparency.types false in
public lemma pit_of {A' : L.Funnel X} (hr : A.Has A') (i' : Cuff A'.slot) {U Ω}
    (hd : L.denoms.Has U
      (L.compareOp (L.liftArrow (C.rootIn j)) (L.liftArrow (A'.pipe i'))))
    (ha : L.wires.Asleep U Ω
      (L.compareOp (L.liftArrow (C.rootIn j)) (L.liftArrow (A'.pipe i'))))
    {r} (hb : r < L.wires.size j.tag) :
    (C.blast A i).Pit U Ω r := by
  obtain ⟨f,h⟩ := hr
  let r := i.wrap.inv ≫ₐ L.H.gen.map f ≫ₐ i'.wrap.hom
  have hr : i.spool.h.Strict i'.spool.h r :=
    i.ok.inv.seq ((Bundle.strict_map ..).seq i'.ok.hom)
  have pr : A.pipe i ≫ₐ r = A'.pipe i' := by
    have e : A.ga ≫ₐ L.H.gen.map f = A'.ga :=
      (L.H.gen.map_seq ..).symm.trans (congrArg _ h)
    unfold pipe r
    erw [Mor.seq_assoc _ i.wrap.hom, i.wrap.hom_inv_seq, ←Mor.seq_assoc A.ga _, e]
    rfl
  refine ⟨j.spool,i'.spool,j.wrap.inv,fun z => (L.D.translate false z).arrow r,
    hb.trans_eq j.spool.size_tag,j.ok.inv,?_,?_⟩
  · unfold Spool.Crafted Spool.dispatch
    change L.denoms.Sends (fun z => (Spool.hard L _).send (.hard L _) _)
    simp only [Spool.send_hard,lift_turn]
    exact Sends.vertical ((L.strict_liftArrow _).mpr hr)
  · have e (z) : j.wrap.inv ≫ₐ (C.blast A i).plot z ≫ₐ (L.D.translate false z).arrow r =
          puffOp C A' j i' z := by
      erw [← Mor.seq_assoc, plot_eq]
      unfold puffOp
      erw [Mor.seq_assoc (C.rootIn j) _ ((L.D.translate false z).arrow r),
        ← BasedAddMap.arrow_seq, pr]
      rfl
    erw [funext e]
    refine ⟨blade hd (comp_eq C A' j i'), ?_⟩
    rwa [posed]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip
