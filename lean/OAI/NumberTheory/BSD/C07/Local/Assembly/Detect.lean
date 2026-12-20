module

public import OAI.NumberTheory.BSD.C07.Local.Assembly.Overlap
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.PanelSpec
import OAI.NumberTheory.BSD.C04.Packet.Point
import OAI.NumberTheory.BSD.Cat.Grid.Complete

/-!
# Finite offset detection

Take width-many distinct offsets and rays large enough to include
all pairs of unit depth (one pair per label and offset). Then the
moats jointly detect. The number of horizontal packets needed is
*not* bounded uniformly, since horizontal width is unbounded:
we only need the number of offsets uniform.
-/

-- Local workaround to avoid costly instance searches over Kalg.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open RankCircuits.EC (Geo)

open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

def Deep (r : Ray) (B : Box) : Prop :=
  r.l * B.h + (B.band.upper * 1 + 1) ≤ r.e

section

variable {L : Type*} [RankLat L] {G : Type*}

private theorem span_gate (P : BSD.Panel L G) {ι : Type} [Fintype ι]
    {g : ι → G} (hg : Function.Injective g) (h : P.width ≤ Fintype.card ι) :
    (⨆ i, P.pkt (g i) 1) = ⊤ := by
  let Q := P.relabel ⟨g,hg⟩
  have : Q.width ≤ ∑ _i : ι, max (1 : ℝ) 0 := by
    simpa using (show Q.width ≤ (Fintype.card ι : ℝ) from h)
  change (⨆ i, Q.pkt i 1) = _
  simpa [Finset.sup_eq_iSup] using Q.span (d := fun _ => 1) this

private theorem span_full (P : BSD.Panel L G) [Infinite G] :
    (⨆ g, P.pkt g 1) = ⊤ := by
  obtain ⟨n,hn⟩ := exists_nat_gt P.width
  let g : Fin n ↪ G := Fin.valEmbedding.trans (Infinite.natEmbedding G)
  apply top_unique
  rw [← span_gate P g.injective (by rw [Fintype.card_fin]; exact hn.le)]
  exact iSup_le fun _ => le_iSup (fun g => P.pkt g 1) _

end

open RankCircuits EC
open scoped Quaternion

variable {S : ArithSys} {E : Geo} {p : goodPrimes E}
variable {ω : ((S.goodEnv E).place p).Eval}
private theorem finite_mem {C : Stage} [C.Full] {X : C.Obj} {ι : Type} [Fintype ι]
    (U : ι → X.Cut) (x : X) (h : ∀ i, x ∈ U i) : x ∈ (⨅ i, U i) := by
  classical
  have all (s : Finset ι) : x ∈ s.inf U := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.inf_empty]; trivial
    | @insert i s _ ih => rw [Finset.inf_insert]; exact ⟨h i,ih⟩
  simpa [Finset.inf_eq_iInf] using all Finset.univ

namespace Beacon

variable (b : Beacon S E p ω)

theorem horizontal_span [Horiz.PktPanelAPI] {w} (hw : 0 < w) :
    (⨅ g, b.pitH w g 1) = ⊥ := by
  let P := (Horiz.pkt_localPanel S E (pr := goodPrimes E) le_rfl hw).point b.good
  exact congrArg ofDual (span_full P)

variable [RFClosed] {κ : Type} [Finite κ] (D : Kit S E ⊤ κ) (v : Veil κ)
variable {ι : Type} [Fintype ι] {K : ℝ}

theorem vertical_span (h : D.Valid K) {q : ℚ} (hq : 0 < q)
    {g : ι → Dyad} (hg : Function.Injective g)
    (count : (q : ℝ) ≤ Fintype.card ι) :
    (⨅ i, b.pitV D v q (g i) 1) = ⊥ := by
  let P := (h.pkt.law (v.pd hq) v.col v.B v.w).point b.good
  have hp : P.width ≤ Fintype.card ι := by
    change ((v.width q).span (v.u.vec ℚ) : ℝ) ≤ _
    rwa [v.span hq]
  exact congrArg ofDual (span_gate P hg hp)

variable [SlotAPI]

theorem one_cross (q w) {r} (deep : Deep r v.B) (g) :
    b.kernel D v q w r ≤ Cut.cross (b.pitV D v q (g-r.τ) 1) (b.pitH w g 1) := by
  let k : r.tri v.B := ⟨v.B,le_rfl,1,1,zero_le_one,zero_le_one,deep⟩
  refine iInf_le_of_le (g-r.τ) (iInf_le_of_le k ?_)
  simp only [stone, k, sub_add_cancel, pitBox_self, bot_sup_eq]
  exact le_rfl

variable [Horiz.PktPanelAPI]

theorem detect_trench (h : D.Valid K) {r : ι → Ray}
    (deep : ∀ i, Deep (r i) v.B) (inj : Function.Injective (fun i => (r i).τ))
    {q w : ℚ} (hq : 0 < q) (hw : 0 < w)
    (count : (q : ℝ) ≤ Fintype.card ι) :
    (⨅ i, b.kernel D v q w (r i)) = ⊥ := by
  apply bot_unique
  suffices (⨅ i, b.kernel D v q w (r i)) ≤ Cut.cross ⊥ (⨅ g, b.pitH w g 1) by
    simpa [b.horizontal_span hw, Cut.cross] using this
  rw [Cut.cross_iInf]
  refine le_iInf fun g => ?_
  have hj : Function.Injective (fun i => g-(r i).τ) :=
    fun _ _ eq => inj (sub_right_injective eq)
  rw [← b.vertical_span D v h hq hj count, Cut.iInf_cross]
  exact iInf_mono fun i => b.one_cross D v q w (deep i) g

theorem detect (h : D.Valid K) {r : ι → Ray}
    (deep : ∀ i, Deep (r i) v.B) (inj : Function.Injective (fun i => (r i).τ))
    {a} (ha : Hot a) (count : (a ay : ℝ) ≤ Fintype.card ι)
    (x : (b.room D v).obj a) (hx : ∀ i, x ∈ b.moat D v (r i) a) :
    x = 0 := by
  apply (b.linkL D v ha).injective
  rw [map_zero]
  refine funext fun j => ?_
  let y := b.linkL D v ha x j
  have hy : y ∈ (⨅ i, b.kernel D v (a ay) (loftL p a) (r i)) := by
    refine finite_mem _ y fun i => ?_
    have hxi := hx i
    rw [← b.linkL_moat D v ha] at hxi
    exact hxi j
  rw [b.detect_trench D v h deep inj (ha ay) ((ha ax).trans_le (ha.loftL p)) count] at hy
  exact hy

end Beacon
end OAI.NumberTheory.BSD.C07.Local
