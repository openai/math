module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Spokes
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Spin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Ink
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Cable
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.Incidence

/-!
# Reading a fleet by wire

Projection of fleet slot lanes to wires. Here the fleet rows
and chosen shapes are constant across batches. Project also to one
of a finite number of summands.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open Filter Studio Scale Fabric
open scoped Classical Studio.Slices

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {I : Batch}

abbrev fixed {E : Point} (T : Zoom E) (I : Batch) (F : ℕ → Fabric E.R (Paint K)) :=
  T.fleet (fun n (_ : I n) => F n)

/-- N-dependent spokes. -/
structure Peel {E : Point} (T : Zoom E) (I : Batch)
    (F G : ℕ → Fabric E.R (Paint K)) (B : Type) [Fintype B] where
  sp (n : ℕ) : (G n).Spokes (F n) B

namespace Peel

variable {E : Point} {T : Zoom E} {F G : ℕ → Fabric E.R (Paint K)}
  {B : Type} [Fintype B] (p : Peel T I F G B)

abbrev dock {R : Type} [Ring R] (G : ℕ → Fabric R (Paint K)) (c : Set (Paint K)) (d : ℕ → Paint K) :=
  fun n => (G n).slot c (d n)

local notation "FF" => fun n (_ : I n) => F n
local notation "P" => fixed T I F

variable {c l : Set (HD I K)} {c' l' : Set (Paint K)}
  {d e r : HD I K} {d' e' r' : ℕ → Paint K}
  (hc : Cart c (fun _ _ => c')) (hl : Cart l (fun _ _ => l'))
  (hd : Draw d (fun n _ => d' n)) (he : Draw e (fun n _ => e' n))
  (i : B)

def read : ((P).slot c d).H 1 →ₗ[T.target.R] Wire T (dock G c' d') :=
  (send T (X := dock F c' d') (fun n => ((p.sp n).pr c' i).diag (d' n))).comp <|
    (T.pickLane _ I.first).comp ((T.slotChart FF hc hd).H 1).toLinearMap

lemma rep_read (x) :
    ∀ᶠ ω in T.env, T.rep (p.read hc hd i x) ω =
      (((p.sp _).pr c' i).diag (d' _)).H 1
        ((T.slotChart FF hc hd).repH 1 x ω (I.first _)) := by
  let y := (T.slotChart FF hc hd).H 1 x
  let f : Cable (dock F c' d') (dock G c' d') :=
    fun n => ((p.sp n).pr c' i).diag (d' n)
  filter_upwards [send_live T f (T.pickLane _ I.first y), T.rep_pickLane _ I.first y]
    with ω a b
  exact a.trans (congrArg _ b)

lemma separate {x : ((P).slot c d).H 1} (h : ∀ i, p.read hc hd i x = 0) :
    ((T.fleetSpin I F).act I.e c d).H 1 x = 0 := by
  rw [← T.pickLane_H_zero I F hc hd, T.pickLane_zero_iff]
  have a (i : B) := p.rep_read hc hd i x
  simp_rw [h] at a
  filter_upwards [eventually_all.mpr a, T.rep_zero (X := fun n => (dock G c' d' n).H 1)]
    with ω ha hz
  apply ((p.sp _).slotH _ _ _).injective
  rw [map_zero]
  exact funext fun i => (ha i).symm.trans hz

/-- A fee operator projects through the spokes. -/
def Images (hc : Cart c (fun _ _ => c')) (hr : Draw r (fun n _ => r' n))
    (a : (P).Op P c r) (v : ∀ n, (G n).Op (G n) c' (r' n)) : Prop :=
  ∃ u : ∀ n, (F n).Op (F n) c' (r' n),
    T.InksOp FF FF hc hr a (fun n _ => u n) ∧
    ∀ᶠ n in uf.f, ∀ j,
      ((p.sp n).pr c' j).putL (u n) = (v n).putR ((p.sp n).pr c' j)

variable {p hc} {hr : Draw r (fun n _ => r' n)}
  {a : (fixed T I F).Op (fixed T I F) c r} {v : ∀ n, (G n).Op (G n) c' (r' n)}

lemma Images.cut (h : p.Images hc hr a v) (s : c ⊆ l) (s' : c' ⊆ l') :
    p.Images hl hr (a.cut s) (fun n => (v n).cut s') := by
  obtain ⟨u,h,k⟩ := h
  refine ⟨fun n => (u n).cut s', h.restrict hl _ (Eventually.of_forall
    fun n _ => ⟨(F n).covers_subset s', rfl⟩), ?_⟩
  filter_upwards [k] with n kn j
  have e := congrArg (fun z => z.cut s') (kn j)
  rw [Op.cut_putL, Op.cut_putR] at e
  unfold Op.cut at e
  rw [Spokes.restrict_pr] at e
  exact e

def run (v : ∀ n, (G n).Op (G n) c' (r' n)) (d' e' : ℕ → Paint K) :
    Cable (dock G c' d') (dock G c' e') :=
  fun n => dispatch (v n) (d' n) (e' n)

lemma Images.read (h : p.Images hc hr a v) (s : d + r ≤ e) (x : ((P).slot c d).H 1) :
    p.read hc he i ((a.map s).H 1 x) =
      send T (run v d' e') (p.read hc hd i x) := by
  obtain ⟨u,h,k⟩ := h
  apply T.ext
  filter_upwards [h.repH hd he s 1 x, T.eventually k, T.eventually (((hd.add hr).le he).mp s),
    p.rep_read hc hd i x, p.rep_read hc he i ((a.map s).H 1 x),
    send_live T (run v d' e') (p.read hc hd i x)] with ω h₁ h₂ h₃ h₄ h₅ h₆
  have sn := h₃ (I.first _)
  rw [h₅, h₆, h₄, h₁ _ sn, run, dispatch_eq _ sn,
    ← LinearMap.comp_apply, ← DC.Hom.comp_H, ← Op.putL_map, h₂, Op.putR_map,
    DC.Hom.comp_H, LinearMap.comp_apply]

variable (p hc)

lemma images_id : p.Images hc (r' := fun _ => 0) draw_zero (Op.id _ _) (fun _ => Op.id _ _) := by
  refine ⟨fun _ => Op.id _ _, Point.Transfer.InksOp.id, Eventually.of_forall fun n j => ?_⟩
  exact (Op.putR_id _).trans (Op.id_putL _).symm

lemma read_up (s : d ≤ e) (x : ((P).slot c d).H 1) :
    p.read hc he i (((P).up c s).H 1 x) =
      send T (X := dock G c' d') (Y := dock G c' e') (fun _ => sendUp ..)
        (p.read hc hd i x) :=
  (p.images_id hc).read hd he i ((add_zero d).le.trans s) x

lemma read_res (s : c ⊆ l) (s' : c' ⊆ l') (x : ((P).slot c d).H 1) :
    p.read hl hd i (((P).res s d).H 1 x) =
      send T (X := dock G c' d') (Y := dock G l' d') (fun n => (G n).res s' _)
        (p.read hc hd i x) := by
  let f : Cable (dock G c' d') (dock G l' d') := fun n => (G n).res s' _
  have h := Point.Transfer.repH_to hc hl hd hd ((P).to_res s d) 1 x
  apply T.ext
  filter_upwards [h, p.rep_read hl hd i (((P).res s d).H 1 x),
    send_live T f (p.read hc hd i x), p.rep_read hc hd i x] with ω h a b y
  have h := h (I.first _) ((F _).to_res s' _)
  have sq := ((p.sp (T.idx ω)).pr c' i).cut_res s' (add_zero (d' (T.idx ω))).le
  unfold Op.cut at sq
  rw [Spokes.restrict_pr] at sq
  rw [y] at b
  refine a.trans (Eq.trans ?_ b.symm)
  unfold res f
  rw [h, ← LinearMap.comp_apply, ← DC.Hom.comp_H, ← LinearMap.comp_apply, ← DC.Hom.comp_H]
  unfold res at sq
  unfold Op.diag
  rw [sq]
  rfl

end Peel

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
