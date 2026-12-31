module

public import OAI.NumberTheory.Langlands.Biscore.BiscoreOps
public import Mathlib.Topology.Algebra.Group.Order
import OAI.NumberTheory.Langlands.Meter.Split

/-!
# Splitting by opposite pairs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Biscore
open RankMetric Filter Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P Q : Biscore L} {x y : L}

theorem Splits.flip (hx : P.Splits x) : (-P).Splits x := by
  let := Ranked.metricSpace L
  intro t
  simp only [flip_pos, flip_neg]
  have hneg : Tendsto (fun s => -s) (𝓝[>] (-t)) (𝓝[<] t) := by
    exact tendsto_neg_nhdsGT_neg
  apply tendsto_nhds_unique _ (tendsto_const_nhds (f := 𝓝[>] (-t)))
  have hc : Continuous (fun ab : L × L => x ⊓ ab.1 ⊔ x ⊓ ab.2) :=
    (continuous_const.inf continuous_fst).sup (continuous_const.inf continuous_snd)
  refine Tendsto.congr' ?_ (hc.continuousAt.tendsto.comp
    (((P.neg.tendsto_gt_left t).comp hneg).prodMk_nhds (P.pos.tendsto_ge_right (-t))))
  exact Eventually.of_forall fun s => (sup_comm ..).trans (hx s)

theorem splits_bot (P : Biscore L) : P.Splits ⊥ := by simp [Splits]

theorem splits_top (P : Biscore L) : P.Splits ⊤ := by
  intro t
  rw [top_inf_eq, top_inf_eq, (P.isCompl t).sup_eq_top]

theorem splits_iff_proj : P.Splits x ↔
    ∀ t, (x ⊔ P.neg.gt (-t)) ⊓ P.pos.ge t ≤ x :=
  forall_congr' fun t => Meter.Binary.iff_projection (P.isCompl t)

theorem Splits.sup (hx : P.Splits x) (hy : P.Splits y) : P.Splits (x ⊔ y) :=
  fun _ => Meter.Binary.sup (hx _) (hy _)

theorem Splits.inf (hx : P.Splits x) (hy : P.Splits y) : P.Splits (x ⊓ y) :=
  fun _ => Meter.Binary.inf (hx _) (hy _) (P.isCompl _)

theorem splits_iSup {ι : Sort*} {f : ι → L} (h : ∀ i, P.Splits (f i)) :
    P.Splits (⨆ i, f i) := by
  intro t
  refine Meter.Binary.of_le (iSup_le fun i => (h i t).symm.le.trans ?_)
  exact sup_le_sup (inf_le_inf_right _ (le_iSup f i)) (inf_le_inf_right _ (le_iSup f i))

theorem splits_iInf {ι : Sort*} {f : ι → L} (h : ∀ i, P.Splits (f i)) :
    P.Splits (⨅ i, f i) := by
  apply splits_iff_proj.mpr
  intro t
  exact le_iInf (fun i =>
    (inf_le_inf_right _ (sup_le_sup_right (iInf_le f i) _)).trans
    (splits_iff_proj.mp (h i) t))

theorem isClosed_splits [MetricSpace L] [RankMetric L] :
    IsClosed {x | P.Splits x} := by
  unfold Splits
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq ((continuous_id.inf continuous_const).sup
    (continuous_id.inf continuous_const)) continuous_id

variable {F G : Score L}

theorem Respects.gt (h : P.Respects F) (t) : P.Splits (F.gt t) :=
  splits_iSup fun _ => splits_iSup fun _ => h _

theorem respects_iff_gt : P.Respects F ↔ ∀ t, P.Splits (F.gt t) :=
  ⟨Respects.gt, fun h _ => by rw [F.ge_eq_iInf_gt]; exact splits_iInf fun _ => splits_iInf fun _ => h _⟩

theorem respects_zero (P : Biscore L) : P.Respects 0 := by
  intro t
  rw [Score.zero_def, Score.ge_constant]
  split
  · exact P.splits_top
  · exact P.splits_bot

theorem Respects.add (h : P.Respects F) (h' : P.Respects G) : P.Respects (F + G) :=
  respects_iff_gt.mpr fun _ => by
    rw [Score.gt_add]
    exact splits_iSup fun _ => splits_iSup fun _ => (h _).inf (h' _)

theorem Respects.scale (h : P.Respects F) (t) : P.Respects (F.scale t) :=
  respects_iff_gt.mpr fun _ => by
    erw [Score.scale, Score.gt_map]
    exact splits_iSup fun _ => splits_iSup fun _ => h _

theorem Respects.flip (h : P.Respects F) : (-P).Respects F := fun _ => (h _).flip

/-- Commutation by all cells of one measurement splitting one cut:
duality of a binary split against a biscore. -/
theorem mutual_left (hx : P.Splits x) (hy : P.Splits y) (hc : IsCompl x y) (t) :
    let z := P.pos.ge t
    z ⊓ x ⊔ z ⊓ y = z := by
  dsimp
  rw [inf_comm _ x, inf_comm _ y, ← Meter.Binary.sup_inf (hx t) (hy t) (P.isCompl t).1,
      hc.sup_eq_top, top_inf_eq]

theorem Comm.flip_left (h : P.Comm Q) : (-P).Comm Q := ⟨h.1.flip, h.2.flip⟩

theorem Comm.flip_right (h : P.Comm Q) : P.Comm (-Q) := ⟨h.2, h.1⟩

theorem Comm.symm (h : P.Comm Q) : Q.Comm P :=
  ⟨fun _ _ => mutual_left (h.1 _) (h.2.gt _) (Q.isCompl _) _,
   fun _ _ => mutual_left (h.1 _).flip (h.2.gt _).flip (Q.isCompl _) _⟩

theorem respects_pos (P : Biscore L) : P.Respects P.pos := by
  intro t s
  rcases le_total s t with h|h
  · exact Meter.Binary.of_le_left (P.pos.ge_antitone h)
  · have he := P.pos.ge_antitone h
    rw [inf_eq_right.mpr he, inf_comm, ← sup_inf_assoc_of_le _ he]
    rw [(P.isCompl s).sup_eq_top, top_inf_eq]

theorem respects_neg (P : Biscore L) : P.Respects P.neg :=
  neg_neg P ▸ (-P).respects_pos.flip

theorem comm_self (P : Biscore L) : P.Comm P :=
  ⟨P.respects_pos, P.respects_neg⟩

theorem comm_zero (P : Biscore L) : P.Comm 0 :=
  ⟨P.respects_zero, P.respects_zero⟩

theorem Comm.scale_right (h : P.Comm Q) (t) : P.Comm (Q.scale t) :=
  ⟨h.1.scale _, h.2.scale _⟩

theorem Comm.scale_left (h : P.Comm Q) (t) : (P.scale t).Comm Q :=
  (h.symm.scale_right _).symm

end Biscore

end OAI.NumberTheory.Langlands
