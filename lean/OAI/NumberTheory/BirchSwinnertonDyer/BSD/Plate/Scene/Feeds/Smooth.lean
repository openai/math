module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.Adjunction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.BettiComm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageLC

/-!
# Integration formula against tests on the curve

For a smooth map tending to a point, push realizes fibre
integration tested against smooth closed one-forms vanishing
near that point. Both wedge orders, in complex coefficients.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds
open Sing Filter _root_.Topology Topology

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
variable {A : Scene X} {B : Scene E} {t : ℕ} {e : E} {f : X → E}
variable (h : A.Feeds B t e f)
include h

theorem pour_odd {M : Type} [AddCommGroup M] (x : Betti X M) :
    h.pour M ((Betti X M).odd x) = (Betti E M).odd (h.pour M x) := by
  rw [← h.pour_part, DG.part_odd, map_tw, h.pour_part, (h.deg_pour x).odd,
    tw_add_one, tw_even _ (even_two_mul _), tw_one]

variable {a : A.Form} {b : B.Form}

theorem compact_pull (van : B.Agree e b 0) :
    IsCompact (A.supp (A.pull B.toStage f b)) := by
  have k : (f ⁻¹' B.supp b)ᶜ ∈ cocompact X :=
    h.tends ((B.isClosed_supp _).isOpen_compl.mem_nhds (B.notMem_supp.mpr van))
  obtain ⟨K,hk,k⟩ := mem_cocompact.mp k
  exact hk.of_isClosed_subset (A.isClosed_supp _) ((A.supp_pull B.toStage h.continuous b).trans
    (Set.compl_subset_compl.mp k))

private lemma sip_period [OpenLC E]
    (hf : A.Smooth B.toStage f)
    (hb : B.Holds b) (db : B.Deg 1 b) (van : B.Agree e b 0) :
    sip h.continuous h.tends ℂ (B.period b) =
      A.periodCompact (A.pull B.toStage f b) := by
  have hb' : B.HoldsK (𝓝 e) b :=
    ⟨hb, le_outside.mpr ((B.isClosed_supp _).isOpen_compl.mem_nhds
      (B.notMem_supp.mpr van))⟩
  rw [← B.kι_periodK hb', sip_kι, (B.periodK_deg hb' db).eq]
  exact (A.periodK_pull B.toStage hb' hf h.tends).symm

theorem holdsCompact_pull
    (hf : A.Smooth B.toStage f) (hb : B.Holds b) (van : B.Agree e b 0) :
    A.HoldsCompact (A.pull B.toStage f b) := by
  exact (hb.pull hf).holdsCompact (h.compact_pull van)

variable [CompactSpace E]

theorem classic_period_pour
    (hf : A.Smooth B.toStage f)
    (ha : A.Holds a) (hb : B.Holds b) (db : B.Deg 1 b) (van : B.Agree e b 0) :
    B.orientation.classic ℂ (bCup _ _ (B.period b) (h.pour ℂ (A.period a))) =
      A.orientation.integral (A.pull B.toStage f b * a) := by
  have := B.openLC
  rw [classic_pour, sip_period h hf hb db van]
  exact A.orientation.pd_period h.dim_src (h.holdsCompact_pull hf hb van) ha

theorem classic_pour_period
    (hf : A.Smooth B.toStage f)
    (ha : A.Holds a) (hb : B.Holds b) (db : B.Deg 1 b) (van : B.Agree e b 0) :
    B.orientation.classic ℂ (bCup _ _ (h.pour ℂ (A.period a)) (B.period b)) =
      A.orientation.integral (a * A.pull B.toStage f b) := by
  have := B.openLC
  rw [bCup_comm_right _ (B.period_deg hb db), DG.par_one, ← pour_odd,
    classic_pour, sip_period h hf hb db van]
  exact A.orientation.pd_period_left h.dim_src (even_two_mul _) ha
    (h.holdsCompact_pull hf hb van)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds
