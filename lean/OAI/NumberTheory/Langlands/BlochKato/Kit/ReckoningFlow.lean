module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Rotate

/-!
# Continuity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Descent Mark Lab EN
open ArithmeticIntersections.Packet
open scoped Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
variable {A Y : Lab finiteKit}

namespace Kit

open Analysis.Langlands

variable {K : Kit F}
variable {ι : Type}

open _root_.Filter _root_.Topology

variable [Fintype ι] [Fintype B.Bad] [SiteAPI] [AxisAPI] [BasicAPI] [RRAPI]
  [OrdinaryAPI] [Scope.RoomAPI] [F.Sound]
variable (v : K.Valid) {f : ι → Age G} (p : Place A)
include v

theorem flow (t : Pitched B f)
    {α : Type} {l : Filter α} {u x w z}
    (hx : Tendsto u l (𝓝 x)) (hz : Tendsto w l (𝓝 z)) :
    Tendsto (fun a => K.reckoning p f (u a) (w a)) l (𝓝 (K.reckoning p f x z)) := by
  refine v.meter.tendsto (Rotate.tray t) (v.rich_float p z)
    (Eventually.of_forall fun _ => v.rich_float p _) hx ?_
  refine tendsto_pi_nhds.mpr (fun ⟨i,j⟩ => ?_)
  exact ((Isometry.of_dist_eq ((v.far i j).dist p)).continuous.tendsto _).comp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hz i) j)

end Kit
end OAI.NumberTheory.Langlands.BlochKato
