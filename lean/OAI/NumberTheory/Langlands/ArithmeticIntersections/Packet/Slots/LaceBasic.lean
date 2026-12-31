module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Lace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Seam.KneeAligned

/-!
# Asymptotics of laces at knees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
namespace Slots

variable {ι α : Type} {S : RankPP Mat}
    {A : Slots G ι S} {P Q : Chart G ι}
    {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}
    {b : Band l z f m}

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem lost_zero {D} (d : (A.box P Q).Has D) : A.lost P Q D 0 0 = (A.box P Q).lo := by
  rw [lost, P.cut_zero, Q.cut_zero, inf_eq_right.mpr d.1]

namespace Lace

open Langlands

variable {D : α → Cut S} (w : A.Lace P Q b D False)

theorem tendsto_size (w : A.Lace P Q b D False) (hp : 0 < P.width) (hq : 0 < Q.width) :
    Tendsto (fun a => (A.box P Q).size (D a) / m a) l
      (𝓝 (P.width + scale z * Q.width)) := by
  apply b.isScale.match_const_iff.mp
  refine (w.loss (Seam.Bend.zero b hp hq)).transfer (.of_forall fun a => ?_)
  rw [lost_zero (w.has a), (w.has a).size_eq_gap]
  simp [Seam.target]

variable {X Y : α → MP G ι} {X₀ Y₀ : MP G ι}
  (k : Knee l z m P.width Q.width X Y X₀ Y₀)
include w k

theorem tendsto_lost (hp : 0 < P.width) (hq : 0 < Q.width) :
    Tendsto (fun a => (A.box P Q).size (A.lost P Q (D a) (X a) (Y a)) / m a) l
      (𝓝 (X₀.mass + scale z * Y₀.mass)) := by
  apply b.isScale.match_const_iff.mp
  refine ((b.isScale.match_const_iff.mpr (w.tendsto_size hp hq)).sub (w.loss (.free k))).transfer
    (.of_forall fun a => ?_)
  rw [Cut.gap_of_ge (show A.lost P Q (D a) (X a) (Y a) ≤ D a from inf_le_left),
    Ivl.size_def, Ivl.size_def, Seam.target]
  ring

theorem tendsto_gap {X' Y' X₁ Y₁}
    (k' : Knee l z m P.width Q.width X' Y' X₁ Y₁)
    (e : (Seam.combine z X₀ Y₀ - Seam.combine z X₁ Y₁).mass = 0) :
    Tendsto (fun a => (A.lost P Q (D a) (X a) (Y a)).gap
        (A.lost P Q (D a) (X' a) (Y' a)) / m a) l (𝓝 0) := by
  refine b.isScale.match_const_iff.mp ⟨?_, b.isScale.of_eventually (.of_forall fun a => ?_)⟩
  · have g := w.gap (.free k) (.free k')
    rwa [e] at g
  · rw [zero_mul]
    exact Cut.gap_nonneg ..

end Lace
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
