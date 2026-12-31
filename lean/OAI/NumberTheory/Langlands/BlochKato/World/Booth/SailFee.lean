module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Sail
import OAI.NumberTheory.Langlands.BlochKato.Convolution.Generated.Ferry
import OAI.NumberTheory.Langlands.BlochKato.World.HighFlat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.HorizontalMDS
import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.BlochKato.Motif.SlotCrop

/-!
# Sliding fees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

namespace Sail

variable {b : W.Booth T} {i : Bool} {S : b.Sail i}
  {P Q : Chart (C.G k) Early}

open _root_.Filter _root_.Topology

omit [HaveMarker] in
theorem apart_u {u} (l : Local u) (p : P.wire ∉ u) : Apart u P :=
  (l.apart_set.mpr ⟨_, Local.singleton _, P.supports,
    Set.disjoint_singleton_left.mpr p⟩).symm

omit [HaveMarker] in
theorem apart_dawn {u} (l : Local u) (p : P.wire ∉ u) : Apart u P.dawn :=
  (l.apart_set.mpr ⟨_, Local.singleton _, P.dawn.supports,
    Set.disjoint_singleton_left.mpr p⟩).symm

theorem marker (p : S.Ok P) (j k) :
    Apart P.dawn ((S.m.lane j).mark k) :=
  (apart_dawn S.near p.1).symm.of_support S.near (S.requests.based j k)

omit [HaveMarker] in
theorem off_zero (i : Early) (f g) :
    Disjoint (.single i.val f : MP G ℝ) (.single 0 g) := by
  exact MP.disjoint_single (by simp [(show i.val < 0 from i.2).ne]) _

theorem crop [b.F.Sound] [AxisAPI] (p : S.Ok P)
    {j : Early} {f} (c : Motif.ClearOf S.H.cap j.val)
    (q : S.Ok (P.cut (.single j f))) :
    S.sail (P.cut (.single j f)) = S.sail P ⊔ (A).slot P.dawn (.single j.val f) := by
  unfold sail
  rw [Chart.dawn_single, Motif.slot_crop _ _ b.stagePayload.mds b.stagePayload.mobile
    S.requests.partition (marker p) (off_zero j f), S.H.crop c (backs q),
    sup_sup_sup_comm, sup_idem]

variable [W.slots.DetectionLaws] [W.stage.slots.DetectionLaws]

theorem agree {u} (l : Local u) (s : S.u ⊆ u)
    (p : Sky u S.d P) (q : Sky u S.d Q) (w : P.width = Q.width) :
    ∃ R, R.Iso ((A).obj P.dawn) ((A).obj Q.dawn) ∧
      (W.stage.gauge 0).Flat R ∧ Apart u R ∧ R.image (S.sail P) = S.sail Q := by
  obtain ⟨R,h,f,a⟩ := b.iso (apart_u l p.1) (apart_u l q.1) w
  have g := gen (S := S) (FilmPath.restrict s le_rfl p) (FilmPath.restrict s le_rfl q)
  exact ⟨_, h.iso, f, a, (g.mono s).ferry b.stagePayload.toSeams l h a
    (apart_dawn l p.1) (apart_dawn l q.1)⟩

theorem same_fee (p : S.Ok P) (q : S.Ok Q) (w : P.width = Q.width) :
    S.fee P = S.fee Q := by
  obtain ⟨R,h,f,_,e⟩ := agree S.near (S := S) le_rfl p q w
  change ((W.stage.gauge 0).cut (S.sail P)).toReal =
    ((W.stage.gauge 0).cut (S.sail Q)).toReal
  rw [← e]
  congr 1
  refine le_antisymm ?_ (f.image_le _)
  simpa only [h.rev_image_image (has p)] using f.rev.image_le (R.image (S.sail P))

end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
