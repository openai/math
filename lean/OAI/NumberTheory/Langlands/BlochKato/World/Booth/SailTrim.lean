module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailFee
import OAI.NumberTheory.Langlands.BlochKato.FineWalk

/-!
# Fine crops on a sail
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

variable (law : Motif.Law W.stage 0)
include law

theorem trim (S : b.Sail i) {j : Early} (c : Motif.ClearOf S.H.cap j.val)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ f : Profile G, f.mass = d ∧
      ∀ P, S.Ok P → S.d < P.width - d →
        S.m.Crops W.stage 0 S.u P.dawn (S.H.high P) ε (.single j.val f) := by
  filter_upwards [law.crop S.requests hε] with d go
  obtain ⟨f, e, a⟩ := go
  refine ⟨f, e, fun P p w => a _ _ _ (encloses p) ?_ j.val j.prop c⟩
  rw [Chart.dawn, Chart.width_reindex]
  linarith [S.sum_cap]

variable [W.stage.slots.DetectionLaws] [W.stage.slots.ArrowLaws]

omit law in
theorem pair_clear (S : b.Sail i) (D : (A).Divisor) :
    ∃ j : Early, Motif.ClearOf S.H.cap j.val ∧ Motif.ClearOf D j.val := by
  have n := (S.H.cap.countable b.stagePayload.toScene).union
    (D.countable b.stagePayload.toScene)
  have k := n.preimage (Subtype.val_injective (p := fun i => i ∈ Set.Iio 0))
  obtain ⟨j,g⟩ := Set.not_subset.mp (mt k.mono
    (Set.not_countable_univ : ¬ (Set.univ : Set Early).Countable))
  simp at g
  exact ⟨j, Motif.clear_of_onto b.stagePayload.mds g.1,
    Motif.clear_of_onto b.stagePayload.mds g.2⟩

variable [W.slots.DetectionLaws] [b.F.Sound] [AxisAPI]

theorem run_fee (p : S.Ok P) (q : S.Ok Q) :
    S.fee P - P.width * S.drift = S.fee Q - Q.width * S.drift := by
  obtain ⟨j,c,_⟩ := pair_clear S S.H.cap
  refine FineWalk.level (fun P : J => P.width) (fun P => S.fee P - P.width * S.drift)
    S.Ok S.d (fun _ g => g.2) (fun _ _ p q w => by rw [w, same_fee p q w]) ?_ p q
  intro ε ep
  filter_upwards [trim law S c ep] with d f
  obtain ⟨f,rfl,g⟩ := f
  intro Q q w
  let R := Q.cut (.single j f)
  have e : R.width = Q.width - f.mass := by simp [R]
  have r : S.Ok R := ⟨q.1, e.symm ▸ w⟩
  refine ⟨R, r, e, ?_⟩
  have k := (g Q q w).price
  rw [MP.mass_single] at k
  have h : S.m.fee W.stage 0 Q.dawn (S.H.high Q ⊔ (A).slot Q.dawn (.single j.val f)) =
      S.fee R := by
    rw [Motif.fee, ← sup_assoc]
    change ((W.stage.gauge 0).cut (S.sail Q ⊔ _)).toReal = _
    rw [← crop q c r]
    rfl
  rw [h] at k
  change |S.fee Q - S.fee R - f.mass * S.drift| ≤ _ at k
  rw [e]
  convert k using 2
  ring

end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
