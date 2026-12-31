module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.EchoAPI.RampaAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Row
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Range
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperTransfer
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.OK.Glaze

/-!
# Reading seam membership
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio Scale _root_.Filter

variable [Burst]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} {r : Radar K J} {I : ℕ → Type} {T : Track K I}
  {A : Aura K} (h : A.Shines r.R) (q : QBatch I)
  (ok : T.OK r A) (hear : Heard r T.toDial)

local notation "F" => A.ink.F I

include hear

lemma seam_track [r.R.Valid] (z : (F).W T.v) :
    z.val ∈ (F).W (T.v - T.cut) ↔
      ∀ᶠ ω in A.T.env, let n := A.T.idx ω
        ∀ k, showing (h.readEtch q ok.vTab z) ω k ∈
          kernel A.D (dark n) T.x T.y (T.e n k).Grip (T.vr n k).1 := by
  have rev := h.ink_ok.reveals I
  have zx := (rev.W T.v).le z.property
  obtain ⟨x, -, xz⟩ := zx
  rw [← xz, LinearMap.comp_apply, rev.eta_W, h.ink_ok.sat_w_eq _ _
    (ok.vTab.draw.sub (ok.edge.seam T.x T.y)), Raw.take, Point.Transfer.mem_lane]
  apply eventually_congr
  filter_upwards [A.T.eventually (ok.range hear), h.readEtch_compat q ok.vTab z xz.symm]
    with ω hk hzx
  apply forall_congr' fun k => ?_
  rw [← hzx k]
  exact seam_row h ok.ne (hk k).read (hk k).rect (hk k).high
    (hk k).hx.le (hk k).hy.le ((A.T.rep (h.readEtch q ok.vTab z) ω k).property)

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo
