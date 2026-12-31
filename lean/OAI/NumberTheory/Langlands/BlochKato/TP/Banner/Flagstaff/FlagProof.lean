module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.FlagAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Horizontal.DocketAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI

import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Sight
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Fly
import OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff.Bench

/-!
# Combining the horizontal and vertical arguments
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

section

open Scale _root_.Filter
variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

variable {A : Aura K} {R : Rates K} {B : Braid A.D A.dye}
  {d : Type} [Fintype d] {χ : Chime K d} {S : Finset (Place ℚ)}
  (P : Production R B χ S)
  {s : A.Shines R} {a : A.Alloy} {I : Batch}

private lemma vertical
    (g : (field s.toStageLights P.song P.hz).Goalie s a I.alloySize S) :
    Vertical P.flag g := by
  intro x hx k hk
  let c : Horizon A S I := ⟨x, k, hk, P.valid, hx.2⟩
  obtain ⟨n, hn⟩ := c.roof
  refine ⟨_, n, c.covered, c.h_one, hn, ?_⟩
  intro p hp tf lift t page ht hy
  -- Normalize to limit defeq cost.
  have ss := c.sight g
  dsimp +instances only [Horizon.page, Horizon.stripe, Horizon.bill, c] at ss
  dsimp +instances only [c]
  refine ss hx hp ht (tf := tf) hy ?_
  -- Now the finite page is produced by the pole operator.
  let proj := fun n (_ : I n) => (A.D.piano 0).proj (mg n)
  let pole := fun n (_ : I n) => P.flag.pole x p (k n) (flash n)
  let red := fun n (_ : I n) => (A.D.tower (c.site n).page).proj (mg n)
  change c.InSight _ _ (A.T.flock proj lift) (A.T.flock red (A.T.flock pole lift))
  filter_upwards [A.T.rep_flock proj lift, A.T.rep_flock pole lift,
    A.T.rep_flock red (A.T.flock pole lift)] with ω hf hpole hr i
  erw [hf, hr, hpole]
  exact P.produced (x := x) (p := p) ⟨hx, hp⟩ _ (flash_pos _) _ _

end

open Horizontal

public theorem proof (R : Rates K)
    (api : ∀ [Epoch ()], PaletteAPI K ∧ DocketAPI R) :
    FlagAPI R := by
  intro D dye B d _ χ song eqp ok S valid arch z hz
  let P : Production R B χ S := ⟨eqp, ok, valid, z, hz, song⟩
  refine ⟨P.flag, P.flown, ?_⟩
  intro epoch
  let := api.1
  apply bench api.2 arch P.song P.hz
  intro W Z I s a g
  exact vertical (A := W.aura Z) (B := B) P g

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner.Flagstaff
