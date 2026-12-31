module

public import OAI.NumberTheory.Langlands.BlochKato.TP.RaiseBack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.Interlace

/-!
# Cartesian raising

At an axis a coat raise interlaces with completion. This requires only
regularity at that axis on the slot in question, and uses the probing
inverse to the raise.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Studio Local Fabric DC
open scoped LiftChain

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}

namespace Coat.Crew

variable (c : O.Crew ρ D) (x : ℕ) {A C A' C' : ℝ} (s : S.Step A C A' C') (m : ℕ)
    {L : Set (Paint K)}

include c s

local notation "e" => timer p (tack K x)
local notation "f" => Warp.CoOp.op (T.raise x A C A' C') m
local notation "g" => (O.raiseBack x A C A' C' m)

theorem back_raise_matches : ((g).comp f).Matches (Op.id _ _) := by
  intro t i j
  have k := (zero_add _).ge.trans i
  exact (congrArg (Op.pay · k) (c.back_raise x s m))

theorem raise_back_matches : ((f).comp g).Matches (Op.id _ _) := by
  intro t i j
  have k := (add_zero _).ge.trans i
  exact (congrArg (Op.pay · k) (c.raise_back x s m))

theorem raise_lace
    (u : ((T.patch x A C).F m).RadReg e L)
    (v : ((T.patch x A' C').F m).RadReg e L) (d) :
    Lace (((f).cut (Set.empty_subset L)).diag d)
      (((f).cut (Set.empty_subset L)).capDiag [e] d)
      (slotCap _ [e] L d) (slotCap _ [e] L d) := by
  have t := add_nonneg (O.cost_nonneg c.pos.le A' C' m) (O.cost_nonneg c.pos.le A C m)
  refine Op.lace _ ((g).cut (Set.empty_subset L)) ?_ ?_ _ ?_ ?_
  · have h := (c.back_raise_matches x s m).cut (Set.empty_subset L)
    rw [Op.cut_comp] at h
    simpa only [Op.cut,Op.restrict_id] using h
  · have h := (c.raise_back_matches x s m).cut (Set.empty_subset L)
    rw [Op.cut_comp] at h
    simpa only [Op.cut,Op.restrict_id] using h
  · rw [add_sub_cancel_left, backDue_eq]
    exact u.nearPin t
  · rw [add_sub_cancel_left, backDue_eq]
    exact v.nearPin t

end Coat.Crew
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
