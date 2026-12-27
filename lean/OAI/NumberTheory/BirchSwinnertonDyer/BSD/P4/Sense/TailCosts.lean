module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Len
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Decay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.KitSystem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Fade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.DecayFlow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RefinesPole.PlacePins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.RefinedPole.Ordinary

/-!
# Vanishing cost of tail slots
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter Topology

namespace BSD.P4.Sense
open SharedCat P2 P3 Patch Selvage
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [LinearOrder I] (S : Sense R p I)

private lemma scalar_fund [Fintype I] (E : Lens S.P) (b : ℝ)
    (h : Priced (E.view S.mat) (LocalLen.weigh S.apply) b) :
    Fund Finset.univ ((Sh.push S.apply).obj (E.view S.mat)) b := by
  simpa using! frame_fund h (fun g n =>
    (S.mat_frame.gates_regular S.mat_pMat.toIsSheaf g n).push E.pre)
    List.nodup_nil 0 (by simp)

variable [Finite I]
variable (x : Wrd I) (l : I → Leg)

public theorem seam_decay {i j : I} (s : Cut Seam) :
    Decay S.len (RΓ (S.slice x l)) (fun t => seamCut i j (fringe s t)) atTop := by
  let := Fintype.ofFinite I
  apply S.decay_of_priced
  exact fun E b h => (S.scalar_fund E b h).decay_seam (.inl (Finset.mem_univ _)) s

public theorem pin_decay (i : I) :
    Decay S.len (RΓ (S.slice x l)) (physPin p i) (𝓝[>] 0) := by
  have e : ⇑(physPin p i) = (fun t : NNReal =>
      unaryCut i (RefinesPole.pinCut (RefinedPole p) (.finite p) t)) := by
    funext t
    exact Subtype.ext (by rw [coe_physPin, coe_unaryCut, RefinesPole.coe_pinCut,
      RefinedPole.ordinary_uniform]; rfl)
  rw [e]
  let := Fintype.ofFinite I
  apply S.decay_of_priced
  exact fun E b h => (S.scalar_fund E b h).decay_pin (Finset.mem_univ _) _

end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
