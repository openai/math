module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Heave
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Veil
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Billow.Fielding.Billow
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights.VeilRows

/-!
# Diagonal and mixing bounds for the veil
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
open Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {A : Aura K} {R : Rates K}

namespace StageLights

variable (h : A.StageLights R)
include h

theorem veilHeave : Grid.Heave A.veil := by
  obtain ⟨C, s⟩ := h.ok
  have hC : 1 ≤ C := (s 1).one_le
  let field {I} (d : ∀ n, I n → Paint K) :
      Billow.Fielding (fun _ => A.E) A.ink.M I :=
    ⟨fun n i => A.ink.X n (d n i), fun n i => A.mist (mg n) (d n i)⟩
  have good {I d} (hd : A.space.rectDomain I d) : (field d).Good C := by
    have hf := A.sheet_of_rectDomain hd
    refine ⟨Eventually.of_forall hf.finite, ?_, h.gauge hf⟩
    exact hf.quarto.mono fun n hn i => ⟨_, (h.mist s _).radius (hn i)⟩
  constructor
  · intro r hr k hk I J d e hd he q hq x y hx hy
    refine Billow.Fielding.mix (a := field d) (b := field e) (r := r)
      (T := A.T) (x := x) (y := y)
      (good hd) (good he) hC hr k hk q ?_ hx hy
    filter_upwards [hq] with n hn j
    refine ⟨(hn j).1, fun i ne => ?_⟩
    simp only [field, (hn j).2 i ne, and_self]

  · intro r s hr hs k hk I d hd rd q hq x y hx hy
    exact Billow.Fielding.diag (a := field d) (r := r) (s := s)
      (T := A.T) (x := x) (y := y)
      (good ⟨hd, rd⟩) hC hr hs k hk q hq hx hy

end StageLights
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
end
