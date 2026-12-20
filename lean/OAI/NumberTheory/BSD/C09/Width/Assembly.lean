module

public import OAI.NumberTheory.BSD.C09.Width.API
public import OAI.NumberTheory.BSD.C09.Vol.SilkAPI
public import OAI.NumberTheory.BSD.C09.Vol.ArenaAPI
public import OAI.NumberTheory.BSD.C08.Cross
public import OAI.NumberTheory.BSD.C08.Core.API
public import OAI.NumberTheory.BSD.C08.Diag.API
public import OAI.NumberTheory.BSD.C08.Gain.Focus
import OAI.NumberTheory.BSD.C09.Width.Probe
import OAI.NumberTheory.BSD.C03.Slope.TiltFull
import OAI.NumberTheory.BSD.C03.Slope.BundleTilt
import OAI.NumberTheory.BSD.C03.Slope.Law

namespace OAI.NumberTheory.BSD.C09.Width

private theorem caps (A : AC) [A.Tensor] [A.Tilted] : Caps A := by
  intro X Y hX hY
  exact
    { cd := X.closed_D
      ce := Y.closed_D
      cf := (X ⊗ᵦ Y).closed_D
      nd := X.neutral_D.mpr hX
      ne := Y.neutral_D.mpr hY
      nf := (X ⊗ᵦ Y).neutral_D.mpr (hX.tens hY)
      grid := (X.tilted Y).grid X.closed_D Y.closed_D (X ⊗ᵦ Y).closed_D
      cell := (X.tilted Y).cellConv X.closed_D Y.closed_D (X ⊗ᵦ Y).closed_D
      box_strict := fun _ _ =>
        (X.tilted Y).box_strictOn X.closed_D Y.closed_D (X ⊗ᵦ Y).closed_D _ _ }

public theorem assemble
    [SectionAPI] [ArenaAPI] [VolumeAPI] [SilkAPI]
    [DiagTheory] [CoreAPI] [Kernel.FocusAPI] [KernelCrossAPI] :
    API := by
  apply api (fun A _ _ => caps A)
  intro A _ _ G T _ _ _ R g w P
  rw [← funext (g.tr_K w P)]
  exact (g.core_K w P).family

end OAI.NumberTheory.BSD.C09.Width
