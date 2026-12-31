module

public import OAI.Geometry.PlaneColoring.Book.Base
public import OAI.Geometry.PlaneColoring.Book.Atlas.Coverage
public import OAI.Geometry.PlaneColoring.Pipes.TicketCoverage
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
import OAI.Geometry.PlaneColoring.Book.AtlasProof.SymCert
import OAI.Geometry.PlaneColoring.Book.AtlasProof.IncidenceCert
import OAI.Geometry.PlaneColoring.Book.AtlasProof.CoverageCert
import OAI.Geometry.PlaneColoring.Book.AtlasProof.Incidence
import OAI.Geometry.PlaneColoring.Book.AtlasProof.Coverage
import OAI.Geometry.PlaneColoring.Book.SoundProof.Pipes
import OAI.Geometry.PlaneColoring.PaletteCrossing.CrossingCrown
import OAI.Geometry.PlaneColoring.Book.SoundProof.FrameCert
import OAI.Geometry.PlaneColoring.Book.SoundProof.PipeCert
import OAI.Geometry.PlaneColoring.PaletteCrossing.Checked

public section

namespace OAI.Geometry.PlaneColoring.Book
open Pipes

open SoundProof in
theorem sound : Sound := by
  exact SoundProof.sound frame_checks pipe_checks AtlasProof.sym_check

open AtlasProof in
theorem base_correct : base.Correct :=
  correct incidence_checks sym_check

private theorem verified : PaletteCrossing.Verified :=
  @PaletteCrossing.Checked.valid

theorem residualPaletteSeparation (H : Cover) [H.Good] [H.HasParity] : H.ResidualPaletteSeparation :=
  PaletteCrossing.residual_off_blockers verified H

theorem crossingCrown (H : Cover) [H.Good] [H.HasParity] : H.CrossingCrown :=
  PaletteCrossing.crossing_is_crowned verified H

open AtlasProof in
theorem base_good [Sound] {H : Cover} [H.Good] [H.HasParity] (s : Score H)
    [Census s] [HasTickets s] : base.Good s := by
  let := crossingCrown H
  exact good coverage_checks sym_check

end OAI.Geometry.PlaneColoring.Book
