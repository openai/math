module
public import OAI.Geometry.PlaneColoring.Pipes.TicketCoverage
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
import OAI.Geometry.PlaneColoring.Pipes.CensusTest.Soundness
import OAI.Geometry.PlaneColoring.Pipes.Raw.TicketCoverage
import OAI.Geometry.PlaneColoring.Pipes.Polish.Exclusions
import OAI.Geometry.PlaneColoring.Pipes.Standard

import OAI.Geometry.PlaneColoring.Pipes.CertRaw
import OAI.Geometry.PlaneColoring.Pipes.CertPolish
import OAI.Geometry.PlaneColoring.Pipes.CertCensus

namespace OAI.Geometry.PlaneColoring.Pipes
open Book

lemma raw_verified : Raw.Verified := @CertRaw.valid

lemma census_verified : CensusTest.Verified := @CertCensus.valid

lemma polish_verified : Polish.Verified := @CertPolish.valid

public theorem score_census [Sound] {H : Cover} [H.Good] [H.HasParity] (s : Score H) : Census s where
  has_view := s.has_view
  pipe_in := CensusTest.pipe_in census_verified
  next_node := s.active_node

public theorem score_hasTickets [Sound] {H : Cover} [H.Good] [H.HasParity] (s : Score H)
    [Census s] : HasTickets s where
  coverage := Pivot.coverage (by
    intro z t h m
    obtain ⟨r, hr, rfl⟩ := Raw.ticket_in raw_verified h m
    exact ⟨r, Polish.post polish_verified hr m, rfl⟩)

end OAI.Geometry.PlaneColoring.Pipes
