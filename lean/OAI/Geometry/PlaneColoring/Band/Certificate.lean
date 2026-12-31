module

public import OAI.Tactic.RelationalAlgebra.Front.Instantiate
public import OAI.Geometry.PlaneColoring.Band.Claim.Meta
public import OAI.Geometry.PlaneColoring.Band.Registry
public import OAI.Geometry.PlaneColoring.Band.CertificateData

/-!
# The band certificate

The generated module `Band.CertificateData` checks the column equations
in dependency order. Its last check proves the scalar conditions required
by `Band.Registry`.

This module assembles the checked dictionary and proves the claim.
See `Band.KnotsFromBand` for the resulting tagging of the crowns of a cover.
-/

-- Check the instance before checking its claims to limit peak memory.
set_option Elab.async false

ra_instance OAI.Geometry.PlaneColoring.Band.Checked
  using OAI.Geometry.PlaneColoring.Band.CertificateData "Band/instance"
ra_claims OAI.Geometry.PlaneColoring.Band.Checked
  using OAI.Geometry.PlaneColoring.Band.CertificateData "Band/claims"
