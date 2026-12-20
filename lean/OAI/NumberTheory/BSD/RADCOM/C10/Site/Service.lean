module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Calib
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
public import OAI.NumberTheory.BSD.RADCOM.C10.Site.Defs
public import OAI.NumberTheory.BSD.RADCOM.C10.Kernel.OfSky
public import OAI.NumberTheory.BSD.RADCOM.Cat.FullScale

/-!
# Existence of sites

Input: query laws, widths of kernels, calibrated volumes, first variation,
and regularity upgrade for endpoint inputs.
Output: positive-length pair intervals and their extensions to arbitrarily
many pairs, with common numerical output data, attaining any precision.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C10

public class SitesService : Prop where
  sites (s : Kit) [s.N.FullScale] [s.OfSky] [s.Calib]
    [s.Law] [s.FirstVar] [s.EndpointLaw] : s.HasSites

end OAI.NumberTheory.BSD.RADCOM.C10
