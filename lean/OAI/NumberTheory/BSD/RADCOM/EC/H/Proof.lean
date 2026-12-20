module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Higher
import OAI.NumberTheory.BSD.RADCOM.EC.H.Kunneth

/-! # Cohomology service discharge -/

public section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.AG

theorem cohigher : Cohigher where
  flat V n _ _ := V.isBC_flat n
  field V := V.good_field
  of_fibers V := V.of_fibers
  subsingleton_of_fibers V := V.subsingleton_of_fibers
  polarized_external := Line.Polar.external
  polarized_pi := Line.polar_pi
  concentrated_external h k := Line.Concentrated.external h k
  concentrated_pi := Line.concentrated_pi
  vanishes_external _ _ h := h.elim (fun z => z.external_left _) (fun z => z.external_right _)
  vanishes_pi := Line.vanishes_pi

end OAI.NumberTheory.BSD.RADCOM.AG
