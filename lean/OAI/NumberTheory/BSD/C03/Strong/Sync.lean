module

public import OAI.NumberTheory.BSD.C03.Strong.Place
public import OAI.NumberTheory.BSD.C03.Regular
import OAI.NumberTheory.BSD.C03.Strong.BundleOps

/-!
# Specialization of arrows under change of category
-/

noncomputable section
namespace OAI.NumberTheory.BSD.AC.Map
open ShaFiniteness Stage Obj

variable {A A' : AC} {F : AC.Map A A'}


namespace BarePlaceLink
variable {v : A.BarePlace} {w : A'.BarePlace}
  (h : F.BarePlaceLink v w) (t : ℝ)
  {X Y : A.C.Obj} {x y : A'.C.Obj}

public theorem rel_red_prodIso (l : F.C.Link X x) (m : F.C.Link Y y) :
    (h.red t (l.prod m)).relIso ((h.red t l).prod (h.red t m))
      ((v.red t).prodIso X Y) ((w.red t).prodIso x y) := by
  have hmap {X Y x y} {l : F.C.Link X x} {m : F.C.Link Y y}
      {f f'} (hf : l.relHom m f f') :
      (h.red t l).relHom (h.red t m) ((v.red t).map f) ((w.red t).map f') :=
    hf.quotMap (h.ideal t l) (h.ideal t m) (v.map_ideal_le t f)
  exact (hmap (l.rel_fst m)).prod (hmap (l.rel_snd m))

end BarePlaceLink

namespace PlaceLink

variable [A.Tensor] [A'.Tensor] {v : A.Place} {w : A'.Place}
  (h : F.PlaceLink v w)
  {B D : A.Bundle} {b d : A'.Bundle}
  {l : F.Link B b} {m : F.Link D d}
  {f : B.fiber ⟶ₒ D.fiber} {f' : b.fiber ⟶ₒ d.fiber}

public theorem sync {t g g'}
    (hf : l.fiber.relHom m.fiber f f')
    (hg : (l.red h.bare t).relHom (m.red h.bare t) g g')
    (hs : v.Sync t B D f g) : w.Sync t b d f' g' := by
  have hcut := (h.bare.rel_red_prodIso t l.obj m.obj).hom.map
    (h.spec t (l.prod m) hf.graph)
  exact AC.Place.sync_iff.mpr (hcut.congr_eq hg.graph hs.graph)

/-- The specialized arrows, if they exist, again correspond. -/
public theorem rel_sync {t g g'} (hf : l.fiber.relHom m.fiber f f')
    (hs : v.Sync t B D f g) (hs' : w.Sync t b d f' g') :
    (l.red h.bare t).relHom (m.red h.bare t) g g' :=
  (h.sync hf rfl hs).rhom_eq.symm.trans hs'.rhom_eq

end PlaceLink
end OAI.NumberTheory.BSD.AC.Map
