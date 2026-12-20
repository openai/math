module

public import OAI.NumberTheory.BSD.Central.Arith.Projects
public import OAI.NumberTheory.BSD.C03.Strong.Place
import OAI.NumberTheory.BSD.Cat.LinkCut

/-!
# Mapping sector decompositions
-/

public section

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Map

variable {A A' : AC} {F : A.Map A'}

namespace BarePlaceLink

variable {v x : A.BarePlace} {v' x' : A'.BarePlace}
    (hv : F.BarePlaceLink v v') (hx : F.BarePlaceLink x x')
    {X : A.C.Obj} {X' : A'.C.Obj}

theorem down (h : v.Each x) (h' : v'.Each x') (t : ℝ) (l : F.C.Link X X') :
    (hv.red t l).relHom (hx.red t l) (v.down x t X) (v'.down x' t X') := by
  show _ = _
  apply (Hom.cancel_right (v'.proj_surjective t X')).mp
  rw [h'.down_comp_proj]
  exact (((hv.red t l).rel_map _ _).comp (hv.proj t l)).congr_eq
    (hx.proj t l) (h.down_comp_proj t X)

variable (h : v.Branch x) (h' : v'.Branch x')
include hv hx h h'

theorem into (t : ℝ) (l : F.C.Link X X') :
    (hx.red t l).relHom (hv.red t l) (v.into x t X) (v'.into x' t X') :=
  h'.eq_into (((hv.down hx h.each h'.each t l).comp
    ((hx.red t l).rel_map _ _)).congr_eq (hx.red t l).rel_id (h.down_into t X))

theorem block {Y : A.C.Obj} {Y' : A'.C.Obj} {s t} {l : F.C.Link X X'} {m : F.C.Link Y Y'}
    {f f'} (hf : (hv.red s l).relHom (hv.red t m) f f') :
    (hx.red s l).relHom (hx.red t m) (v.block x f) (v'.block x' f') :=
  (hv.down hx h.each h'.each t m).comp (hf.comp (hv.into hx h h' s l))

theorem sel_red (t : ℝ) (l : F.C.Link X X') :
    (hv.red t l).relHom (hv.red t l) (x.sel _) (x'.sel _) := by
  rw [← h.into_down, ← h'.into_down]
  exact (hv.into hx h h' t l).comp (hv.down hx h.each h'.each t l)

theorem sel (hX : v.IsLocal X) (l : F.C.Link X X') :
    l.relHom l (x.sel X) (x'.sel X') := by
  obtain ⟨t, ht⟩ := hX
  have hi := (hv.proj t l).injective (v.killed_iff_injective_proj.mp ht)
  show _ = _
  apply (Hom.cancel_left hi).mp
  rw [h'.sel_natural (v'.killed_iff_injective_proj.mpr hi).isLocal (v'.isLocal_red t X')]
  exact ((hv.proj t l).comp (l.rel_map l _)).congr_eq
    ((hv.sel_red hx h h' t l).comp (hv.proj t l))
    (h.sel_natural ht.isLocal (v.isLocal_red t X) _)

theorem part (hX : v.IsLocal X) (l : F.C.Link X X') :
    l.relCut (x.part X) (x'.part X') :=
  (hv.sel hx h h' hX l).range

theorem piece (hX : v.IsLocal X) {l : F.C.Link X X'} {U U'} (hu : l.relCut U U') :
    l.relCut (x.piece U) (x'.piece U') :=
  hu.inf (hv.part hx h h' hX l)

end BarePlaceLink

variable [A.Tensor] [A'.Tensor]

theorem PlaceLink.of_projects {v x : A.Place} {v' x' : A'.Place}
    (hv : F.PlaceLink v v') (h : v.Projects x) (h' : v'.Projects x')
    (hx : F.BarePlaceLink x x') : F.PlaceLink x x' := by
  refine ⟨hx, ?_⟩
  intro t B B' l X X' hX
  rw [← h.spec, ← h'.spec]
  exact (hv.bare.down hx h.each h'.each t l.obj).map (hv.spec t l hX)

end OAI.NumberTheory.BSD.AC.Map
