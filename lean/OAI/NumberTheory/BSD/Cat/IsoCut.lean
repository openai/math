module
public import OAI.NumberTheory.BSD.Cat.Sq
public import OAI.NumberTheory.BSD.Cat.Exact
public import OAI.NumberTheory.BSD.C09.Chart.IsoCut

/-! # Transport of cuts through isomorphisms -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj HeckeWeil.AR

variable {C : Stage} {A B X Y : C.Obj}

namespace Obj.Iso

variable (e : X ≅ₒ Y)

theorem hom_map_le_map {U V} : e.hom.map U ≤ e.hom.map V ↔ U ≤ V := e.cut.le_iff_le

theorem hom_map_injective : Function.Injective e.hom.map := e.cut.injective

theorem hom_map_inf (U V) : e.hom.map (U ⊓ V) = e.hom.map U ⊓ e.hom.map V :=
  map_inf e.cut U V

theorem hom_map_top : e.hom.map ⊤ = ⊤ := map_top e.cut

theorem hom_len_map (U) : len (e.hom.map U) = len U := e.len_cut U

theorem hom_gap_map (U V) : gap (e.hom.map U) (e.hom.map V) = gap U V := e.gap_cut U V

theorem hom_comap_eq (V) : e.hom.comap V = e.symm.hom.map V := e.comap_eq_cut V

theorem symm_hom_comap_eq (U) : e.symm.hom.comap U = e.hom.map U := by
  rw [hom_comap_eq, symm_symm]

theorem hom_map_eq_iff {U V} : e.hom.map U = V ↔ U = e.symm.hom.map V :=
  e.cut.toEquiv.eq_symm_apply.symm

end Obj.Iso

namespace Sq

variable {l : A ≅ₒ X} {r : B ≅ₒ Y} {t : A ⟶ₒ B} {b : X ⟶ₒ Y}

theorem w_map_comap (h : Sq l.hom r.hom t b) (U) :
    l.hom.map (t.comap U) = b.comap (r.hom.map U) := by
  rw [← l.symm_hom_comap_eq, ← r.symm_hom_comap_eq, h.vinv.w_comap]

theorem w_ker (h : Sq l.hom r.hom t b) : l.hom.map t.ker = b.ker := by
  simpa only [Hom.map_bot] using! h.w_map_comap ⊥

theorem w_range (h : Sq l.hom r.hom t b) : r.hom.map t.range = b.range := by
  simpa only [l.hom_map_top] using! h.w_map ⊤

end Sq
end OAI.NumberTheory.ShaFiniteness.Stage
