module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# Order isomorphism on cuts

To avoid competing simp norms we don't automatically rewrite `e.cut U` to
`e.hom.map U` or vice versa; use `cut_eq_map`. Prefer `e.cut U` for
order/lattice calculations (e.g. rank, sup). `e.cut.symm` reduces to image
under `e.symm.hom`, not preimage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj.Iso
open HeckeWeil.AR

variable {G : Stage} {X Y Z : G.Obj}

@[simp] lemma map_symm_map (e : X ≅ₒ Y) (V : Y.Cut) :
    e.hom.map (e.symm.hom.map V) = V := by
  rw [← Hom.comp_map, show e.hom.comp e.symm.hom = Y.id from Hom.ext e.apply_symm_apply,
    Hom.id_map]

@[simp] lemma symm_map_map (e : X ≅ₒ Y) (U : X.Cut) :
    e.symm.hom.map (e.hom.map U) = U := by
  rw [← Hom.comp_map, show e.symm.hom.comp e.hom = X.id from Hom.ext e.symm_apply_apply,
    Hom.id_map]

def cut (e : X ≅ₒ Y) : X.Cut ≃o Y.Cut where
  toFun := e.hom.map
  invFun := e.symm.hom.map
  left_inv := e.symm_map_map
  right_inv := e.map_symm_map
  map_rel_iff' := by
    intro a b
    change e.hom.map a ≤ e.hom.map b ↔ _
    rw [e.hom.gc, Hom.comap_map_of_injective e.injective]

variable (e : X ≅ₒ Y)

lemma cut_eq_map (U) : e.cut U = e.hom.map U := rfl

lemma comap_eq_cut (V) : e.hom.comap V = e.symm.cut V :=
  e.cut.injective ((Hom.map_comap_of_surjective e.surjective V).trans
    (e.map_symm_map V).symm)

@[simp] lemma cut_symm : e.cut.symm = e.symm.cut := OrderIso.ext rfl

@[simp] lemma cut_symm_cut (V) : e.cut (e.symm.cut V) = V := e.cut.apply_symm_apply V

@[simp] lemma symm_cut_cut (U) : e.symm.cut (e.cut U) = U := e.cut.symm_apply_apply U

@[simp] lemma cut_refl : (refl X).cut = OrderIso.refl X.Cut :=
  OrderIso.ext (funext Hom.id_map)

@[simp] lemma trans_cut (f : Y ≅ₒ Z) (U) :
    (e.trans f).cut U = f.cut (e.cut U) :=
  Hom.comp_map ..

@[simp] lemma len_cut (U) : len (e.cut U) = len U :=
  Hom.len_map_of_injective e.injective U

@[simp] lemma gap_cut (U V) : gap (e.cut U) (e.cut V) = gap U V := by
  simp only [gap, ← map_inf, len_cut]

@[simp] lemma apply_mem_cut (x : X) (U) : e x ∈ e.cut U ↔ x ∈ U := by
  change x ∈ e.hom.comap (e.cut U) ↔ _
  rw [e.comap_eq_cut, symm_cut_cut]

lemma mem_cut (y : Y) (U) : y ∈ e.cut U ↔ e.symm y ∈ U := by
  rw [← e.apply_mem_cut, e.apply_symm_apply]

@[fun_prop] lemma continuous_cut [G.Full] : Continuous e.cut :=
  e.hom.continuous_map

end OAI.NumberTheory.ShaFiniteness.Stage.Obj.Iso
