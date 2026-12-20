module
public import OAI.NumberTheory.BSD.C03.Sat

/-!
# The determinant inequality for two cuts

For BSD.
-/

public section
open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC

lemma dlen_sup_map_sub (A : AC) {M N : A.C.Obj}
    (f : M ⟶ₒ N) (U : M.Cut) (V : N.Cut) :
    A.dlen (f.map U ⊔ V) - A.dlen V = A.dlen U - A.dlen (U ⊓ f.comap V) := by
  have h := A.dlen_map (V.proj.comp f) U
  rw [Hom.comp_map, dlen_proj_map, ← Hom.comap_bot,
    Hom.comp_comap, Hom.comap_bot, Cut.ker_proj] at h
  rw [← h]
  exact sub_eq_sub_iff_add_eq_add.mpr (A.dlen_mod _ _)

namespace Bundle

variable {A : AC} {B D : A.Bundle} {X : B.Cut} {Y : D.Cut}

lemma Hom.det_ineq (f : B ⟶ᵦ D) (hx : B.Good X) (hy : D.Good Y) :
    B.price X - B.price (X ⊓ f.fiber.comap Y) ≤
    D.price (f.fiber.map X ⊔ Y) - D.price Y := by
  rw [price_def, price_def B, B.sat_inf hx (hy.comap f), f.sat_comap hy,
      ← A.dlen_sup_map_sub]
  have h := D.dlen_le_price (f.obj.map (B.sat X) ⊔ D.sat Y)
  rw [generic_sup, f.generic_map, hx.generic_sat, hy.generic_sat] at h
  exact sub_le_sub h le_rfl

lemma Integral.det_ineq {f} (hf : B.Integral D f) (hx : B.Good X) (hy : D.Good Y) :
    B.price X - B.price (X ⊓ f.comap Y) ≤ D.price (f.map X ⊔ Y) - D.price Y :=
  hf.lift.det_ineq hx hy

end Bundle
end OAI.NumberTheory.BSD.AC
