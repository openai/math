module

public import OAI.NumberTheory.BSD.C03.Grid.Pure
public import OAI.NumberTheory.BSD.C03.Sat

/-!
# The two-step grid rule in a coherent arithmetic category

Tensors and crosses preserve saturation. This gives exact price formulas
on the elementary boxes and crosses; the two cylinders form an exact
(no degree defect) diamond.

Also formulas for torsion, saturation, and degree of tensors at the
object level.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD

/-! ## Saturated quotients -/

namespace TF
variable {A : AC} [A.Tensor] {X Y : A.C.Obj} {U : X.Cut} {V : Y.Cut}

theorem quot_cross (hU : TF U.quot) (hV : TF V.quot) : TF (U.cross V).quot :=
  (AC.Tensor.tf_tens hU hV).iso (U.crossQuotIso V).symm

theorem quot_tens_top (hU : TF U.quot) (hY : TF Y) :
    TF (U ⊗ₛ (⊤ : Y.Cut)).quot := by
  rw [← Cut.cross_bot]
  exact hU.quot_cross hY.quot_bot

theorem quot_top_tens (hX : TF X) (hV : TF V.quot) :
    TF ((⊤ : X.Cut) ⊗ₛ V).quot := by
  rw [← Cut.bot_cross]
  exact hX.quot_bot.quot_cross hV

theorem quot_tens (hU : TF U.quot) (hV : TF V.quot) (hX : TF X) (hY : TF Y) :
    TF (U ⊗ₛ V).quot := by
  rw [U.tens_eq_inf_of_flat_left V (AC.Tensor.flat hU)]
  exact (hU.quot_tens_top hY).quot_inf (hX.quot_top_tens hV)

end TF

namespace AC

variable (A : AC) [A.Tensor] {X Y : A.C.Obj} {U : X.Cut} {V : Y.Cut}


theorem close_cross (U : X.Cut) (V : Y.Cut) :
    A.close (U.cross V) = (A.close U).cross (A.close V) := by
  refine (A.free_quot_close _).eq_of_len ?_ ?_
  · rw [A.close_le_iff ((A.free_quot_close _).quot_cross (A.free_quot_close _))]
    exact Cut.cross_mono (A.le_close _) (A.le_close _)
  · simp [Cut.len_cross]

theorem torsion_tens (X Y : A.C.Obj) :
    A.torsion (X ⊗ₒ Y) = (A.torsion X).cross (A.torsion Y) := by
  simpa using A.close_cross (⊥ : X.Cut) (⊥ : Y.Cut)

theorem close_tens (hX : TF X) (hY : TF Y) (U : X.Cut) (V : Y.Cut) :
    A.close (U ⊗ₛ V) = A.close U ⊗ₛ A.close V := by
  refine (A.free_quot_close _).eq_of_len ?_ ?_
  · rw [A.close_le_iff ((A.free_quot_close _).quot_tens (A.free_quot_close _) hX hY)]
    exact Cut.tens_mono (A.le_close _) (A.le_close _)
  · simp

/-! ## Degree -/

theorem degree_tens_left (hX : TF X) (Y : A.C.Obj) :
    A.degree (X ⊗ₒ Y) = A.degree X * Y.vol + X.vol * A.degree Y :=
  Tensor.degree_tens hX Y

theorem degree_tens_right (X : A.C.Obj) (hY : TF Y) :
    A.degree (X ⊗ₒ Y) = A.degree X * Y.vol + X.vol * A.degree Y := by
  rw [A.degree_iso (X.braid Y), A.degree_tens_left hY]
  ring


theorem dlen_tens (hX : TF X) (hY : TF Y) (U : X.Cut) (V : Y.Cut) :
    A.dlen (U ⊗ₛ V) = A.dlen U * len V + len U * A.dlen V :=
  (A.dlen_range (U.incl_tens_injective_of_tf V hX hY)).trans
    (by simp [A.degree_tens_left (hX.sub U)])

theorem dlen_tens_left (hX : TF X) (hU : TF U.quot) (V : Y.Cut) :
    A.dlen (U ⊗ₛ V) = A.dlen U * len V + len U * A.dlen V := by
  have hi : Injective (U.incl ⊗ₕ V.incl) := by
    rw [Hom.tens_fg]
    exact (Hom.id_tens_injective V.incl_injective (Tensor.flat hX)).comp
      (Hom.tens_id_injective_of_tf U.incl_injective (by simpa) _)
  exact (A.dlen_range hi).trans (by simp [A.degree_tens_left (hX.sub U)])

theorem dlen_tens_right (U : X.Cut) (hY : TF Y) (hV : TF V.quot) :
    A.dlen (U ⊗ₛ V) = A.dlen U * len V + len U * A.dlen V := by
  have hi : Injective (U.incl ⊗ₕ V.incl) := by
    rw [Hom.tens_gf]
    exact (Hom.tens_id_injective U.incl_injective (Tensor.flat hY)).comp
      (Hom.id_tens_injective_of_tf V.incl_injective (by simpa) _)
  exact (A.dlen_range hi).trans (by simp [A.degree_tens_right _ (hY.sub V)])


theorem dlen_top_tens (hX : TF X) (V : Y.Cut) :
    A.dlen ((⊤ : X.Cut) ⊗ₛ V) = A.degree X * len V + X.vol * A.dlen V := by
  simpa using A.dlen_tens_left hX (TF.quot_top _) V

theorem dlen_tens_top (U : X.Cut) (hY : TF Y) :
    A.dlen (U ⊗ₛ (⊤ : Y.Cut)) = A.dlen U * Y.vol + len U * A.degree Y := by
  simpa using A.dlen_tens_right U hY (TF.quot_top _)

theorem degree_sub_dlen_cross_left (hU : TF U.quot) (V : Y.Cut) :
    A.degree (X ⊗ₒ Y) - A.dlen (U.cross V) =
      (A.degree X - A.dlen U) * (Y.vol - len V) +
      (X.vol - len U) * (A.degree Y - A.dlen V) := by
  rw [← degree_quot, A.degree_iso (U.crossQuotIso V), A.degree_tens_left hU]
  simp

theorem degree_sub_dlen_cross_right (U : X.Cut) (hV : TF V.quot) :
    A.degree (X ⊗ₒ Y) - A.dlen (U.cross V) =
      (A.degree X - A.dlen U) * (Y.vol - len V) +
      (X.vol - len U) * (A.degree Y - A.dlen V) := by
  rw [← degree_quot, A.degree_iso (U.crossQuotIso V), A.degree_tens_right _ hV]
  simp

/-! ## Generic tensor -/

namespace Bundle
variable {A} (B D : A.Bundle) {x : B.Cut} {y : D.Cut}


theorem generic_tens (U : B.obj.Cut) (V : D.obj.Cut) :
    (B ⊗ᵦ D).generic (U ⊗ₛ V) = B.generic U ⊗ₛ D.generic V := by
  have h : B.link.relCut U (B.generic U) := rfl
  exact h.tens (show D.link.relCut V (D.generic V) from rfl)

theorem generic_cross (U : B.obj.Cut) (V : D.obj.Cut) :
    (B ⊗ᵦ D).generic (U.cross V) = (B.generic U).cross (D.generic V) := by
  have h : B.link.relCut U (B.generic U) := rfl
  exact h.cross (show D.link.relCut V (D.generic V) from rfl)

theorem good_tens (hx : B.Good x) (hy : D.Good y) : (B ⊗ᵦ D).Good (x ⊗ₛ y) := by
  rw [← hx.generic_sat, ← hy.generic_sat, ← generic_tens]
  exact (B ⊗ᵦ D).good_generic _

theorem good_cross (hx : B.Good x) (hy : D.Good y) : (B ⊗ᵦ D).Good (x.cross y) := by
  rw [← hx.generic_sat, ← hy.generic_sat, ← generic_cross]
  exact (B ⊗ᵦ D).good_generic _

variable {B D}

theorem Good.tens (hx : B.Good x) (hy : D.Good y) : (B ⊗ᵦ D).Good (x ⊗ₛ y) :=
  B.good_tens D hx hy

theorem Good.cross (hx : B.Good x) (hy : D.Good y) : (B ⊗ᵦ D).Good (x.cross y) :=
  B.good_cross D hx hy

/-! ## Saturation and price -/

variable (B D)

theorem sat_tens (hx : B.Good x) (hy : D.Good y) :
    (B ⊗ᵦ D).sat (x ⊗ₛ y) = B.sat x ⊗ₛ D.sat y :=
  (B ⊗ᵦ D).sat_eq
    ((B.free_quot_sat x).quot_tens (D.free_quot_sat y) B.free D.free)
    (by rw [generic_tens, hx.generic_sat, hy.generic_sat])

theorem sat_cross (hx : B.Good x) (hy : D.Good y) :
    (B ⊗ᵦ D).sat (x.cross y) = (B.sat x).cross (D.sat y) :=
  (B ⊗ᵦ D).sat_eq
    ((B.free_quot_sat x).quot_cross (D.free_quot_sat y))
    (by rw [generic_cross, hx.generic_sat, hy.generic_sat])

theorem price_tens (hx : B.Good x) (hy : D.Good y) :
    (B ⊗ᵦ D).price (x ⊗ₛ y) = B.price x * len y + len x * D.price y := by
  rw [price_def, B.sat_tens D hx hy, A.dlen_tens B.free D.free,
    hx.len_sat, hy.len_sat]
  rfl

theorem price_tens_top (hx : B.Good x) :
    (B ⊗ᵦ D).price (x ⊗ₛ ⊤) = B.price x * D.rank + len x * D.mass := by
  rw [B.price_tens D hx D.good_top, price_top]
  rfl

theorem price_top_tens (hy : D.Good y) :
    (B ⊗ᵦ D).price (⊤ ⊗ₛ y) = B.mass * len y + B.rank * D.price y := by
  rw [B.price_tens D B.good_top hy, price_top]
  rfl

theorem mass_sub_price_cross (hx : B.Good x) (hy : D.Good y) :
    (B ⊗ᵦ D).mass - (B ⊗ᵦ D).price (x.cross y) =
      (B.mass - B.price x) * (D.rank - len y) +
      (B.rank - len x) * (D.mass - D.price y) := by
  rw [price_def, B.sat_cross D hx hy]
  exact (A.degree_sub_dlen_cross_left (B.free_quot_sat x) (D.sat y)).trans (by
    rw [hx.len_sat, hy.len_sat, B.vol_obj, D.vol_obj]; rfl)

theorem price_cross (hx : B.Good x) (hy : D.Good y) :
    (B ⊗ᵦ D).price (x.cross y) =
      (B ⊗ᵦ D).price (x ⊗ₛ ⊤) + (B ⊗ᵦ D).price (⊤ ⊗ₛ y) -
      (B ⊗ᵦ D).price (x ⊗ₛ y) := by
  rw [← sub_right_inj (a := (B ⊗ᵦ D).mass), B.mass_sub_price_cross D hx hy,
      B.price_tens_top D hx, B.price_top_tens D hy, B.price_tens D hx hy, mass_tens]
  ring

end Bundle
end AC
end OAI.NumberTheory.BSD
