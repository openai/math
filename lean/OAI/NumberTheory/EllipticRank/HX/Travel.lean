module
public import OAI.NumberTheory.RankCircuits.HX.Leak

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX

open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I J K : NSA.Obj.{0}}

variable {A B D H : kx.Wire}

namespace Zone
variable {U V : C.Zone A}

/-- Symmetric distance between cuts/zones (also dimension of join minus dimension of meet). -/
def travel (U V : C.Zone A) : G.R := U.leak V + V.leak U

@[legal] theorem legal_travel : Legal (@travel G kx C) := by unfold travel; legal

theorem travel_nonneg (U V : C.Zone A) : 0 ≤ U.travel V :=
  add_nonneg (leak_nonneg ..) (leak_nonneg ..)

theorem travel_comm (U V : C.Zone A) : U.travel V = V.travel U := add_comm ..

@[simp] theorem travel_zero : U.travel V = 0 ↔ U = V := by
  rw [travel, add_eq_zero_iff_of_nonneg (leak_nonneg ..) (leak_nonneg ..), leak_eq_zero,
    leak_eq_zero, le_antisymm_iff.symm]

@[simp] theorem travel_self (U : C.Zone A) : U.travel U = 0 := travel_zero.mpr rfl

@[simp] theorem travel_bot (U : C.Zone A) : U.travel ⊥ = U.dim := by simp [travel]

theorem travel_sup (U V : C.Zone A) :
    U.travel V = 2*(U ⊔ V).dim - U.dim - V.dim := by
  rw [travel,leak_eq,leak_eq,sup_comm V]
  ring

theorem travel_inf (U V : C.Zone A) :
    U.travel V = U.dim + V.dim - 2*(U ⊓ V).dim := by
  rw [travel,leak,leak,inf_comm V]
  ring

theorem travel_triangle (U V W : C.Zone A) : U.travel W ≤ U.travel V + V.travel W := by
  unfold travel
  linarith [leak_triangle U V W, leak_triangle W V U]

theorem travel_sort (U V W Z : C.Zone A) :
    (U ⊓ V).travel (W ⊓ Z) + (U ⊔ V).travel (W ⊔ Z) ≤ U.travel W + V.travel Z := by
  simp only [travel_inf]
  rw [inf_inf_inf_comm U V W Z]
  have d : (U ⊓ W) ⊔ (V ⊓ Z) ≤ (U ⊔ V) ⊓ (W ⊔ Z) :=
    sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)
  linarith [dim_inf_add_sup U V, dim_inf_add_sup W Z, dim_inf_add_sup (U ⊓ W) (V ⊓ Z), dim_mono d]

theorem travel_prod (U : C.Zone A) (V : C.Zone B) (W : C.Zone A) (Z : C.Zone B) :
    (U.prod V).travel (W.prod Z) = U.travel W + V.travel Z := by
  simp only [travel,leak_prod]
  ring

end Zone

namespace Obj.Sub
variable {X Y : C.Obj}

variable {U V : X.Sub}

/-- Symmetric distance between cuts/zones (also dimension of join minus dimension of meet). -/
def travel (U V : X.Sub) : G.R := U.leak V + V.leak U

@[legal] theorem legal_travel : Legal (@travel G kx C) := by unfold travel; legal

theorem travel_nonneg (U V : X.Sub) : 0 ≤ U.travel V :=
  add_nonneg (leak_nonneg ..) (leak_nonneg ..)

theorem travel_comm (U V : X.Sub) : U.travel V = V.travel U := add_comm ..

@[simp] theorem travel_zero : U.travel V = 0 ↔ U = V := by
  rw [travel, add_eq_zero_iff_of_nonneg (leak_nonneg ..) (leak_nonneg ..), leak_eq_zero,
    leak_eq_zero, le_antisymm_iff.symm]

@[simp] theorem travel_self (U : X.Sub) : U.travel U = 0 := travel_zero.mpr rfl

@[simp] theorem travel_bot (U : X.Sub) : U.travel ⊥ = U.dim := by simp [travel]

theorem travel_sup (U V : X.Sub) :
    U.travel V = 2*(U ⊔ V).dim - U.dim - V.dim := by
  rw [travel,leak_eq,leak_eq,sup_comm V]
  ring

theorem travel_inf (U V : X.Sub) :
    U.travel V = U.dim + V.dim - 2*(U ⊓ V).dim := by
  rw [travel,leak,leak,inf_comm V]
  ring

theorem travel_triangle (U V W : X.Sub) : U.travel W ≤ U.travel V + V.travel W := by
  unfold travel
  linarith [leak_triangle U V W, leak_triangle W V U]

@[simp] theorem travel_zone (U V : X.Sub) :
    U.zone.travel V.zone = U.travel V := by rw [Zone.travel,leak_zone,leak_zone]; rfl

theorem travel_sort (U V W Z : X.Sub) :
    (U ⊓ V).travel (W ⊓ Z) + (U ⊔ V).travel (W ⊔ Z) ≤ U.travel W + V.travel Z := by
  simpa only [← zone_inf, ← zone_sup, travel_zone] using
    Zone.travel_sort U.zone V.zone W.zone Z.zone

theorem travel_prod (U : X.Sub) (V : Y.Sub) (W : X.Sub) (Z : Y.Sub) :
    (U.prod V).travel (W.prod Z) = U.travel W + V.travel Z := by
  simp only [travel,leak_prod]
  ring

@[simp] theorem travel_top (U : X.Sub) : U.travel ⊤ = X.dim-U.dim := by simp [travel]

theorem travel_of_le (h : U ≤ V) : U.travel V = V.dim-U.dim := by
  rw [travel_inf,inf_eq_left.mpr h]
  ring

theorem travel_inf_le (U V W Z : X.Sub) :
    (U ⊓ V).travel (W ⊓ Z) ≤ U.travel W + V.travel Z :=
  (le_add_of_nonneg_right (travel_nonneg ..)).trans (travel_sort U V W Z)

theorem travel_sup_le (U V W Z : X.Sub) :
    (U ⊔ V).travel (W ⊔ Z) ≤ U.travel W + V.travel Z :=
  (le_add_of_nonneg_left (travel_nonneg ..)).trans (travel_sort U V W Z)

end Obj.Sub

namespace Hom
variable {X Y : C.Obj}

theorem travel_image_le (f : X ⟶ₕ Y) (U V : X.Sub) :
    (f.image U).travel (f.image V) ≤ U.travel V :=
  add_le_add (leak_image_le ..) (leak_image_le ..)

theorem travel_preimage_le (f : X ⟶ₕ Y) (U V : Y.Sub) :
    (f.preimage U).travel (f.preimage V) ≤ U.travel V :=
  add_le_add (leak_preimage_le ..) (leak_preimage_le ..)

theorem Injective.travel_image {f : X ⟶ₕ Y} (h : f.Injective) (U V : X.Sub) :
    (f.image U).travel (f.image V) = U.travel V := by
  simp [Obj.Sub.travel,h.leak_image]

theorem Surjective.travel_preimage {f : X ⟶ₕ Y} (h : f.Surjective) (U V : Y.Sub) :
    (f.preimage U).travel (f.preimage V) = U.travel V := by
  simp [Obj.Sub.travel,h.leak_preimage]
