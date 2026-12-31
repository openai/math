module

public import OAI.NumberTheory.Langlands.FRep.FRepClass
public import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Simplicity on classes
-/

@[expose] public section

set_option autoImplicit false

universe u

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type u} {H : Type*} [Field k] [Field l] [Group G] [Group H]
  (X Y Z : FRep k G)

variable {ι : Type*} (s : Finset ι)
variable {f : H →* G}

namespace Class

@[simp] theorem simple_cl : X.cl.Simple ↔ X.Simple := X.out_cl.simple
@[simp] theorem semisimple_cl : X.cl.Semisimple ↔ X.Semisimple := X.out_cl.semisimple

@[simp] theorem not_simple_zero : ¬ (0 : Class k G).Simple := by
  rw [← cl_zero, simple_cl]; exact FRep.not_simple_zero

@[simp] theorem simple_one : (1 : Class k G).Simple := by
  rw [← cl_one, simple_cl]; exact FRep.simple_one

@[simp] theorem semisimple_zero : (0 : Class k G).Semisimple := by
  rw [← cl_zero, semisimple_cl]; exact FRep.semisimple_zero

@[simp] theorem semisimple_one : (1 : Class k G).Semisimple := by
  rw [← cl_one, semisimple_cl]; exact FRep.semisimple_one

variable {x y : Class k G}

@[simp] theorem semisimple_add : (x + y).Semisimple ↔ x.Semisimple ∧ y.Semisimple :=
  (semisimple_cl _).trans semisimple_prod

theorem Semisimple.add (h : x.Semisimple) (h' : y.Semisimple) : (x + y).Semisimple :=
  semisimple_add.mpr ⟨h, h'⟩

@[simp] theorem semisimple_sum (v : ι → Class k G) :
    (∑ i ∈ s, v i).Semisimple ↔ ∀ i ∈ s, (v i).Semisimple := by
  classical
  induction s using Finset.induction_on <;> simp_all

theorem Semisimple.nsmul (h : x.Semisimple) (n : ℕ) : (n • x).Semisimple := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem Simple.out (h : x.Simple) : x.out.Simple := h

theorem Semisimple.out (h : x.Semisimple) : x.out.Semisimple := h

theorem Simple.dim_pos (h : x.Simple) : 0 < x.dim := h.out.dim_pos

theorem Simple.ne_zero (h : x.Simple) : x ≠ 0 := mt (dim_eq_zero x).mpr h.dim_pos.ne'

theorem Simple.semisimple (h : x.Simple) : x.Semisimple := h.out.semisimple

@[simp] theorem simple_dual : x.dual.Simple ↔ x.Simple :=
  (simple_cl _).trans FRep.simple_dual

@[simp] theorem semisimple_dual : x.dual.Semisimple ↔ x.Semisimple :=
  (semisimple_cl _).trans FRep.semisimple_dual

theorem Simple.dual (h : x.Simple) : x.dual.Simple := simple_dual.mpr h
theorem Semisimple.dual (h : x.Semisimple) : x.dual.Semisimple := semisimple_dual.mpr h

variable (x)

theorem simple_comp_iff (hf : Function.Surjective f) : (x.comp f).Simple ↔ x.Simple :=
  (simple_cl _).trans (x.out.simple_comp_iff hf)

theorem semisimple_comp_iff (hf : Function.Surjective f) :
    (x.comp f).Semisimple ↔ x.Semisimple :=
  (semisimple_cl _).trans (x.out.semisimple_comp_iff hf)

theorem comp_injective (hf : Function.Surjective f) :
    Function.Injective (fun x : Class k G => x.comp f) := by
  intro x y
  cases x; cases y
  dsimp only
  rw [← cl_comp, ← cl_comp, cl_eq_iff, cl_eq_iff, iso_comp_iff _ _ hf]
  exact id

theorem simple_mul_line (χ : G →* k) : (x * (line χ).cl).Simple ↔ x.Simple := by
  cases x; rw [← cl_twist, simple_cl, simple_twist, simple_cl]

theorem semisimple_mul_line (χ : G →* k) : (x * (line χ).cl).Semisimple ↔ x.Semisimple := by
  cases x; rw [← cl_twist, semisimple_cl, semisimple_twist, semisimple_cl]

theorem semisimple_of_finite [Finite G] [CharZero k] : x.Semisimple :=
  x.out.semisimple_of_finite

theorem Semisimple.induction {P : Class k G → Prop} {x : Class k G} (h : x.Semisimple)
    (zero : P 0)
    (step : ∀ x y : Class k G, x.Simple → y.Semisimple → P y → P (x + y)) : P x := by
  rw [← x.cl_out]
  refine h.out.induction (P := fun X => P X.cl) (fun X Y e => by rw [e.cl]; exact id)
    zero (fun X Y hx hy => ?_)
  rw [cl_prod]
  exact step _ _ ((simple_cl _).mpr hx) ((semisimple_cl _).mpr hy)

/-! ### Hom dimensions -/

variable (y) (z : Class k G)

@[simp] theorem homDim_zero_left : (0 : Class k G).homDim x = 0 := by
  cases x
  rw [← cl_zero, homDim_cl, FRep.homDim_zero_left]

@[simp] theorem homDim_zero_right : x.homDim 0 = 0 := by
  cases x
  rw [← cl_zero, homDim_cl, FRep.homDim_zero_right]

@[simp] theorem homDim_add_left :
    (x + y).homDim z = x.homDim z + y.homDim z := by
  cases x; cases y; cases z
  simp only [← cl_prod, homDim_cl, homDim_prod_left]

@[simp] theorem homDim_add_right :
    x.homDim (y + z) = x.homDim y + x.homDim z := by
  cases x; cases y; cases z
  simp only [← cl_prod, homDim_cl, homDim_prod_right]

def homDimLeft : Class k G →+ ℕ where
  toFun y := y.homDim x
  map_zero' := homDim_zero_left x
  map_add' _ _ := homDim_add_left _ _ x

def homDimRight : Class k G →+ ℕ where
  toFun y := x.homDim y
  map_zero' := homDim_zero_right x
  map_add' := homDim_add_right x

@[simp] theorem homDim_sum_left (v : ι → Class k G) :
    (∑ i ∈ s, v i).homDim x = ∑ i ∈ s, (v i).homDim x :=
  map_sum x.homDimLeft _ _

@[simp] theorem homDim_sum_right (v : ι → Class k G) :
    x.homDim (∑ i ∈ s, v i) = ∑ i ∈ s, x.homDim (v i) :=
  map_sum x.homDimRight _ _

@[simp] theorem homDim_nsmul_left (n : ℕ) : (n • x).homDim y = n • x.homDim y :=
  map_nsmul y.homDimLeft n x

@[simp] theorem homDim_nsmul_right (n : ℕ) : x.homDim (n • y) = n • x.homDim y :=
  map_nsmul x.homDimRight n y

@[simp] theorem homDim_dual : x.dual.homDim y.dual = y.homDim x :=
  (homDim_cl ..).trans (FRep.homDim_dual ..)

theorem homDim_comp (hf : Function.Surjective f) :
    (x.comp f).homDim (y.comp f) = x.homDim y :=
  (homDim_cl ..).trans (x.out.homDim_comp y.out hf)

theorem homDim_mul_left : (x * y).homDim z = x.homDim (y.dual * z) := by
  cases x; cases y; cases z
  simp only [← cl_tensor, ← cl_dual, homDim_cl]
  exact homDim_tensor_left ..

theorem homDim_mul_right : x.homDim (y * z) = (x * y.dual).homDim z := by
  rw [homDim_mul_left, dual_dual]

theorem homDim_eq_invariant : x.homDim y = (1 : Class k G).homDim (x.dual * y) := by
  rw [← homDim_mul_left, one_mul]

variable {x y}

@[simp] theorem iso_out : x.out.Iso y.out ↔ x = y := by
  rw [← cl_eq_iff, cl_out, cl_out]

theorem Simple.homDim_pos_iff (hx : x.Simple) (hy : y.Simple) :
    0 < x.homDim y ↔ x = y :=
  (hx.out.homDim_pos_iff hy.out).trans iso_out

theorem Simple.homDim_self_pos (hx : x.Simple) : 0 < x.homDim x :=
  hx.out.homDim_self_pos

theorem Simple.homDim_self [IsAlgClosed k] (hx : x.Simple) : x.homDim x = 1 :=
  hx.out.homDim_self

theorem Simple.homDim_zero (hx : x.Simple) (hy : y.Simple) (h : x ≠ y) : x.homDim y = 0 :=
  hx.out.homDim_zero hy.out (mt iso_out.mp h)

theorem Semisimple.homDim_comm (hx : x.Semisimple) (hy : y.Semisimple) :
    x.homDim y = y.homDim x := by
  refine hx.induction (P := fun x => x.homDim y = y.homDim x)
    (by simp) (fun x _ hx _ ih => ?_)
  rw [homDim_add_left, homDim_add_right, ih]
  congr 1
  refine hy.induction (P := fun y => x.homDim y = y.homDim x)
    (by simp) (fun y _ hy _ ih => ?_)
  rw [homDim_add_right, homDim_add_left, ih]
  congr 1
  by_cases h : x = y
  · rw [h]
  · rw [hx.homDim_zero hy h, hy.homDim_zero hx (Ne.symm h)]

end Class

theorem Semisimple.homDim_comm {X Y : FRep k G} (hx : X.Semisimple) (hy : Y.Semisimple) :
    X.homDim Y = Y.homDim X := by
  rw [← Class.homDim_cl, ← Class.homDim_cl Y]
  exact ((Class.semisimple_cl _).mpr hx).homDim_comm ((Class.semisimple_cl _).mpr hy)

/-! ### Irreducible classes -/

def irr (h : X.Simple) : Irr k G := ⟨X.cl, (Class.simple_cl _).mpr h⟩

@[simp] theorem val_irr (h) : (X.irr h).val = X.cl := rfl

namespace Irr

variable (i j : Irr k G)

abbrev out := i.val.out

@[simp] theorem simple_out : i.out.Simple := i.simple.out
theorem cl_out : i.out.cl = i.val := i.val.cl_out
@[simp] theorem irr_out : i.out.irr i.simple_out = i := ext i.cl_out

@[simp] theorem val_inj : i.val = j.val ↔ i = j := ⟨ext, congrArg val⟩
theorem iso_out : i.out.Iso j.out ↔ i = j := Class.iso_out.trans (val_inj ..)

instance : One (Irr k G) := ⟨⟨1, Class.simple_one⟩⟩
instance : Inhabited (Irr k G) := ⟨1⟩

@[simp] theorem val_one : (1 : Irr k G).val = 1 := rfl

def dual : Irr k G := ⟨_, i.simple.dual⟩

@[simp] theorem val_dual : i.dual.val = i.val.dual := rfl

@[simp] theorem dual_dual : i.dual.dual = i := ext i.val.dual_dual

def twist (χ : G →* k) : Irr k G :=
  ⟨_, (i.val.simple_mul_line χ).mpr i.simple⟩

@[simp] theorem val_twist (χ) : (i.twist χ).val = i.val * (line χ).cl := rfl

def comp (hf : Function.Surjective f) : Irr k H :=
  ⟨_, (i.val.simple_comp_iff hf).mpr i.simple⟩

@[simp] theorem val_comp (hf : Function.Surjective f) :
    (i.comp hf).val = i.val.comp f := rfl

end Irr

end OAI.NumberTheory.Langlands.FRep
