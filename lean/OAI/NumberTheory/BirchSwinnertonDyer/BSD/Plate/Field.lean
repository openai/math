module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Vertical

/-!
# Vertical field calculus

The operator `d` is a total linear map on fields, local on vertical
analytic germs (`thread`). `Fresh` means vertically smooth there.
We also have vertical holomorphicity of functions `FiberReg`.
Use `v.Reg` for regularity in the algebraic or holomorphic view.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


namespace QP
variable (X)

def FiberReg := X.vertical.FiberReg
def Fresh := X.vertical.Fresh
def d := X.vertical.d

lemma d_part (n : ℤ) (α : X.Raw) :
    X.d (X.part n α) = X.part (n+1) (X.d α) :=
  X.vertical.d_part _ _

lemma part_d (n : ℤ) (α : X.Raw) :
    X.part n (X.d α) = X.d (X.part (n-1) α) := by
  rw [d_part, sub_add_cancel]

lemma deg_d {n : ℤ} {α : X.Raw} (h : X.Deg n α) :
    X.Deg (n+1) (X.d α) :=
  (X.d_part n α).symm.trans (congrArg X.d h)

lemma d_one : X.d 1 = 0 := X.vertical.d_one

lemma d_congr {x : X.space.All} {α β : X.Raw} (h : X.Match (X.thread x) α β) :
    X.d α x = X.d β x := X.vertical.d_congr h

lemma d_rawBC (a : R →+* S) (α : X.Raw) :
    (X.bc a).d (X.rawBC a α) = X.rawBC a (X.d α) :=
  X.vertical_d_bc a α

variable {X} {x : X.space.All} {α β : X.Raw}

namespace Fresh
lemma zero : X.Fresh 0 x := X.vertical.fresh_zero _
lemma add (h : X.Fresh α x) (k : X.Fresh β x) : X.Fresh (α+β) x :=
  X.vertical.fresh_add h k
lemma mul (h : X.Fresh α x) (k : X.Fresh β x) : X.Fresh (α*β) x :=
  X.vertical.fresh_mul h k
lemma d (h : X.Fresh α x) : X.Fresh (X.d α) x := X.vertical.fresh_d h
lemma congr (h : X.Fresh α x) (e : X.Match (X.thread x) β α) : X.Fresh β x :=
  X.vertical.fresh_congr h e

lemma d_d (h : X.Fresh α x) : X.d (X.d α) x = 0 := X.vertical.d_d h

lemma d_mul (h : X.Fresh α x) (k : X.Fresh β x) :
    X.d (α*β) x = X.d α x * β x + X.odd α x * X.d β x :=
  X.vertical.d_mul h k

lemma d_raw (u : X ⟶ Y) {α : Y.Raw} (h : Y.Fresh α (u.hom.allApp x)) :
    X.d (u.raw α) x = u.raw (Y.d α) x :=
  vertical_d_raw u h

end Fresh

variable {f g : X.space.All → ℂ}

namespace FiberReg

lemma of_algAt (h : Sch.AlgAt f x) : X.FiberReg f x := X.vertical.reg_algAt h

lemma congr (h : X.FiberReg f x) (e : g =ᶠ[X.thread x] f) : X.FiberReg g x :=
  X.vertical.reg_congr h e

lemma const (c : ℂ) : X.FiberReg (fun _ => c) x := X.vertical.reg_const _ _

lemma fn (h : X.FiberReg f x) : X.Fresh (X.fn f) x := X.vertical.fresh_fn h

lemma inv (h : X.FiberReg f x) (hx : f x ≠ 0) : X.FiberReg f⁻¹ x := X.vertical.reg_inv h hx

end FiberReg

variable (X)

/-- Relative differential of a function. -/
def df : (X.space.All → ℂ) →ₗ[ℂ] X.Raw :=
  X.d.comp X.fn.toLinearMap

lemma d_fn (f : X.space.All → ℂ) : X.d (X.fn f) = X.df f := rfl

lemma deg_df (f : X.space.All → ℂ) : X.Deg 1 (X.df f) :=
  X.deg_d (X.deg_fn _)

lemma odd_df (f : X.space.All → ℂ) : X.odd (X.df f) = - X.df f :=
  X.odd_of_deg_one (X.deg_df f)

lemma df_one : X.df 1 = 0 := by rw [← d_fn, map_one, d_one]

lemma df_const (c : ℂ) : X.df (fun _ => c) = 0 := by
  rw [show (fun _ => c) = (c • (1 : X.space.All → ℂ)) from funext fun _ => (mul_one _).symm,
    map_smul, df_one, smul_zero]

lemma df_congr {x : X.space.All} {f g} (h : f =ᶠ[X.thread x] g) :
    X.df f x = X.df g x :=
  X.d_congr (.fn h)

lemma df_val (v : View R) (c : v.K) : X.df (v.val X c) = 0 := by
  funext x
  have h : v.val X c =ᶠ[X.thread x] (fun _ => v.val X c x) :=
    eventually_map.mpr (Eventually.of_forall fun y => v.val_fiber c y x.pt)
  rw [X.df_congr h, df_const]

lemma d_val_smul (v : View R) (c : v.K) (α : X.Raw) :
    X.d (v.val X c • α) = v.val X c • X.d α := by
  funext x
  have h : X.Match (X.thread x) (v.val X c • α) (v.val X c x • α) :=
    eventually_map.mpr (Eventually.of_forall fun y =>
      congrArg (· • α ⟨_,y⟩) (v.val_fiber c y x.pt))
  rw [X.d_congr h, map_smul]
  rfl

/-- Logarithmic differential. -/
def dLog (f : X.space.All → ℂ) : X.Raw :=
  f⁻¹ • X.df f

lemma dLog_eq (f : X.space.All → ℂ) : X.dLog f = X.fn f⁻¹ * X.df f :=
  (X.fn_mul _ _).symm

lemma dLog_one : X.dLog 1 = 0 := by rw [dLog_eq, df_one, mul_zero]

lemma deg_dLog (f : X.space.All → ℂ) : X.Deg 1 (X.dLog f) := by
  rw [X.deg_iff]
  exact fun x => ((X.deg_iff.mp (X.deg_df f)) x).smul _

lemma odd_dLog (f : X.space.All → ℂ) : X.odd (X.dLog f) = - X.dLog f :=
  X.odd_of_deg_one (X.deg_dLog f)

lemma dLog_congr {x : X.space.All} {f g} (h : f =ᶠ[X.thread x] g) :
    X.dLog f x = X.dLog g x :=
  congrArg₂ (·⁻¹ • ·) (X.thread_self (P := fun z => f z = g z) h) (X.df_congr h)

lemma smul_dLog {x : X.space.All} {f} (h : f x ≠ 0) :
    f x • X.dLog f x = X.df f x :=
  smul_inv_smul₀ h _

lemma mul_comm_of_deg {m n : ℤ} {α β} (h : X.Deg m α) (k : X.Deg n β) :
    α * β = (-1 : ℂ) ^ (m*n) • (β * α) :=
  funext fun x => Blade.mul_comm_of_deg ((X.deg_iff.mp h) x) ((X.deg_iff.mp k) x)

lemma mul_self_of_deg_one {α} (h : X.Deg 1 α) : α * α = 0 := by
  have a := X.mul_comm_of_deg h h
  rw [one_mul, zpow_one, neg_smul, one_smul] at a
  suffices e : (2:ℂ) • (α*α) = 0 from (smul_eq_zero.mp e).resolve_left (by norm_num)
  rw [two_smul, ← neg_eq_iff_add_eq_zero]
  exact a.symm

lemma rawBC_df (a : R →+* S) (f : X.space.All → ℂ) :
    X.rawBC a (X.df f) = (X.bc a).df (f ∘ X.space.allProj a) := by
  rw [← d_fn, ← d_rawBC, rawBC_fn, d_fn]

lemma rawBC_dLog (a : R →+* S) (f : X.space.All → ℂ) :
    X.rawBC a (X.dLog f) = (X.bc a).dLog (f ∘ X.space.allProj a) := by
  rw [dLog_eq, map_mul, rawBC_df, rawBC_fn, dLog_eq]; rfl

variable {X}

namespace FiberReg

lemma eventually_ne (h : X.FiberReg f x) (hx : f x ≠ 0) : ∀ᶠ y in X.thread x, f y ≠ 0 :=
  X.vertical.reg_ne h hx

lemma df (h : X.FiberReg f x) : X.Fresh (X.df f) x := h.fn.d

lemma dLog (h : X.FiberReg f x) (hx : f x ≠ 0) : X.Fresh (X.dLog f) x := by
  rw [dLog_eq]; exact (h.inv hx).fn.mul h.df

lemma d_df (h : X.FiberReg f x) : X.d (X.df f) x = 0 := h.fn.d_d

lemma d_smul (h : X.FiberReg f x) (k : X.Fresh α x) :
    X.d (f • α) x = X.df f x * α x + f x • X.d α x := by
  rw [← fn_mul, h.fn.d_mul k, odd_fn, d_fn, fn_apply, smul_mul_assoc, one_mul]

lemma d_dLog (h : X.FiberReg f x) (hx : f x ≠ 0) :
    X.d (X.dLog f) x = 0 := by
  have e : X.Match (X.thread x) (f • X.dLog f) (X.df f) :=
    (h.eventually_ne hx).mono fun _ hy => X.smul_dLog hy
  have e' : X.df f x * X.dLog f x = 0 := by
    rw [← X.smul_dLog hx, smul_mul_assoc, ← Pi.mul_apply,
      X.mul_self_of_deg_one (X.deg_dLog f), Pi.zero_apply, smul_zero]
  have k := X.d_congr e
  rw [h.d_smul (h.dLog hx), h.d_df, e', zero_add] at k
  exact (smul_eq_zero.mp k).resolve_left hx

lemma df_mul (h : X.FiberReg f x) (k : X.FiberReg g x) :
    X.df (f*g) x = g x • X.df f x + f x • X.df g x := by
  rw [← d_fn, map_mul, fn_mul, h.d_smul k.fn, d_fn, fn_apply, mul_smul_comm, mul_one]

lemma dLog_mul (h : X.FiberReg f x) (k : X.FiberReg g x)
    (hx : f x ≠ 0) (kx : g x ≠ 0) :
    X.dLog (f*g) x = X.dLog f x + X.dLog g x := by
  apply smul_right_injective _ (mul_ne_zero hx kx)
  beta_reduce
  rw [show f x * g x = (f*g) x from rfl, X.smul_dLog (f := f*g) (x := x) (mul_ne_zero hx kx), h.df_mul k,
    ← X.smul_dLog hx, ← X.smul_dLog kx,
    smul_smul, smul_smul, mul_comm (g x), smul_add]
  rfl

variable (u : X ⟶ Y) {g : Y.space.All → ℂ}

lemma comp (k : Y.FiberReg g (u.hom.allApp x)) : X.FiberReg (g ∘ u.hom.allApp) x :=
  vertical_reg_comp u k

lemma raw_df (k : Y.FiberReg g (u.hom.allApp x)) :
    u.raw (Y.df g) x = X.df (g ∘ u.hom.allApp) x := by
  rw [← d_fn, ← k.fn.d_raw u, Hom.raw_fn, d_fn]

lemma raw_dLog (k : Y.FiberReg g (u.hom.allApp x)) :
    u.raw (Y.dLog g) x = X.dLog (g ∘ u.hom.allApp) x := by
  rw [dLog_eq, map_mul, Hom.raw_fn, Pi.mul_apply, k.raw_df u, dLog_eq]; rfl

end FiberReg

end QP

namespace View

/-- Regularity in the given view. -/
@[instance_reducible]
def Reg : (v : View R) → (X.space.All → ℂ) → v.site X → Prop
  | .alg => Sch.AlgAt
  | .hol r => fun f x => X.FiberReg f ⟨r,x⟩

namespace Reg
variable {v : View R} {f g : X.space.All → ℂ} {x : v.site X}

lemma of_algAt (h : Sch.AlgAt f (v.atPt x)) : v.Reg f x := by
  cases v with
  | alg => exact h
  | hol _ => exact QP.FiberReg.of_algAt h

lemma fiber (h : v.Reg f x) : X.FiberReg f (v.atPt x) := by
  cases v with
  | alg => exact QP.FiberReg.of_algAt h
  | hol _ => exact h

lemma congr (h : v.Reg f x) (e : g =ᶠ[v.nh x] f) : v.Reg g x := by
  cases v with
  | alg => exact Sch.AlgAt.congr h e
  | hol _ => exact QP.FiberReg.congr h e

lemma eventually (h : v.Reg f x) : ∀ᶠ y in 𝓝 x, v.Reg f y := by
  cases v with
  | alg => exact Sch.AlgAt.eventually h
  | hol r => exact X.vertical.reg_eventually (x := ⟨r,x⟩) h

lemma eventually_fiber (h : v.Reg f x) : ∀ᶠ z in v.nh x, X.FiberReg f z :=
  v.eventually_nh.mpr (h.eventually.mono fun _ hy => hy.fiber)

lemma eventually_ne (h : v.Reg f x) (hx : f (v.atPt x) ≠ 0) :
    ∀ᶠ z in v.nh x, f z ≠ 0 := by
  cases v with
  | alg => exact Sch.AlgAt.eventually_ne h hx
  | hol _ => exact QP.FiberReg.eventually_ne h hx

lemma val (c : v.K) : v.Reg (v.val X c) x := by
  cases v with
  | alg => exact Sch.AlgAt.scalar x c
  | hol _ => exact QP.FiberReg.const c

lemma zero : v.Reg 0 x := of_algAt .zero
lemma one : v.Reg 1 x := of_algAt .one

lemma add (h : v.Reg f x) (k : v.Reg g x) : v.Reg (f+g) x := by
  cases v with
  | alg => exact Sch.AlgAt.add h k
  | hol _ => exact X.vertical.reg_add h k

lemma mul (h : v.Reg f x) (k : v.Reg g x) : v.Reg (f*g) x := by
  cases v with
  | alg => exact Sch.AlgAt.mul h k
  | hol _ => exact X.vertical.reg_mul h k

lemma neg (h : v.Reg f x) : v.Reg (-f) x := by
  cases v with
  | alg => exact Sch.AlgAt.neg h
  | hol _ => exact X.vertical.reg_neg h

lemma sub (h : v.Reg f x) (k : v.Reg g x) : v.Reg (f-g) x := by
  rw [sub_eq_add_neg]; exact h.add k.neg

lemma inv (h : v.Reg f x) (hx : f (v.atPt x) ≠ 0) : v.Reg f⁻¹ x := by
  cases v with
  | alg => exact Sch.AlgAt.inv h hx
  | hol _ => exact QP.FiberReg.inv h hx

lemma div (h : v.Reg f x) (k : v.Reg g x) (kx : g (v.atPt x) ≠ 0) : v.Reg (f/g) x := by
  rw [div_eq_mul_inv]; exact h.mul (k.inv kx)

lemma comp (u : X ⟶ Y) {g : Y.space.All → ℂ}
    (h : v.Reg g (v.map u x)) : v.Reg (g ∘ u.hom.allApp) x := by
  cases v with
  | alg => exact Sch.AlgAt.comp _ h
  | hol _ => exact QP.FiberReg.comp u h

end Reg
end View
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
