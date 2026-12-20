module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.EnoughFlat
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Saturation under tensor products

Includes purity results used in local degree calculations. The product
charge formula holds for arbitrary cuts on bundles. Also if the first
cut is saturated, the second can be any cut even on a torsion object.
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

/-! ## Exchange and saturation of products -/

namespace Saturated
variable {W}

theorem shortExact_mul (h : W.Saturated A U) (B : W.C.Ob) :
    ShortExact (A.incl U * B.id) (A.proj U * B.id) :=
  (A.shortExact U).mul_id_of_flat_tgt (by rw [Ob.tgt_proj]; exact h.bundle.flat) B

theorem shortExact_mul' (h : W.Saturated B V) (A : W.C.Ob) :
    ShortExact (A.id * B.incl V) (A.id * B.proj V) :=
  (B.shortExact V).id_mul_of_flat_tgt (by rw [Ob.tgt_proj]; exact h.bundle.flat) A

theorem exchange (h : W.Saturated A U) (v : V ≤ B.full) :
    U * B.full ⊓ A.full * V = U * V := by
  have e := (A.epi_proj U).exchange_ker (by rw [Ob.tgt_proj]; exact h.bundle.flat) v
  rwa [Ob.ker_proj h.le, Ob.src_proj] at e

theorem exchange' (h : W.Saturated B V) (u : U ≤ A.full) :
    U * B.full ⊓ A.full * V = U * V := by
  have v := h.le
  have eq := congrArg (B.swap A).map (h.exchange u)
  rwₒ [(B.mono_swap A).map_inf, Ob.map_swap_mul, Ob.map_swap_mul, Ob.map_swap_mul] at eq
  rwa [inf_comm]

theorem mul_full (h : W.Saturated A U) (b : W.Bundle B) :
    W.Saturated (A * B) (U * B.full) := by
  have k := (h.bundle.mul b).saturated_ker
    (show A.proj U * B.id :ₒ A * B ⟶ A.quot U * B by wt)
  rwa [(A.epi_proj U).ker_mul_id, Ob.ker_proj h.le] at k

theorem full_mul (h : W.Saturated B V) (a : W.Bundle A) :
    W.Saturated (A * B) (A.full * V) := by
  have k := (a.mul h.bundle).saturated_ker
    (show A.id * B.proj V :ₒ A * B ⟶ A * B.quot V by wt)
  rwa [(B.epi_proj V).ker_id_mul, Ob.ker_proj h.le] at k

theorem mul (h : W.Saturated A U) (k : W.Saturated B V)
    (a : W.Bundle A) (b : W.Bundle B) :
    W.Saturated (A * B) (U * V) := by
  rw [← h.exchange k.le]
  exact (h.mul_full b).inf (k.full_mul a)

end Saturated

/-! ## Charge and meets -/

private theorem charge_mul_aux (u : U ≤ A.full) (v : V ≤ B.full)
    (a : W.Bundle (A.sub U)) (m : (A.incl U * B.id).Mono) :
    W.charge (U * V) = len (W.η.cut U) * W.charge V + W.charge U * len (W.η.cut V) := by
  have eq := W.charge.map_mono_arr m
    (show (A.sub U).full * V ≤ _ by wt)
  rwₒ [Arr.map_mul_id, Arr.map_full, Ob.im_incl] at eq
  rw [eq, W.charge_full_mul a v, W.r_sub u, W.d_sub u]

theorem charge_mul (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ A.full) (v : V ≤ B.full) :
    W.charge (U * V) = len (W.η.cut U) * W.charge V + W.charge U * len (W.η.cut V) :=
  W.charge_mul_aux u v (a.sub _) (b.flat.mono_mul_id (A.mono_incl _))

theorem charge_mul_comm (u : U ≤ A.full) (v : V ≤ B.full) :
    W.charge (U * V) = W.charge (V * U) := by
  rwₒ [← Ob.map_swap_mul u v, W.charge.map_mono_arr]

namespace Saturated
variable {W}

theorem charge_mul (h : W.Saturated A U) (a : W.Bundle A) (v : V ≤ B.full) :
    W.charge (U * V) = len (W.η.cut U) * W.charge V + W.charge U * len (W.η.cut V) :=
  W.charge_mul_aux h.le v (a.sub _) (h.shortExact_mul B).mono

theorem charge_mul' (h : W.Saturated B V) (b : W.Bundle B) (u : U ≤ A.full) :
    W.charge (U * V) = len (W.η.cut U) * W.charge V + W.charge U * len (W.η.cut V) := by
  rw [W.charge_mul_comm u h.le, h.charge_mul b u, add_comm]
  exact congrArg₂ _ (mul_comm ..) (mul_comm ..)

end Saturated

private theorem inf_mul_aux {U' : W.C.Cut}
    (u : U ≤ A.full) (u' : U' ≤ A.full) (v : V ≤ B.full)
    (b : W.Bundle B) (m : (A.id * B.incl V).Mono) :
    (U ⊓ U') * V = U * V ⊓ U' * V := by
  have h := Arr.inf_mul_im (by rw [Ob.src_incl]; exact (b.sub _).flat) m u u'
  rwa [Ob.im_incl v] at h

private theorem mul_inf_aux {V' : W.C.Cut}
    (u : U ≤ A.full) (v : V ≤ B.full) (v' : V' ≤ B.full)
    (a : W.Bundle A) (m : (B.id * A.incl U).Mono) :
    U * (V ⊓ V') = U * V ⊓ U * V' := by
  have h := congrArg (B.swap A).map (W.inf_mul_aux v v' u a m)
  rwₒ [Ob.map_swap_mul, (B.mono_swap A).map_inf, Ob.map_swap_mul, Ob.map_swap_mul] at h
  exact h

variable {U' V' : W.C.Cut}

theorem inf_mul (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ A.full) (u' : U' ≤ A.full) (v : V ≤ B.full) :
    (U ⊓ U') * V = U * V ⊓ U' * V :=
  W.inf_mul_aux u u' v b (a.flat.mono_id_mul (B.mono_incl _))

theorem mul_inf (a : W.Bundle A) (b : W.Bundle B)
    (u : U ≤ A.full) (v : V ≤ B.full) (v' : V' ≤ B.full) :
    U * (V ⊓ V') = U * V ⊓ U * V' :=
  W.mul_inf_aux u v v' a (b.flat.mono_id_mul (A.mono_incl _))

namespace Saturated
variable {W}

theorem inf_mul (h : W.Saturated B V) (b : W.Bundle B)
    (u : U ≤ A.full) (u' : U' ≤ A.full) :
    (U ⊓ U') * V = U * V ⊓ U' * V :=
  W.inf_mul_aux u u' h.le b (h.shortExact_mul' A).mono

theorem mul_inf (h : W.Saturated A U) (a : W.Bundle A)
    (v : V ≤ B.full) (v' : V' ≤ B.full) :
    U * (V ⊓ V') = U * V ⊓ U * V' :=
  W.mul_inf_aux h.le v v' a (h.shortExact_mul' B).mono

end Saturated

/-! ## Rational cuts -/

variable [W.Strict]

namespace Host
variable {W}

@[wt] theorem mul (h : W.Host A X) (k : W.Host B Y) : W.Host (A * B) (X * Y) := by
  refine ⟨h.bundle.mul k.bundle, ?_⟩
  rw [W.η.ob_mulT]
  exact Cut.mul_le_full h.le k.le

end Host

namespace Reg
variable {W}

theorem eta_mul_sat (h : W.Reg A X) (k : W.Reg B Y) :
    W.η.cut (W.sat A X * W.sat B Y) = X * Y := by
  rw [W.η.cut_mul, h.eta_sat, k.eta_sat]

@[wt] theorem mul (h : W.Reg A X) (k : W.Reg B Y) :
    W.Reg (A * B) (X * Y) :=
  (h.bundle.mul k.bundle).reg_of_eq (by wt) (h.eta_mul_sat k)

theorem sat_mul (h : W.Reg A X) (k : W.Reg B Y) :
    W.sat (A * B) (X * Y) = W.sat A X * W.sat B Y :=
  (h.saturated.mul k.saturated h.bundle k.bundle).sat_eq (h.eta_mul_sat k)

theorem deg_mul (h : W.Reg A X) (k : W.Reg B Y) :
    W.deg (A * B) (X * Y) = len X * W.deg B Y + W.deg A X * len Y := by
  rwₒ [deg, h.sat_mul k, W.charge_mul h.bundle k.bundle, h.eta_sat, k.eta_sat,
    W.charge_sat, W.charge_sat]

theorem sat_mul_full (h : W.Reg A X) (b : W.Bundle B) :
    W.sat (A * B) (X * (W.η.ob B).full) = W.sat A X * B.full := by
  rw [h.sat_mul b.reg_full, W.sat_full]

theorem sat_full_mul (h : W.Reg B Y) (a : W.Bundle A) :
    W.sat (A * B) ((W.η.ob A).full * Y) = A.full * W.sat B Y := by
  rw [a.reg_full.sat_mul h, W.sat_full]

theorem deg_mul_full (h : W.Reg A X) (b : W.Bundle B) :
    W.deg (A * B) (X * (W.η.ob B).full) = len X * W.d B + W.deg A X * W.r B := by
  rw [h.deg_mul b.reg_full, W.deg_full, Ob.len_full, W.rk_eta]

theorem deg_full_mul (h : W.Reg B Y) (a : W.Bundle A) :
    W.deg (A * B) ((W.η.ob A).full * Y) = W.r A * W.deg B Y + W.d A * len Y := by
  rw [a.reg_full.deg_mul h, W.deg_full, Ob.len_full, W.rk_eta]

end Reg

end OAI.NumberTheory.BSD.RADCOM.Coh
