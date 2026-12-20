module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Price
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackFlag
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Charge
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Basis
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Spectral
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-!
# Controlled phases

At each site pick a projector. On each pair use the sign of the product
projector. Total action is by bilinear parity on each assignment of
projector bits. Thus the price is controlled by worst sign displacement.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}


namespace Sheet.Weave.Good
open Arr Ob PermCharge

private def block (p : C.Arr) : Bool → C.Cut
| false => p.ker
| true => p.im

private def bit : Bool → ZMod 2
| false => 0
| true => 1

section
variable {A B : C.Ob} {p q : C.Arr}

private theorem span (hp : p.Proj A) : univ.sup (block p) = A.full := by
  rw [show (@univ Bool _) = {true, false} by decide, sup_insert, sup_singleton]
  exact hp.sup

private theorem block_le (hp : p.Proj A) (b) : block p b ≤ A.full :=
  (le_sup (f := block p) (mem_univ b)).trans (span hp).le

private theorem mass [C.Length] (hp : p.Proj A) :
    ∑ b, len (block p b) = A.rk := by
  rw [show (@univ Bool _) = {true, false} by decide, Finset.sum_insert (by simp),
    Finset.sum_singleton, ← hp.src]
  exact len_add_ker _

private theorem phase [C.Tensor] [C.Rectangle] (hp : p.Proj A) (hq : q.Proj B) (b c) :
    (p * q).sign.EigenSign (block p b * block q c) (bit b * bit c) := by
  have h : (p*q).Proj (A*B) :=
    ⟨hp.toOn.mul hq.toOn, by rwₒ [← comp_mul_comp, hp.idem, hq.idem]⟩
  cases b
  · intro x hx
    rw [bit, zero_mul, ite_eq_left rfl]
    have hc := block_le hq c
    rw [← hq.src] at hc
    exact h.sign_apply_ker (ker_mul_le p q ((mul_le_mul' le_rfl hc) hx))
  cases c
  · intro x hx
    rw [bit, bit, mul_zero, ite_eq_left rfl]
    have hc := block_le hp true
    rw [← hp.src] at hc
    exact h.sign_apply_ker (mul_ker_le p q ((mul_le_mul' hc le_rfl) hx))
  rw [block, block, bit, mul_one, ← im_mul]
  intro x hx
  rw [ite_eq_right one_ne_zero]
  exact h.sign_apply_im hx

end

variable [C.Tensor] [C.Rectangle] [C.Reg]
variable [C.Length] [C.Complete] [C.ProductLength]
variable [Fintype J] {Λ : Type} [Finite Λ] {V : C.Weave (J × Bool)}
variable (hv : V.Good) {X : C.Stack Λ} {π : Λ → Equiv.Perm J} {F : X.total.Flag}
include hv

theorem toll_control {p : J × Bool → C.Arr} (hp : ∀ s, (p s).Proj (V.obj {s}))
    {M : ℝ} (hd : ∀ z, X.dispSign F (fun s => parity (π s) z) ^ 2 ≤ M) :
    V.toll X π F (fun i j => (p (i,false) * p (j,true)).sign) ^ 2 ≤
      (V.obj univ).rk * M := by
  obtain ⟨S,ht,him⟩ := hv.rect_basis (fun i => span (hp i)) (fun i => mass (hp i))
  let z (b : J × Bool → Bool) : Signs J :=
    (fun i => bit (b (i,false)), fun j => bit (b (j,true)))
  let y i j := (p (i,false) * p (j,true)).sign
  have hy : V.PairOn V y := fun _ _ => ((hp _).toOn.mul (hp _).toOn).sign
  have he (b s) :
      (V.pairZip V (π s) y).EigenSign (S.inc b).im (parity (π s) (z b)) := by
    rw [him, ← hv.pairRect_local (π s) (fun i => block_le (hp i) (b i))]
    exact hv.pairZip_eigenSign hy (fun _ => phase (hp _) (hp _) _ _)
  refine (X.motion_ride_eigen S ht (fun _ => hv.pairZip_on hv ..) he F).le.trans ?_
  rw [← ht, Stack.rk_total, Finset.sum_mul]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hd (z b)) (rk_nonneg _)

theorem price_control {p : J × Bool → C.Arr} (hp : ∀ s, (p s).Proj (V.obj {s}))
    {D b : ℝ} (hD : 0 < D) (hb : 0 ≤ b)
    (hl : V.pack.Live) (hX : 0 < X.total.rk)
    (hd : ∀ z, X.dispSign F (fun s => parity (π s) z) ^ 2 ≤ (b*D)^2 * X.total.rk) :
    V.price X π F D (fun i j => (p (i,false) * p (j,true)).sign) ≤ b := by
  apply le_of_sq_le_sq _ hb
  rw [price_sq, div_le_iff₀ (mul_pos (sq_pos_of_pos hD) (mul_pos (hv.rk_total_pos hl) hX))]
  exact (hv.toll_control hp hd).trans (by rw [mul_pow]; exact le_of_eq (by ac_rfl))

end Sheet.Weave.Good
end OAI.NumberTheory.BSD.RADCOM
