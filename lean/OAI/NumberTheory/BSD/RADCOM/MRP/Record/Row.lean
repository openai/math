module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Price
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Defs
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Short
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.ArrSub

/-!
# Row-supported fee estimate
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}


namespace Sheet.Weave.Good

open MRP Arr Ob
variable [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
variable [Fintype J] {Λ : Type} [Fintype Λ]

variable {V : C.Weave (J × Bool)} (hv : V.Good)
variable {x : J → J → C.Arr} (hx : V.pack.Auto x) (i : J)
variable (he : ∀ k, k ≠ i → ∀ j, x k j = (V.pack.obj k j).id)
include hv hx he

private theorem row_rank {δ : ℝ}
    (h : ∀ j, len (x i j - (V.pack.obj i j).id) ≤ δ * (V.pack.obj i j).rk)
    (σ : Equiv.Perm J) :
    len (V.pairZip V σ x - (V.obj univ).id) ≤ δ * (V.obj univ).rk := by
  have := hx.typed i (σ i)
  have hc := hv.pairCone_iso i (σ i)
  have hr := hc.rk_eq
  rw [hv.src_pairCone, hv.tgt_pairCone, rk_mul] at hr
  have sq : (V.pairZip V σ x - (V.obj univ).id) ⊚ V.pairCone i (σ i) =
      V.pairCone i (σ i) ⊚ (x i (σ i) - (V.pack.obj i (σ i)).id) * (V.pairBack i (σ i)).id := by
    rwₒ [sub_comp, hv.pairZip_single hx.typed i (fun k hk => he k hk _), sub_mul_arr,
      comp_sub, id_comp, ← id_mul, comp_id]
  rwₒ [← hc.epi.len_comp, sq, hc.mono.len_comp, len_mul, len_id, ← hr, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _) (rk_nonneg _)

omit [C.Rectangle] [C.Length] [C.ProductLength] in
private theorem row_swap (σ : Equiv.Perm J) :
    V.pairZip V σ x = V.pairZip V (Equiv.swap i (σ i)) x := by
  have h (τ : Equiv.Perm J) := hv.pairZip_single (π := τ) hx.typed i (fun k hk => he k hk _)
  apply (hv.pairCone_iso i (σ i)).epi.cancel (by wt) (by wt)
  have k := h (Equiv.swap i (σ i))
  rw [Equiv.swap_apply_left] at k
  rw [h σ, k]

variable [C.Complete] {X : C.Stack Λ} {π : Λ → Equiv.Perm J}
  {F : X.total.Flag} {L δ : ℝ}

theorem toll_row (hL : 0 ≤ L) (hs : (PermObj.mk X π F).Shift L)
    (h : ∀ j, len (x i j - (V.pack.obj i j).id) ≤ δ * (V.pack.obj i j).rk) :
    V.toll X π F x ^ 2 ≤ 2 * L^2 * (δ * ((V.obj univ).rk * X.total.rk)) := by
  let f j := V.pairZip V (Equiv.swap i j) x
  rw [toll, action, show (fun s => V.pairZip V (π s) x) = fun s => f (π s i)
    from funext fun s => hv.row_swap hx i he _]
  exact X.ride_short (f := f) (l := fun s => π s i) (fun _ => hv.pairZip_on hv ..)
    hL (hs i) (fun _ => hv.pairZip_iso hv hx.typed hx.iso _) (fun _ => hv.row_rank hx i he h _)

theorem price_row {D : ℝ}
    (hX : 0 < X.total.rk) (hL : 0 ≤ L) (hs : (PermObj.mk X π F).Shift L)
    (hl : V.pack.Live) (hD : 0 < D) (hn : 2 * L^2 * Fintype.card J ≤ D^2)
    (hδ : 0 ≤ δ)
    (h : ∀ j, len (x i j - (V.pack.obj i j).id) ≤ δ * (V.pack.obj i j).rk) :
    V.price X π F D x ^ 2 ≤ δ / Fintype.card J := by
  have : Nonempty J := ⟨i⟩
  have hp := mul_pos (hv.rk_total_pos hl) hX
  rw [price_sq, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hD) hp) (show (0:ℝ) < Fintype.card J from Nat.cast_pos.mpr Fintype.card_pos)]
  calc
    _ ≤ (2 * L^2 * (δ * ((V.obj univ).rk * X.total.rk))) * Fintype.card J :=
      mul_le_mul_of_nonneg_right (hv.toll_row hx i he hL hs h) (by positivity)
    _ = δ * (2 * L^2 * Fintype.card J * ((V.obj univ).rk * X.total.rk)) := by ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hp.le) hδ

end Sheet.Weave.Good
end OAI.NumberTheory.BSD.RADCOM
