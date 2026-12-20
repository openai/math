module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Toll
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Middle
public import OAI.NumberTheory.BSD.RADCOM.MRP.Fee
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Motion
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Of
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Tensor

/-!
# Price: normalized displacement

At scale D the price is the toll divided by D √M, M the total host rank.
It also makes sense on packs, as it does not depend on the Weave used
to present them.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}


theorem MRP.Pack.exists_weave [C.Tensor] (P : MRP.Pack C J) :
    ∃ V : C.Weave (J × Bool), V.Good ∧ V.pack = P := by
  let x (s : J × Bool) := if s.2 then P.r s.1 else P.l s.1
  refine ⟨Weave.of x, Weave.of_good _, ?_⟩
  ext <;> simp [Weave.pack, x]

open MRP Arr Ob
variable [C.Tensor] [C.Rectangle] [C.Length] [C.Complete]
variable [Fintype J] {Λ : Type} [Finite Λ]

namespace Sheet.Weave
section
variable (V : C.Weave (J × Bool)) (X : C.Stack Λ) (π : Λ → Equiv.Perm J)
  (F : X.total.Flag)

def price (D : ℝ) (x : J → J → C.Arr) : ℝ :=
  V.toll X π F x / (D * Real.sqrt ((V.obj univ).rk * X.total.rk))

theorem toll_nonneg (x) : 0 ≤ V.toll X π F x := dist_nonneg

theorem price_nonneg {D : ℝ} (hD : 0 < D) (x) :
    0 ≤ V.price X π F D x :=
  div_nonneg (V.toll_nonneg ..) (mul_nonneg hD.le (Real.sqrt_nonneg _))

theorem price_sq (D : ℝ) (x) :
    V.price X π F D x ^ 2 =
      V.toll X π F x ^ 2 / (D ^ 2 * ((V.obj univ).rk * X.total.rk)) := by
  rw [price, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg (rk_nonneg _) (rk_nonneg _))]

end
namespace Good
variable {V : C.Weave (J × Bool)} {W : C.Weave (J × Bool)} {x y z : J → J → C.Arr}

variable (hv : V.Good) (hw : W.Good) (X : C.Stack Λ) (π : Λ → Equiv.Perm J)
  (F : X.total.Flag)
include hv

theorem price_triangle {D : ℝ} (hD : 0 < D) (hx : V.pack.Auto x) (hy : V.pack.Auto y) :
    V.price X π F D (fun i j => x i j ⊚ y i j) ≤ V.price X π F D x + V.price X π F D y := by
  rw [price, price, price, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg hD.le (Real.sqrt_nonneg _))
  rw [toll, hv.action_comp hv hv X π hy.typed hx.typed]
  exact motion_triangle (action_on ..) (action_on ..)
    (hv.action_iso hv X π hx.typed hx.iso) (hv.action_iso hv X π hy.typed hy.iso) _

theorem price_quadr (D : ℝ) (hx : V.pack.Auto x) (hy : V.pack.Auto y) (hz : V.pack.Auto z)
    (e : ∀ i j, y i j ⊚ x i j = x i j ⊚ y i j)
    (h : ∀ i j, z i j ⊚ y i j = (V.pack.obj i j).id) :
    V.price X π F D (fun i j => x i j ⊚ y i j) ^ 2 +
      V.price X π F D (fun i j => x i j ⊚ z i j) ^ 2 ≤
      2 * (V.price X π F D x ^ 2 + V.price X π F D y ^ 2) := by
  simp_rw [price, div_pow, ← add_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold toll
  rw [hv.action_comp hv hv X π hy.typed hx.typed, hv.action_comp hv hv X π hz.typed hx.typed]
  refine motion_quadr (action_on ..) (action_on ..) (action_on ..)
    (hv.action_iso hv X π hx.typed hx.iso) (hv.action_iso hv X π hy.typed hy.iso)
    (hv.action_iso hv X π hz.typed hz.iso) ?_ ?_ _
  · simp_rw [← hv.action_comp hv hv X π hx.typed hy.typed,
      ← hv.action_comp hv hv X π hy.typed hx.typed, e]
  · simp_rw [← hv.action_comp hv hv X π hy.typed hz.typed, h, hv.action_id]

variable [C.ProductLength] (D : ℝ)

theorem price_local {f : J × Bool → C.Arr}
    (hf : ∀ s, f s :ₒ V.obj {s} ⟶ V.obj {s}) (hi : ∀ s, (f s).Iso) :
    V.price X π F D (fun i j => f (i,false) * f (j,true)) = 0 := by
  rw [price, toll, hv.action_local hv X π hf, push_left_rFlag _ (hv.zip_on hv ..)
    (hv.zip_iso hv (fun s _ => hf s) (fun s _ => hi s)), dist_self, zero_div]

include hw

theorem price_transport (hx : V.pack.Auto x) (hy : W.pack.Auto y)
    {f : J × Bool → C.Arr}
    (hf : ∀ s, f s :ₒ V.obj {s} ⟶ W.obj {s}) (hi : ∀ s, (f s).Iso)
    (he : ∀ i j, y i j ⊚ f (i,false) * f (j,true) = f (i,false) * f (j,true) ⊚ x i j) :
    W.price X π F D y = V.price X π F D x := by
  have ht := hv.zip_on hw f univ
  have iz := hv.zip_iso hw (s := univ) (fun s _ => hf s) (fun s _ => hi s)
  have hr := iz.rk_eq
  rw [ht.src, ht.tgt] at hr
  rw [price, price, hr]
  suffices W.toll X π F y = V.toll X π F x by rw [this]
  refine motion_transport (y := W.action W X π y) (action_on ..)
    (hv.action_iso hv X π hx.typed hx.iso) (ht.mul (by wt)) (by wt) ?_ (push_left_rFlag _ ht iz F)
  have hf' : V.PairOn W (fun i j => f (i,false) * f (j,true)) := fun _ _ => (hf _).mul (hf _)
  simp_rw [← hv.action_local hw X π hf, ← hv.action_comp hw hw X π hf' hy.typed,
    ← hv.action_comp hv hw X π hx.typed hf', he]

theorem price_same (es : W.pack = V.pack) (hx : V.pack.Auto x) :
    W.price X π F D x = V.price X π F D x := by
  apply hv.price_transport hw X π F D hx (by rwa [es])
    (f := fun s => (V.obj {s}).id) _ (by intro; wt)
  · intro i j
    change x i j ⊚ (V.pack.l i).id * (V.pack.r j).id = (V.pack.l i).id * (V.pack.r j).id ⊚ _
    rw [← id_mul]
    exact (comp_id (hx.typed i j).src).trans (id_comp (hx.typed i j).tgt).symm
  · rintro ⟨i,b⟩
    refine ⟨rfl, ?_⟩
    cases b
    · exact congrArg (fun P => P.l i) es.symm
    · exact congrArg (fun P => P.r i) es.symm

theorem toll_amp_sq (hx : V.pack.Auto x) (hy : (V*W).pack.Auto y)
    (he : ∀ i j, y i j ⊚ V.pack.link W.pack i j =
      V.pack.link W.pack i j ⊚ x i j * (W.pack.obj i j).id) :
    (V*W).toll X π F y ^ 2 = (W.obj univ).rk * V.toll X π F x ^ 2 := by
  have := hv.action_iso hv X π hx.typed hx.iso
  refine Eq.trans (congrArg (· ^ 2) ?_) (motion_rFlag _ (action_on ..) this _)
  refine motion_transport (by wt) (by wt) (by wt) (iso_middle ..)
    (hv.action_amp hw X π hx.typed hy.typed he) ?_
  refine ofCuts_eq fun a => ?_
  rw [atCut_rFlag, atCut_rFlag, map_middle_full _ _ (F.atCut_le _), atCut_rFlag]
  rfl

theorem price_amp {D : ℝ} (hD : 0 < D) (hl : W.pack.Live)
    (hx : V.pack.Auto x) (hy : (V*W).pack.Auto y)
    (he : ∀ i j, y i j ⊚ V.pack.link W.pack i j =
      V.pack.link W.pack i j ⊚ x i j * (W.pack.obj i j).id) :
    (V*W).price X π F D y = V.price X π F D x := by
  rw [← Real.sqrt_sq ((V*W).price_nonneg X π F hD y),
    ← Real.sqrt_sq (V.price_nonneg X π F hD x), price_sq, price_sq,
    hv.toll_amp_sq hw X π F hx hy he, mul_obj, rk_mul, mul_comm (V.obj univ).rk,
    mul_assoc, mul_left_comm (D ^ 2), mul_div_mul_left _ _ (hw.rk_total_pos hl).ne']

end Good
end Sheet.Weave

namespace MRP
variable (X : C.Stack Λ) (π : Λ → Equiv.Perm J) (F : X.total.Flag) (D : ℝ)

def cost (P : Pack C J) : (J → J → C.Arr) → ℝ :=
  P.exists_weave.choose.price X π F D

theorem cost_given (P : Pack C J) :
    ∃ V : C.Weave (J × Bool), V.Good ∧ V.pack = P ∧ cost X π F D P = V.price X π F D :=
  ⟨_, P.exists_weave.choose_spec.1, P.exists_weave.choose_spec.2, rfl⟩

theorem cost_eq [C.ProductLength] {V : C.Weave (J × Bool)}
    (hv : V.Good) {x} (hx : V.pack.Auto x) :
    cost X π F D V.pack x = V.price X π F D x := by
  obtain ⟨W,hw,e,k⟩ := cost_given X π F D V.pack
  rw [k, hv.price_same hw X π F D e hx]

end MRP
end OAI.NumberTheory.BSD.RADCOM
