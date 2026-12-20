module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Price
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Upper
import OAI.NumberTheory.BSD.RADCOM.MRP.Bit
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.TensorStack
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length
import Mathlib.Order.Extension.Linear

/-!
# Doubling left sites

Bit strings index copies of the old sites in the new ones. Inclusion
and projection are pair arrows zipped from site-local data (hence
independent of matching). We use their pair descriptions for:

* Kronecker identities, hence (by rank) these copies form a stack;
* upper triangularity of the matching action and identification of
  its diagonal, under the analogous triangularity on pairs.

Combining with the triangular motion bound gives the fee monotonicity.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}


namespace Sheet
open Arr Ob MRP

theorem sum_kronecker [C.Length] [C.Ranked] [Fintype J]
    {A : J → C.Ob} {B : C.Ob} {f g : J → C.Arr}
    (hf : ∀ i, f i :ₒ A i ⟶ B) (hg : ∀ i, g i :ₒ B ⟶ A i)
    (hd : ∀ i, g i ⊚ f i = (A i).id)
    (hz : ∀ i j, i ≠ j → g i ⊚ f j = (A j).zero (A i))
    (hr : B.rk = ∑ i, (A i).rk) :
    B.sumAll B (fun i => f i ⊚ g i) = B.id := by
  let X := stack A
  have h : X.lift B g ⊚ X.desc B f = X.total.id := by
    refine X.block_ext X (by wt) (by wt) (fun i j => ?_)
    rwₒ [comp_assoc, X.desc_inc hf, ← comp_assoc, X.pr_lift hg, id_comp]
    by_cases e : i = j
    · subst j
      exact (hd i).trans (X.pr_inc i).symm
    · exact (hz i j e).trans (X.pr_inc_ne e).symm
  have iso := (mono_of_left_inv h).iso_of_le (by
    rw [Stack.tgt_desc, Stack.src_desc, X.rk_total]
    exact hr.le)
  rw [← X.desc_lift _ _ hg]
  apply iso.epi.cancel (by wt) (by wt)
  rwₒ [comp_assoc, h, comp_id, id_comp]

namespace Weave
variable [C.Tensor]

structure Double (V W : C.Weave (J × Bool)) : Prop where
  left : V.Good
  right : W.Good
  eq : W.pack = V.pack * Pack.bit

namespace Double
variable (V : C.Weave (J × Bool))

/-- Site inclusions and projections. -/
def iSite (b : J → Bool) : J × Bool → C.Arr
| (i,false) => if b i then V.pack.in1 i else V.pack.in0 i
| (j,true) => (V.pack.r j).id

def pSite (b : J → Bool) : J × Bool → C.Arr
| (i,false) => if b i then V.pack.out1 i else V.pack.out0 i
| (j,true) => (V.pack.r j).id

def I (b : J → Bool) (i j : J) := iSite V b (i,false) * iSite V b (j,true)
def P (b : J → Bool) (i j : J) := pSite V b (i,false) * pSite V b (j,true)

theorem I_formula (b i j) :
    I V b i j = if b i then V.pack.i1 i j else V.pack.i0 i j := by
  rw [I, iSite]
  split <;> rfl

theorem P_formula (b i j) :
    P V b i j = if b i then V.pack.p1 i j else V.pack.p0 i j := by
  rw [P, pSite]
  split <;> rfl

theorem PI (b i j) : P V b i j ⊚ I V b i j = (V.pack.obj i j).id := by
  rw [P_formula, I_formula]
  split
  · exact (V.pack.fork i j).p1_i1
  · exact (V.pack.fork i j).p0_i0

theorem PI_zero {b c : J → Bool} {i} (h : c i ≠ b i) (j) :
    P V c i j ⊚ I V b i j = (V.pack.obj i j).zero (V.pack.obj i j) := by
  rw [P_formula, I_formula]
  cases hc : c i <;> cases hb : b i
  · exact (h (hc.trans hb.symm)).elim
  · exact (V.pack.fork i j).p0_i1
  · exact (V.pack.fork i j).p1_i0
  · exact (h (hc.trans hb.symm)).elim

variable {V} {W : C.Weave (J × Bool)} (d : Double V W)
include d

theorem i_on (b s) : iSite V b s :ₒ V.obj {s} ⟶ W.obj {s} := by
  rcases s with ⟨i,_|_⟩
  · change _ :ₒ V.pack.l i ⟶ W.pack.l i
    rw [iSite, d.eq]
    split <;> wt
  · change _ :ₒ V.pack.r i ⟶ W.pack.r i
    rw [iSite, d.eq]; wt

theorem p_on (b s) : pSite V b s :ₒ W.obj {s} ⟶ V.obj {s} := by
  rcases s with ⟨i,_|_⟩
  · change _ :ₒ W.pack.l i ⟶ V.pack.l i
    rw [pSite, d.eq]
    split <;> wt
  · change _ :ₒ W.pack.r i ⟶ V.pack.r i
    rw [pSite, d.eq]; wt

theorem I_on (b) : V.PairOn W (I V b) :=
  fun _ _ => (d.i_on ..).mul (d.i_on ..)

theorem P_on (b) : W.PairOn V (P V b) :=
  fun _ _ => (d.p_on ..).mul (d.p_on ..)

variable [Fintype J]

def inc (_d : Double V W) (b) := V.zip W (iSite V b) univ
def pr (_d : Double V W) (b) := W.zip V (pSite V b) univ

theorem inc_on (b) : d.inc b :ₒ V.obj univ ⟶ W.obj univ :=
  d.left.zip_on d.right ..

theorem pr_on (b) : d.pr b :ₒ W.obj univ ⟶ V.obj univ :=
  d.right.zip_on d.left ..

theorem pr_inc_zip (c b) :
    d.pr c ⊚ d.inc b = V.pairZip V 1 (fun i j => P V c i j ⊚ I V b i j) := by
  rw [d.left.pairZip_comp d.right d.left (d.I_on b) (d.P_on c)]
  exact congrArg₂ (· ⊚ ·)
    (d.right.pairZip_local d.left _ (d.p_on c)).symm
    (d.left.pairZip_local d.right _ (d.i_on b)).symm

theorem pr_inc (b) : d.pr b ⊚ d.inc b = (V.obj univ).id := by
  simp_rw [d.pr_inc_zip, PI, d.left.pairZip_id]

theorem pr_inc_ne (c b) (h : c ≠ b) :
    d.pr c ⊚ d.inc b = (V.obj univ).zero (V.obj univ) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [d.pr_inc_zip]
  exact d.left.pairZip_zero d.left
    (fun i j => (d.P_on c i j).comp (d.I_on b i j)) (PI_zero V hi _)

variable [C.Rectangle] [C.Length] [C.ProductLength]

theorem rank [DecidableEq J] :
    (W.obj univ).rk = Fintype.card (J → Bool) * (V.obj univ).rk := by
  rw [d.right.rk_total 1, d.left.rk_total 1, d.eq]
  simp_rw [Pack.rk_obj_mul, Pack.rk_obj_bit, prod_mul_distrib]
  rw [mul_comm]
  simp

variable [C.Complete]

def side (d : Double V W) : C.Stack (J → Bool) where
  part _ := V.obj univ
  total := W.obj univ
  inc := d.inc
  pr := d.pr
  inc_on := d.inc_on
  pr_on := d.pr_on
  pr_inc := d.pr_inc
  pr_inc_ne := d.pr_inc_ne _ _
  sum_inc_pr := sum_kronecker d.inc_on d.pr_on d.pr_inc d.pr_inc_ne
    (by rw [sum_const, card_univ, nsmul_eq_mul, d.rank])

variable {Λ : Type} [Finite Λ] (X : C.Stack Λ) (π : Λ → Equiv.Perm J)
variable {x y : J → J → C.Arr}

theorem matrix (hy : W.PairOn W y) (c b) :
    (d.side.tensorRight X.total).pr c ⊚ W.action W X π y ⊚ (d.side.tensorRight X.total).inc b =
      V.action V X π (fun i j => P V c i j ⊚ y i j ⊚ I V b i j) := by
  have e : V.PairOn W (fun i j => y i j ⊚ I V b i j) :=
    fun i j => (hy i j).comp (d.I_on b i j)
  rw [d.left.action_comp d.right d.left X π e (d.P_on c),
      d.left.action_comp d.right d.right X π (d.I_on b) hy]
  unfold P I
  rw [d.right.action_local d.left X π (d.p_on c), d.left.action_local d.right X π (d.i_on b)]
  rfl

variable (hx : V.pack.Auto x) (hy : W.pack.Auto y)
  (h₀ : ∀ i j, y i j ⊚ V.pack.i0 i j = V.pack.i0 i j ⊚ x i j)
  (h₁ : ∀ i j, V.pack.p1 i j ⊚ y i j = x i j ⊚ V.pack.p1 i j)
include hx hy h₀

include h₁ in
theorem matrix_diag (b) :
    (d.side.tensorRight X.total).pr b ⊚ W.action W X π y ⊚ (d.side.tensorRight X.total).inc b =
      V.action V X π x := by
  rw [d.matrix X π hy.typed]
  apply congrArg
  funext i j
  have e := PI V b i j
  rw [P_formula, I_formula] at e ⊢
  cases h : b i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at e ⊢
  · rw [h₀, ← comp_assoc, e, id_comp (hx.typed i j).tgt]
  · rw [← comp_assoc, h₁, comp_assoc, e, comp_id (hx.typed i j).src]

theorem matrix_zero {b c : J → Bool} (h : ¬ c ≤ b) :
    (d.side.tensorRight X.total).pr c ⊚ W.action W X π y ⊚ (d.side.tensorRight X.total).inc b =
      (V.obj univ * X.total).zero (V.obj univ * X.total) := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hb : b i = false := by
    cases h : b i
    · rfl
    · exact (hi (by simp [h])).elim
  rw [d.matrix X π hy.typed]
  apply d.left.action_zero d.left X π
    (fun i j => (d.P_on c i j).comp ((hy.typed i j).comp (d.I_on b i j))) (i := i)
  intro j
  have e := PI_zero V (ne_of_not_ge hi).symm j
  rw [I_formula, hb] at e ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at e ⊢
  rw [h₀, ← comp_assoc, e, zero_comp, (hx.typed i j).src]

omit d hx hy h₀ [Fintype J] in
noncomputable def orderChoice (J : Type) :
    {o : LinearOrder (J → Bool) // ∀ {b c}, o.lt b c → ¬ c ≤ b} :=
  ⟨inferInstanceAs (LinearOrder (LinearExtension (J → Bool))),
    fun {_ _} h hle => (toLinearExtension.monotone hle).not_gt h⟩

include h₁ in
theorem toll_sq [DecidableEq J] (F : X.total.Flag) :
    Fintype.card (J → Bool) * V.toll X π F x ^ 2 ≤ W.toll X π F y ^ 2 := by
  let := (orderChoice J).val
  have h := (d.side.tensorRight X.total).upper_motion (action_on ..)
    (d.right.action_iso d.right X π hy.typed hy.iso)
    (g := fun _ => V.action V X π x) (fun _ => action_on ..)
    (fun _ => d.left.action_iso d.left X π hx.typed hx.iso)
    (d.matrix_diag X π hx hy h₀ h₁)
    (fun _ _ h => d.matrix_zero X π hx hy h₀ ((orderChoice J).property h))
    (fun b => (d.side.part b).rFlag X.total F)
  rw [d.side.tensorRight_box_rFlag] at h
  change ∑ _b : J → Bool, V.toll X π F x ^ 2 ≤ W.toll X π F y ^ 2 at h
  rwa [sum_const, card_univ, nsmul_eq_mul] at h

end Double

variable [C.Rectangle] [C.Length] [C.ProductLength] [C.Complete]
variable [Fintype J] {Λ : Type} [Finite Λ]

public theorem Good.price_triangular {V W : C.Weave (J × Bool)}
    (hv : V.Good) (hw : W.Good) (he : W.pack = V.pack * Pack.bit)
    (X : C.Stack Λ) (π : Λ → Equiv.Perm J) (F : X.total.Flag) {D : ℝ} (hD : 0 < D)
    {x y} (hx : V.pack.Auto x) (hy : W.pack.Auto y)
    (h₀ : ∀ i j, y i j ⊚ V.pack.i0 i j = V.pack.i0 i j ⊚ x i j)
    (h₁ : ∀ i j, V.pack.p1 i j ⊚ y i j = x i j ⊚ V.pack.p1 i j) :
    V.price X π F D x ≤ W.price X π F D y := by
  have d : Double V W := ⟨hv,hw,he⟩
  have hp : (0:ℝ) < Fintype.card (J → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_sq_le_sq _ (W.price_nonneg X π F hD _)
  rw [price_sq, price_sq]
  refine le_trans ?_ (div_le_div_of_nonneg_right (d.toll_sq X π hx hy h₀ h₁ F)
    (mul_nonneg (sq_nonneg _) (mul_nonneg (rk_nonneg _) (rk_nonneg _))))
  rw [d.rank, mul_assoc, mul_left_comm (D ^ 2) (Fintype.card (J → Bool) : ℝ),
    mul_div_mul_left _ _ hp.ne']

end Weave
end Sheet
end OAI.NumberTheory.BSD.RADCOM
