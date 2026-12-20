module
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.SecService
public import OAI.NumberTheory.BSD.RADCOM.Selector.StackDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Linear
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsLength

/-!
# Commutation and length of section cuts
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.GaugeOp

open Sheet OAI.NumberTheory.HeckeWeil.AR C11EC AG

variable {C : Sheet} [C.Linear KB] {W : C.Ob} {I : Type} [Fintype I]

private theorem card_degree {q : ℤ} (h : 0 ≤ q) :
    (Nat.card (Fin q.toNat) : ℝ) = q := by
  exact_mod_cast (show (Nat.card (Fin q.toNat) : ℤ) = q by simp [Int.toNat_of_nonneg h])

section Comm
variable {P : GaugeOp W I} {p : W.End}

theorem Comm.gaugedMat_comm (h : P.Comm p) {J : Type} [Fintype J]
    {S : Type*} (t) (e : Matrix J J P.aff.Fn) (row) (x : S) (j) :
    Commute p (P.gaugedMat t e row x j) :=
  (h.gauge _).mul_right (h.act _)

theorem Comm.gaugedArr_comm (h : P.Comm p) {J : Type} [Fintype J]
    {S : Type*} [Finite S] (t : S → I → Γ) (e : Matrix J J P.aff.Fn) (row) :
    (p.cols S).arr ⊚ P.gaugedArr t e row =
      P.gaugedArr t e row ⊚ (p.cols J).arr :=
  W.commute_opMat _ _ (h.gaugedMat_comm _ _ _)

theorem Comm.secMat_comm (h : P.Comm p) (a w L q x j) :
    Commute p (P.secMat a w L q x j) :=
  h.gaugedMat_comm ..

theorem Comm.secArr_comm (h : P.Comm p) (a w L q) (S : Finset Γ) :
    (p.cols S).arr ⊚ P.secArr a w L q S =
      P.secArr a w L q S ⊚ (p.cols (Fin q.toNat)).arr :=
  h.gaugedArr_comm ..

theorem Comm.map_sec (h : P.Comm p) (a w L q) (S : Finset Γ) :
    (p.cols S).arr.map (P.sec a w L q S) ≤ P.sec a w L q S := by
  rw [sec, ← Arr.im_comp, h.secArr_comm]
  exact Arr.im_comp_le_im ..

theorem stable_sec {Λ : Type*} {sel : Selector W.End Λ}
    (h : ∀ s, P.Comm (sel s)) (a w L q) (S : Finset Γ) :
    (sel.cols S).Stable (P.sec a w L q S) :=
  ⟨P.sec_le_full .., fun s => (h s).map_sec ..⟩

variable [C.Length] [SecService]

theorem Comm.len_map_sec (h : P.Comm p) {L q} (hL : IsTwist L q) (hq : 0 < q)
    (a w) {S : Finset Γ} (hS : q < S.card) :
    len ((p.cols S).arr.map (P.sec a w L q S)) = q * len p.arr := by
  rw [sec, ← Arr.im_comp, h.secArr_comm, Arr.im_comp]
  have m := (SecService.sec P).mono_secArr hL hq a w hS
  rw [m.len_map ((p.cols (Fin q.toNat)).arr.im_le_full),
    Ob.Hom.arr_cols, Ob.colsMap_eq _ p.on]
  change len (p.arr.cols _) = _
  rw [Arr.len_cols, card_degree hq.le]

theorem len_sec (P : GaugeOp W I) {L q} (hL : IsTwist L q) (hq : 0 < q)
    (a w) {S : Finset Γ} (hS : q < S.card) :
    len (P.sec a w L q S) = q * W.rk := by
  change len (P.secArr a w L q S) = _
  rw [((SecService.sec P).mono_secArr hL hq a w hS).len_eq, src_secArr, Ob.rk_cols]
  rw [card_degree hq.le]

end Comm

theorem res_secArr (P : GaugeOp W I) (a w L q)
    {S T : Finset Γ} (h : T ⊆ S) :
    W.colsRes h ⊚ P.secArr a w L q S = P.secArr a w L q T :=
  W.sel_opMat _ _

theorem res_sec (P : GaugeOp W I) (a w L q)
    {S T : Finset Γ} (h : T ⊆ S) :
    (W.colsRes h).map (P.sec a w L q S) = P.sec a w L q T := by
  rw [sec, ← Arr.im_comp, res_secArr, sec]

variable (P : GaugeOp W (Fin 2))

theorem res_surfSecArr (L B) {S T : Finset Tor2} (h : T ⊆ S) :
    W.colsRes h ⊚ P.surfSecArr L B S = P.surfSecArr L B T :=
  W.sel_opMat _ _

theorem res_surfSec (L B) {S T : Finset Tor2} (h : T ⊆ S) :
    (W.colsRes h).map (P.surfSec L B S) = P.surfSec L B T := by
  rw [surfSec, ← Arr.im_comp, res_surfSecArr, surfSec]

theorem len_surfSec [C.Length] [SecService] {L B} (h : IsMat L B) (hp : BinPos B)
    {S : Finset Tor2} {S₁ S₂ : Finset Γ}
    (h₁ : B 0 0 < S₁.card) (h₂ : B 1 1 < S₂.card)
    (hS : ∀ x ∈ S₁, ∀ y ∈ S₂, ![x,y] ∈ S) :
    len (P.surfSec L B S) = B.det * W.rk := by
  change len (P.surfSecArr L B S) = _
  rw [((SecService.surf P).mono_surfSecArr h hp h₁ h₂ hS).len_eq,
    (P.surfSecArr_on ..).src, Ob.rk_cols, card_degree hp.det_pos.le]

end OAI.NumberTheory.BSD.RADCOM.C11.GaugeOp
