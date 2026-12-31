module

public import OAI.NumberTheory.Langlands.ED.BoxAssoc
import OAI.NumberTheory.Langlands.ED.Width.WidthBasic

/-! # Product API, change of target, spectators -/

public section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory.Langlands

variable [Division] {C C' : Ac} [SemTensor C] [SemTensor C']
variable {T : Target C} {T' : Target C'}
variable {d e : Type} [Fintype d] [Fintype e]
variable {D : Set (Width d)} {E : Set (Width e)} {A : Diagram d C} {B : Diagram e C}
variable {X : Diagram (d ⊕ e) C}

theorem IsBox.post_tensor
    (h : IsBox T (tensorBi C) D E A B X)
    (ht : T'.Effective) (F : STFun C C') (hf : T.Preserves T' F) :
    IsBox T' (tensorBi C') D E (A.post F) (B.post F) (X.post F) := by
  apply isBox_pre.mp
  apply (h.post ht hf).change
  refine ⟨fun x y => (F.mul x y).symm, fun f g => ?_⟩
  exact Fits.symm (i := F.mul _ _) (j := F.mul _ _) (F.mul_nat f g)

/-- Commutation with a tensor spectator in second position. -/
theorem IsBox.tRight
    (h : IsBox T (tensorBi C) D E A B X)
    (ht : T.Effective) (hp : T.PreservesTensor) (Z : C) :
    IsBox T (tensorBi C) D E A (B.post (tRight Z)) (X.post (tRight Z)) := by
  apply (isBox_pre (G := AF.id C) (A := A)).mp
  apply (h.post ht (hp.right Z)).change
  exact ⟨fun _ _ => tAssoc _ _ Z, fun _ _ => tAssoc_nat _ _ _⟩

theorem Diagram.iso_braid (A : Diagram d C) (D : Set (Width d)) (Z : C) :
    (A.post (tLeft Z)).IsoOn (A.post (tRight Z)) D :=
  .mk (fun _ _ => tBraid Z _) (fun _ _ _ _ _ => tBraid_nat _ _)

open Division.Laws

/-- Restrict to first-factor marks. -/
theorem IsBox.left [Division.Laws]
    (h : IsBox T (tensorBi C) D E A B X) (hb : IsPencil T E B) (hv : 0 ∈ E) :
    Compares D (A.post (Langlands.tRight (B 0))) (joint D E) X (markMatrix Sum.inl) := by
  classical
  have e (W : Width d) : W.pull (markMatrix Sum.inl) = W.sum (0 : Width e) := by
    rw [markMatrix_inl, Width.pull_fst]
  refine ⟨fun W hw => by rw [e]; exact sum_mem_joint hw hv, ?_⟩
  apply Diagram.IsoOn.symm
  apply Diagram.IsoOn.mk (fun W hw => h.splitting.isoAt hw hv (e W))
  intro W W' hw hw' f
  have k := h.splitting.fitsAt hw hw' hv hv (e W) (e W') f (Division.id 0)
    (x := Division.pull (markMatrix Sum.inl) f)
    (by rw [symbol_pull, Division.box_symbol, symbol_id, changeVars_one, mul_one])
  rw [hb.id _ hv] at k
  exact k

/-- Restrict to second-factor marks. -/
theorem IsBox.right [Division.Laws]
    (h : IsBox T (tensorBi C) D E A B X) (ha : IsPencil T D A) (hw : 0 ∈ D) :
    Compares E (B.post (tLeft (A 0))) (joint D E) X (markMatrix Sum.inr) := by
  classical
  have e (V : Width e) : V.pull (markMatrix Sum.inr) = (0 : Width d).sum V := by
    rw [markMatrix_inr, Width.pull_snd]
  refine ⟨fun V hv => by rw [e]; exact sum_mem_joint hw hv, ?_⟩
  apply Diagram.IsoOn.symm
  apply Diagram.IsoOn.mk (fun V hv => h.splitting.isoAt hw hv (e V))
  intro V V' hv hv' g
  have k := h.splitting.fitsAt hw hw hv hv' (e V) (e V') (Division.id 0) g
    (x := Division.pull (markMatrix Sum.inr) g)
    (by rw [symbol_pull, Division.box_symbol, symbol_id, changeVars_one, one_mul])
  rw [ha.id _ hw] at k
  exact k

end OAI.NumberTheory.Langlands.ED
