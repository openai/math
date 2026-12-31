module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank.WickHeat
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank.Carve

/-!
# Distant pair savings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MPoly ID _root_.NumberField Filter
open scoped Finset

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {a : μ → ℝ}

namespace Plank

variable (P : Plank a) (B : Kiln a L) {N : ℕ}
variable {y : K} {d g : Pin} {j : Fin N}

/-- Guard absorbs thin losses. -/
def Guard (N : ℕ) (g : Pin) :=
  ∀ v : PinPoint, P.η * (2*N+6) * Pin.H v ≤ (1/2)*g v

/-- If y is near root j, cool the flame by earning a pin. -/
def Water (j : Fin N) (y : K) (d : Pin) :=
  ∀ v : PinPoint, 0 < d v → ∃ h : ℝ, 0 ≤ h ∧ v.abv (root j - y) ≤ Real.exp (-h)
    ∧ d v ≤ P.η * h

variable (good : P.Guard N g) (water : P.Water j y d)

include good

private theorem cool_charge (s : ℝ) (q : Pin) (v : PinPoint) (le : B.p v ≤ q v) (j : Fin N) :
    P.Charge (root j) [] s v (B.p - (1/2:ℝ) • g) q := by
  refine ⟨_,_,mul_nonneg (Nat.cast_nonneg _) (H_nonneg v),le_rfl,root_abv ..,by simp,?_⟩
  simp only [Voice.sub_apply,Voice.smul_apply]
  linarith only [good v,le,mul_nonneg P.thin.le (H_nonneg v)]

include water

private theorem cool_credit {t} (ht : 0 ≤ t) (v) (hd : 0 < d v) :
    P.Credit (root j) y (t*P.η) v (B.p - (1/2:ℝ) • g) (B.p - t • d) := by
  obtain ⟨h,h0,hv,pay⟩ := water v hd
  refine ⟨_,_,mul_nonneg (Nat.cast_nonneg _) (H_nonneg v),h0,root_abv ..,hv,?_⟩
  simp only [Voice.sub_apply,Voice.smul_apply]
  linarith only [good v,mul_le_mul_of_nonneg_left pay ht]

variable (hy : y ≠ 0) (hg : 0 < g) (hd : 0 < d)
include hy hg hd

private theorem cool_lit (F : GField) {s t : ℝ} (st : s+t < 1/2) :
    B.lit F (P.flame y g) (1/2) ≤
      B.lit F (P.branch (root j)) s ⊔ B.lit F (.pin d) t := by
  rw [lit_flame _ _ hy hg,tuck,max_eq_left (by norm_num),Kiln.lit,Kiln.lit,Dial.lit_pin hd]
  have le : B.p - (1/2:ℝ) • g ≤ B.p :=
    sub_le_self _ (fun v => mul_nonneg (by norm_num) (hg.le v))
  rcases le_total s 0 with hs|hs
  · rw [P.branch_low (root_ne _) hs]
    exact le_sup_of_le_left (inf_le_left.trans (deck_mono le))
  rcases le_total t 0 with ht|ht
  · rw [tuck_nonpos ht]
    exact le_sup_of_le_right (inf_le_left.trans (deck_mono le))
  rw [P.lit_branch (root_ne _),tuck,max_eq_left ht]
  have int : P.Intent F (root j) (s*P.η) [] 0 :=
    ⟨root_mem ..,by simp,mul_nonneg hs P.thin.le,le_rfl,by
      simpa using mul_le_of_le_one_left P.thin.le (show s ≤ 1 by linarith)⟩
  obtain ⟨q,hq,qh⟩ := exists_rat_btwn (mul_lt_mul_of_pos_right st P.thin)
  have qp := (mul_nonneg (add_nonneg hs ht) P.thin.le).trans hq.le
  refine (inf_le_inf le_rfl (leaf_le qh)).trans ?_
  refine le_trans ?_ (sup_le_sup (inf_le_inf le_rfl le_leaf) le_rfl)
  refine save B.hu int le qp ⟨_,rfl⟩ (B:=t*P.η) (by linarith)
    (fun v => cool_charge P B good _ _ v le_rfl _) (fun v => ?_)
  rcases le_or_gt (d v) 0 with hv|hv
  · exact .inl (cool_charge P B good _ _ v
      ((sub_zero _).ge.trans (sub_le_sub_left (mul_nonpos_of_nonneg_of_nonpos ht hv) _)) _)
  · exact .inr (cool_credit P B good water ht v hv)

theorem cool [Finite μ] [SceneAPI] {r t : ℝ} (ht : 0 ≤ t) (le : r+t ≤ 1/2) :
    B.cut (P.flame y g) (1/2) ≤
      B.cut (P.branch (root j)) r ⊔ tag B.c (t • d) := by
  rw [B.tag_cut hd ht]
  exact B.triangle (Eventually.of_forall fun _ _ _ h => cool_lit P B good water hy hg hd _ (h.trans_le le))

end Plank

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
