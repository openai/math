module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank.Branch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Centers
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank.Carve

/-!
# Heat transfer from close pair
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MPoly ID _root_.NumberField Filter
open scoped Finset

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {a : μ → ℝ}

namespace Plank

def flame (P : Plank a) (y : K) (g : Pin) : Dial μ :=
  Dial.min (P.branch y) (Dial.pin g)

variable (P : Plank a) (B : Kiln a L) {N : ℕ} {F : GField}
variable {y : K} {d g : Pin} {r : ℝ}

theorem clear_flame (y : K) (g : Pin) (t : ℝ) : B.clear (B.cut (P.flame y g) t) :=
  B.cinf (P.clear_branch B y t) (B.cpin g t)

theorem lit_flame (hy : y ≠ 0) (hg : 0 < g) {t} :
    B.lit F (P.flame y g) t = deck B.u F (tuck B.p g t) a ⊓ P.leaf B.u y (t * P.η) := by
  rw [flame,Kiln.lit,Dial.lit_min,P.lit_branch hy,Dial.lit_pin hg]
  rw [inf_comm,← inf_assoc, inf_eq_left.mpr (deck_mono (tuck_le hg.le _ _))]

/-- Pair extrapolation budget at fractional depth. -/
def Oil (i : Fin N) (y : K) (g d : Pin) (r : ℝ) :=
  ∀ v : PinPoint, ∃ h : ℝ, 0 ≤ h ∧ v.abv (root i - y)⁻¹ ≤ Real.exp h ∧
    g v + (r + 1/2) * (P.η * h) + P.η * (2*N+4) * Pin.H v ≤ d v

variable {i : Fin N} (hy : y ≠ 0) (hg : 0 < g) (gd : g ≤ d)
variable (ne : root i ≠ y) (oil : P.Oil i y g d r) (le : r + 1/2 ≤ 1)
include hy hg gd ne oil le

private theorem heat_lit (mem : y ∈ F.subfield) {s t : ℝ} (st : s + t < r + 1/2) :
    B.lit F (label d) 1 ≤ B.lit F (P.branch (root i)) s ⊔ B.lit F (P.flame y g) t := by
  have nn := hg.le.trans gd
  rw [Kiln.lit,B.lit_label _ nn,lit_flame _ _ hy hg,Kiln.lit]
  rcases le_total s 0 with hs|hs
  · rw [P.branch_low (root_ne _) hs]
    exact le_sup_of_le_left (deck_mono (sub_le_self _ nn))
  rcases le_total t 0 with ht|ht
  · rw [tuck_nonpos ht, leaf_low (mul_nonpos_of_nonpos_of_nonneg ht P.thin.le),inf_top_eq]
    exact le_sup_of_le_right (deck_mono (sub_le_self _ nn))
  rw [P.lit_branch (root_ne _),tuck,max_eq_left ht]
  have cheap : s * P.η + [y].length * (t * P.η) ≤ (r+1/2)*P.η := by
    simpa [add_mul] using mul_le_mul_of_nonneg_right st.le P.thin.le
  have int : P.Intent F (root i) (s*P.η) [y] (t*P.η) :=
    ⟨root_mem ..,by simpa,mul_nonneg hs P.thin.le,mul_nonneg ht P.thin.le,
      cheap.trans (mul_le_of_le_one_left P.thin.le le)⟩
  refine (split B.hu int (by simpa) (sub_le_sub_left gd _) cheap (fun v => ?_)).trans ?_
  · obtain ⟨h,h0,vh,pay⟩ := oil v
    refine ⟨_,_,mul_nonneg (Nat.cast_nonneg _) (H_nonneg v),h0,root_abv ..,by simpa using vh,?_⟩
    simp only [Voice.sub_apply]
    linarith only [pay]
  · have tg : t • g ≤ g := fun v => mul_le_of_le_one_left (hg.le v) (by linarith)
    exact sup_le_sup (inf_le_inf (deck_mono (sub_le_self _ hg.le)) le_leaf)
      (inf_le_inf (deck_mono (sub_le_sub_left tg _))
        (iInf₂_le_of_le _ List.mem_cons_self le_leaf))

theorem heat [Finite μ] [SceneAPI] :
    tag B.c d ≤ B.cut (P.branch (root i)) r ⊔ B.cut (P.flame y g) (1/2) := by
  rw [B.tag_eq]
  apply B.triangle
  filter_upwards [over_eventually y] with F h s t st
  exact heat_lit P B hy hg gd ne oil le h st

end Plank

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
