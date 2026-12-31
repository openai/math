module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank.Branch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Centers
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Plank.Crate

/-!
# One branch costs its codimension modulo anchors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open MPoly ID _root_.NumberField Filter
open scoped Finset

variable {μ L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {a : μ → ℝ}

namespace Plank

variable [Finite μ] [SceneAPI] (P : Plank a) (B : Kiln a L)
variable {N : ℕ} {t m : ℝ} {k : L}

private theorem gap_aux (i : Fin N) (lt : t ≤ 1) (h : B.anchor k m)
    {s} (hs : 0 ≤ s) (st : s < t*P.η) (rs : Ruler s) :
    gap (B.cut (P.branch (root i)) t) k ≤ (1-s/P.η)*m := by
  have thin : s < P.η := st.trans_le (mul_le_of_le_one_left P.thin.le lt)
  obtain ⟨F,hF⟩ := (P.branch (root i)).eventually_over.exists
  let q := B.p + sky (P.η * (2*N+2))
  have hq : q.Through F := (sky_through ..).add (sky_through ..)
  have le : B.lit F (P.branch (root i)) t ≤
      times (↑(P.chip (root i) s)) (book B.u F q 0 (P.smaller s)) := by
    rw [Kiln.lit,lit_branch _ (root_ne _)]
    refine (inf_le_inf le_rfl (leaf_le st)).trans
      (crate B.hu hs rs thin (root_mem ..) (fun v =>
        ⟨_,mul_nonneg (Nat.cast_nonneg N) (H_nonneg _),root_abv ..,?_⟩))
    change _ ≤ B.p v + P.η * (2*N+2) * Pin.H v
    exact le_of_eq (by ring)
  have bound := ((B.bills h _ t hF (sky_through _ _) (sky_width _)).bounds q hq 0 (P.smaller s)
    _ (P.chip_regular B.hu hs) (chip_over (root_mem F i))).2
  unfold Kiln.lit Kiln.p at le
  rw [gapW_of_le _ le,add_zero,debit,smaller_breadth thin,← mul_assoc,← mul_assoc,B.unit,one_mul] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (min_le_left ..)
    (sub_nonneg.mpr ((div_le_one P.thin).mpr thin.le)))

theorem gap_branch (i : Fin N) (lt : t ≤ 1) (pos : 0 < t) (h : B.anchor k m)
    (hp : 0 < m) :
    gap (B.cut (P.branch (root i)) t) k ≤ (1-t)*m := by
  let w := gap (B.cut (P.branch (root i)) t) k
  change w ≤ _
  by_contra! high
  have less : 1 - w/m < t := by linarith [(lt_div_iff₀ hp).mpr high]
  obtain ⟨q,hq,qh⟩ := exists_rat_btwn (max_lt (mul_pos pos P.thin)
    (mul_lt_mul_of_pos_right less P.thin))
  have g : w ≤ (1-q/P.η)*m := P.gap_aux B i lt h ((le_max_left ..).trans hq.le) qh ⟨q,rfl⟩
  linarith only [(lt_div_iff₀ P.thin).mpr ((le_max_right ..).trans_lt hq),(div_le_iff₀ hp).mpr g]

end Plank

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
