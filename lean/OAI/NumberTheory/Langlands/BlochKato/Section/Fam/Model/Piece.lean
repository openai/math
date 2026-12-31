module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.ChargeGain

/-!
# The denominator formula for the section length

This is binary (`S5`), also used later for unary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section.Fam

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

variable {D : DivSys} {F : Fam D} {i : Bool} {M : F.Model}
variable {x y : F.Generic}

namespace Model

/-- Enlarge the model towards a top along a cut. The usual case has `M ≤ T`. -/
def inflate (M T : F.Model) (x : F.Generic) : F.Model :=
  of (M.val ⊔ (T.val ⊓ F.rep x)) (M.small.sup (T.small.mono inf_le_left))
    (M.large.mono le_sup_left)

lemma val_inflate (M T : F.Model) (x) :
    (M.inflate T x).val = F.bd (M.val ⊔ (T.val ⊓ F.rep x)) := rfl

lemma le_inflate (M T : F.Model) (x) : M ≤ M.inflate T x :=
  (le_def ..).mpr (le_sup_left.trans (F.le_bd _))

variable {T : F.Model} (h : M ≤ T)
include h

lemma inflate_fill (x) :
    (M.inflate T x).val = T.val ⊓ M.sect x ⊤ := by
  rw [le_def] at h
  rw [val_inflate, inf_comm T.val (F.rep x), ← sup_inf_assoc_of_le _ h,
    F.bd_inf, closed, sect_top, inf_comm]

lemma inflate_le (x) : M.inflate T x ≤ T := by
  rw [le_def, inflate_fill h]
  exact inf_le_left

lemma inflate_piece (x y) :
    (M.inflate T x).val ⊓ F.rep y = M.sect x y ⊓ T.val := by
  rw [inflate_fill h, inf_assoc, M.sect_inf, top_inf_eq, inf_comm]

lemma inflate_full (x) :
    (M.inflate T x).val ⊓ F.rep x = T.val ⊓ F.rep x := by
  rw [inflate_piece h, sect_refl, inf_comm]

omit h

/-- The denominator piece at the top T. -/
def piece (M T : F.Model) (x y : F.Generic) (w) :=
  F.ell w ((M.inflate T x).val ⊓ F.rep y) (T.val ⊓ F.rep x)

include h

lemma piece_ell (x y w) : M.piece T x y w = F.ell w (M.sect x y ⊓ T.val) (F.rep x) := by
  rw [piece, inflate_piece h, inf_comm T.val, Gap.inf_diag]

lemma piece_le (x y w) : M.piece T x y w ≤ M.hilb x y w := by
  rw [piece_ell h]; exact (F.ell w).mono_left inf_le_left

lemma piece_mono {U : F.Model} (k : T ≤ U) (x y w) : M.piece T x y w ≤ M.piece U x y w := by
  rw [piece_ell h, piece_ell (h.trans k)]
  exact (F.ell w).mono_left (inf_le_inf le_rfl k)

lemma piece_add (xy : x ≤ y) (w) :
    M.piece T x y w + F.ell w (T.val ⊓ F.rep x) ⊥ =
      F.ell w ((M.inflate T x).val ⊓ F.rep y) ⊥ := by
  rw [piece, ← inflate_full h]
  exact (F.ell w).add (inf_le_inf le_rfl (F.rep_mono xy)) bot_le

lemma piece_finite (x y w) : M.piece T x y w < ⊤ := by
  rw [piece_ell h]
  exact (T.small.mono inf_le_right).finite ..

omit h

lemma hilb_denominators (M : F.Model) (x y w) :
    M.hilb x y w = ⨆ (p : D.pr) (_ : 0 ≤ p) (_ : M ≤ F.line p.val),
      M.piece (F.line p.val) x y w := by
  apply le_antisymm _ (iSup_le fun _ => iSup_le fun _ => iSup_le fun h => piece_le h x y w)
  obtain ⟨q, n, -, le⟩ := M.bounds
  rw [hilb, ← F.exhaust_inf (M.sect x y), F.lower w (F.inf_pr_dir _)]
  refine iSup_le fun t => ?_
  obtain ⟨p, pq, pt⟩ := exists_ge_ge q (-t)
  have mp := le.trans (F.line_mono pq)
  refine le_iSup_of_le p (le_iSup_of_le (n.trans pq) (le_iSup_of_le mp ?_))
  rw [piece_ell mp]
  exact (F.ell w).mono_left (inf_le_inf le_rfl (F.scalar_anti (neg_le.mp pt)))

include h

lemma inflate_restrict {U : F.Model} (k : T ≤ U) (x) :
    T ⊓ M.inflate U x = M.inflate T x := by
  ext
  rw [val_inf, inflate_fill (h.trans k), inflate_fill h, ← inf_assoc,
    inf_eq_left.mpr ((le_def ..).mp k)]

lemma charge_inflate [F.Sound] (xy : x ≤ y) (hy : F.Actual y) (i) :
    (M.inflate T x).charge i y =
      M.charge i y + ↑((M.inflate T x).charges i - M.charges i) := by
  refine charge_filled (M.le_inflate T x) ?_ hy i
  rw [inflate_fill h]
  exact inf_le_right.trans (sect_mono le_rfl xy le_rfl)

lemma charge_full (x i) :
    (M.inflate T x).charge i x = T.charge i x := by
  unfold charge
  rw [inflate_full h]

lemma chargesOn_inflate [F.Sound] [AxisAPI] (xy : x ≤ y) (hx : F.Good x) (hy : F.Good y) :
    (M.inflate T x).chargesOn x y = M.chargesOn x y := by
  funext i
  have k (z) (xz : x ≤ z) (g : F.Good z) :
      ((M.inflate T x).charge i z).toReal =
      (M.charge i z).toReal + ((M.inflate T x).charges i - M.charges i) := by
    rw [← EReal.coe_eq_coe_iff, EReal.coe_add, F.ax.good_charge _ i g, F.ax.good_charge _ i g]
    exact charge_inflate h xz g.1 _
  rw [chargesOn, chargesOn, k x le_rfl hx, k y xy hy, add_sub_add_right_eq_sub]

end Model

end OAI.NumberTheory.Langlands.BlochKato.Section.Fam
