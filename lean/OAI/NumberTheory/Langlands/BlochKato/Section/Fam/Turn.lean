module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Detect
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Displacement

/-!
# Turning by arbitrary divisors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

namespace Fam

variable {D : DivSys} (F : Fam D) {x y : F} {d e : D}

theorem bd_turn (d x) : F.bd (F.turn d x) = F.turn d x := by
  rw [turn_def, F.bd.idempotent]

theorem cut_le_turn {p : D.pr} (hp : (p : D) ≤ d) (x) : F.cut (-p) x ≤ F.turn d x := by
  rw [turn_def]
  exact le_trans (le_iSup₂_of_le p hp le_rfl) (F.le_bd _)

theorem turn_le_iff (hy : F.bd y = y) : F.turn d x ≤ y ↔
    ∀ p : D.pr, (p : D) ≤ d → F.cut (-p) x ≤ y := by
  rw [turn_def, (F.bd.isClosed_iff.mpr hy).closure_le_iff, iSup₂_le_iff]

theorem turn_le (hy : F.bd y = y)
    (h : ∀ p : D.pr, (p : D) ≤ d → F.cut (-p) x ≤ y) : F.turn d x ≤ y :=
  (F.turn_le_iff hy).mpr h

variable [F.Sound]

theorem turn_mono (hd : d ≤ e) (hx : x ≤ F.bd y) : F.turn d x ≤ F.turn e y := by
  refine F.turn_le (F.bd_turn ..) fun p hp => ((F.cut _).monotone hx).trans ?_
  rw [cut_bd]
  exact (F.bd.monotone (F.cut_le_turn (hp.trans hd) y)).trans_eq (F.bd_turn ..)

theorem turn_mono' (hd : d ≤ e) (hx : x ≤ y) : F.turn d x ≤ F.turn e y :=
  F.turn_mono hd (hx.trans (F.le_bd _))

theorem turn_bd (d x) : F.turn d (F.bd x) = F.turn d x :=
  le_antisymm (F.turn_mono le_rfl le_rfl) (F.turn_mono' le_rfl (F.le_bd x))

theorem turn_pr (p : D.pr) (x) : F.turn p x = F.cut (-p) (F.bd x) := by
  rw [cut_bd]
  exact le_antisymm
    (F.turn_le (F.bd.idempotent _) (fun q hq =>
      (F.cut_anti (neg_le_neg (show q ≤ p from hq)) x).trans (F.le_bd _)))
    ((F.bd.monotone (F.cut_le_turn (p := p) le_rfl x)).trans_eq (F.bd_turn ..))

theorem turn_zero (x) : F.turn 0 x = F.bd x := by simpa using F.turn_pr 0 x

omit [F.Sound] in
theorem turn_rep (d x) : F.turn d (F.rep x) = F.rep x := by
  obtain ⟨p,hp⟩ := D.exists_le d
  refine le_antisymm (F.turn_le (F.bd_rep _) (fun _ _ => (F.cut_rep ..).le)) ?_
  exact (F.cut_rep ..).symm.trans_le (F.cut_le_turn hp _)

theorem gen_turn (d x) : F.gen (F.turn d x) = F.gen x := by
  apply le_antisymm
  · apply (F.gen_gc ..).mpr
    exact (F.turn_mono' le_rfl (F.le_rep_gen x)).trans_eq (F.turn_rep ..)
  obtain ⟨p,hp⟩ := D.exists_le d
  exact (F.gen_cut ..).symm.trans_le (F.gen_mono (F.cut_le_turn hp x))

theorem turn_turn_le (d e x) : F.turn d (F.turn e x) ≤ F.turn (d + e) x := by
  apply F.turn_le (F.bd_turn ..)
  intro p hp
  rw [cut_le_iff]
  apply F.turn_le
  · rw [← cut_bd, bd_turn]
  intro q hq
  rw [← cut_le_iff, ← cut_add, ← neg_add]
  exact F.cut_le_turn (show ((p + q : D.pr) : D) ≤ d + e from add_le_add hp hq) _

theorem turn_neg_ge (d x) : x ≤ F.turn (-d) (F.turn d x) := by
  rw [← F.bd_turn (-d) _, F.le_bd_iff, gen_turn, gen_turn]
  refine ⟨le_rfl, fun i => ?_⟩
  obtain ⟨p,hp,pl⟩ := D.lowerSeq i d
  obtain ⟨q,hq,ql⟩ := D.upperSeq i d
  have l := ENNReal.tendsto_ofReal ((ql.sub pl).mul_const (rk (F.gen x)))
  rw [sub_self,zero_mul,ENNReal.ofReal_zero] at l
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto' l fun n => ?_)
  have c : F.cut (q n - p n) x ≤ F.turn (-d) (F.turn d x) := by
    rw [sub_eq_add_neg, cut_add]
    refine ((F.cut _).monotone (F.cut_le_turn (hp n) _)).trans ?_
    simpa using F.cut_le_turn (p := -q n) (neg_le_neg (hq n)) (F.turn d x)
  have h : 0 ≤ q n - p n := sub_nonneg.mpr ((hp n).trans (hq n))
  refine ((F.beta i).anti_right c).trans ?_
  simpa using F.beta_displacement i h x

theorem turn_neg (d x) : F.turn (-d) (F.turn d x) = F.bd x :=
  le_antisymm (by simpa [turn_zero] using F.turn_turn_le (-d) d x)
    ((F.bd.monotone (F.turn_neg_ge d x)).trans_eq (F.bd_turn ..))

theorem turn_neg' (d x) : F.turn d (F.turn (-d) x) = F.bd x := by simpa using F.turn_neg (-d) x

theorem turn_adj : F.turn d x ≤ F.bd y ↔ x ≤ F.turn (-d) y := by
  refine ⟨fun h => (F.turn_neg_ge d x).trans (F.turn_mono le_rfl h), ?_⟩
  exact fun h => (F.turn_mono' le_rfl h).trans_eq (F.turn_neg' ..)

theorem le_turn_iff : x ≤ F.turn d y ↔ F.turn (-d) x ≤ F.bd y := by rw [turn_adj, neg_neg]

theorem turn_add (d e x) : F.turn (d + e) x = F.turn d (F.turn e x) := by
  refine le_antisymm ?_ (F.turn_turn_le ..)
  rw [F.le_turn_iff, F.bd_turn]
  simpa using F.turn_turn_le (-d) (d + e) x

theorem turn_inf (d x y) : F.turn d (x ⊓ y) = F.turn d x ⊓ F.turn d y := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_inf_iff, F.le_turn_iff, F.le_turn_iff, F.le_turn_iff, bd_inf, le_inf_iff]

theorem turn_sup (d x y) : F.turn d (x ⊔ y) = F.bd (F.turn d x ⊔ F.turn d y) := by
  apply le_antisymm
  · rw [turn_adj, sup_le_iff, ← F.turn_adj, ← F.turn_adj]
    exact ⟨le_sup_left.trans (F.le_bd _),le_sup_right.trans (F.le_bd _)⟩
  · exact (F.bd.monotone (sup_le (F.turn_mono' le_rfl le_sup_left)
      (F.turn_mono' le_rfl le_sup_right))).trans_eq (F.bd_turn ..)

theorem turn_scalar (d e) : F.turn d (F.scalar e) = F.scalar (e - d) := by
  have h (d e) : F.turn d (F.scalar e) ≤ F.scalar (e - d) := by
    refine F.turn_le (F.bd_scalar _) fun p hp => ?_
    rw [cut_scalar, add_comm, Submodule.coe_neg, ← sub_eq_add_neg]
    exact F.scalar_anti (sub_le_sub_left hp _)
  refine le_antisymm (h ..) ?_
  rw [F.le_turn_iff, bd_scalar]
  simpa using h (-d) (e - d)

theorem small_turn (hx : F.Small x) (d) : F.Small (F.turn d x) := by
  obtain ⟨p,hp⟩ := hx
  exact (F.small_scalar _).mono ((F.turn_mono' le_rfl hp).trans_eq (F.turn_scalar ..))

theorem large_turn (hx : F.Large x) (d) : F.Large (F.turn d x) := by
  obtain ⟨p,hp⟩ := hx
  exact (F.large_scalar _).mono ((F.turn_scalar ..).symm.trans_le (F.turn_mono' le_rfl hp))

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
