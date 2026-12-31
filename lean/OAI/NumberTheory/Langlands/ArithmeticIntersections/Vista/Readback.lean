module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Ledger.Aft
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Pair
import Mathlib.Topology.Algebra.Order.Field

/-! # Cross bills read back equality of specialization on a prefix system

Use in particular after taking a quotient. -/

public section
set_option autoImplicit false

open Filter Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Vista
open Ledger

variable {L : Type} [CompleteLattice L] [Ranked L] {scale : ℝ → ℝ}
    (R : Vista L scale) {x y : Score L} {t H : ℝ}

/-- The tail rank of the posting decodes containment when charged at a
strict level. -/
private lemma at_strike (ht : 0 < t) (h : t ≤ H)
    (e : rk (R.post H x ⊓ R.sp H (x.gt t)) = rk (R.post H y ⊓ R.sp H (x.gt t))) :
    gap (R.post H x) (R.inc t H ⊤) ≤ gap (R.post H y) (R.inc t H ⊤) ∧
    (gap (R.post H y) (R.inc t H ⊤) ≤ gap (R.post H x) (R.inc t H ⊤) →
     R.inc t H (R.sp t (x.gt t)) ≤ R.post H y) := by
  let X := R.post H x
  let Y := R.post H y
  let Z := R.sp H (x.gt t)
  let D := R.inc t H ⊤
  have strip : R.inc t H (R.sp t (x.gt t)) = Z ⊓ D := by
    rw [inf_comm]
    apply eq_of_le_of_rk_ge
    · exact le_inf ((R.gc _ _).monotone_l le_top) (inc_sp R _ ht.le h)
    · dsimp only [Z,D]
      rw [R.rk_inc_inf ht.le h, top_inf_eq, rk_inc R ht.le h]
  have pre : X ⊓ (Z ⊓ D) = Z ⊓ D := by
    rw [inf_eq_right, ← strip]
    exact ((R.gc _ _).monotone_l (R.sp_mono ht.le (x.gt_le_ge t))).trans (R.le_post ht h)
  have tail : X ≤ (X ⊓ Z) ⊔ D := by
    refine iSup₂_le fun s hs => ?_
    rcases le_or_gt s t with he|he
    · rw [← R.inc_inc hs.1.le he h]
      exact le_sup_of_le_right ((R.gc _ _).monotone_l le_top)
    · exact le_sup_of_le_left (le_inf (R.le_post hs.1 hs.2)
        ((inc_sp R _ hs.1.le hs.2).trans (R.sp_mono (ht.le.trans h) (x.ge_le_gt he))))
  have e' : gap X D + (rk (Z ⊓ D) - rk (Y ⊓ (Z ⊓ D))) ≤ gap Y D := by
    refine le_trans ?_ (gap_mono_left (inf_le_left (b := Z)) D)
    refine (add_le_add_left (gap_mono_left tail D) _).trans ?_
    rw [gap_eq, sup_assoc, sup_idem, ← gap_eq]
    unfold gap
    change rk (X ⊓ Z) = rk (Y ⊓ Z) at e
    rw [inf_assoc, pre,e,inf_assoc]
    linarith
  rw [strip]
  change gap X D ≤ gap Y D ∧ (gap Y D ≤ gap X D → Z ⊓ D ≤ Y)
  constructor
  · exact le_trans (le_add_of_nonneg_right (sub_nonneg.mpr (rk_mono inf_le_right))) e'
  · intro h'
    exact inf_eq_right.mp (eq_of_le_of_rk_ge inf_le_right (by linarith))

variable [CutOK L]

private lemma read_le (c : Continuous scale) (h : 0 ≤ H)
    (hx : x ≤ Score.constant H) (hy : y ≤ Score.constant H)
    (ex : ∀ s, R.bill x (x.gt s) = R.bill y (x.gt s))
    (ey : ∀ s, R.bill y (y.gt s) = R.bill x (y.gt s)) :
    R.post H x ≤ R.post H y := by
  refine iSup₂_le fun t ht => ?_
  apply inf_eq_left.mp
  apply eq_of_le_of_rk_ge inf_le_left
  rw [rk_inc R ht.1.le ht.2,R.rk_sp ht.1.le]
  apply le_of_tendsto (x := 𝓝[<] t) ((c.continuousWithinAt).tendsto.mul_const _)
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  change scale s * rk (x.ge t) ≤ _
  have h' := hs.2.le.trans ht.2
  rw [← R.rk_sp hs.1.le, ← rk_inc R hs.1.le h']
  refine rk_mono (le_inf ?_ ?_)
  · rw [← R.inc_inc hs.1.le hs.2.le ht.2]
    exact (R.gc _ _).monotone_l (inc_sp R _ hs.1.le hs.2.le)
  · simp only [R.bill_eq h hx,R.bill_eq h hy] at ex ey
    have a := at_strike R hs.1 h' (ex s)
    have b := at_strike R hs.1 h' (ey s)
    exact ((R.gc _ _).monotone_l (R.sp_mono hs.1.le (x.ge_le_gt hs.2))).trans (a.2 b.1)

theorem post_eq_iff (c : Continuous scale) (h : 0 ≤ H)
    (hx : x ≤ Score.constant H) (hy : y ≤ Score.constant H) :
    R.post H x = R.post H y ↔
     (∀ s, R.bill x (x.gt s) = R.bill y (x.gt s)) ∧
     (∀ s, R.bill y (y.gt s) = R.bill x (y.gt s)) := by
  constructor
  · intro he
    simp [R.bill_eq h hx,R.bill_eq h hy,he]
  · rintro ⟨a,b⟩
    exact le_antisymm (read_le R c h hx hy a b) (read_le R c h hy hx b a)

variable {M : Type} [CompleteLattice M] [Ranked M] [CutOK M] {τ : ℝ → ℝ}
    (S : Vista M τ) {p : ScorePair L M} {weight : ℝ} {u v : Score M}

theorem post_agree (c : Continuous scale) (c' : Continuous τ) (w : 0 < weight)
    (e : p.Bills R.bill (fun z a => S.bill z a / weight))
    (hx : p.rel x u) (hy : p.rel y v) (h : 0 ≤ H) (ix : x.InRange 0 H) (iy : y.InRange 0 H) :
    R.post H x = R.post H y ↔ S.post H u = S.post H v := by
  rw [R.post_eq_iff c h ix.2 iy.2,S.post_eq_iff c' h
    ((hx.inRange ..).mp ix).2 ((hy.inRange ..).mp iy).2]
  refine and_congr (forall_congr' fun s => ?_) (forall_congr' fun s => ?_)
  · rw [← mul_right_inj' p.pos.ne', ← e hx ix.1 (hx.gt s), ← e hy iy.1 (hx.gt s),
      div_left_inj' w.ne']
  · rw [← mul_right_inj' p.pos.ne', ← e hy iy.1 (hy.gt s), ← e hx ix.1 (hy.gt s),
      div_left_inj' w.ne']

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Vista
