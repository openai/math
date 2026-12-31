module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Sample
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Clip
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Combinatorics.Langlands.GapSup

/-!
# Sections: Money with terminal margins

Main theorem of the folder.
First handle bounded reference o: clip to the needed range so
that earlier work on the whole available region applies
(the boundary bill is unchanged). Then change units to
total lengths after passive ribbon. Also lower-bounded reference.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Segue

open CategoryTheory.Langlands Combinatorics.Langlands

open Literal Panel Filter BLine

variable {p : ℕ} [Fact p.Prime] {S : StudyOf p} {U : Region p} {V : Scan S}
open BF BL Theater Rack
open scoped Ac
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
variable {c : Canvas U V} {δ : PosReal} {r : ℝ} {l : ℕ}
    {d : Shelf p (BF C)} {g : Gens (FB.system C) (Ground p)}

variable [Subsingleton (Eval C)] [LengthComplete C] [NatTransferWorks.{0, 0}]
  (h : d.Ready) {A : Row (FB C)}
  {u : Ground p → FB.system C A} {m : Ground p → ℝ}

/-- Section lemma. -/
theorem successful
    (tv : (d.theater S U g).Valid) (money : (d.theater S U g).Money u m)
    (o : BL A.obj) (b : ℝ) (b0 : 0 ≤ b)
    (between : ∀ z ∈ c.D, shift (A.point o) (-b) ≤ u z ∧ u z ≤ A.point o)
    (margin : c.Margin u) :
    Successful h c u (A.point o) m := by
  let l := shift o (-b)
  let v := fun z => u z ⊓ A.point o ⊔ A.point l
  let n := fun z => m z + gap (u z) (A.point o)
  have paid : (d.theater S U g).Money v n := money.trim _ _
  have lower (z) : A.point l ≤ v z := le_sup_right
  have upper (z) : v z ≤ A.point o := by
    refine sup_le inf_le_right (A.point_le_point.mpr ?_)
    simpa using shift_mono_right o (neg_nonpos.mpr b0)
  have bounded (z) : ∃ x, A.point x = v z := by
    obtain ⟨s, f, _⟩ := A.bound_point l
    obtain ⟨t, _, k⟩ := A.bound_point o
    exact A.exists_point ⟨max s t,
      (shift_mono_right _ (neg_le_neg (le_max_left _ _))).trans (f.trans (lower z)),
      ((upper z).trans k).trans (shift_mono_right _ (le_max_right _ _))⟩
  choose f eq using bounded
  let w : Target A p := {
    o := o
    d := b
    u := f
    bill := c.b.avg (BLine.extend n) (pt c.x) - n c.x
    nonneg := b0
    upper := fun z => A.point_le_point.mp ((eq z).le.trans (upper z))
    lower := fun z => A.point_le_point.mp ((lower z).trans (eq z).ge)
  }
  refine success h (w := w) (g := g) (m' := n) ⟨?_, ?_⟩
    ⟨tv, .rfl, tv.isOpen, ?_, le_rfl⟩ ?_
  · intro z hz
    refine (eq z).trans ?_
    obtain ⟨lo, hi⟩ := between z hz
    dsimp only [v]
    rw [inf_eq_left.mpr hi]
    exact sup_eq_left.mpr ((A.point_shift ..).le.trans lo)
  · have t (z) (hz : z ∈ c.D) : n z = m z := by
      dsimp only [n]
      rw [gap_eq_zero.mpr (between z hz).2, add_zero]
    apply sub_le_sub _ (t c.x c.center.1).ge
    refine (c.b.avg_congr ?_).le
    intro y hy
    have yU := c.compare (c.b.bd_subset hy)
    have pn := (paid.tender.receipt tv).2 y yU
    have pm := (money.tender.receipt tv).2 y yU
    exact le_antisymm (c.inward y hy pn pm fun z hz => (t z hz).le)
      (c.inward y hy pm pn fun z hz => (t z hz).ge)
  · rw [show (fun z => A.point (w.u z)) = v from funext eq]
    exact paid
  · intro z hz y hy
    refine (margin z hz y hy).imp_right (fun ev => ev.mono fun x hx => ⟨hx.1, ?_⟩)
    have k : A.point (f x) = A.point (f z) := by rw [eq, eq]; simp only [v, hx.2]
    exact le_antisymm (A.point_le_point.mp k.le) (A.point_le_point.mp k.ge)

section
omit [NatTransferWorks] [LengthComplete C]

@[expose] def dub (R J : Row (FB C)) (x : FB.system C A) : FB.system C (R * (J * A)) :=
  (FB.system C).mul 0 ((FB.system C).mul 0 x)

variable {B J : Row (FB C)}

omit [LMS.CompletionTheory] in
lemma exists_ribbon (δ : PosReal) : ∃ R : Row (FB C), R.dim * (seats h δ).dim = 1 := by
  refine ⟨seats h δ⁻¹, ?_⟩
  rw [seats_dim, seats_dim]
  exact inv_mul_cancel₀ δ.prop.ne'

omit [Subsingleton (Eval C)]

/-- Read after a passive ribbon of inverse rank, in total units. Use price function
`A.dim * extend m`, and Copy error ε small enough that both ε and A.dim * ε are
within tolerance. -/
lemma ribbon {f : Ground p → Wire B (J * A)} {o} {ε}
    (copy : Copy c u o m ε f) (R : Row (FB C)) (rank : R.dim * J.dim = 1) :
    ∃ (L : BL (R * B).obj) (sheet : Ground p → BL (R * (J * A)).obj),
      (∀ z ∈ c.D ∩ V.spots,
        Shows (A := R * B) (B := R * (J * A)) (btensor (aid _) (f z)) L (sheet z)) ∧
      (∀ z ∈ c.D ∩ V.spots, (R * (J * A)).point (sheet z) ≤ shift (dub R J o) ε) ∧
      (∀ z ∈ c.T, (R * (J * A)).point (sheet z) ≤ shift (dub R J (u z)) ε) ∧
      (R * (J * A)).dim *
        gap (dub R J (u c.x)) ((R * (J * A)).point (sheet c.x)) ≤
      c.b.avg (fun y => A.dim * BLine.extend m y) (pt c.x) - A.dim * m c.x + A.dim * ε := by
  refine ⟨(base _).tensor copy.L, fun z => (base _).tensor (copy.sheet z),
    fun z hz => (copy.image z hz).left _, ?_, ?_, ?_⟩
  · intro z hz
    rw [Row.point_tensor, Row.point_base, dub, ← LMS.mul_shift]
    exact LMS.mul_mono _ le_rfl (copy.bound z hz)
  · intro z hz
    rw [Row.point_tensor, Row.point_base, dub, ← LMS.mul_shift]
    exact LMS.mul_mono _ le_rfl (copy.terminal z hz)
  · rw [Row.point_tensor, Row.point_base, dub, LMS.gap_mul_right, Row.dim_mul,
      Row.dim_mul, ← mul_assoc R.dim, rank, one_mul, c.b.avg_const_mul,
      ← mul_sub, ← mul_add]
    exact mul_le_mul_of_nonneg_left copy.gap_le A.dim_pos.le

end

omit [NatTransferWorks] [Subsingleton (Eval C)] in
private lemma shave {o : FB.system C A} (lo : ∃ t, shift 0 t ≤ o) {ε : ℝ} (e : 0 < ε) :
    ∃ L, A.point L ≤ o ∧ gap o (A.point L) ≤ ε := by
  obtain ⟨s, so⟩ := lo
  obtain ⟨j, k⟩ := A.dense_point.exists_dist_lt o e
  obtain ⟨t, l, h⟩ := A.bound_point j
  obtain ⟨L, Lp⟩ := A.exists_point (x := o ⊓ A.point j) ⟨max (-s) t,
    le_inf ((shift_mono_right _ (neg_le.mp (le_max_left (-s) t))).trans so)
      ((shift_mono_right _ (neg_le_neg (le_max_right _ _))).trans l),
    inf_le_right.trans (h.trans (shift_mono_right _ (le_max_right ..)))⟩
  refine ⟨L, Lp.le.trans inf_le_left, ?_⟩
  have d := BTMetric.gap_le_dist o (A.point j)
  rw [(FB.system C).mass, Real.sqrt_one, one_mul] at d
  rw [Lp]
  refine (gap_inf₂_right ..).trans ?_
  simpa using d.trans k.le

/-- Variant for references in the d₂ completion merely bounded from below. -/
theorem successful_lower
    (tv : (d.theater S U g).Valid) (money : (d.theater S U g).Money u m)
    (o : FB.system C A) (lo : ∃ t, shift 0 t ≤ o) (b : ℝ) (b0 : 0 ≤ b)
    (between : ∀ z ∈ c.D, shift o (-b) ≤ u z ∧ u z ≤ o)
    (margin : c.Margin u) :
    Successful h c u o m := by
  intro ε he
  obtain ⟨L, Lo, gL⟩ := shave lo (half_pos he)
  let a := A.point L
  let l := shift a (-b)
  have la : l ≤ a := by simpa using shift_mono_right a (neg_nonpos.mpr b0)
  let v z := u z ⊓ a ⊔ l
  let n z := m z + gap (u z) a
  have paid : (d.theater S U g).Money v n := money.trim _ _
  have vu z (hz : z ∈ c.D) : v z ≤ u z :=
    sup_le inf_le_left ((shift_mono Lo le_rfl).trans (between _ hz).1)
  have avg : c.b.avg (BLine.extend n) (pt c.x) ≤
      c.b.avg (BLine.extend m) (pt c.x) + ε/2 := by
    calc
      _ ≤ c.b.avg (fun y => BLine.extend m y + ε/2) (pt c.x) := by
        apply c.b.avg_le c.inside
        intro y hy
        have yU := c.compare (c.b.bd_subset hy)
        have pn := (paid.tender.receipt tv).2 y yU
        have pm := (money.tender.receipt tv).2 y yU
        have e := pm.extend_add (wpshAt_const (ε/2))
        rw [extend_const] at e
        rw [← e]
        exact c.inward y hy pn (pm.add (wpshAt_const _)) fun z hz =>
          add_le_add le_rfl ((gap_mono_left (between z hz).2 a).trans gL)
      _ = _ := by rw [c.b.avg_add _ (fun _ => ε/2), c.b.avg_const c.inside]
  have mv : c.Margin v := fun z hz y hy =>
    (margin _ hz y hy).imp_right (fun ev => ev.mono fun x hx =>
      ⟨hx.1, by simp only [v, hx.2]⟩)
  obtain ⟨k, k0, run⟩ := successful h tv paid L b b0
    (fun _ _ => ⟨le_sup_right, sup_le inf_le_right la⟩) mv _ (half_pos he)
  refine ⟨k, k0, fun δ dδ => ?_⟩
  obtain ⟨r, w, cost, poles, inj, self, copies⟩ := run δ dδ
  refine ⟨r, w, cost, poles, inj, self, fun Y R hr M mt => ?_⟩
  obtain ⟨copy⟩ := copies Y R hr M mt
  refine ⟨⟨copy.L, copy.sheet, copy.image,
    fun z hz => (copy.bound z hz).trans (shift_mono
      (LMS.mul_mono _ le_rfl Lo) (half_le_self he.le)),
    fun z hz => (copy.terminal z hz).trans (shift_mono
      (LMS.mul_mono _ le_rfl (vu z (c.terminals hz).1)) (half_le_self he.le)), ?_⟩⟩
  refine (gap_triangle ..).trans ((add_le_add le_rfl copy.gap_le).trans ?_)
  rw [LMS.gap_mul_right]
  have x : gap (u c.x) (v c.x) + m c.x ≤ n c.x := by
    unfold n
    rw [add_comm _ (m c.x)]
    refine add_le_add le_rfl ((gap_anti_right le_sup_left _).trans ?_)
    exact (gap_inf₂_right ..).trans (by simp)
  linarith only [x, avg]

end Segue

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
