module
public import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Thicken
public import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Gust
import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.Basic

/-! Placement persists when thickening the ridge. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Wind
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Drum OAI.NumberTheory.ShaFiniteness

variable {W : Coh}

private def twist (A B : W.C.Ob) : W.C.Back.Arr := A.back.swap B.back

private theorem twist_on [BackAPI] (A B : W.C.Ob) :
    twist A B :ₒ (A*B).back ⟶ (B*A).back := by unfold twist; wt

variable {R : Type*} [W.Here] {D : Drum W} {A : W.C.Ob}
variable {Z : Ridge W R} {x : R → W.G.Back.NFlag} {M : ℝ}

def widen (L : Lodge W R) (P : Placement W R) (D : Drum W) (A : W.C.Ob) :
    Placement W R :=
  { P with V := Gust.gust D (L.U.back.swap A.back) (rect P.V (W.H A).full) }

variable [BackAPI]

omit [W.Here] [BackAPI] in
private theorem twist_iso (A B : W.C.Ob) : (twist A B).Iso := by unfold twist; wt

private theorem twist_map {S U : W.C.Ob} {X Y H : W.G.Back.Cut}
    (x : X ≤ (W.H S).full) (y : Y ≤ (W.H U).full) (j : H ≤ (W.H A).full) :
    (Gust.layer S (twist U A)).map (X * Y * H) = X * H * Y := by
  rwₒ [Gust.layer, twist, W.Harr_swap, mul_assoc, Arr.map_id_mul,
    Ob.map_swap_mul, ← mul_assoc]

variable [Fintype R] {L : Lodge W R} {P : Placement W R}

omit [Fintype R] in
private theorem transport {B : Box} {X Y K H : W.G.Back.Cut}
    (xx : X ≤ (W.H (D.S B 0)).full) (y : Y ≤ (W.H L.U).full)
    (k : K ≤ (W.H (D.S B 0)).full) (j : H ≤ (W.H A).full)
    (le : X * Y ≤ P.V B 0 ⊔ K * (W.H L.U).full) :
    X * H * Y ≤ (widen L P D A).V B 0 ⊔ K * H * (W.H L.U).full := by
  rw [← twist_map xx y j, ← twist_map k le_rfl j]
  apply (Arr.map_mono _ (mul_le_mul' le le_rfl)).trans
  rw [Cut.sup_mul_cut, Arr.map_sup]
  exact sup_le_sup (Arr.map_mono _ (mul_le_mul' le_rfl j)) le_rfl

section

variable {rel : Setoid R}
variable (h : D.Good) (z : Z.Good D rel) (u : Offer rel A x)
include h

omit [Fintype R] in
theorem host_age (Z : Ridge W R) (B n j r t) :
    Z.inAge D B n j r t ≤ (W.H (D.S B 0)).full := by unfold inAge; wt

include z u

theorem thick_age (M B n j r s) :
    (thicken Z D A x M).inAge (D.extend A) B n j r s =
      (jumps (Z.tier r)).sup (fun t => Z.inAge D B n j r t * (x r).cut (s-t)) := by
  rw [inAge, up_extend]
  simp only [thicken]
  rw [branch_apply, Arr.map_finset_sup]
  exact Finset.sup_congr rfl fun t _ =>
    Arr.map_mul_id (by rw [h.src_up]; exact (reg z ..).le) ((u.test r).free _).le

theorem le_thick_age (M B n j r) {s k t} (le : s ≤ k + t) :
    Z.inAge D B n j r t * (x r).cut k ≤ (thicken Z D A x M).inAge (D.extend A) B n j r s := by
  rw [inAge, inAge, up_extend]
  rw [← Arr.map_mul_id (by rw [h.src_up]; exact (reg z ..).le) ((u.test r).free k).le]
  exact Arr.map_mono _ ((mul_le_mul' le_rfl ((x r).anti (sub_le_iff_le_add.mpr le))).trans
    (z.le_branch t))

theorem incidence (M) {B j r} {Y : W.G.Back.Cut} (y : Y ≤ (W.H L.U).full)
    {g : ℝ} (old : ∀ t ∈ jumps (Z.tier r), ∃ k, t + g ≤ k ∧
      Z.inAge D B P.n j r t * Y ≤ P.V B 0 ⊔ Z.inAge D B P.n j r k * (W.H L.U).full) (s) :
    (thicken Z D A x M).inAge (D.extend A) B P.n j r s * Y ≤
      (widen L P D A).V B 0 ⊔
      (thicken Z D A x M).inAge (D.extend A) B P.n j r (s+g) * (W.H L.U).full := by
  rw [thick_age h z u, Cut.finset_sup_mul]
  refine Finset.sup_le fun t ht => ?_
  obtain ⟨k,tg,le⟩ := old t ht
  exact (transport (host_age h ..) y (host_age h ..) ((u.test r).free _).le le).trans
    (sup_le_sup le_rfl (mul_le_mul' (le_thick_age h z u M B P.n j r (by linarith)) le_rfl))

end

omit [Fintype R] in
private theorem widen_len (B w) (hV : P.V B w ≤ (W.H (D.S B w * L.U)).full) (A) :
    len ((widen L P D A).V B w) = len (P.V B w) * W.r A := by
  change len ((Gust.layer (D.S B w) (twist L.U A)).map (P.V B w * (W.H A).full)) = _
  rw [Gust.length (twist_on ..) (twist_iso ..) (by wt), Cut.len_mul hV le_rfl,
    Ob.len_full, W.rk_H]

omit [Fintype R] in
private theorem widen_cost (a : W.Register A) (B w)
    (hV : W.Regular (D.S B w * L.U) (P.V B w)) :
    W.cost ((D.extend A).S B w * L.U) ((widen L P D A).V B w) =
      W.cost (D.S B w * L.U) (P.V B w) * W.r A := by
  have y := a.neutral.free_full
  rw [S_extend, mul_assoc]
  apply (Gust.cost (twist_on L.U A) (twist_iso ..)
    (by rw [← mul_assoc]; exact hV.mul y.toRegular)).trans
  rw [← mul_assoc, rect_apply, hV.cost_mul y.toRegular, y.cost, mul_zero, zero_add, Ob.len_full, W.rk_H]

variable [DrumAPI]

omit [Fintype R] in
private theorem widen_splits (h : D.Good) (a : W.Register A) (b : W.Register L.U)
    {B} (sp : (D.extend L.U).Splits B P.V) :
    ((D.extend A).extend L.U).Splits B (widen L P D A).V := by
  have sp' := sp.rectangle (h.extend b) a.bundle.regular_full
  rw [extend_extend] at sp' ⊢
  exact Gust.splits (twist_on ..) h (a.mul b).bundle sp'

omit [BackAPI] [DrumAPI] [Fintype R] in
private theorem scaleBound (a : W.Register A) {B w} {x t : ℝ}
    (le : x ≤ W.r (D.S B w * L.U) * t) :
    x * W.r A ≤ W.r ((D.extend A).S B w * L.U) * t := by
  apply (mul_le_mul_of_nonneg_right le a.pos.le).trans_eq
  rw [S_extend, W.r_mul, W.r_mul, W.r_mul]
  ring

omit [BackAPI] [DrumAPI] in
private theorem gap (J : Finset ℝ) (k : ℝ → ℝ) (pos : ∀ t, t < k t) :
    ∃ g : ℝ, 0 < g ∧ ∀ t ∈ J, t + g ≤ k t := by
  rcases J.eq_empty_or_nonempty with e|h
  · exact ⟨1,by simp [e]⟩
  obtain ⟨t,_,low⟩ := J.exists_min_image (fun t => k t - t) h
  exact ⟨k t - t, sub_pos.mpr (pos t), fun r hr => by linarith [low r hr]⟩

variable [AddCommGroup R]

theorem widen_good (h : D.Good) (l : L.Good D.v) (z : Z.Good D L.rel)
    {p : Param} {c budget : ℝ} (pl : P.Good L p D Z c budget)
    (u : Offer L.rel A x) (M) :
    (widen L P D A).Good L p (D.extend A) (thicken Z D A x M) c budget where
  pos := pl.pos
  le := pl.le
  contains := pl.contains
  len := pl.len
  bound := pl.bound
  splits := widen_splits (L := L) (P := P) (D := D) h u.register l.register_U pl.splits
  cost := (widen_cost (L := L) (P := P) (D := D) u.register _ _ (pl.splits.self.regular _)).trans_le
    (scaleBound (D := D) (L := L) u.register pl.cost)
  tests hi := {
    rank := (widen_len (L := L) (P := P) (D := D) _ _ (((pl.splits.stable hi).regular _).le) A).trans_le
      (scaleBound (D := D) (L := L) u.register (pl.tests hi).rank)
    shallow := by
      intro r j s
      choose k pos weak using (pl.tests hi).shallow r j
      obtain ⟨g,posg,le⟩ := gap (jumps (Z.tier r)) k pos
      exact ⟨s+g,by linarith,incidence (L := L) (P := P) h z u M (pl.le r j) (fun t ht =>
        ⟨k t,le t ht,weak t⟩) s⟩
    deep := fun r j => incidence (L := L) (P := P) h z u M (l.regular_I r).le
      (fun t _ => ⟨_,le_rfl,(pl.tests hi).deep r j t⟩)
  }

end OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Wind
