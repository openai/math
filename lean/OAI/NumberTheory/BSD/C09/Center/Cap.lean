module

public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs
public import OAI.NumberTheory.BSD.Prob.Degree.Basic
import OAI.NumberTheory.RankCircuits.Cash

public section
open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Degree

variable {L : Type*} [RankLat L] (D : Degree L)

/-- Uncross an A-test first with B, then also with C. Comparing A-tested
at width t and B,C tested at width T, the double counting due to B and C
occurs on rank at most `len (B ⊓ C)`. -/
lemma callOn_triple (A B C : L) {t T : ℝ} (h : t ≤ T) :
    D.callOn A (-t) + D.callOn B (-T) + D.callOn C (-T) ≤
      D.callOn (A ⊔ B ⊔ C) (-T) + D.callOn (A ⊓ B) (-t) +
      D.callOn ((A ⊔ B) ⊓ C) (-t) + (T-t) * len (B ⊓ C) := by
  rw [← le_sub_iff_add_le, ← le_sub_iff_add_le]
  refine D.callOn_le fun x hx hxa => ?_
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  refine D.callOn_le fun y hy hyb => ?_
  rw [le_sub_iff_add_le, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  refine D.callOn_le fun z hz hzc => ?_
  have hr : len y + len z ≤ len (x ⊔ y ⊔ z) + len (B ⊓ C) := by
    rw [← len_val y z, add_comm]
    exact add_le_add (len_mono (sup_le_sup_right le_sup_right _))
      (len_mono (inf_le_inf hyb hzc))
  have hxy := D.reg_sup hx hy
  have hxy' := sup_le_sup hxa hyb
  cash only [
    D.le_callOn (D.reg_sup hxy hz) (sup_le_sup hxy' hzc) (-T),
    D.le_callOn (D.reg_inf hx hy) (inf_le_inf hxa hyb) (-t),
    D.le_callOn (D.reg_inf hxy hz) (inf_le_inf hxy' hzc) (-t),
    D.supermod hx hy, D.supermod hxy hz,
    congrArg (t * ·) (len_val x y), congrArg (t * ·) (len_val (x ⊔ y) z),
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h)]

lemma callOn_secant_pair {A B C : L} (hb : B ≤ A) (hc : C ≤ A) {t T : ℝ} (h : t ≤ T) :
    (D.callOn B (-T) - D.callOn B (-t)) + (D.callOn C (-T) - D.callOn C (-t))
      - (T-t) * len (B ⊓ C) ≤
      D.callOn A (-T) - D.callOn A (-t) := by
  have h' := D.callOn_triple A B C h
  rw [sup_eq_left.mpr hb, sup_eq_left.mpr hc, inf_eq_right.mpr hb, inf_eq_right.mpr hc] at h'
  cash only [h']

/-- Width charge less call value at that width (i.e. negative strike).
Here, unlike the probe losses, width will be *actual*. -/
@[expose] noncomputable def callLoss (x : L) (w : ℝ) : ℝ :=
  w * len x - D.callOn x (-w)

lemma callLoss_submod (x y : L) (w : ℝ) :
    D.callLoss (x ⊓ y) w + D.callLoss (x ⊔ y) w ≤ D.callLoss x w + D.callLoss y w := by
  have h := D.callOn_triple x y ⊥ (le_refl w)
  rw [sup_bot_eq, inf_bot_eq, sub_self, zero_mul] at h
  cash only [h, congrArg (w * ·) (len_val x y)] unfold [callLoss]

variable {w : ℝ}

/-- Nonnegativity, for instance in a neutral ambient. -/
lemma callLoss_nonneg (hw : 0 ≤ w) (hd : ∀ y, D.reg y → D.d y ≤ 0) (x : L) :
    0 ≤ D.callLoss x w := by
  exact sub_nonneg.mpr <| D.callOn_le fun y hy hyx => by cash only [hw, hd y hy, len_mono hyx]

lemma callLoss_le {x : L} (hx : D.reg x) (w : ℝ) : D.callLoss x w ≤ -D.d x := by
  cash only [D.le_callOn hx le_rfl (-w)] unfold [callLoss]

lemma callLoss_inf (hn : ∀ z, 0 ≤ D.callLoss z w) (x y : L) :
    D.callLoss (x ⊓ y) w ≤ D.callLoss x w + D.callLoss y w :=
  (le_add_of_nonneg_right (hn _)).trans (D.callLoss_submod ..)

/-- Intersecting with a clear cut can't increase the loss. -/
lemma callLoss_inf_le (hn : ∀ z, 0 ≤ D.callLoss z w) (x : L)
    {y : L} (hy : D.reg y) (hyd : 0 ≤ D.d y) : D.callLoss (x ⊓ y) w ≤ D.callLoss x w := by
  cash only [D.callLoss_inf hn x y, D.callLoss_le hy w, hyd]

lemma callLoss_inf_iInf (hn : ∀ z, 0 ≤ D.callLoss z w)
    (x : L) {ι : Type*} [Fintype ι] (y : ι → L) :
    D.callLoss (x ⊓ ⨅ i, y i) w ≤ D.callLoss x w + ∑ i, D.callLoss (y i) w := by
  classical
  rw [← Finset.inf_univ_eq_iInf]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.inf_insert, inf_left_comm, Finset.sum_insert hi, add_left_comm]
    exact (D.callLoss_inf hn ..).trans (add_le_add le_rfl ih)

variable {M N : Type*} [RankLat M] [RankLat N]
variable (p : Rect M N L)

/-- If V on the right is neutral, the loss on a co-rectangle is bounded
by colength(V) times the left loss. We take in the usual call convolution
identities with a neutral factor as hypotheses at this specific width. -/
lemma callLoss_cross (E : Degree M) (X : M) (V : N)
    (hr : D.callLoss (p.right V) w ≤ 0)
    (hb : D.callOn (p.box X V) (-w) = E.callOn X (-w) * len V)
    (hl : D.callOn (p.left X) (-w) = E.callOn X (-w) * total N) :
    D.callLoss (p.cross X V) w ≤ (total N - len V) * E.callLoss X w := by
  have h : D.callLoss (p.box X V) w + D.callLoss (p.cross X V) w ≤ D.callLoss (p.left X) w := by
    rw [p.box_eq_inf]
    exact (D.callLoss_submod ..).trans (add_le_of_nonpos_right hr)
  unfold callLoss at h ⊢
  rw [hb, hl, p.len_box, p.len_left, len_top] at h
  cash only [h]

lemma callLoss_le_sum_cross (hn : ∀ z, 0 ≤ D.callLoss z w)
    (X : M) (Y : L) (hy : D.callLoss Y w ≤ 0)
    {ι : Type*} [Fintype ι] (U : ι → M) (K : ι → N)
    (hK : (⨅ i, K i) = ⊥)
    (hco : ∀ i, Y ≤ p.cross (U i) (K i)) :
    D.callLoss (p.left X ⊓ Y) w ≤ ∑ i, D.callLoss (p.cross (X ⊓ U i) (K i)) w := by
  suffices p.left X ⊓ Y = Y ⊓ ⨅ i, p.cross (X ⊓ U i) (K i) by
    rw [this]
    exact (D.callLoss_inf_iInf hn ..).trans (add_le_of_nonpos_left hy)
  have eq : p.cross X (⨅ i, K i) = ⨅ i, p.cross X (K i) := by
    let f : InfTopHom N L := ⟨⟨p.cross X, p.cross_inf_right X⟩, p.cross_top_right X⟩
    simpa only [Finset.inf_univ_eq_iInf] using! map_finset_inf f Finset.univ K
  simp_rw [p.cross_inf_left]
  rw [iInf_inf_eq, ← eq, hK, p.cross_bot_right, inf_left_comm Y,
    inf_eq_left.mpr (le_iInf hco)]

end OAI.NumberTheory.BSD.Degree
