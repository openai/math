module

public import OAI.NumberTheory.Langlands.ScoreRealize
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.NumberTheory.Langlands.BTProduct
import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.RectReads

/-!
# Rectangular reading through specialization and tensor product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory

variable {X : Type*} {Y : Type*} {Z : Type*}
  [Lattice X] [Ranked X] [BT X]
  [Lattice Y] [Ranked Y] [BT Y]
  [Lattice Z] [Ranked Z] [BT Z]

namespace BT.Product

variable (P : BT.Product X Y Z)
variable {A : Type*} {B : Type*} {C : Type*}
  [CompleteLattice A] [Ranked A]
  [CompleteLattice B] [Ranked B]
  [CompleteLattice C] [Ranked C]
  {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω]
  {x : X} {y : Y} {z : Z} {w : PosReal}
  {H : Prism A x} {Q : Prism B y} {D : Prism C z}
  {I : IndepPair A B C}

namespace Compatible
variable {P}

/-- Specialization preserves independent rectangles. -/
theorem rect (h : P.Compatible I H Q D) (w : PosReal) (a : A) (b : B) :
    (P.left y (H.rect w a) ⊓ P.right x (Q.rect w b)).val.val =
      (D.rect w (I.rect a b)).val.val := by
  have hz := h.origin
  subst z
  congr 2
  symm
  refine eq_of_le_of_rk_ge (le_inf ?_ ?_) ?_
  · have : P.left y (H.rect w a) = D.rect w (I.left a) := BTWin.ext (h.left w a).symm
    rw [this]
    exact D.rect_mono _ inf_le_left
  · have : P.right x (Q.rect w b) = D.rect w (I.right b) := BTWin.ext (h.right w b).symm
    rw [this]
    exact D.rect_mono _ inf_le_right
  rw [h.even, H.rk_rect, D.rk_rect, I.rk_rect]


/-- Readings specialize successfully, including unboundedly complex packet grids. -/
theorem spec [CutOK A] [CutOK B] [CutOK C] [RankCC X] [RankCC Y] [RankCC Z]
    (h : P.Compatible I H Q D) {G : Grid Ω B} (hg : Q.Carries G)
    {f : Ω → A} {c : C} (hf : (I.reader G).Reads f c) (w : PosReal) :
    (P.reader h.even hg w).Reads (fun ω => H.rect w (f ω))
      (BTWin.clip _ _ (D.rect w c).val.val) := by
  have hz := h.origin
  subst z
  rw [BTWin.clip_val_val]
  refine hf.map _ (H.rect w) (D.rect w) 1 (H.rect_mono _) (D.rect_mono _) rfl
    (by intro; rw [Prism.rk_rect, one_mul]) (by intro; rw [Prism.rk_rect, one_mul]) (fun a s _ => ?_)
  exact BTWin.le_def.mpr (h.rect w a (G.cut s)).le

end Compatible


private theorem win_gap (u v : BTWin z w) :
    gap u.val.val v.val.val = w.val * gap u v := by
  rw [gap, gap, mul_sub, BTWin.len_eq, BTWin.len_eq, sub_sub_sub_cancel_right]
  rfl

/-- Even mixed rectangle is a clipped product. -/
theorem corner (he : ∀ a, P.Even a Q) (u : BTWin x w) (c : B) :
    (P.left y u ⊓ P.right x (Q.rect w c)).val.val =
      P.mul u.val.val (shift (Q.rect w c).val.val (-w.val)) ⊔ P.mul x y := by
  let a := u.val.val
  let v := Q.rect w c
  let s : BTWin a w := ⟨⟨shift x w, u.val.upper, shift_mono u.val.lower le_rfl⟩⟩
  have hr : BT.mass X - rk s = rk u := by
    apply mul_left_cancel₀ w.property.ne'
    rw [mul_sub, BTWin.len_eq, BTWin.len_eq,
      show s.val.val = shift x w from rfl, rk_shift]
    unfold a
    ring
  have hg : gap (P.mul a (shift v.val.val (-w.val))) (P.mul x y)
      = w.val * (rk u * rk c) := by
    rw [P.mul_shift, gap_shift_left, neg_neg, ← P.shift_mul]
    refine (win_gap (P.right a v) (P.left y s)).trans ?_
    rw [gap, P.rk_right, inf_comm, he a w s c, Q.rk_rect w c, ← sub_mul, hr]
  symm
  apply eq_of_le_of_rk_ge
  · refine sup_le (le_inf (P.mul_mono le_rfl ?_) ?_) (le_inf
      (P.mul_mono u.val.lower le_rfl) (P.mul_mono le_rfl v.val.lower))
    · rw [shift_le_iff, neg_neg]
      exact v.val.upper
    · change _ ≤ P.mul x _
      rw [P.mul_shift, shift_le_iff, neg_neg, ← P.shift_mul]
      exact P.mul_mono u.val.upper le_rfl
  · rw [← sub_le_sub_iff_right (rk (P.mul x y)), ← gap_eq, hg,
      ← BTWin.len_eq, he x]

private theorem clip_le (x y z : X) {t : ℝ} (ht : 0 ≤ t)
    (h : y ≤ z ⊔ x) (h' : y ≤ shift x t) :
    y ≤ z ⊓ shift x t ⊔ x := by
  rw [sup_comm, ← sup_inf_assoc_of_le _ (le_shift _ ht), sup_comm]
  exact le_inf h h'

/-- Testing one level of a passive score. -/
theorem level_le_mul (he : ∀ a, P.Even a Q)
    {F : Score B} {b} (hb : Q.Sends F b) (a : X) (t : ℝ) :
    P.left y (BTWin.clip x w (shift a t)) ⊓ P.right x (Q.rect w (F.ge t)) ≤
      BTWin.clip (P.mul x y) w (P.mul a b) := by
  rw [BTWin.le_def, BTWin.val_val_clip]
  refine clip_le _ _ _ w.property.le ?_ ?_
  · let u := (BTWin.clip x w (shift a t))
    let v := Q.rect w (F.ge t)
    let d := shift v.val.val (-w.val)
    let e := shift b (-t) ⊓ y
    have hd : d ≤ shift b (-t) ⊔ shift y (-w.val) := by
      have step : shift v.val.val (t-w.val) ≤ b ⊔ shift y (t-w.val) := by
        have := (hb (t-w.val)).1 (Set.mem_range_self t)
        have ht : 0 < t - (t - w.val) := by linarith [w.property]
        rw [Prism.strip, dite_eq_left ht] at this
        have we : (⟨_,ht⟩ : PosReal) = w := Subtype.ext (show t - _ = _ by ring)
        exact (shift_mono (congrArg (fun c => (Q.rect c (F.ge t)).val.val) we).symm.le le_rfl).trans this
      have cut := shift_mono step (le_refl (-t))
      rw [shift_shift, shift_sup, shift_shift, show t - w.val + -t = -w.val by ring] at cut
      exact cut
    have hd' : d ≤ e ⊔ shift y (-w.val) := by
      rw [sup_comm]
      unfold e
      rw [← sup_inf_assoc_of_le _ (shift_le _ (neg_nonpos.mpr w.property.le)), sup_comm]
      refine le_inf hd ?_
      unfold d
      rw [shift_le_iff, neg_neg]
      exact v.val.upper
    rw [P.corner he]
    refine sup_le ((P.mul_mono le_rfl hd').trans ?_) le_sup_right
    rw [P.mul_sup]
    refine sup_le ?_ ((P.mul_mono u.val.upper le_rfl).trans ?_)
    · rw [BTWin.val_val_clip, P.sup_mul]
      refine sup_le_sup ((P.mul_mono inf_le_left (show e ≤ shift b (-t) from inf_le_left)).trans
        ?_) (P.mul_mono le_rfl inf_le_right)
      simp [P.shift_mul, P.mul_shift]
    · simp [P.shift_mul, P.mul_shift]
  · exact (P.left y (BTWin.clip x w (shift a t)) ⊓ P.right x (Q.rect w (F.ge t))).val.upper



/-- Window rank via call decrease. -/
theorem win_rank (x : X) (w : PosReal) (a : X) (s t : ℝ) (e : s + w = t) :
    w.val * rk (BTWin.clip x w (shift a (-s))) =
      gap a (shift x s) - gap a (shift x t) := by
  rw [BTWin.len_eq, BTWin.val_val_clip]
  have hx : x ≤ shift x w := le_shift _ w.property.le
  let b := shift a (-s)
  have : b ⊓ shift x w ⊔ x = (b ⊔ x) ⊓ shift x w := by
    rw [sup_comm, sup_comm b, sup_inf_assoc_of_le _ hx]
  rw [this]
  have es : gap a (shift x s) = gap b x := by
    rw [gap_shift_right]
  have et : gap a (shift x t) = gap b (shift x w) := by
    unfold b
    rw [gap_shift_left, neg_neg, shift_shift, ← e, add_comm]
  rw [es,et,gap_eq,gap_eq]
  have hh := rk_sup_add_rk_inf (b ⊔ x) (shift x w)
  rw [sup_assoc, sup_eq_right.mpr hx] at hh
  linarith

open Filter
open scoped Topology

omit [Preorder Ω] in
private theorem call_int (a x : X) {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) :
    Integrable (fun ω => gap (shift a (f ω)) x) μ := by
  apply ((integrable_const (gap a x)).add
    ((hf.norm).const_mul (BT.mass X))).mono'
  · simp_rw [gap_shift_left]
    exact (continuous_gap_shift _ _).comp_aestronglyMeasurable hf.neg.aestronglyMeasurable
  · refine .of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (gap_nonneg ..)]
    apply (gap_triangle _ a _).trans
    rw [gap_shift_self]
    change _ ≤ gap a x + _
    rw [add_comm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (max_le (Real.le_norm_self _) (norm_nonneg _)) BT.mass_nonneg)

private theorem call_lim (a x : X) :
    Tendsto (fun n : ℕ => gap a (shift x n)) atTop (𝓝 0) := by
  have lim : Tendsto (fun t => gap a (shift x t)) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun _ h => .of_forall (fun _ => h.trans_le (gap_nonneg ..)),
      fun ε h => ?_⟩
    obtain ⟨t,ht⟩ : ∃ t, gap a (shift x t) < ε := by
      by_contra! bad
      have : IntegrableOn (fun _ : ℝ => ε) (Set.Ici 0) :=
        (BT.integrable_gap x a).mono' aestronglyMeasurable_const (.of_forall fun t =>
          (Real.norm_of_nonneg h.le).trans_le (bad t))
      simp [integrableOn_const_iff, h.ne'] at this
    exact (eventually_ge_atTop t).mono fun t' h' =>
      (gap_shift_antitone a x h').trans_lt ht
  exact lim.comp tendsto_natCast_atTop_atTop


omit [Preorder Ω] in
private theorem call_exact (a x : X) (c z : Z)
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (mass : BT.mass Z = BT.mass X * μ.real Set.univ)
    (mean : rk c - rk z = (rk a - rk x)*μ.real Set.univ + BT.mass X*(∫ ω, f ω ∂μ))
    (anti : Antitone fun t =>
      gap c (shift z t) - ∫ ω, gap (shift a (f ω)) (shift x t) ∂μ)
    (t) :
    gap c (shift z t) = ∫ ω, gap (shift a (f ω)) (shift x t) ∂μ := by
  let d s := gap c (shift z s) - ∫ ω, gap (shift a (f ω)) (shift x s) ∂μ
  apply sub_eq_zero.mp
  change d t = 0
  apply le_antisymm
  · apply ge_of_tendsto (call_lim z c)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-t))]
      with n hn
    have s : -(n:ℝ) ≤ t := neg_le.mp (by simpa using hn)
    refine (anti s).trans ?_
    have h := integral_mono
      (((integrable_const (rk a)).add (hf.const_mul (BT.mass X))).sub
        (integrable_const (rk (shift x (-n:ℝ)))))
      (call_int a (shift x (-n:ℝ)) hf)
      (fun ω => by
        change rk a + _ - _ ≤ _
        rw [← rk_shift, ← gap_sub_gap_swap]
        exact sub_le_self _ (gap_nonneg ..))
    simp only [Pi.sub_apply] at h
    rw [integral_sub ((integrable_const _).add (hf.const_mul _)) (integrable_const _)] at h
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_const _) (hf.const_mul _),
      integral_const, integral_const, integral_const_mul] at h
    dsimp only
    rw [gap_shift_right z c, sub_le_comm, gap_sub_gap_swap, rk_shift, mass]
    convert h using 1
    rw [rk_shift,smul_eq_mul,smul_eq_mul]
    linear_combination mean
  · have lim : Tendsto (fun n : ℕ =>
        ∫ ω, gap (shift a (f ω)) (shift x n) ∂μ) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence _
        (fun n => (call_int a (shift x n) hf).aestronglyMeasurable)
        (call_int a x hf)
        (fun n => .of_forall fun ω => by
          rw [Real.norm_of_nonneg (gap_nonneg ..)]
          exact gap_anti_right (le_shift x (by positivity)) _)
        (.of_forall fun _ => call_lim _ _)
    rw [integral_zero] at lim
    have lim' : Tendsto (fun n : ℕ => d n) atTop (𝓝 0) := by
      simpa only [sub_self] using (call_lim c z).sub lim
    exact le_of_tendsto lim' <|
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)).mono fun _ h => anti h

variable [RankCC X] [RankCC Y] [RankCC Z]

private theorem win_reads (he : ∀ a, P.Even a Q)
    {F : Score B} {b} (hb : Q.Sends F b)
    {G : Grid Ω B} (hg : Q.Carries G) {f} (hf : G.Realizes F f)
    (hi : Integrable f G.law) (x a : X) (w : PosReal) (s t : ℝ) (e : s + w = t) :
    ∃ u : BTWin (P.mul x y) w,
      (P.reader (he x) hg w).Reads
        (fun ω => BTWin.clip x w (shift (shift a (f ω)) (-s))) u ∧
      u ≤ BTWin.clip (P.mul x y) w (shift (P.mul a b) (-s)) ∧
      w.val * rk u =
        (∫ ω, gap (shift a (f ω)) (shift x s) ∂G.law) -
        ∫ ω, gap (shift a (f ω)) (shift x t) ∂G.law := by
  have hx : Monotone (fun r => BTWin.clip x w (shift (shift a r) (-s))) := fun _ _ h =>
    BTWin.monotone_clip _ _ (shift_mono (shift_mono le_rfl h) le_rfl)
  have read := (P.reader (he x) hg w).reads_slit hf.meas hf.mono hx
  refine ⟨_, read, iSup_le (fun r => ?_), ?_⟩
  · change P.left y (BTWin.clip x w (shift (shift a r) (-s))) ⊓
      P.right x (Q.rect w (G.cut _)) ≤ _
    rw [hf.cut_ge, shift_shift, add_comm, ← shift_shift, ← P.shift_mul a (-s) b]
    exact P.level_le_mul he hb _ _

  · rw [read.rk_eq, ← integral_const_mul, ← integral_sub (call_int _ _ hi) (call_int _ _ hi)]
    simp only [win_rank x w _ s t e]
    rfl

/-- **Rectangular reading of a product**
with a passive specialization, in any window.

The passive score's first moment is assumed to give the rank gain
(for convenient import depth). The proof uses evenness to specialize
individual rectangle generators, then upgrades majorization to equality
using first moments.
-/
theorem reads_mul (he : ∀ a, P.Even a Q)
    {F : Score B} {b} (hb : Q.Sends F b)
    {G : Grid Ω B} (hg : Q.Carries G) {f} (hf : G.Realizes F f)
    (hi : Integrable f G.law)
    (hmean : rk b - rk y = ∫ ω, f ω ∂G.law)
    (x a : X) (w : PosReal) :
    (P.reader (he x) hg w).Reads (fun ω => BTWin.clip x w (shift a (f ω)))
      (BTWin.clip (P.mul x y) w (P.mul a b)) := by
  have call (t : ℝ) :
      gap (P.mul a b) (shift (P.mul x y) t) =
        ∫ ω, gap (shift a (f ω)) (shift x t) ∂G.law := by
    apply call_exact _ _ _ _ hi
    · rw [G.total, ← Q.mass, ← P.mass_eq]
    · rw [G.total, ← Q.mass, ← hmean, ← P.rank_mul a x y, ← P.mul_rank a b y]
      ring
    · intro i j hij
      rcases hij.eq_or_lt with h|h
      · exact h ▸ le_rfl
      let v : PosReal := ⟨_, sub_pos.mpr h⟩
      have e : i + v = j := by dsimp [v]; ring
      obtain ⟨u,-,hu,hr⟩ := P.win_reads he hb hg hf hi x a v i j e
      have := mul_le_mul_of_nonneg_left (rk_mono hu) v.property.le
      rw [hr, win_rank _ v _ i j e] at this
      linarith
  obtain ⟨u,read,hu,hr⟩ := P.win_reads he hb hg hf hi x a w 0 w (zero_add _)
  have eq := eq_of_le_of_rk_ge hu (by
    apply le_of_mul_le_mul_left _ w.property
    rw [hr, win_rank _ w _ 0 w (zero_add _), call, call])
  rw [eq] at read
  simpa only [neg_zero, shift_zero] using read

end BT.Product
end OAI.NumberTheory.Langlands
