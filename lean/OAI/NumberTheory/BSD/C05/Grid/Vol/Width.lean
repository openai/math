module

public import Mathlib.Topology.Instances.Real.Lemmas

public import OAI.NumberTheory.BSD.C05.Grid.Vol.Frame
public import OAI.NumberTheory.BSD.C05.Grid.Pair.WidthLift
import OAI.NumberTheory.BSD.C04.Herm.Reindex
import OAI.NumberTheory.BSD.C04.Herm.Schur
import OAI.NumberTheory.BSD.C05.QEmb.Shear
import OAI.NumberTheory.BSD.C04.Herm.Block
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.C04.Herm.Basic

/-!
# Width calculus

Working with widths in the dual frames of `Vol.Frame`. Also convenience
lemmas for diagonal widths, especially on a single pair.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Vol

section

variable {a b c d e f : Bool → Type}
variable [∀ i, Finite (a i)] [∀ i, Finite (b i)] [∀ i, Finite (c i)]
variable [∀ i, Finite (d i)] [∀ i, Finite (e i)]

lemma Assoc.width {s : DSplit a b d} {t : DSplit d c f}
    {u : DSplit b c e} {v : DSplit a e f}
    (h : Assoc s t u v) (A : DWidth a) (B : DWidth b) (C : DWidth c) :
    t.joinWidth (s.joinWidth A B) C = v.joinWidth A (u.joinWidth B C) := by
  simp [DIso.joinWidth, DWidth.lift_add, DWidth.lift_lift,
    h.first, h.middle, h.last, add_assoc]

lemma width_preblock (s : DSplit c d f) (e : DIso a c) (g : DIso b d)
    (A : DWidth a) (B : DWidth b) :
    (s.comp (e.block g)).joinWidth A B = s.joinWidth (A.lift e.toEmb) (B.lift g.toEmb) := by
  simp only [DIso.joinWidth, DWidth.lift_lift]
  congr 2 <;>
    funext <;>
    simp only [DIso.left, DIso.right, DIso.comp, DIso.block, DIso.toEmb,
      DEmb.comp,
      QIso.comp_toQEmb, QIso.block_toQEmb,
      QEmb.comp_left, QEmb.comp_right, QEmb.block_left, QEmb.block_right,
      ← QEmb.comp_assoc] <;>
    rfl

end

variable {A B C : Type}

@[simp] lemma probe_scale (W : Type) [Finite W] : (probe W).scale = 1 := by
  simp [DIso.scale]

section

variable [Finite A] [Finite B] [Finite C]

@[simp] lemma pair_scale (e : QIso A B) : (pair e).scale = 1 := by
  rw [DIso.scale, pair_false, pair_true, QIso.dual_scale, Rat.cast_inv,
    mul_inv_cancel₀ (Rat.cast_pos.mpr e.scale_pos).ne']

@[simp] lemma frame_scale (e : QIso (A ⊕ B) C) : (frame e).scale = 1 :=
  pair_scale e

lemma pair_det (e : QIso A B) (U : DWidth (Ax A)) :
    (U.lift (pair e).toEmb).det = U.det := by simp [DWidth.det_lift]

lemma frame_det (e : QIso (A ⊕ B) C) (U : DWidth (Ax A)) (V : DWidth (Ax B)) :
    ((frame e).joinWidth U V).det = U.det * V.det := by simp [DIso.det_joinWidth]

end

def diag (v : A → ℚ) : DWidth (Ax A) :=
  DWidth.pair 1 (Herm.diag fun i => (v i : ℝ))

@[simp] lemma diag_false (v : A → ℚ) : diag v false = 1 := rfl
@[simp] lemma diag_true (v : A → ℚ) :
    diag v true = Herm.diag (fun i => (v i : ℝ)) := rfl

lemma rational_diag (v : A → ℚ) : (diag v).Rational :=
  DWidth.rational_iff.mpr ⟨Herm.rational_one,Herm.rational_diag v⟩

lemma pd_diag {v : A → ℚ} : (diag v).PD ↔ ∀ i, 0 < v i := by
  simp [DWidth.pd_iff, Herm.pd_one, Herm.pd_diag_iff]

lemma det_diag [Fintype A] (v : A → ℚ) :
    (diag v).det = ∏ i, (v i : ℝ) := by
  rw [DWidth.det, diag_false, Herm.det_one, one_mul, diag_true, Herm.det_diag]

lemma diag_mono : Monotone (diag (A := A)) := by
  intro v w h b
  cases b
  · exact le_rfl
  · exact Herm.diag_le_diag.mpr fun i => Rat.cast_le.mpr (h i)

lemma diag_reindex [Finite A] [Finite B] (e : A ≃ B) (v : B → ℚ) :
    (diag (v ∘ e)).lift (pair (.reindex e)).toEmb = diag v := by
  apply dpair_ext
  · simp [Herm.lift_reindex, Herm.reindex_one]
  · simp [Herm.lift_reindex, Herm.reindex_diag, Function.comp_def]

lemma diag_join [Finite A] [Finite B] [Finite C] (e : A ⊕ B ≃ C) (v : C → ℚ) :
    (frame (.reindex e)).joinWidth
      (diag (v ∘ e ∘ Sum.inl)) (diag (v ∘ e ∘ Sum.inr)) = diag v := by
  classical
  rw [DIso.joinWidth_eq]
  refine Eq.trans ?_ (diag_reindex e v)
  apply dpair_ext
  · simp [Herm.block_one]
  · simp only [DWidth.lift_apply, DWidth.block_apply, diag_true]
    congr 1
    ext (_|_) (_|_) <;> simp [Herm.diag_apply, Matrix.diagonal_apply]

def thin (t : ℚ) : DWidth (Ax Unit) := diag (fun _ => t)

@[simp] lemma thin_false (t : ℚ) : thin t false = 1 := rfl

@[simp] lemma thin_true (t : ℚ) : thin t true = (t : ℝ) • 1 := by
  ext ⟨⟩ ⟨⟩
  simp [thin]

lemma rational_thin (t : ℚ) : (thin t).Rational := rational_diag _

lemma pd_thin {t : ℚ} : (thin t).PD ↔ 0 < t := by simp [thin, pd_diag]

@[simp] lemma det_thin (t : ℚ) : (thin t).det = t := by simp [thin, det_diag]

@[simp] lemma thin_one : thin 1 = 1 := by apply dpair_ext <;> simp

lemma thin_mono : Monotone thin := fun _ _ h => diag_mono (fun _ => h)

lemma diag_unit (v : Unit → ℚ) : diag v = thin (v ()) :=
  congrArg diag (funext (fun | () => rfl))

lemma thin_sub (s t : ℚ) :
    thin (s - t) = thin s - DWidth.single true ((t : ℝ) • 1) := by
  apply dpair_ext <;> simp [sub_smul]

private def dilation {q : ℚ} (hq : q ≠ 0) : QIso Unit Unit where
  mat := q • (1 : Matrix Unit Unit ℚ)
  indep := QEmb.indep_of_left (L := q⁻¹ • 1) (by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hq, one_smul])
  card := ⟨.refl _⟩

private lemma dilation_mat {q : ℚ} (hq : q ≠ 0) :
    (dilation hq).mat = q • (1 : Matrix Unit Unit ℚ) := rfl

private lemma dilation_dual {q : ℚ} (hq : q ≠ 0) :
    (dilation hq).dual.mat = q⁻¹ • (1 : Matrix Unit Unit ℚ) := by
  have h : (dilation hq).symm = dilation (inv_ne_zero hq) := QIso.symm_eq (QIso.ext (by
    rw [QIso.mat_comp, dilation_mat, dilation_mat, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, inv_mul_cancel₀ hq, one_smul, QIso.id_toQEmb, QEmb.mat_id]))
  rw [QIso.mat_dual, h, dilation_mat, Matrix.transpose_smul, Matrix.transpose_one]

lemma thin_fourth {q : ℚ} (hq : q ≠ 0) :
    ∃ e : QIso Unit Unit,
      (thin (q^4)).lift (pair e).toEmb = (q : ℝ)^2 • 1 := by
  refine ⟨dilation hq, dpair_ext ?_ ?_⟩
  · ext ⟨⟩ ⟨⟩
    simp [Herm.mat_lift, Matrix.mul_apply, QEmb.M_apply, dilation_mat, sq]
  · ext ⟨⟩ ⟨⟩
    simp [Herm.mat_lift, Matrix.mul_apply, QEmb.M_apply, dilation_dual]
    have : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
    field_simp

/-!
## Comparing widths along shears

The two transitions fix the active columns, respectively on vectors
and on covectors. Thus in the second presentation the active block is

* exactly unchanged in one color,
* changed by adding a continuous function of the complement width
  (vanishing at zero) in the other color.

We can thus use a tiny width in the latter color while using any,
say arbitrarily large, width in the former.
-/

private lemma dominate [Finite A] [Finite B] {W : Herm (A ⊕ B) ℝ} (hW : W.PD)
    {U : Herm A ℝ} (h : (U - W.res Sum.inl).PD) :
    U.PD ∧ ∃ V : Herm B ℝ, V.PD ∧ W ≤ U.block V := by
  let V := -(U.block 0 - W).schurL
  have k : W ≤ U.block V := by
    apply sub_nonneg.mp
    rw [Herm.nonneg_iff_schurL (by rw [Herm.res_sub, Herm.res_inl_block]; exact h)]
    have : U.block V - W = U.block 0 - W + Herm.block 0 V := by
      rw [sub_add_eq_add_sub, Herm.block_add_block, add_zero, zero_add]
    rw [this, Herm.schurL_add_block, add_neg_cancel]
  obtain ⟨hu,hv⟩ := Herm.pd_block_iff.mp (hW.mono k)
  exact ⟨hu,V,hv,k⟩

private lemma res_join [Finite A] [Finite B]
    (g : QIso (A ⊕ B) (A ⊕ C)) (U : Herm A ℝ) (V : Herm B ℝ) :
    (g.join U V).res Sum.inl =
      U.push (g.M ℝ).toBlocks₁₁ + V.push (g.M ℝ).toBlocks₁₂ := by
  simp only [QIso.join, Herm.res_add, Herm.lift_eq_push, Herm.res_push]
  congr 2
  · ext i j; exact QEmb.M_left_apply (K := ℝ) g.toQEmb (.inl i) j
  · ext i j; exact QEmb.M_right_apply (K := ℝ) g.toQEmb (.inl i) j

private lemma margin [Finite A] [Finite B] [Finite C]
    (g : QIso (A ⊕ B) (A ⊕ C)) (U : Herm A ℝ) (V : Herm B ℝ) {r : ℝ} (hr : 0 < r)
    (h : g.dual.left = .pad .inl ∨ (g.left = .pad .inl ∧ V = r • 1)) :
    (U + r • (Herm.push 1 (g.M ℝ).toBlocks₁₂ + 1) - (g.join U V).res Sum.inl).PD := by
  classical
  rw [res_join]
  rcases h with h | ⟨h,rfl⟩
  · have m := QIso.blocks_dual_of_left (K := ℝ) g.dual h
    rw [QIso.dual_dual] at m
    rw [m.1, Herm.push_one, m.2, Herm.push_zero_matrix,
      Herm.push_zero_matrix, zero_add, add_zero, add_sub_cancel_left]
    exact Herm.pd_one.smul hr
  · rw [QIso.toBlocks₁₁_of_left g h, Herm.push_one, Herm.push_smul, smul_add,
      ← add_assoc, add_sub_cancel_left]
    exact Herm.pd_one.smul hr

open Filter Topology

section

variable {a b c d : Bool → Type}
  [∀ i, Finite (a i)] [∀ i, Finite (b i)] [∀ i, Finite (c i)] [∀ i, Finite (d i)]

/-- The function `g` on one block of axes is visible in `f` on the full axes
by taking arbitrarily large widths in the complementary block.
Even prescribing *one color* width on the complement, we can approach
the limiting value. -/
structure Visible (f : DWidth d → ℝ) (s : DSplit a b d) (g : DWidth a → ℝ) : Prop where
  mono : ∀ {U U' : DWidth d}, U.PD → U ≤ U' → f U ≤ f U'
  cont : ∀ {U : DWidth a}, U.PD → ∀ X, Tendsto (fun r : ℝ => g (U+r • X)) (𝓝[>] 0) (𝓝 (g U))
  upper : ∀ {U : DWidth a} {V : DWidth b}, U.PD → V.PD → f (s.joinWidth U V) ≤ g U
  near : ∀ {U : DWidth a}, U.PD → ∀ (i : Bool) {W : DWidth b}, W.PD →
    ∀ {r : ℝ}, r < g U →
    ∃ V : DWidth b, V.PD ∧ V i = W i ∧ r < f (s.joinWidth U V)

def Stabilizes (g : DIso (DSum a b) (DSum a c)) (i : Bool) : Prop :=
  ∀ j, (g j).dual.left = .pad .inl ∨ ((g j).left = .pad .inl ∧ j = i)

lemma Stabilizes.symm {g : DIso (DSum a b) (DSum a c)} {i : Bool}
    (hg : Stabilizes g i) : Stabilizes g.symm i := by
  intro j
  rcases hg j with h | ⟨h,rfl⟩
  · left
    simpa using QIso.symm_left_eq _ h
  · exact .inr ⟨QIso.symm_left_eq _ h,rfl⟩

namespace Visible

variable {f : DWidth d → ℝ} {s : DSplit a b d} {t : DSplit a c d}
variable {g k : DWidth a → ℝ}

private lemma compare (hs : Visible f s g) (ht : Visible f t k)
    {m : DIso (DSum a b) (DSum a c)} (hm : t.comp m = s)
    {i : Bool} (stab : Stabilizes m i) {U} (hU : DWidth.PD U) :
    g U ≤ k U := by
  let X : DWidth a := fun j => Herm.push 1 ((m j).M ℝ).toBlocks₁₂ + 1
  apply ge_of_tendsto (ht.cont hU X)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  by_contra! lt
  have hr' : DWidth.PD (r • (1 : DWidth b)) := fun _ => Herm.pd_one.smul hr
  obtain ⟨V,hV,hVi,H⟩ := hs.near hU i hr' lt
  have hW := m.pd_joinWidth.mpr ⟨hU,hV⟩
  have hdom (j) := dominate (U := (U+r • X) j) (hW j) (margin _ _ _ hr <| by
    rcases stab j with h | ⟨h,rfl⟩
    · exact .inl h
    · exact .inr ⟨h,hVi⟩)
  choose V' hV' hle using fun j => (hdom j).2
  refine H.not_ge (le_trans (hs.mono (s.pd_joinWidth.mpr ⟨hU,hV⟩) ?_)
    (ht.upper (fun j => (hdom j).1) hV'))
  rw [← hm, DIso.comp_joinWidth, DIso.joinWidth_eq t]
  exact DWidth.lift_le_lift hle _

lemma shear (hs : Visible f s g) (ht : Visible f t k)
    {m : DIso (DSum a b) (DSum a c)} (hm : t.comp m = s)
    {i : Bool} (stab : Stabilizes m i) {U} (hU : DWidth.PD U) :
    g U = k U :=
  (hs.compare ht hm stab hU).antisymm (ht.compare hs
    (by rw [← hm, DIso.comp_assoc, DIso.comp_symm, DIso.comp_id]) stab.symm hU)

omit [∀ i, Finite (d i)] in
lemma pure [IsEmpty (b true)] (hs : Visible f s g)
    {U : DWidth a} (hU : U.PD) {V : DWidth b} (hV : V.PD) :
    f (s.joinWidth U V) = g U := by
  refine (hs.upper hU hV).eq_or_lt.resolve_right (fun lt => ?_)
  obtain ⟨W,_,h,k⟩ := hs.near hU false hV lt
  have : W = V := dpair_ext h (by ext i; exact isEmptyElim i)
  exact lt_irrefl _ (by rwa [this] at k)

end Visible
end

def ceiling (b : Bool → Type) : Filter (DWidth b) :=
  map (Subtype.val (p := DWidth.PD)) atTop

section

variable {b : Bool → Type}

lemma pd_one : DWidth.PD (1 : DWidth b) := fun _ => Herm.pd_one

instance : (ceiling b).NeBot := by
  let : Nonempty {W : DWidth b // W.PD} := ⟨⟨_,pd_one⟩⟩
  let : IsDirectedOrder {W : DWidth b // W.PD} :=
    ⟨fun ⟨x,hx⟩ ⟨y,hy⟩ => ⟨⟨x+y,fun i => (hx i).add (hy i)⟩,
      le_add_of_nonneg_right hy.nonneg, le_add_of_nonneg_left hx.nonneg⟩⟩
  unfold ceiling
  infer_instance

lemma ceiling_pd : ∀ᶠ W in ceiling b, W.PD :=
  eventually_map.mpr (Eventually.of_forall fun w => w.property)

lemma ceiling_ge {V : DWidth b} (h : V.PD) : ∀ᶠ W in ceiling b, V ≤ W :=
  eventually_map.mpr (eventually_ge_atTop (Subtype.mk V h))

end

section

variable {a b c d : Bool → Type}
  [∀ i, Finite (a i)] [∀ i, Finite (b i)] [∀ i, Finite (c i)] [∀ i, Finite (d i)]
variable {f : DWidth d → ℝ} {s : DSplit a b d} {g : DWidth a → ℝ}

lemma Visible.limit (hs : Visible f s g) {U} (hU : DWidth.PD U) :
    Tendsto (fun V => f (s.joinWidth U V)) (ceiling b) (𝓝 (g U)) := by
  apply tendsto_order.2
  constructor
  · intro r hr
    obtain ⟨V,hV,_,h⟩ := hs.near hU false pd_one hr
    filter_upwards [ceiling_ge hV] with W hW
    exact h.trans_le (hs.mono (s.pd_joinWidth.mpr ⟨hU,hV⟩)
      (s.joinWidth_le_joinWidth.mpr ⟨le_rfl,hW⟩))
  · intro r hr
    filter_upwards [ceiling_pd] with V hV
    exact (hs.upper hU hV).trans_lt hr

lemma Visible.pre (hs : Visible f s g) (e : DIso c a) {k}
    (ht : Visible f (s.comp (e.block (.id b))) k)
    {U} (hU : DWidth.PD U) :
    g (U.lift e.toEmb) = k U := by
  refine tendsto_nhds_unique (hs.limit (hU.lift e)) ?_
  simpa only [width_preblock, DIso.id_toEmb, DWidth.lift_id] using ht.limit hU

end

section

variable [Finite A] [Finite B] [Finite C]

private lemma stabilizes_pair (m : QIso (Unit ⊕ B) (Unit ⊕ C))
    (hm : m.left = .pad .inl ∨ m.dual.left = .pad .inl) :
    ∃ i, Stabilizes
      (a := Ax Unit) (b := Ax B) (c := Ax C) (dpair m m.dual) i := by
  rcases hm with h | h
  · use false
    intro j; cases j
    · exact .inr ⟨h,rfl⟩
    · left; simpa
  · use true
    intro j; cases j
    · exact .inl h
    · exact .inr ⟨h,rfl⟩

variable {f : DWidth (Ax A) → ℝ}

private lemma change_frame
    (e : QIso (Unit ⊕ C) A) (m : QIso (Unit ⊕ B) (Unit ⊕ C))
    (hm : m.left = .pad .inl ∨ m.dual.left = .pad .inl)
    {g k} (he : Visible f (frame e) g) (hk : Visible f (frame (e.comp m)) k)
    {U} (hU : DWidth.PD U) :
    k U = g U := by
  obtain ⟨i,h⟩ := stabilizes_pair m hm
  exact hk.shear he (dpair_ext rfl (by simp)) h hU

/-- One-pair invariance. We ask for visibility also along all other frames
in the same ambient with complement like the second frame. -/
lemma Visible.one [Nonempty C] {e : QIso (Unit ⊕ B) A} {d : QIso (Unit ⊕ C) A}
    {g k} (he : Visible f (frame e) g) (hd : Visible f (frame d) k)
    (hall : ∀ t : QIso (Unit ⊕ C) A, ∃ p, Visible f (frame t) p)
    {U} (hU : DWidth.PD U) :
    g U = k U := by
  let P (m : QIso (Unit ⊕ B) (Unit ⊕ C)) :=
    ∀ (t : QIso (Unit ⊕ C) A), t.comp m = e → ∀ p, Visible f (frame t) p → g U = p U
  have all (m) : P m := by
    refine QIso.by_left_stabilizers P ?_ ?_ m
    · intro m hm t ht p hp
      exact change_frame t m (.inl hm) hp (ht.symm ▸ he) hU
    · intro x hx m ih t ht p hp
      obtain ⟨q,hq⟩ := hall (t.comp x)
      exact (ih _ (by rwa [QIso.comp_assoc]) q hq).trans (change_frame t x hx hp hq hU)
  exact all (d.symm.comp e) d (by simp [← QIso.comp_assoc]) _ hd

end

end OAI.NumberTheory.BSD.C05.Vol
