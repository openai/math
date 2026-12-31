module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Firing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Relay
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Wind

/-!
# Getting space

Width thresholds behind the two tests `Entry.Ample` and `Entry.Spacious`.
Along the loud-score schedule these can be attained. They can also be
attained by adding marks disjoint from current endpoint marks; such
raises waive on any larger slot.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale
open Filter Fabric

namespace Entry

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [HasContact K]
variable (P : Packets K) (b : ℕ → ℝ)

local notation "bar₀" => P.hbar I b
local notation "bed₀" => P.hbed I b

variable {p : Entry I K} {R : Rates K}

open scoped Studio.Slices in
theorem Valid.threshold_ample (v : p.Valid R) :
    ∃ M : HB I, ∀ t,
      M ≤ (bed₀).w t p.x → M ≤ (bed₀).w t p.y → p.Ample P b t := by
  refine ⟨HB.mk _ v.2.qp + 1, fun t x y => ?_⟩
  unfold Ample
  ultra [x,y] with n hx hy i
  exact ⟨(lt_add_of_pos_right _ one_pos).trans_le (hx i),
    (lt_add_of_pos_right _ one_pos).trans_le (hy i)⟩

open scoped Studio.Slices in
theorem Valid.threshold_spacious (v : p.Valid R) (a c : HP I K) :
    ∃ M : HB I, ∀ t, (bar₀).High t →
      M ≤ (bed₀).w t p.x → M ≤ (bed₀).w t p.y → p.Spacious P b a c t := by
  refine ⟨1 + 4 * (HB.mk _ v.2.qp + a.width + c.width) + 1,
    fun t h x y => ⟨h,?_⟩⟩
  ultra [x,y] with n hx hy i
  exact ⟨(lt_add_of_pos_right _ one_pos).trans_le (hx i),
    (lt_add_of_pos_right _ one_pos).trans_le (hy i)⟩

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
theorem late_w (ok : (bar₀).OK) (d : HD I K) (i) (M) :
    ∀ᶠ u in (hyperScore I K).late, M ≤ (bed₀).w (d+u) i := by
  filter_upwards [(P.hyperScore_loud I b).late_axis ok.bed i (M - (bed₀).w d i)]
    with u h
  rw [Bed.w_add]
  exact sub_le_iff_le_add'.mp h

theorem Valid.late_ample (v : p.Valid R) (ok : (bar₀).OK) (d : HD I K) :
    ∀ᶠ u in (hyperScore I K).late, p.Ample P b (d+u) := by
  obtain ⟨M,h⟩ := v.threshold_ample P b
  filter_upwards [late_w P b ok d p.x M,late_w P b ok d p.y M] with _ hx hy
  exact h _ hx hy

/-- Widening with a rectangular fee, intrinsically waived
in every covered fabric. -/
structure WaivedRect (A B u : HD I K) : Prop where
  nonneg : 0 ≤ u
  rect : u.2 = 0
  waive {R : Type} [Ring R] {F : Fabric R (HD I K)} :
    F.Covered → F.Waive {A,B} u

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
theorem pay_wide {x y} (xy : x ≠ y) {a c : HP I K} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (ok : (bar₀).OK) {t : HD I K} (ht : (bar₀).High t) (M : HB I) :
    ∃ u, WaivedRect (mark x a) (mark y c) u ∧
      (bar₀).High (t+u) ∧ (bar₀).High (t+u-mark x a-mark y c) ∧
      M ≤ (bed₀).w (t+u) x ∧ M ≤ (bed₀).w (t+u) y := by
  obtain ⟨a',-,da,wa⟩ := HP.fresh ha
    (show (0 : HB I) ≤ (0 ⊔ M) ⊔ a.width from le_sup_left.trans le_sup_left)
  obtain ⟨c',-,dc,wc⟩ := HP.fresh hc
    (show (0 : HB I) ≤ (0 ⊔ M) ⊔ c.width from le_sup_left.trans le_sup_left)
  let u : HD I K := mark x a' + mark y c'
  have hu : 0 ≤ u := add_nonneg (mark_nonneg.mpr (da.ge.trans inf_le_left))
    (mark_nonneg.mpr (dc.ge.trans inf_le_left))
  have wr : WaivedRect (mark x a) (mark y c) u := by
    refine ⟨hu,?_,?_⟩
    · simp [u]
    intro R _ F cov
    exact ((cov x da).waive.cut (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).add
      ((cov y dc).waive.cut (Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem _ rfl)))
  have hi := ht.add ok hu (((bar₀).null_mark _ _).add ((bar₀).null_mark _ _))
  have wx : (0 ⊔ M) ⊔ a.width ≤ (bed₀).w (t+u) x := by
    rw [Bed.w_add]
    apply le_add_of_nonneg_of_le (ht.2 x)
    simp [u, Bed.shift_mark,xy.symm,wa]
  have wy : (0 ⊔ M) ⊔ c.width ≤ (bed₀).w (t+u) y := by
    rw [Bed.w_add]
    apply le_add_of_nonneg_of_le (ht.2 y)
    simp [u, Bed.shift_mark,xy,wc]
  refine ⟨u,wr,hi,⟨(hi.1.sub ((bar₀).null_mark _ _)).sub ((bar₀).null_mark _ _),?_⟩,
    le_sup_right.trans (le_sup_left.trans wx),le_sup_right.trans (le_sup_left.trans wy)⟩
  intro i
  rw [Bed.w_sub,Bed.w_sub,Bed.shift_mark,Bed.shift_mark]
  rcases eq_or_ne i x with rfl|ne
  · simpa [xy.symm] using sub_nonneg.mpr (le_sup_right.trans wx)
  rcases eq_or_ne i y with rfl|ne'
  · simpa [xy] using sub_nonneg.mpr (le_sup_right.trans wy)
  simpa [ne.symm,ne'.symm] using hi.2 i

theorem Valid.widen (v : p.Valid R) {q} (e : p.Aligned q)
    (ok : (bar₀).OK) {t} (ht : (bar₀).High t) :
    ∃ u, WaivedRect q.A q.B u ∧ p.Spacious P b q.a.pole q.b.pole (t+u) ∧
      (bar₀).High (t+u-q.A-q.B) := by
  obtain ⟨M,h⟩ := v.threshold_spacious P b q.a.pole q.b.pole
  obtain ⟨u,r,hi,hj,x,y⟩ := pay_wide P b q.xy q.a.pole_nonneg q.b.pole_nonneg ok ht M
  rw [e.1] at x
  rw [e.2] at y
  exact ⟨u,r,h _ hi x y,hj⟩

end Entry
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
