module

public import OAI.NumberTheory.BSD.AG.Widths.Signed

/-!
# Density of good widths at divided scopes
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

set_option maxSynthPendingDepth 4

variable {W A B : Width} {x y : MarkRow} {I J : Scope}
variable {s t : Bool} {c : Color}
variable {i j k : Axis}

open Filter Topology

private lemma exists_real_approx (r : ℝ) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 r) ∧
      (∀ n, ∃ q : ℚ, f n = q) ∧ (r = 0 → ∀ n, f n = 0) := by
  by_cases hr : r = 0
  · subst r
    exact ⟨fun _ => 0, tendsto_const_nhds, fun _ => ⟨0, by simp⟩, fun _ _ => rfl⟩
  obtain ⟨f, hf, t⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast r)
  exact ⟨f, t, fun n => let ⟨q, hq⟩ := hf n; ⟨q, hq.symm⟩, fun h => (hr h).elim⟩

lemma exists_QI_approx :
    ∃ f : ℕ → ℂ → ℂ, (∀ z, Tendsto (fun n => f n z) atTop (𝓝 z)) ∧
      (∀ n z, f n z ∈ QI) ∧
      (∀ n, f n 0 = 0) ∧ (∀ n z, z.im = 0 → (f n z).im = 0) := by
  choose g t q o using exists_real_approx
  refine ⟨fun n z => g z.re n + g z.im n * Complex.I, fun z => ?_, ?_, ?_, ?_⟩
  · simpa using (t z.re).ofReal.add ((t z.im).ofReal.mul_const Complex.I)
  · intro n z
    simp [mem_QI, q]
  · intro n
    simp [o _ rfl]
  · intro n z hz
    simp [hz, o _ rfl]

lemma RealRowIn.exists_seq_good (hx : RealRowIn J c x) :
    ∃ f : ℕ → MarkRow, (∀ n, GoodRowIn J c (f n)) ∧
      ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (x i)) := by
  obtain ⟨g, t, q, o, r⟩ := exists_QI_approx
  refine ⟨fun n => Finsupp.mapRange (g n) (o n) x,
    fun n => ⟨?_, Finsupp.support_mapRange.trans hx.2⟩, fun i => t _⟩
  exact {
    cross := fun i h => congrArg (g n) (hx.1.cross h) |>.trans (o n)
    real := fun h i => r n _ (hx.1.real h i)
    divided := fun i h => congrArg (g n) (hx.1.divided h) |>.trans (o n)
    rat := fun i => q n _
  }

lemma RealWidthIn.exists_seq_psd (hw : RealWidthIn J W) (h : AllDiv J) (hp : 0 ≤ W) :
    ∃ f : ℕ → Width, (∀ n, GoodWidthIn J (f n) ∧ 0 ≤ f n) ∧
      ∀ i j, Tendsto (fun n => f n i j) atTop (𝓝 (W i j)) := by
  refine hw.psd_induction (P := fun W =>
    ∃ f : ℕ → Width, (∀ n, GoodWidthIn J (f n) ∧ 0 ≤ f n) ∧
      ∀ i j, Tendsto (fun n => f n i j) atTop (𝓝 (W i j))) hp ?_ ?_ ?_ ?_
  · exact ⟨fun _ => 0, fun _ => ⟨.zero, le_rfl⟩, fun _ _ => tendsto_const_nhds⟩
  · intro A B _ _ a _ _ b
    obtain ⟨f, hf, tf⟩ := a
    obtain ⟨g, hg, tg⟩ := b
    exact ⟨fun n => f n + g n,
      fun n => ⟨(hf n).1.add (hg n).1, add_nonneg (hf n).2 (hg n).2⟩,
      fun i j => (tf i j).add (tg i j)⟩
  · intro i hi e
    have := h hi
    simp [e] at this
  · intro c x hx
    obtain ⟨f, hf, t⟩ := hx.exists_seq_good
    refine ⟨fun n => outer (f n), fun n => ⟨(hf n).outer, outer_nonneg _⟩, fun i j => ?_⟩
    simpa only [outer_apply] using (t i).star.mul (t j)

lemma RealWidthIn.exists_seq_pd (hw : RealWidthIn J W) (h : AllDiv J) (hp : 0 ≤ W) :
    ∃ f : ℕ → Width, (∀ n, GoodWidth (f n) ∧ (f n).PD J) ∧
      ∀ i j, Tendsto (fun n => f n i j) atTop (𝓝 (W i j)) := by
  obtain ⟨f, hf, t⟩ := hw.exists_seq_psd h hp
  obtain ⟨u, _, hu, tu⟩ := exists_seq_strictAnti_tendsto (0 : ℚ)
  refine ⟨fun n => u n • projW J + f n, fun n => ?_, fun i j => ?_⟩
  · have g := ((GoodWidthIn.proj h).qsmul h (u n)).add (hf n).1
    refine ⟨g.1, PD.add_psd ?_ (hf n).1.2 (FMat.nonneg_iff.mp (hf n).2)⟩
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    exact PD.proj.smul (by exact_mod_cast hu n)
  · simpa only [FMat.add_apply, FMat.smul_apply, zero_smul, zero_add] using
      (tu.smul (tendsto_const_nhds (x := projW J i j))).add (t i j)

lemma RealWidthIn.exists_seq_good (hw : RealWidthIn J W) (h : AllDiv J) :
    ∃ f : ℕ → Width, (∀ n, GoodWidthIn J (f n)) ∧
      ∀ i j, Tendsto (fun n => f n i j) atTop (𝓝 (W i j)) := by
  obtain ⟨A, B, ha, hap, hb, hbp, rfl⟩ := hw.diff_nonneg
  obtain ⟨f, hf, tf⟩ := ha.exists_seq_psd h hap
  obtain ⟨g, hg, tg⟩ := hb.exists_seq_psd h hbp
  exact ⟨fun n => f n - g n, fun n => (hf n).1.sub (hg n).1,
    fun i j => (tf i j).sub (tg i j)⟩

variable {α : Type*} {l : Filter α}

lemma MarkRow.sum_smul_row (hx : x.support ⊆ J) :
    ∑ i ∈ J, x i • i.row = x := by
  simp only [Axis.row, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [← Finsupp.sum_of_support_subset x hx Finsupp.single (by simp), Finsupp.sum_single]

lemma Width.sum_smul_single (hw : W.On I J) :
    ∑ i ∈ I, ∑ j ∈ J, W i j • single i j (1 : ℂ) = W := by
  refine Eq.trans ?_ hw.sum_single
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ext1 k l
  rw [FMat.smul_apply, single_apply, single_apply]
  split <;> simp

section

variable [TopologicalSpace MarkRow] [ContinuousAdd MarkRow] [ContinuousSMul ℂ MarkRow]

lemma MarkRow.tendsto_entries (hx : x.support ⊆ J) {f : α → MarkRow}
    (hs : ∀ᶠ n in l, (f n).support ⊆ J)
    (ht : ∀ i ∈ J, Tendsto (fun n => f n i) l (𝓝 (x i))) :
    Tendsto f l (𝓝 x) := by
  rw [← sum_smul_row hx]
  refine Tendsto.congr' (hs.mono fun _ h => sum_smul_row h) ?_
  exact tendsto_finsetSum J fun i hi => (ht i hi).smul tendsto_const_nhds

lemma RealRowIn.mem_closure (hx : RealRowIn J c x) :
    x ∈ closure {y | GoodRowIn J c y} := by
  obtain ⟨f, hf, t⟩ := hx.exists_seq_good
  exact mem_closure_of_tendsto
    (MarkRow.tendsto_entries hx.2 (.of_forall fun n => (hf n).2) (fun i _ => t i))
    (.of_forall hf)

end

section

variable [TopologicalSpace Width] [ContinuousAdd Width] [ContinuousSMul ℂ Width]

lemma Width.tendsto_entries (hw : W.On I J) {f : α → Width}
    (hs : ∀ᶠ n in l, (f n).On I J)
    (ht : ∀ i ∈ I, ∀ j ∈ J, Tendsto (fun n => f n i j) l (𝓝 (W i j))) :
    Tendsto f l (𝓝 W) := by
  rw [← sum_smul_single hw]
  refine Tendsto.congr' (hs.mono fun _ h => sum_smul_single h) ?_
  exact tendsto_finsetSum I fun i hi => tendsto_finsetSum J fun j hj =>
    (ht i hi j hj).smul tendsto_const_nhds

lemma RealWidthIn.mem_closure_pd (hw : RealWidthIn J W) (h : AllDiv J) (hp : 0 ≤ W) :
    W ∈ closure {A | GoodWidth A ∧ A.PD J} := by
  obtain ⟨f, hf, t⟩ := hw.exists_seq_pd h hp
  exact mem_closure_of_tendsto
    (Width.tendsto_entries hw.2 (.of_forall fun n => (hf n).2.1) (fun i _ j _ => t i j))
    (.of_forall hf)

lemma RealWidthIn.mem_closure (hw : RealWidthIn J W) (h : AllDiv J) :
    W ∈ closure {A | GoodWidthIn J A} := by
  obtain ⟨f, hf, t⟩ := hw.exists_seq_good h
  exact mem_closure_of_tendsto
    (Width.tendsto_entries hw.2 (.of_forall fun n => (hf n).2) (fun i _ j _ => t i j))
    (.of_forall hf)

end

end OAI.NumberTheory.BSD
