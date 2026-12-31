module

public import OAI.Analysis.Langlands.Age.Laws

/-!
# Cuts in pitch and compact support
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Multiplicative
open scoped Topology

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {f g : Age G} {I J : Set ℝ}

theorem inPitch_iff_sig :
    f.InPitch I ↔ ∀ z, z.1.toAdd ∉ I → f.sig z = 0 := by
  unfold InPitch
  simp [sig_apply, (rt_pos _).ne']

namespace InPitch

theorem sig (h : f.InPitch I) : ∀ z, z.1.toAdd ∉ I → f.sig z = 0 :=
  inPitch_iff_sig.mp h

theorem mono (h : f.InPitch I) (hI : I ⊆ J) : f.InPitch J :=
  fun z hz => h z (mt (@hI _) hz)

theorem of_abs_le (h : f.InPitch I) (hg : |g| ≤ |f|) : g.InPitch I := by
  intro z hz
  simpa [h z hz] using le_iff.mp hg z

theorem of_le (h : f.InPitch I) (h0 : 0 ≤ g) (hg : g ≤ f) : g.InPitch I :=
  h.of_abs_le <| (abs_of_nonneg h0).trans_le (hg.trans (le_abs_self _))

theorem compact (h : f.InPitch I) (hb : Bornology.IsBounded I) : f.Compact := by
  obtain ⟨a, ha⟩ := hb.bddBelow
  obtain ⟨b, hb⟩ := hb.bddAbove
  exact ⟨max (-a) b, h.mono fun _ hx => ⟨(neg_le.mpr (le_max_left ..)).trans (ha hx),
    (hb hx).trans (le_max_right ..)⟩⟩

theorem zero : (0 : Age G).InPitch I := fun _ _ => rfl

theorem add (hf : f.InPitch I) (hg : g.InPitch I) : (f + g).InPitch I :=
  fun z hz => by simp [hf z hz, hg z hz]

theorem sub (hf : f.InPitch I) (hg : g.InPitch I) : (f - g).InPitch I :=
  fun z hz => by simp [hf z hz, hg z hz]

theorem smul (hf : f.InPitch I) (c : ℝ) : (c • f).InPitch I :=
  fun z hz => by simp [hf z hz]

theorem neg (hf : f.InPitch I) : (-f).InPitch I := fun z hz => by simp [hf z hz]
theorem abs (hf : f.InPitch I) : (|f|).InPitch I := fun z hz => by simp [hf z hz]

theorem sup (hf : f.InPitch I) (hg : g.InPitch I) : (f ⊔ g).InPitch I :=
  fun z hz => by simp [hf z hz, hg z hz]

theorem inf (hf : f.InPitch I) (hg : g.InPitch I) : (f ⊓ g).InPitch I :=
  fun z hz => by simp [hf z hz, hg z hz]

theorem check (h : f.InPitch I) : f.check.InPitch ((- ·) ⁻¹' I) :=
  fun z hz => by rw [check_apply, h z⁻¹ hz, mul_zero]

theorem left (h : f.InPitch I) (a : TimeGroup G) :
    (f.left a).InPitch ((-a.1.toAdd + ·) ⁻¹' I) :=
  fun z hz => by rw [left_apply, h (a⁻¹ * z) hz, mul_zero]

theorem slide (h : f.InPitch I) (t : ℝ) :
    (f.slide t).InPitch ((-t + ·) ⁻¹' I) := h.left _

theorem cut_eq (h : f.InPitch I) (hI : I.OrdConnected) : f.cut I = f := by
  ext z
  rw [cut_apply _ hI]
  split
  · rfl
  · exact (h _ ‹_›).symm

end InPitch

theorem InPitch.slide_Ioc {a b : ℝ} (h : f.InPitch (Ioc a b)) (t : ℝ) :
    (f.slide t).InPitch (Ioc (t+a) (t+b)) := by
  apply (h.slide t).mono
  intro _ hx
  obtain ⟨ha, hb⟩ := mem_Ioc.mp (mem_preimage.mp hx)
  exact ⟨by linarith, by linarith⟩

namespace Compact

theorem joint (hf : f.Compact) (hg : g.Compact) :
    ∃ r, f.InPitch (Icc (-r) r) ∧ g.InPitch (Icc (-r) r) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨max a b, ha.mono (Icc_subset_Icc (neg_le_neg (le_max_left ..)) (le_max_left ..)),
    hb.mono (Icc_subset_Icc (neg_le_neg (le_max_right ..)) (le_max_right ..))⟩

theorem of_abs_le (h : f.Compact) (hg : |g| ≤ |f|) : g.Compact :=
  h.imp fun _ hf => hf.of_abs_le hg

theorem of_le (h : f.Compact) (h0 : 0 ≤ g) (hg : g ≤ f) : g.Compact :=
  h.imp fun _ hf => hf.of_le h0 hg

theorem zero : (0 : Age G).Compact := ⟨0, InPitch.zero⟩
theorem neg (h : f.Compact) : (-f).Compact := h.imp fun _ hf => hf.neg

theorem abs (h : f.Compact) : (|f|).Compact := h.imp fun _ hf => hf.abs
theorem smul (h : f.Compact) (c : ℝ) : (c • f).Compact := h.imp fun _ hf => hf.smul c

theorem add (hf : f.Compact) (hg : g.Compact) : (f + g).Compact :=
  (hf.joint hg).imp fun _ h => h.1.add h.2
theorem sub (hf : f.Compact) (hg : g.Compact) : (f - g).Compact :=
  (hf.joint hg).imp fun _ h => h.1.sub h.2
theorem sup (hf : f.Compact) (hg : g.Compact) : (f ⊔ g).Compact :=
  (hf.joint hg).imp fun _ h => h.1.sup h.2
theorem inf (hf : f.Compact) (hg : g.Compact) : (f ⊓ g).Compact :=
  (hf.joint hg).imp fun _ h => h.1.inf h.2

theorem check (h : f.Compact) : f.check.Compact := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ha.check.mono fun _ hx => ?_⟩
  obtain ⟨hb, hc⟩ := mem_Icc.mp (mem_preimage.mp hx)
  exact ⟨by linarith, by linarith⟩

theorem left (h : f.Compact) (a : TimeGroup G) : (f.left a).Compact := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b + |a.1.toAdd|, (hb.left a).mono fun _ hx => ?_⟩
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp (mem_preimage.mp hx)
  exact ⟨by linarith [neg_le_abs a.1.toAdd], by linarith [le_abs_self a.1.toAdd]⟩

theorem slide (h : f.Compact) (t : ℝ) : (f.slide t).Compact := h.left _
theorem right (h : f.Compact) (a : TimeGroup G) : (f.right a).Compact := by
  rw [← check_check (f.right _), right_check]
  exact (h.check.left _).check

theorem cut (h : f.Compact) (I : Set ℝ) : (f.cut I).Compact :=
  h.of_abs_le (abs_cut_le f I)

end Compact

theorem compact_box (c a b : ℝ) : (box (G := G) c a b).Compact :=
  (box_inPitch c a b).compact (isCompact_Icc.isBounded.subset Ioc_subset_Icc_self)

/-- Pitch majorant on a bounded interval. -/
theorem InPitch.packet {a b} (h : f.InPitch (Ioc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ |f| ≤ C • box 0 a b := by
  obtain ⟨C, hC, hf⟩ := f.regular.bounded
  refine ⟨C, hC, sig_le_sig.mp (fun z => ?_)⟩
  simp only [sig_abs, sig_smul, Pi.smul_apply, sig_box, zero_mul,
    Real.exp_zero, smul_eq_mul]
  change |f.sig z| ≤ _
  split
  · simpa using hf z
  · simp [h.sig z ‹_›]

/-- Decompose compact f into short pieces, with optional left edge. -/
theorem Compact.pieces_from (hf : f.Compact) {a δ : ℝ} (ha : f.InPitch (Ioi a)) (hδ : 0 < δ) :
    ∃ n : ℕ, f = ∑ k ∈ Finset.range n,
      f.cut (Ioc (a + k * δ) (a + k * δ + δ)) := by
  have stripe (n : ℕ) : (∑ k ∈ Finset.range n, f.cut (Ioc (a + k * δ) (a + k * δ + δ))) =
      f.cut (Ioc a (a + n * δ)) := by
    induction n with
    | zero =>
      ext z
      rw [cut_apply _ ordConnected_Ioc]
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      ext z
      rw [add_apply]
      simp only [cut_apply _ ordConnected_Ioc]
      set b := a + n * δ
      have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
      have hbc : b ≤ b + δ := by linarith
      rcases le_or_gt z.1.toAdd b with hx|hx
      · simp [mem_Ioc, hx, hx.trans hbc, not_lt.mpr hx]
      · simp [mem_Ioc, hx, not_le.mpr hx, hab.trans_lt hx]
  obtain ⟨r, hr⟩ := hf
  obtain ⟨n, hn⟩ := exists_nat_gt ((r-a)/δ)
  refine ⟨n, ?_⟩
  rw [stripe]
  symm
  apply InPitch.cut_eq _ ordConnected_Ioc
  intro z hz
  by_cases hx : a < z.1.toAdd
  · exact hr _ fun h => hz ⟨hx, h.2.trans (by rw [div_lt_iff₀ hδ] at hn; linarith)⟩
  · exact ha _ hx

theorem Compact.pieces (hf : f.Compact) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (a : ℝ), f = ∑ k ∈ Finset.range n,
      f.cut (Ioc (a + k * δ) (a + k * δ + δ)) := by
  obtain ⟨r, hr⟩ := id hf
  have : f.InPitch (Ioi (-r-1)) := hr.mono fun _ h =>
    mem_Ioi.mpr ((show -r-1 < -r by linarith).trans_le h.1)
  obtain ⟨n, hn⟩ := hf.pieces_from this hδ
  exact ⟨n, _, hn⟩

end OAI.Analysis.Langlands.Age
