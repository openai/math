module

public import OAI.NumberTheory.Langlands.DSeries.DSeriesPhase
public import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Aligned approximations and cutting them

An aligned family of prices sees the right limiting mass on X.
It is then aligned automatically for both pieces of any cut of X,
because their total mass drop bounds the overall drop.
-/

public section

namespace OAI.NumberTheory.Langlands.DSeries

open CategoryTheory Limits Filter Topology

variable {I : Type*} {U : UFrame I} {C : I → TriCat.{0}} (s : DSeries U C)
  {A X B Y : ∀ i, C i}

open MeasureTheory

structure Aligned (P : ∀ i, Price (C i)) (X : ∀ i, C i) : Prop where
  bulk : s.Bulk X
  fits : ∀ᶠ i in U.f, (s.d i).Fits (P i)
  mass : Tendsto (fun i => (P i).mass (X i)) U.f (𝓝 (s.mass X))

variable {P : ∀ i, Price (C i)} {p q : ℝ} {v : I → ℝ}

namespace Aligned
variable {s}

private lemma error (h : s.Aligned P X) :
    Tendsto (fun i => (s.d i).K * Real.sqrt ((P i).mass (X i) *
      ((P i).mass (X i) - (s.d i).mass (X i)))) U.f (𝓝 0) := by
  obtain ⟨k, hk⟩ := s.bddK
  have t := (h.mass.mul (h.mass.sub h.bulk.tendsto_mass)).sqrt.const_mul k
  rw [sub_self, mul_zero, Real.sqrt_zero, mul_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun i =>
    mul_nonneg (s.d i).K_nonneg (Real.sqrt_nonneg _)) ?_ t
  filter_upwards [hk] with i hi
  exact mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _)

lemma band (h : s.Aligned P X) : ∃ a b, ∀ᶠ i in U.f, (P i).Ioc a b (X i) := by
  obtain ⟨a, b, hx⟩ := h.bulk.band
  obtain ⟨k, hk⟩ := s.bddK
  refine ⟨a-k, b+k, ?_⟩
  filter_upwards [h.fits, hk, hx] with i hi ki xi
  exact (hi.disp.mono ki).ioc xi

lemma tendsto_Z (h : s.Aligned P X) : Tendsto (fun i => (P i).Z (X i)) U.f (𝓝 (s.Z X)) := by
  apply h.bulk.tendsto_Z.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) ?_ h.error
  filter_upwards [h.fits] with i hi
  rw [dist_comm, dist_eq_norm]
  exact hi.charge _

lemma tendsto_r (h : s.Aligned P X) (p : ℝ) :
    Tendsto (fun i => (P i).r p (X i)) U.f (𝓝 (s.r p X)) := by
  apply (h.bulk.tendsto_r p).congr_dist
  refine squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) ?_ h.error
  filter_upwards [h.fits] with i hi
  rw [dist_comm, Real.dist_eq]
  exact hi.test _ _

lemma tendsto_phase (h : s.Aligned P X) :
    Tendsto (fun i => (P i).phase (X i)) U.f (𝓝 (s.phase X)) :=
  let ⟨_, _, hb⟩ := h.band
  h.bulk.phaseLaw.tendsto (Eventually.of_forall fun i => (P i).phaseLaw _)
    (hb.mono fun i => (P i).ae_Icc_of_ioc) h.tendsto_r

private lemma part (h : s.Aligned P X) {a b : ℝ}
    (band : ∀ᶠ i in U.f, (P i).Ioc a b (A i))
    (mass : ∀ᶠ i in U.f, (P i).mass (A i) ≤ (P i).mass (X i))
    (drop : ∀ᶠ i in U.f, (P i).mass (A i) - (s.d i).mass (A i) ≤
      (P i).mass (X i) - (s.d i).mass (X i)) : s.Aligned P A := by
  obtain ⟨k, hk⟩ := s.bddK
  obtain ⟨l, hl⟩ := h.mass.isBoundedUnder_le
  have ha : s.Bulk A := by
    refine ⟨⟨a-k, b+k, ?_⟩, ⟨l, ?_⟩⟩
    · filter_upwards [h.fits, hk, band] with i hi ki bi
      exact (hi.disp.symm.mono ki).ioc bi
    · filter_upwards [h.fits, mass, hl] with i hi mi li
      exact (hi.mass _).trans (mi.trans li)
  have t := ha.tendsto_mass.add (h.mass.sub h.bulk.tendsto_mass)
  rw [sub_self, add_zero] at t
  refine ⟨ha, h.fits, tendsto_of_tendsto_of_tendsto_of_le_of_le' ha.tendsto_mass t
    (h.fits.mono fun i hi => hi.mass _) ?_⟩
  filter_upwards [drop] with i di
  linarith

lemma split (h : s.Aligned P X)
    (t : ∀ᶠ i in U.f, (P i).IsCut (v i) (A i) (X i) (B i)) :
    s.Aligned P A ∧ s.Aligned P B := by
  obtain ⟨a, b, hb⟩ := h.band
  refine ⟨h.part (a := a) (b := b) ?_ ?_ ?_, h.part (a := a) (b := b) ?_ ?_ ?_⟩
  · filter_upwards [t, hb] with i ti bi
    exact ⟨(ti.high_of_high bi.1).1, (ti.low_of_low bi.2).1⟩
  · filter_upwards [t] with i ti
    rw [(P i).mass_split ti]
    exact le_add_of_nonneg_right ((P i).mass_nonneg _)
  · filter_upwards [t, h.fits] with i ti hi
    rw [(P i).mass_split ti]
    linarith [hi.mass (B i), (s.d i).mass_triangle ti.ext]
  · filter_upwards [t, hb] with i ti bi
    exact ⟨(ti.high_of_high bi.1).2, (ti.low_of_low bi.2).2⟩
  · filter_upwards [t] with i ti
    rw [(P i).mass_split ti]
    exact le_add_of_nonneg_left ((P i).mass_nonneg _)
  · filter_upwards [t, h.fits] with i ti hi
    rw [(P i).mass_split ti]
    linarith [hi.mass (A i), (s.d i).mass_triangle ti.ext]

lemma τ_split (h : s.Aligned P X)
    (t : ∀ᶠ i in U.f, (P i).IsCut (v i) (A i) (X i) (B i)) :
    s.τ X = s.τ A + s.τ B := by
  obtain ⟨ha, hb⟩ := h.split t
  refine h.bulk.phaseLaw.unique (ha.bulk.phaseLaw.add hb.bulk.phaseLaw) ?_
  intro p
  exact tendsto_nhds_unique_of_eventuallyEq (h.tendsto_r p)
    ((ha.tendsto_r p).add (hb.tendsto_r p))
    (t.mono fun i ti => (P i).r_split p ti)

lemma upper (h : s.Aligned P X) (v : I → ℝ) :
    s.Aligned P (fun i => (P i).upper (v i) (X i)) :=
  (h.split (Eventually.of_forall fun i => (P i).cut (v i) (X i))).1

lemma lower (h : s.Aligned P X) (v : I → ℝ) :
    s.Aligned P (fun i => (P i).lower (v i) (X i)) :=
  (h.split (Eventually.of_forall fun i => (P i).cut (v i) (X i))).2

lemma ge_of_ge (h : s.Aligned P X) (hv : Tendsto v U.f (𝓝 p))
    (hx : ∀ᶠ i in U.f, (P i).Ge (v i) (X i)) : s.Ge p X := by
  rw [h.bulk.ge_iff_r]
  intro q hq
  refine tendsto_nhds_unique_of_eventuallyEq (h.tendsto_r q) tendsto_const_nhds ?_
  filter_upwards [hx, hv.eventually (lt_mem_nhds hq)] with i hi vi
  exact (P i).ge_iff_r.mp hi q vi

lemma low_of_low (h : s.Aligned P X) (hv : Tendsto v U.f (𝓝 p))
    (hx : ∀ᶠ i in U.f, (P i).Low (v i) (X i)) : s.Low p X := by
  rw [h.bulk.low_iff_r]
  intro q hq
  refine tendsto_nhds_unique_of_eventuallyEq (h.tendsto_r q) tendsto_const_nhds ?_
  filter_upwards [hx, hv.eventually (gt_mem_nhds hq)] with i hi vi
  exact (P i).low_iff_r.mp hi q vi

lemma ge_upper (h : s.Aligned P X) (hv : Tendsto v U.f (𝓝 p)) :
    s.Ge p (fun i => (P i).upper (v i) (X i)) :=
  (h.upper v).ge_of_ge hv
    (Eventually.of_forall fun i => (P i).high_ge ((P i).upper_high _ _))

lemma low_lower (h : s.Aligned P X) (hv : Tendsto v U.f (𝓝 p)) :
    s.Low p (fun i => (P i).lower (v i) (X i)) :=
  (h.lower v).low_of_low hv (Eventually.of_forall fun i => (P i).lower_low _ _)

private lemma neg_disjoint (hx : s.Bulk X) (hi : s.High p X) (lo : s.Low p X) : s.Neg X := by
  rw [hx.neg_iff_τ]
  by_contra hz
  have : NeZero (s.τ X) := ⟨hz⟩
  obtain ⟨x, hx, lx⟩ := (Eventually.and hi lo).exists
  exact hx.not_ge lx

lemma neg_lower (h : s.Aligned P X) (hv : Tendsto v U.f (𝓝 p)) (hx : s.High p X) :
    s.Neg (fun i => (P i).lower (v i) (X i)) := by
  refine neg_disjoint (h.lower v).bulk ?_ (h.low_lower hv)
  rw [High, h.τ_split (Eventually.of_forall fun i => (P i).cut (v i) (X i)),
    ae_add_measure_iff] at hx
  exact hx.2

lemma neg_upper (h : s.Aligned P X) (hx : s.Low p X)
    (hi : s.High p (fun i => (P i).upper (v i) (X i))) :
    s.Neg (fun i => (P i).upper (v i) (X i)) := by
  apply neg_disjoint (h.upper v).bulk hi
  rw [Low, h.τ_split (Eventually.of_forall fun i => (P i).cut (v i) (X i)),
    ae_add_measure_iff] at hx
  exact hx.1

lemma neg_upper_of_lt (h : s.Aligned P X) (hv : Tendsto v U.f (𝓝 p))
    (hx : s.Low q X) (lt : q < p) :
    s.Neg (fun i => (P i).upper (v i) (X i)) :=
  h.neg_upper hx ((s.ge_iff.mp (h.ge_upper hv)) q lt)

lemma mass_zero (h : s.Aligned P X) (n : s.Neg X) :
    Tendsto (fun i => (P i).mass (X i)) U.f (𝓝 0) := by
  simpa [h.bulk.neg_iff.mp n] using h.mass

end Aligned

lemma aligned_of_le {ε : I → ℝ} (hε : Tendsto ε U.f (𝓝 0)) (hx : s.Bulk X)
    (hf : ∀ᶠ i in U.f, (s.d i).Fits (P i))
    (hm : ∀ᶠ i in U.f, (P i).mass (X i) ≤ (s.d i).mass (X i) + ε i) : s.Aligned P X := by
  have t := hx.tendsto_mass.add hε
  rw [add_zero] at t
  exact ⟨hx, hf, tendsto_of_tendsto_of_tendsto_of_le_of_le' hx.tendsto_mass t
    (hf.mono fun _ hi => hi.mass _) hm⟩

lemma aligned_now (hx : (now U C P).Bulk X) : (now U C P).Aligned P X :=
  ⟨hx, Eventually.of_forall fun i => (P i).fits_delay, hx.tendsto_mass⟩

variable [U.CI]

lemma exists_pos (U : UFrame I) [U.CI] : ∃ ε : I → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε U.f (𝓝 0) :=
  let ⟨g, hg⟩ := UFrame.CI.exists_tendsto U
  let ⟨u, _, hu, ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  ⟨u ∘ g, fun _ => hu _, ht.comp hg⟩

lemma exists_aligned_good {good : ∀ i, Price (C i) → Prop}
    (hg : ∀ᶠ i in U.f, (s.d i).Approx (good i))
    {S : Set (∀ i, C i)} (hf : S.Finite) (hS : ∀ X ∈ S, s.Bulk X) :
    ∃ P : ∀ i, Price (C i), (∀ᶠ i in U.f, good i (P i)) ∧ ∀ X ∈ S, s.Aligned P X := by
  obtain ⟨ε, hε, ht⟩ := exists_pos U
  have : ∀ i, Nonempty (Price (C i)) := fun i => ⟨(s.d i).base⟩
  obtain ⟨P, hP⟩ := U.eventually_exists.mp (hg.mono fun i hi =>
    hi _ (hf.image fun x => x i) (hε i))
  refine ⟨P, hP.mono fun _ hi => hi.1, fun X hx => ?_⟩
  exact s.aligned_of_le ht (hS X hx) (hP.mono fun _ hi => hi.2.1)
    (hP.mono fun _ hi => hi.2.2 _ ⟨X, hx, rfl⟩)

lemma exists_aligned {S : Set (∀ i, C i)} (hf : S.Finite) (hS : ∀ X ∈ S, s.Bulk X) :
    ∃ P, ∀ X ∈ S, s.Aligned P X :=
  let ⟨P, _, h⟩ := s.exists_aligned_good (Eventually.of_forall fun i => (s.d i).approx) hf hS
  ⟨P, h⟩

lemma Bulk.exists_aligned {s : DSeries U C} (hx : s.Bulk X) : ∃ P, s.Aligned P X :=
  let ⟨P, h⟩ := s.exists_aligned (Set.finite_singleton X) (by simpa)
  ⟨P, h X rfl⟩

end OAI.NumberTheory.Langlands.DSeries
