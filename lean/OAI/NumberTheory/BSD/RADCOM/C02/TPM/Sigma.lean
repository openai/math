module

public import OAI.NumberTheory.RankCircuits.Mean
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Disintegration of means

All expectations total as in RC.Mean; order respected only on bounded
functions. `Typical.disintegration` lifts limits of means on the fibers of
a family of sets, to a mean on ultralimits supported on every full-measure
event.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits
open Filter Set Topology

namespace OAI.NumberTheory.BSD.RADCOM.TPM

lemma lim_abs {I : Type*} (u : Ultrafilter I) {g : I → ℝ} {C : ℝ}
    (h : ∀ᶠ i in u.toFilter, |g i| ≤ C) :
    Tendsto g u (𝓝 (limUnder u.toFilter g)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds
    (u.map g) (le_principal_iff.mpr (h.mono fun _ hi => abs_le.mp hi))
  exact tendsto_nhds_limUnder ⟨x,hx⟩

variable {T : Type*} {P : T → Type*}

def Controlled (u : Ultrafilter T) (g : Sigma P → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ t in u.toFilter, ∀ p, |g ⟨t,p⟩| ≤ C

structure Typical (u : Ultrafilter T) (μ : ∀ t, Mean (P t)) where
  f : Ultrafilter (Sigma P)
  fst : f.map Sigma.fst = u
  nonnull (A : Set (Sigma P)) (hA : A ∈ f) :
    0 < limUnder u.toFilter (fun t => (μ t).avg (fun p =>
      A.indicator (fun _ => (1:ℝ)) ⟨t,p⟩))

variable {u : Ultrafilter T} {μ : ∀ t, Mean (P t)} {g h : Sigma P → ℝ}

lemma Typical.tendsto_u (s : Typical u μ) :
    Tendsto Sigma.fst s.f.toFilter u.toFilter := by
  change (s.f.map Sigma.fst).toFilter ≤ _
  rw [s.fst]

namespace Controlled

lemma const (c : ℝ) : Controlled u (fun _ : Sigma P => c) :=
  ⟨_, .of_forall fun _ _ => le_rfl⟩

lemma of_bounded (hg : Mean.Bounded g) : Controlled u g := by
  obtain ⟨C,hC⟩ := hg
  exact ⟨C, .of_forall fun _ _ => hC _⟩

lemma bounded (hg : Controlled u g) :
    ∀ᶠ t in u.toFilter, Mean.Bounded (fun p => g ⟨t,p⟩) := by
  obtain ⟨C,hC⟩ := hg
  exact hC.mono fun _ ht => ⟨C,ht⟩

lemma add (hg : Controlled u g) (hh : Controlled u h) :
    Controlled u (fun i => g i + h i) := by
  obtain ⟨C,hC⟩ := hg
  obtain ⟨D,hD⟩ := hh
  exact ⟨C+D, (hC.and hD).mono fun _ ht _ =>
    (abs_add_le ..).trans (add_le_add (ht.1 _) (ht.2 _))⟩

lemma neg (hg : Controlled u g) : Controlled u (fun i => -g i) := by
  simpa only [Controlled, abs_neg]

lemma sub (hg : Controlled u g) (hh : Controlled u h) :
    Controlled u (fun i => g i - h i) := by
  simpa only [sub_eq_add_neg] using hg.add hh.neg

lemma tendsto_mean (hg : Controlled u g) (μ : ∀ t, Mean (P t)) :
    Tendsto (fun t => (μ t).avg (fun p => g ⟨t,p⟩)) u
      (𝓝 (limUnder u.toFilter (fun t => (μ t).avg (fun p => g ⟨t,p⟩)))) := by
  obtain ⟨C,hC⟩ := hg
  apply lim_abs _ (C := C)
  exact hC.mono fun t ht => abs_le.mpr
    ⟨(μ t).ge_const ⟨C,ht⟩ fun p => (abs_le.mp (ht p)).1,
     (μ t).le_const ⟨C,ht⟩ fun p => (abs_le.mp (ht p)).2⟩

lemma tendsto (hg : Controlled u g) (s : Typical u μ) :
    Tendsto g s.f (𝓝 (limUnder s.f.toFilter g)) := by
  obtain ⟨C,hC⟩ := hg
  exact lim_abs _ ((s.tendsto_u.eventually hC).mono fun i hi => hi i.2)

lemma lim_bounded (hg : Controlled u g) (μ : ∀ t, Mean (P t)) :
    Mean.Bounded (fun s : Typical u μ => limUnder s.f.toFilter g) := by
  obtain ⟨C,hC⟩ := hg
  exact ⟨C, fun s => le_of_tendsto ((Controlled.tendsto ⟨C,hC⟩ s).abs)
    ((s.tendsto_u.eventually hC).mono fun i hi => hi i.2)⟩

end Controlled

namespace Typical

private def ind (A : Set (Sigma P)) : Sigma P → ℝ :=
  A.indicator (fun _ => 1)

private lemma ibdd (A : Set (Sigma P)) : Mean.Bounded (ind A) :=
  ⟨1, fun i => by by_cases hi : i ∈ A <;> simp [ind, hi]⟩

lemma tendsto_zero (s : Typical u μ)
    (hb : ∀ᶠ t in u.toFilter, Mean.Bounded (fun p => g ⟨t,p⟩))
    (hn : ∀ᶠ t in u.toFilter, ∀ p, 0 ≤ g ⟨t,p⟩)
    (hz : Tendsto (fun t => (μ t).avg (fun p => g ⟨t,p⟩)) u (𝓝 0)) :
    Tendsto g s.f (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun a ha => (s.tendsto_u.eventually hn).mono fun i hi => ha.trans_le (hi i.2), ?_⟩
  intro ε hε
  by_contra hf
  let A := {i | ¬ g i < ε}
  have hp := s.nonnull A (Ultrafilter.compl_mem_iff_notMem.mpr hf)
  have hc := Controlled.of_bounded (u := u) (ibdd A)
  refine (mul_pos hε hp).not_ge (le_of_tendsto_of_tendsto
    ((hc.tendsto_mean μ).const_mul ε) hz ?_)
  filter_upwards [hb, hn, hc.bounded] with t hb' hn' hc'
  rw [← Mean.const_mul]
  refine (μ t).mono (hc'.const_mul ε) hb' fun p => ?_
  by_cases hi : (⟨t,p⟩ : Sigma P) ∈ A
  · simpa [ind, hi] using (not_lt.mp hi)
  · simpa [ind, hi] using hn' p

variable (u μ)

private def prob (A : Set (Sigma P)) : ℝ :=
  limUnder u.toFilter (fun t => (μ t).avg (fun p => ind A ⟨t,p⟩))

private lemma prob_lim (A : Set (Sigma P)) :
    Tendsto (fun t => (μ t).avg (fun p => ind A ⟨t,p⟩)) u (𝓝 (prob u μ A)) :=
  (Controlled.of_bounded (ibdd A)).tendsto_mean μ

private lemma prob_zero (A : Set (Sigma P))
    (h : ∀ᶠ t in u.toFilter, ∀ p, (⟨t,p⟩ : Sigma P) ∉ A) :
    prob u μ A = 0 := by
  refine tendsto_nhds_unique (prob_lim ..) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with t ht
  simp [ind, ht]

private lemma ib (A : Set (Sigma P)) (t : T) : Mean.Bounded (fun p => ind A ⟨t,p⟩) :=
  (ibdd A).comp _

private def full : Filter (Sigma P) where
  sets := {A | prob u μ (Aᶜ) ≤ 0}
  univ_sets := (prob_zero u μ univᶜ (.of_forall fun _ _ h => h trivial)).le
  sets_of_superset {A B} hA h := le_trans (le_of_tendsto_of_tendsto'
    (prob_lim u μ Bᶜ) (prob_lim u μ Aᶜ) fun t =>
      (μ t).mono (ib ..) (ib ..) fun p => by
        generalize (⟨t,p⟩ : Sigma P) = i
        by_cases ha : i ∈ A
        · simp [ind, ha, h ha]
        · by_cases hb : i ∈ B <;> simp [ind, ha, hb]) hA
  inter_sets {A B} hA hB := le_trans (le_of_tendsto_of_tendsto'
    (prob_lim u μ (A ∩ B)ᶜ) ((prob_lim u μ Aᶜ).add (prob_lim u μ Bᶜ)) fun t => by
      rw [← Mean.add]
      refine (μ t).mono (ib ..) ((ib ..).add (ib ..)) ?_
      intro p
      generalize (⟨t,p⟩ : Sigma P) = i
      by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ind, ha, hb])
    (add_nonpos hA hB)

private def of_full (w : Ultrafilter (Sigma P)) (hw : w.toFilter ≤ full u μ) :
    Typical u μ where
  f := w
  fst := by
    apply Ultrafilter.coe_le_coe.mp
    intro A hA
    refine hw ((prob_zero _ _ (Sigma.fst ⁻¹' A)ᶜ ?_).le)
    exact (show ∀ᶠ t in u.toFilter, t ∈ A from hA).mono fun _ ht _ h => h ht
  nonnull A hA := by
    by_contra! h
    exact Ultrafilter.compl_mem_iff_notMem.mp (hw
      (show prob u μ Aᶜᶜ ≤ 0 by rw [compl_compl]; exact h)) hA

lemma mean_le_of_lim_le (hg : Controlled u g) {b : ℝ}
    (h : ∀ s : Typical u μ, limUnder s.f.toFilter g ≤ b) :
    limUnder u.toFilter (fun t => (μ t).avg (fun p => g ⟨t,p⟩)) ≤ b := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  let A := {i | g i < r}
  have hA : A ∈ full u μ := mem_iff_ultrafilter.mpr fun w hw =>
    (hg.tendsto (of_full u μ w hw)).eventually (gt_mem_nhds ((h _).trans_lt hr))
  obtain ⟨C,hC⟩ := hg
  let M := |C - r|
  calc
    _ ≤ r + M * prob u μ Aᶜ := le_of_tendsto_of_tendsto
      (Controlled.tendsto_mean ⟨C,hC⟩ μ)
      (tendsto_const_nhds.add ((prob_lim ..).const_mul M))
      (hC.mono fun t ht => by
        dsimp only
        rw [← Mean.const_mul, ← (μ t).const r, ← Mean.add]
        refine (μ t).mono ⟨C,ht⟩ ((Mean.Bounded.const r).add ((ib ..).const_mul M)) ?_
        intro p
        by_cases hi : (⟨t,p⟩ : Sigma P) ∈ A
        · simpa [ind, hi] using (show g ⟨t,p⟩ < r from hi).le
        · simp only [ind, indicator_of_mem (show (⟨t,p⟩ : Sigma P) ∈ Aᶜ from hi), mul_one]
          exact (abs_le.mp (ht p)).2.trans (sub_le_iff_le_add'.mp (le_abs_self _)))
    _ ≤ r := add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hA)

theorem disintegration :
    ∃ m : Mean (Typical u μ), ∀ g, Controlled u g →
      Tendsto (fun t => (μ t).avg (fun p => g ⟨t,p⟩)) u
        (𝓝 (m.avg (fun s => limUnder s.f.toFilter g))) := by
  let Test (φ : Typical u μ → ℝ) : Prop :=
    ∃ g : Sigma P → ℝ, Controlled u g ∧
      Tendsto (fun t => (μ t).avg (fun p => g ⟨t,p⟩)) u (𝓝 0) ∧
      ∀ s : Typical u μ, Tendsto g s.f (𝓝 (φ s))
  obtain ⟨m,hm⟩ := Mean.exists_by_tests Test
    ⟨_, .const 0, by simp, fun _ => tendsto_const_nhds⟩
    (by
      rintro _ _ ⟨_,hg,hg₀,lg⟩ ⟨_,hh,hh₀,lh⟩
      exact ⟨_, hg.add hh, by simpa using hg₀.add hh₀, fun s => (lg s).add (lh s)⟩)
    (by
      rintro _ ⟨_,hg,hg₀,lg⟩ b hb
      rw [← hg₀.limUnder_eq]
      exact mean_le_of_lim_le u μ hg fun s => (lg s).limUnder_eq.trans_le (hb s))
  have zero φ (h : Test φ) (hb : Mean.Bounded φ) : m.avg φ = 0 := by
    refine le_antisymm (neg_nonneg.mp ?_) (hm φ h hb)
    obtain ⟨_,hg,hg₀,lg⟩ := h
    rw [← m.neg]
    exact hm _ ⟨_, hg.neg, by simpa using hg₀.neg, fun s => (lg s).neg⟩ hb.neg
  refine ⟨m, fun g hg => ?_⟩
  let b := limUnder u.toFilter (fun t => (μ t).avg (fun p => g ⟨t,p⟩))
  have h : Test (fun s => limUnder s.f.toFilter g - b) :=
    ⟨_, hg.sub (.const b), by simpa [b] using (hg.tendsto_mean μ).sub (tendsto_const_nhds (x := b)),
      fun s => (hg.tendsto s).sub (tendsto_const_nhds (x := b))⟩
  have z := zero _ h ((hg.lim_bounded μ).sub (.const _))
  rw [m.sub, m.const, sub_eq_zero] at z
  rw [z]
  exact hg.tendsto_mean μ

end Typical
end OAI.NumberTheory.BSD.RADCOM.TPM
