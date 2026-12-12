module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Dirichlet
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# API for the analytic interface

Linearity, uniqueness, conjugation symmetry and locally finite support
of the residue functions.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues

open Complex Filter
open scoped Topology ComplexConjugate

variable {w w' : Nat.Primes → ℂ} {r r' : ℂ → ℂ}

public lemma zero : HasResidues (fun _ => 0) (fun _ => 0) :=
  ⟨0, fun z _ => by simp [analyticAt_const], fun z _ => by simp⟩

public lemma add (h : HasResidues w r) (h' : HasResidues w' r') :
    HasResidues (fun p => w p + w' p) (fun z => r z + r' z) := by
  obtain ⟨F, ha, hs⟩ := h
  obtain ⟨F', ha', hs'⟩ := h'
  refine ⟨fun z => F z + F' z, fun z hz => ?_, fun z hz => ?_⟩
  · apply ((ha z hz).add (ha' z hz)).congr
    exact Eventually.of_forall fun s => by simp only [Pi.add_apply]; ring
  · exact ⟨by simp [(hs z hz).1, (hs' z hz).1],
      by simpa [add_mul] using (hs z hz).2.add (hs' z hz).2⟩

public lemma mul (h : HasResidues w r) (c : ℂ) :
    HasResidues (fun p => c * w p) (fun z => c * r z) := by
  obtain ⟨F, ha, hs⟩ := h
  refine ⟨fun z => c * F z, fun z hz => ?_, fun z hz => ?_⟩
  · apply (analyticAt_const (v := c) |>.mul (ha z hz)).congr
    exact Eventually.of_forall fun s => by simp only [Pi.mul_apply]; ring
  · exact ⟨by simp [(hs z hz).1],
      by simpa [mul_assoc] using (hs z hz).2.mul_left c⟩

public lemma sum {ι : Type*} {t : Finset ι} {w : ι → Nat.Primes → ℂ} {r : ι → ℂ → ℂ}
    (h : ∀ i ∈ t, HasResidues (w i) (r i)) :
    HasResidues (fun p => ∑ i ∈ t, w i p) (fun z => ∑ i ∈ t, r i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Changing finitely many coefficients adds an entire function. -/
public lemma congr_cofinite (h : HasResidues w r) (he : w =ᶠ[cofinite] w') :
    HasResidues w' r := by
  classical
  suffices HasResidues (fun p => w' p - w p) (fun _ => 0) by
    simpa using this.add h
  have hb : {p | w p ≠ w' p}.Finite := he
  let F (z : ℂ) := ∑ p ∈ hb.toFinset,
    (w' p - w p) * Complex.exp ((1 - z) * ↑(Real.log p.val))
  refine ⟨F, fun z _ => ?_, fun z _ => ⟨rfl, hasSum_sum_of_ne_finset_zero ?_⟩⟩
  · simp only [zero_div, sub_zero]
    unfold F
    fun_prop
  · intro p hp
    have : w p = w' p := by simpa using hp
    simp [this]

public lemma tendsto_residue {F : ℂ → ℂ} {z c : ℂ}
    (h : AnalyticAt ℂ (fun s => F s - c / (s - z)) z) :
    Tendsto (fun s => (s - z) * F s) (𝓝[≠] z) (𝓝 c) := by
  have h' : Tendsto (fun s => (s - z) * (F s - c / (s - z)) + c) (𝓝 z) (𝓝 c) := by
    simpa using ((tendsto_id.sub_const z).mul h.continuousAt).add_const c
  refine (h'.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ z)
  field_simp [sub_ne_zero.mpr hs]
  ring

lemma meromorphic {F : ℂ → ℂ} {z c : ℂ}
    (h : AnalyticAt ℂ (fun s => F s - c / (s - z)) z) :
    MeromorphicAt F z := by
  have : MeromorphicAt (fun s => c / (s - z)) z := by fun_prop
  simpa [Pi.add_def] using h.meromorphicAt.add this

public lemma unique (h : HasResidues w r) (h' : HasResidues w r')
    {z : ℂ} (hz : 1 / 2 < z.re) :
    r z = r' z := by
  obtain ⟨F, ha, hs⟩ := h
  obtain ⟨F', ha', hs'⟩ := h'
  have hm : MeromorphicOn (F - F') {z : ℂ | 1 / 2 < z.re} :=
    fun z hz => (meromorphic (ha z hz)).sub (meromorphic (ha' z hz))
  have he : meromorphicOrderAt (F - F') 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with s h
    exact sub_eq_zero.mpr ((hs s h).2.unique (hs' s h).2)
  have hz' : meromorphicOrderAt (F - F') z = ⊤ := by
    by_contra hz'
    exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_re_gt _).isPreconnected hz (by norm_num) hz' he
  refine tendsto_nhds_unique ((tendsto_residue (ha z hz)).congr' ?_)
    (tendsto_residue (ha' z hz))
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hz'] with s h
  exact congrArg ((s - z) * ·) (sub_eq_zero.mp h)

/-- Finitely many poles in any compact part of the half-plane. -/
public lemma finite (h : HasResidues w r) {s : Set ℂ}
    (hs : IsCompact s) (hRe : ∀ z ∈ s, 1 / 2 < z.re) :
    (s ∩ Function.support r).Finite := by
  obtain ⟨F, ha, -⟩ := h
  have hm : MeromorphicOn F s := fun z hz => meromorphic (ha z (hRe z hz))
  refine (hs.finite_sdiff_of_mem_codiscreteWithin hm.analyticAt_mem_codiscreteWithin).subset ?_
  rintro z ⟨hz, hr⟩
  refine ⟨hz, fun han => hr ?_⟩
  exact tendsto_nhds_unique (tendsto_residue (ha z (hRe z hz)))
    (tendsto_residue (by simpa using han))

lemma conjugate (h : HasResidues w r) :
    HasResidues (fun p => conj (w p)) (fun z => conj (r (conj z))) := by
  obtain ⟨F, ha, hs⟩ := h
  refine ⟨fun z => conj (F (conj z)), fun z hz => ?_, fun z hz => ?_⟩
  · let G := fun s => F s - r (conj z) / (s - conj z)
    have : AnalyticAt ℂ G (conj z) := ha (conj z) hz
    have h' : AnalyticAt ℂ (conj ∘ G ∘ conj) z := by
      rw [analyticAt_iff_eventually_differentiableAt] at this ⊢
      filter_upwards [(continuous_conj.tendsto z).eventually this] with s hs
      exact differentiableAt_conj_conj_iff.mpr hs
    simpa [Function.comp_def, G] using h'
  · obtain ⟨hr, hsum⟩ := hs (conj z) hz
    refine ⟨by simp [hr], ?_⟩
    simpa only [Function.comp_def, map_mul, ← exp_conj, map_sub, map_one, conj_conj,
      conj_ofReal] using hsum.map conj continuous_conj

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.HasResidues

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open scoped ComplexConjugate

public lemma PrimeAnalytic.conj {w : Nat.Primes → ℝ} {r : ℂ → ℂ} {d : ℕ}
    (h : PrimeAnalytic w r d) {z : ℂ} (hz : 1 / 2 < z.re) :
    r (conj z) = conj (r z) := by
  have h' : HasResidues (fun p => w p) (fun z => conj (r (conj z))) := by
    simpa using h.hasResidues.conjugate
  simpa using h.hasResidues.unique h' (z := conj z) hz

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
