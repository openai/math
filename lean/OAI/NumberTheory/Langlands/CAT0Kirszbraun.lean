module

public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.InnerProductSpace.Basic
import OAI.NumberTheory.Langlands.CAT0ConvexMinimization
import Mathlib.Order.Zorn
import Mathlib.Tactic.LinearCombination

/-!
# Kirszbraun extension to CAT(0) targets

Extend graph to a maximal family of triples (input `x`, output `p`, squared-error
allowance `r`). Two triples are compatible if squared output distance satisfies
the Lipschitz estimate up to the sum of their allowances. Maximality makes this
family closed under interpolation with suitable correction to the allowance.
Thus for each input, on the output space there is a strongly convex objective.
Its minimizer fits the family with zero error.
-/

open Set Filter Topology NNReal
namespace OAI.NumberTheory.Langlands
section

variable {X : Type*} [PseudoMetricSpace X]

private lemma find_center [CAT0 X] [CompleteSpace X] (S : Set (X × ℝ))
    (hne : S.Nonempty) (hn : ∀ p ∈ S, 0 ≤ p.2)
    (hc : ∀ p ∈ S, ∀ q ∈ S, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (interp p.1 q.1 t, (1-t)*p.2 + t*q.2 - t*(1-t)*dist p.1 q.1 ^ 2) ∈ S) :
    ∃ x : X, ∀ q ∈ S, dist x q.1 ^ 2 ≤ q.2 := by
  have h : StrongGeoLevels 1 (fun x a ↦ (x,a) ∈ closure S) := by
    intro x a hx y b hy t ht ht'
    refine ⟨_, ?_, le_rfl⟩
    rw [one_mul]
    have hm : ((x,a),(y,b)) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
    let f := fun z : (X × ℝ) × (X × ℝ) ↦ (interp z.1.1 z.2.1 t,
      (1-t)*z.1.2 + t*z.2.2 - t*(1-t)*dist z.1.1 z.2.1 ^ 2)
    have hf : MapsTo f (S ×ˢ S) S := fun z hz ↦ hc z.1 hz.1 z.2 hz.2 _ ht ht'
    change f ((x,a),(y,b)) ∈ closure S
    exact hf.closure (by unfold f; fun_prop) hm
  have hn' : closure S ⊆ {p | 0 ≤ p.2} :=
    closure_minimal (fun _ hx ↦ hn _ hx) (isClosed_le continuous_const continuous_snd)
  obtain ⟨⟨_,_⟩,hp⟩ := hne
  obtain ⟨x,a,ha,hmin⟩ := h.exists_min zero_lt_one ⟨_,_,subset_closure hp⟩
    ⟨0,fun _ _ hx ↦ hn' hx⟩ (by
      intro x a m hmem hcx hm
      obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hcx
      exact ⟨y,m,isClosed_closure.mem_of_tendsto
        (hy.prodMk_nhds hm) (Eventually.of_forall hmem),le_rfl⟩)
  refine ⟨x, fun q hq ↦ ?_⟩
  have h0 : 0 ≤ a := hn' ha
  linear_combination hmin q.1 q.2 (subset_closure hq) + h0

variable {E : Type*} [SeminormedAddCommGroup E]

private structure Triple (E X : Type*) where
  x : E
  p : X
  r : ℝ

private def Fits (K : ℝ≥0) (a b : Triple E X) : Prop :=
  dist a.p b.p ^ 2 ≤ (K:ℝ)^2 * dist a.x b.x ^ 2 + a.r + b.r

private def Compat (K : ℝ≥0) (S : Set (Triple E X)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Fits K a b

variable {K : ℝ≥0} {S : Set (Triple E X)}

private lemma Fits.symm {a b : Triple E X} (h : Fits K a b) : Fits K b a := by
  unfold Fits
  rw [dist_comm, dist_comm b.x, add_right_comm]
  exact h

private lemma fits_self {a : Triple E X} : Fits K a a ↔ 0 ≤ a.r := by
  simp [Fits]

private lemma max_mem (h : Maximal (Compat K) S)
    (a : Triple E X) (ha : 0 ≤ a.r) (hf : ∀ b ∈ S, Fits K a b) : a ∈ S := by
  have : Compat K (insert a S) := by
    rintro b (rfl | hb) c (rfl | hc)
    · exact fits_self.mpr ha
    · exact hf _ hc
    · exact (hf _ hb).symm
    · exact h.1 _ hb _ hc
  exact h.2 this (subset_insert ..) (mem_insert _ _)

private lemma zorn_compat (h : Compat K S) :
    ∃ S', S ⊆ S' ∧ Maximal (Compat K) S' := by
  refine zorn_subset_nonempty {S | Compat K S} ?_ S h
  intro c hc hch _
  refine ⟨⋃₀ c, ?_, fun _ ↦ subset_sUnion_of_mem⟩
  rintro a ⟨s,hs,ha⟩ b ⟨t,ht,hb⟩
  obtain ⟨u,hu,hsu,htu⟩ := hch.directedOn s hs t ht
  exact hc hu _ (hsu ha) _ (htu hb)

variable [InnerProductSpace ℝ E]

private lemma affine_sq (x y z : E) (t : ℝ) :
    dist ((1-t) • x + t • y) z ^ 2 =
      (1-t) * dist x z ^ 2 + t * dist y z ^ 2 - t*(1-t)*dist x y ^ 2 := by
  simp only [dist_eq_norm_sub, norm_sub_sq_real]
  simp only [← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x y]
  ring

variable [CAT0 X]

private lemma total [CompleteSpace X] (h : Maximal (Compat K) S)
    (hne : S.Nonempty) (z : E) : ∃ p, Triple.mk z p 0 ∈ S := by
  let f := fun a : Triple E X ↦ (a.p, (K:ℝ)^2 * dist a.x z ^ 2 + a.r)
  have hn (a) (ha : a ∈ S) : 0 ≤ a.r := fits_self.mp (h.1 _ ha _ ha)
  obtain ⟨p,hp⟩ := find_center (f '' S) (hne.image _) (by
    rintro _ ⟨a,ha,rfl⟩
    exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hn a ha)) (by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ t ht ht'
    have ht'' := sub_nonneg.mpr ht'
    have hh := h.1 a ha b hb
    unfold Fits at hh
    let c : Triple E X :=
      ⟨(1-t) • a.x + t • b.x, interp a.p b.p t, (1-t)*a.r + t*b.r +
        t*(1-t)*((K:ℝ)^2 * dist a.x b.x ^ 2 - dist a.p b.p ^ 2)⟩
    have hc : c ∈ S := by
      refine max_mem h c ?_ (fun d hd ↦ ?_)
      · dsimp [c]
        linear_combination (1-t)^2 * hn a ha + t^2 * hn b hb + t*(1-t)*hh
      · have had := h.1 a ha d hd
        have hbd := h.1 b hb d hd
        unfold Fits at had hbd ⊢
        dsimp [c]
        rw [affine_sq]
        linear_combination (1-t)*had + t*hbd + dist_interp_sq_le a.p b.p d.p ht ht'
    refine ⟨c,hc,Prod.ext rfl ?_⟩
    dsimp [f,c]
    rw [affine_sq]
    ring)
  refine ⟨p,max_mem h _ le_rfl (fun b hb ↦ ?_)⟩
  have hb' := hp _ (mem_image_of_mem f hb)
  unfold Fits
  dsimp
  rw [add_zero, dist_comm z]
  exact hb'

end

/-- Kirszbraun extension for CAT(0) targets. -/
public theorem cat0_kirszbraun {E X : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [PseudoMetricSpace X] [CAT0 X] [CompleteSpace X] [Nonempty X]
    {s : Set E} {K : ℝ≥0} {f : E → X} (hf : LipschitzOnWith K f s) :
    ∃ g : E → X, LipschitzWith K g ∧ EqOn g f s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ ↦ Classical.ofNonempty, lipschitzWith_iff_dist_le_mul.mpr ?_, by simp⟩
    intro x y
    rw [dist_self]
    exact mul_nonneg K.coe_nonneg dist_nonneg
  have h : Compat K ((fun x ↦ Triple.mk x (f x) 0) '' s) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    unfold Fits
    simpa [mul_pow] using pow_le_pow_left₀ dist_nonneg (hf.dist_le_mul x hx y hy) 2
  obtain ⟨S,hS,hM⟩ := zorn_compat h
  have ht (x : E) : ∃ p, Triple.mk x p 0 ∈ S ∧ (x ∈ s → p = f x) := by
    by_cases hx : x ∈ s
    · exact ⟨f x, hS ⟨x,hx,rfl⟩, fun _ ↦ rfl⟩
    · obtain ⟨p,hp⟩ := total hM ((hne.image _).mono hS) x
      exact ⟨p,hp,fun hxs ↦ (hx hxs).elim⟩
  choose g hg he using ht
  refine ⟨g,lipschitzWith_iff_dist_le_mul.mpr (fun x y ↦
    le_of_sq_le_sq ?_ (mul_nonneg K.coe_nonneg dist_nonneg)), fun x ↦ he x⟩
  have hxy := hM.1 _ (hg x) _ (hg y)
  simpa [Fits,mul_pow] using hxy

end OAI.NumberTheory.Langlands
