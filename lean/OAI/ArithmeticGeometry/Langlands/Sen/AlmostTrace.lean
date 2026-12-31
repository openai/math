module

public import OAI.ArithmeticGeometry.Langlands.Sen.Tate.TateGap
import OAI.ArithmeticGeometry.Langlands.Sen.Iterate
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Acyclicity from almost trace

General averaging argument for continuous semilinear actions.
-/

public section

namespace OAI.ArithmeticGeometry.Langlands.Sen

open Filter Topology IsUltrametricDist

variable {G : Type*} [Group G]

lemma cosetSum_fixed {E : Type*} [AddCommMonoid E] [DistribMulAction G E]
    (U : Subgroup G) [Fintype (G ⧸ U)]
    {x : E} (hx : ∀ h ∈ U, h • x = x) (g : G) :
    g • ∑ i : G ⧸ U, i.out • x = ∑ i : G ⧸ U, i.out • x := by
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun i ↦ ?_)
  obtain ⟨h, hh, e⟩ := Tate.coset_shift U g i
  rw [← mul_smul, e, mul_smul, hx h hh]
  rfl

section
variable {A : Type*} [NormedCommRing A] [MulSemiringAction G A]

/-- Arbitrarily small finite-index subgroups admit trace-one elements
of norm ≤ B. -/
@[expose]
def AlmostTrace (G : Type*) [Group G] [TopologicalSpace G]
    (A : Type*) [NormedCommRing A] [MulSemiringAction G A] (B : ℝ) : Prop :=
  ∀ s ∈ 𝓝 (1 : G), ∃ (U : Subgroup G) (_ : Fintype (G ⧸ U)),
    (U : Set G) ⊆ s ∧ ∃ x : A, ‖x‖ ≤ B ∧ (∀ h ∈ U, h • x = x) ∧
      ∑ i : G ⧸ U, i.out • x = 1

lemma normalize_trace [CompleteSpace A] [IsUltrametricDist A]
    (U : Subgroup G) [Fintype (G ⧸ U)] {B : ℝ} {x : A} (hn : ‖x‖ ≤ B)
    (hx : ∀ h ∈ U, h • x = x)
    (he : ‖(∑ i : G ⧸ U, i.out • x) - 1‖ < 1) :
    ∃ y : A, ‖y‖ ≤ B ∧ (∀ h ∈ U, h • y = y) ∧ ∑ i : G ⧸ U, i.out • y = 1 := by
  let t := ∑ i : G ⧸ U, i.out • x
  have ht : ‖1-t‖ < 1 := by rwa [norm_sub_rev]
  have hu : IsUnit t := by simpa using isUnit_one_sub_of_norm_lt_one ht
  obtain ⟨y, hy⟩ : ∃ y, t*y=x :=
    ⟨Ring.inverse t * x, by rw [← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]⟩
  have htfix : ∀ g : G, g • t = t := cosetSum_fixed U hx
  have em (g : G) : t * g • y = g • x := by rw [← hy, smul_mul', htfix]
  refine ⟨y, ?_, fun h hh ↦ hu.mul_right_inj.mp (by rw [em, hx _ hh, hy]), ?_⟩
  · by_contra! h
    have he : y = (1-t)*y + x := by rw [sub_mul, one_mul, hy, sub_add_cancel]
    have hp : 0 < ‖y‖ := ((norm_nonneg _).trans hn).trans_lt h
    have hle := norm_add_le_max ((1-t)*y) x
    rw [← he] at hle
    exact hle.not_gt (max_lt ((norm_mul_le _ _).trans_lt (mul_lt_of_lt_one_left hp ht))
      (hn.trans_lt h))
  · apply hu.mul_right_inj.mp
    rw [mul_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ em _

variable [TopologicalSpace G] {E : Type*} [NormedAddCommGroup E]
  [Module A E] [IsBoundedSMul A E] [IsUltrametricDist E]
  [IsIsometricSMul G A]

/-- Solve a continuous cocycle, with estimate. The action is presented as a
family of additive homs, avoiding competing action instances. -/
lemma AlmostTrace.solve [CompleteSpace E] {B : ℝ} (H : AlmostTrace G A B) (hb : 0 < B)
    (act : G → E →+ E)
    (mul : ∀ g h x, act (g*h) x = act g (act h x))
    (scalar : ∀ g (a : A) x, act g (a • x) = (g • a) • act g x)
    (norm : ∀ g x, ‖act g x‖ = ‖x‖)
    (cont : ∀ x, Continuous fun g ↦ act g x)
    {f : G → E} (hc : Continuous f)
    (hf : ∀ g h, f (g*h) = f g + act g (f h))
    {R : ℝ} (hn : ∀ g, ‖f g‖ ≤ R) :
    ∃ z, ‖z‖ ≤ B * R ∧ ∀ g, f g = act g z - z := by
  have hR := (norm_nonneg _).trans (hn 1)
  have hiso (g : G) : Isometry (act g) := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, ← map_sub, norm, dist_eq_norm]
  let P (z : E) (r : ℝ) := ∀ g, ‖f g - (act g z - z)‖ ≤ r
  suffices hs : ∃ z, P z 0 ∧ dist 0 z ≤ B * R by
    obtain ⟨z, hz, hb⟩ := hs
    exact ⟨z, by simpa using hb, fun g ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (hz g))⟩
  refine iterate P (c := 1/2) (by norm_num) (by norm_num) hR ?_ 0 (by simpa [P]) ?_
  · unfold P
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun g ↦ isClosed_le (continuous_const.sub
      (((hiso g).continuous.comp continuous_fst).sub continuous_fst)).norm continuous_snd
  intro z r hr _ hz
  let F g := f g - (act g z - z)
  have hF (g h) : F (g*h) = F g + act g (F h) := by
    unfold F
    rw [hf, mul, map_sub, map_sub]
    abel
  have hF1 : F 1 = 0 := by
    apply (hiso 1).injective
    simpa using (hF 1 1).symm
  have hcF : Continuous F := hc.sub ((cont z).sub continuous_const)
  obtain ⟨U, inst, hU, a, ha, hfix, htr⟩ :=
    H _ (hcF.norm.continuousAt (ge_mem_nhds
      (show ‖F 1‖ < (1/2 * r) / B by rw [hF1, norm_zero]; positivity)))
  let summand (g : G) := (g • a) • F g
  let w := ∑ i : G ⧸ U, summand i.out
  refine ⟨z-w, ?_, ?_⟩
  · intro g
    have e : f g - (act g (z-w) - (z-w)) = F g + act g w - w := by
      unfold F; rw [map_sub]; abel
    have shift (v : G → E) :
        (∑ i : G ⧸ U, v (g • i).out) = ∑ i : G ⧸ U, v i.out :=
      Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun _ ↦ rfl)
    have sum : (∑ i : G ⧸ U, ((g • i).out • a) • F g) = F g := by
      rw [shift (fun j ↦ (j • a) • F g), ← Finset.sum_smul, htr, one_smul]
    have aw : act g w = ∑ i : G ⧸ U, act g (summand i.out) := map_sum ..
    have sw : (∑ i : G ⧸ U, summand (g • i).out) = w := shift summand
    rw [e, aw, ← sw, ← sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ ↦ ?_
    obtain ⟨h, hh, e⟩ := Tate.coset_shift U g i
    have weight : g • i.out • a = (g • i).out • a := by
      rw [← mul_smul, e, mul_smul, hfix _ hh]
    unfold summand
    rw [scalar, weight, ← smul_add, ← smul_sub, ← hF, e, hF,
        add_sub_cancel_left]
    apply (norm_smul_le ..).trans
    rw [Tate.norm_act, norm]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
      ((le_div_iff₀' hb).mp (hU hh))
  · rw [dist_eq_norm, sub_sub_cancel]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ ↦ ?_
    unfold summand
    refine (norm_smul_le ..).trans ?_
    rw [Tate.norm_act]
    exact mul_le_mul ha (hz _) (norm_nonneg _) hb.le

end

variable {F : Type*} [Field F] [MulSemiringAction G F]


/-- A subgroup cut out by its fixed field. -/
@[expose]
def Detected (F : Type*) [Field F] [MulSemiringAction G F] (U : Subgroup G) : Prop :=
  ∀ g : G, (∀ x : F, (∀ h ∈ U, h • x = x) → g • x = x) → g ∈ U

variable {U : Subgroup G}

lemma Detected.indep [Fintype (G ⧸ U)] (hU : Detected F U)
    (c : G ⧸ U → F)
    (hc : ∀ x : F, (∀ h ∈ U, h • x = x) → ∑ i, c i * (i.out • x) = 0) :
    ∀ i, c i = 0 := by
  let L := FixedPoints.subfield U F
  let f (i : G ⧸ U) : L →* F :=
    ((MulSemiringAction.toRingHom G F i.out).comp L.subtype).toMonoidHom
  have hf : Function.Injective f := by
    intro i j e
    rw [← i.out_eq', ← j.out_eq']
    refine QuotientGroup.eq.mpr (hU _ (fun x hx ↦ ?_))
    have hy : x ∈ L := fun h ↦ hx h h.property
    have he : i.out • x = j.out • x := DFunLike.congr_fun e ⟨x, hy⟩
    rw [mul_smul, ← he, inv_smul_smul]
  apply Fintype.linearIndependent_iff.mp
    ((linearIndependent_monoidHom _ _).comp f hf) c
  ext x
  rw [Finset.sum_apply]
  exact hc x (fun h hh ↦ x.property ⟨h, hh⟩)

lemma Detected.trace_one [Fintype (G ⧸ U)] (hU : Detected F U) :
    ∃ x : F, (∀ h ∈ U, h • x = x) ∧ ∑ i : G ⧸ U, i.out • x = 1 := by
  obtain ⟨x, hx, ht⟩ : ∃ x : F, (∀ h ∈ U, h • x = x) ∧ ∑ i : G ⧸ U, i.out • x ≠ 0 := by
    by_contra! h
    exact one_ne_zero (hU.indep (fun _ ↦ 1) (fun x hx ↦ by simpa using h x hx)
      ((1:G) : G ⧸ U))
  refine ⟨x / ∑ i : G ⧸ U, i.out • x, fun g hg ↦ ?_, ?_⟩
  · rw [smul_div₀', hx g hg, cosetSum_fixed U hx]
  · simp only [smul_div₀', cosetSum_fixed U hx]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ ht

/-- If smooth vectors detect the action, there are arbitrarily
small open subgroups cut out by their fixed field. -/
lemma exists_detected [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (hf : ∀ g : G, (∀ x : F, IsOpen (MulAction.stabilizer G x : Set G) →
      g • x = x) → g = 1)
    {s : Set G} (hs : s ∈ 𝓝 1) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ (U : Set G) ⊆ s ∧ Detected F U := by
  obtain ⟨t, ht, hopen, h1⟩ := mem_nhds_iff.mp hs
  let ι := {x : F // IsOpen (MulAction.stabilizer G x : Set G)}
  let S (i : ι) := MulAction.stabilizer G i.val
  have hS (i : ι) : IsOpen ((S i : Set G)ᶜ) :=
    ((S i).isClosed_of_isOpen i.property).isOpen_compl
  have hc : tᶜ ⊆ ⋃ i : ι, (S i : Set G)ᶜ := by
    intro g hg
    rw [Set.mem_iUnion]
    by_contra! he
    have he' : g = 1 := hf g fun x hx ↦ not_not.mp (he ⟨x, hx⟩)
    exact hg (he'.symm ▸ h1)
  obtain ⟨J, hJ⟩ := hopen.isClosed_compl.isCompact.elim_finite_subcover _ hS hc
  refine ⟨⨅ i : J, S i, ?_, ?_, ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i ↦ i.val.property
  · intro g hg
    apply ht
    by_contra he
    obtain ⟨i, h⟩ := Set.mem_iUnion.mp (hJ he)
    obtain ⟨hi, h⟩ := Set.mem_iUnion.mp h
    exact h ((iInf_le (fun i : J ↦ S i) ⟨i, hi⟩) hg)
  · intro g hg
    rw [Subgroup.mem_iInf]
    intro i
    exact hg _ (fun h hh ↦ iInf_le (fun i : J ↦ S i) i hh)

end OAI.ArithmeticGeometry.Langlands.Sen
