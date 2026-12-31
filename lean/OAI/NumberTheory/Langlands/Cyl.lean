module
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
public import OAI.NumberTheory.Langlands.TimeGroup.Test
import OAI.LieTheory.Langlands.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic

open Filter Function Set
open scoped ContDiff

/-!
# Working with cylindrical functions
-/

public section

open OAI.LieTheory.Langlands

namespace OAI.NumberTheory.Langlands.TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K]
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : TimeGroup K → E}

lemma map_surjective {p : K →ₜ* G} (hp : Surjective p) : Surjective (map p) := by
  rintro ⟨t, g⟩
  obtain ⟨k, rfl⟩ := hp g
  exact ⟨(t, k), rfl⟩

lemma CylSmooth.continuous (hf : CylSmooth f) : Continuous f := by
  obtain ⟨q, g, hg, rfl⟩ := hf
  exact hg.continuous.comp (map_continuous _)

lemma CylTest.continuous (hf : CylTest f) : Continuous f :=
  hf.cylSmooth.continuous

variable [IsTopologicalGroup K] [CompactSpace K]

omit [NormedSpace ℝ E] in
lemma hasCompactSupport_map [T2Space G] {f : TimeGroup G → E} (p : K →ₜ* G)
    (hf : HasCompactSupport f) : HasCompactSupport (f ∘ map p) :=
  .of_support_subset_isCompact ((isProperMap_map p).isCompact_preimage hf)
    (fun _ hx => subset_tsupport f hx)

omit [NormedSpace ℝ E] in
lemma hasCompactSupport_map_iff [T2Space G] {f : TimeGroup G → E}
    (p : K →ₜ* G) (hp : Surjective p) :
    HasCompactSupport (f ∘ map p) ↔ HasCompactSupport f := by
  refine ⟨fun hc => .of_support_subset_isCompact (hc.image (map_continuous (map p))) ?_,
    hasCompactSupport_map p⟩
  intro x hx
  obtain ⟨x, rfl⟩ := map_surjective hp x
  exact ⟨x, subset_tsupport _ hx, rfl⟩

omit [IsTopologicalGroup K] [CompactSpace K] in
lemma CylSmooth.eventually (hf : CylSmooth f) :
    ∀ᶠ q : LieQuotient K in atTop, ∃ g, Smooth g ∧ f = g ∘ map q.proj := by
  obtain ⟨q, g, hg, rfl⟩ := hf
  filter_upwards [eventually_ge_atTop q] with r hr
  refine ⟨_, hg.comp_hom (map (LieQuotient.projOfLE hr)), ?_⟩
  funext z
  simp [Function.comp, map]

lemma CylTest.eventually (hf : CylTest f) :
    ∀ᶠ q : LieQuotient K in atTop, ∃ g, IsGroupTest g ∧ f = g ∘ map q.proj := by
  filter_upwards [hf.cylSmooth.eventually] with q hq
  obtain ⟨g, hg, rfl⟩ := hq
  exact ⟨g, ⟨hg, (hasCompactSupport_map_iff _ q.proj_surjective).mp hf.hasCompactSupport⟩, rfl⟩

section Lie

variable [IsMatrixLie G]
variable {f : TimeGroup G → E}

lemma cylSmooth_map (hf : Smooth f) (p : K →ₜ* G) : CylSmooth (f ∘ map p) := by
  refine ⟨LieQuotient.ofHom p, _, hf.comp_hom (map (LieQuotient.ofHomIncl p)), ?_⟩
  funext z
  simp [Function.comp, map]

lemma cylSmooth_map_iff (p : K →ₜ* G) (hp : Surjective p) :
    CylSmooth (f ∘ map p) ↔ Smooth f := by
  refine ⟨fun hf => ?_, fun h => cylSmooth_map h p⟩
  obtain ⟨q, hq, g, hg, he⟩ :=
    ((eventually_ge_atTop (LieQuotient.ofHom p)).and hf.eventually).exists
  let π := q.lift p hq
  have heq (x : TimeGroup K) : map π (map q.proj x) = map p x := by
    exact Prod.ext rfl (q.lift_proj p hq _)
  have hs : Surjective (map π) := by
    intro y
    obtain ⟨x, rfl⟩ := map_surjective hp y
    exact ⟨_, heq x⟩
  have e : f ∘ map π = g := by
    funext y
    obtain ⟨x, rfl⟩ := map_surjective q.proj_surjective y
    rw [Function.comp_apply, heq]
    exact congrFun he x
  exact (isC_comp_surjective_iff _ hs).mp (e.symm ▸ hg : Smooth (f ∘ map π))

lemma cylTest_map (hf : IsGroupTest f) (p : K →ₜ* G) : CylTest (f ∘ map p) :=
  ⟨cylSmooth_map hf.smooth p, hasCompactSupport_map p hf.hasCompactSupport⟩

lemma cylTest_map_iff (p : K →ₜ* G) (hp : Surjective p) :
    CylTest (f ∘ map p) ↔ IsGroupTest f :=
  ⟨fun h => ⟨(cylSmooth_map_iff p hp).mp h.cylSmooth,
    (hasCompactSupport_map_iff p hp).mp h.hasCompactSupport⟩, fun h => cylTest_map h p⟩

end Lie

lemma CylSmooth.comp_map {f : TimeGroup G → E} (hf : CylSmooth f) (p : K →ₜ* G) :
    CylSmooth (f ∘ map p) := by
  obtain ⟨q, g, hg, rfl⟩ := hf
  exact cylSmooth_map hg (q.proj.comp p)

lemma CylTest.comp_map [T2Space G] {f : TimeGroup G → E}
    (hf : CylTest f) (p : K →ₜ* G) : CylTest (f ∘ map p) :=
  ⟨hf.cylSmooth.comp_map p, hasCompactSupport_map p hf.hasCompactSupport⟩

omit [IsTopologicalGroup K] [CompactSpace K] in
lemma cylSmooth_of_time {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    CylSmooth (fun z : TimeGroup K => f z.1.toAdd) :=
  ⟨⊥, _, smooth_time.postcomp hf, rfl⟩

lemma cylTest_of_time {f : ℝ → E} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : CylTest (fun z : TimeGroup K => f z.1.toAdd) :=
  cylTest_map (isGroupTest_time hf hc) (⊥ : LieQuotient K).proj

end OAI.NumberTheory.Langlands.TimeGroup

/-! ## Algebra -/

open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f g : TimeGroup K → E}

lemma cylSmooth_const (c : E) : CylSmooth (fun _ : TimeGroup K => c) :=
  ⟨⊥, _, isC_const, rfl⟩

lemma cylTest_zero : CylTest (0 : TimeGroup K → E) :=
  ⟨cylSmooth_const _, .zero⟩

lemma CylSmooth.postcomp {u : E → F} (hf : CylSmooth f) (hu : ContDiff ℝ ∞ u) :
    CylSmooth (fun z => u (f z)) := by
  obtain ⟨q, f, hf, rfl⟩ := hf
  exact ⟨q, _, hf.postcomp hu, rfl⟩

lemma CylTest.postcomp {u : E → F} (hf : CylTest f) (hu : ContDiff ℝ ∞ u) (h0 : u 0 = 0) :
    CylTest (fun z => u (f z)) :=
  ⟨hf.cylSmooth.postcomp hu, hf.hasCompactSupport.comp_left h0⟩

lemma CylSmooth.clm (hf : CylSmooth f) (u : E →L[ℝ] F) : CylSmooth (fun z => u (f z)) :=
  hf.postcomp u.contDiff

lemma CylTest.clm (hf : CylTest f) (u : E →L[ℝ] F) : CylTest (fun z => u (f z)) :=
  hf.postcomp u.contDiff (map_zero u)

lemma CylSmooth.conj {f : TimeGroup K → ℂ} (hf : CylSmooth f) :
    CylSmooth (fun z => conj (f z)) :=
  hf.clm Complex.conjCLE.toContinuousLinearMap

lemma CylTest.conj {f : TimeGroup K → ℂ} (hf : CylTest f) :
    CylTest (fun z => conj (f z)) :=
  hf.clm Complex.conjCLE.toContinuousLinearMap

lemma CylSmooth.neg (hf : CylSmooth f) : CylSmooth (-f) := by
  obtain ⟨q, f, hf, rfl⟩ := hf
  exact ⟨q, _, hf.neg, rfl⟩

lemma CylTest.neg (hf : CylTest f) : CylTest (-f) :=
  ⟨hf.cylSmooth.neg, hf.hasCompactSupport.neg⟩

lemma CylSmooth.const_smul {R : Type*} [DistribSMul R E] [SMulCommClass ℝ R E]
    [ContinuousConstSMul R E] (c : R) (hf : CylSmooth f) : CylSmooth (c • f) := by
  obtain ⟨q, f, hf, rfl⟩ := hf
  exact ⟨q, _, hf.const_smul c, rfl⟩

lemma CylTest.const_smul {R : Type*} [DistribSMul R E] [SMulCommClass ℝ R E]
    [ContinuousConstSMul R E] (c : R) (hf : CylTest f) : CylTest (c • f) :=
  ⟨hf.cylSmooth.const_smul c, hf.hasCompactSupport.comp_left (g := (c • ·)) (smul_zero _)⟩

lemma CylSmooth.comp_inv (hf : CylSmooth f) :
    CylSmooth (fun z => f z⁻¹) := by
  obtain ⟨q, f, hf, rfl⟩ := hf
  refine ⟨q, _, hf.comp_inv, ?_⟩
  ext; simp

lemma CylTest.comp_inv [IsTopologicalGroup K] (hf : CylTest f) :
    CylTest (fun z => f z⁻¹) :=
  ⟨hf.cylSmooth.comp_inv, hf.hasCompactSupport.comp_homeomorph (Homeomorph.inv _)⟩

lemma CylSmooth.comp_mul_left (hf : CylSmooth f) (a : TimeGroup K) :
    CylSmooth (fun z => f (a * z)) := by
  obtain ⟨q, f, hf, rfl⟩ := hf
  refine ⟨q, _, hf.comp_mul_left (map q.proj a), ?_⟩
  ext; simp

lemma CylTest.comp_mul_left [IsTopologicalGroup K] (hf : CylTest f) (a : TimeGroup K) :
    CylTest (fun z => f (a * z)) :=
  ⟨hf.cylSmooth.comp_mul_left a, hf.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft a)⟩

lemma CylSmooth.comp_mul_right (hf : CylSmooth f) (a : TimeGroup K) :
    CylSmooth (fun z => f (z * a)) := by
  obtain ⟨q, f, hf, rfl⟩ := hf
  refine ⟨q, _, hf.comp_mul_right (map q.proj a), ?_⟩
  ext; simp

lemma CylTest.comp_mul_right [IsTopologicalGroup K] (hf : CylTest f) (a : TimeGroup K) :
    CylTest (fun z => f (z * a)) :=
  ⟨hf.cylSmooth.comp_mul_right a, hf.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight a)⟩

variable [IsTopologicalGroup K] [CompactSpace K]

lemma CylSmooth.add (hf : CylSmooth f) (hg : CylSmooth g) : CylSmooth (f + g) := by
  obtain ⟨q, ⟨f, h₁, rfl⟩, g, h₂, rfl⟩ := (hf.eventually.and hg.eventually).exists
  exact ⟨q, _, h₁.add h₂, rfl⟩

lemma CylTest.add (hf : CylTest f) (hg : CylTest g) : CylTest (f + g) :=
  ⟨hf.cylSmooth.add hg.cylSmooth, hf.hasCompactSupport.add hg.hasCompactSupport⟩

lemma CylSmooth.sub (hf : CylSmooth f) (hg : CylSmooth g) : CylSmooth (f - g) := by
  obtain ⟨q, ⟨f, h₁, rfl⟩, g, h₂, rfl⟩ := (hf.eventually.and hg.eventually).exists
  exact ⟨q, _, h₁.sub h₂, rfl⟩

lemma CylTest.sub (hf : CylTest f) (hg : CylTest g) : CylTest (f - g) :=
  ⟨hf.cylSmooth.sub hg.cylSmooth, hf.hasCompactSupport.sub hg.hasCompactSupport⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

section
variable {f g : TimeGroup K → A}

lemma CylSmooth.mul (hf : CylSmooth f) (hg : CylSmooth g) : CylSmooth (f * g) := by
  obtain ⟨q, ⟨f, h₁, rfl⟩, g, h₂, rfl⟩ := (hf.eventually.and hg.eventually).exists
  exact ⟨q, _, h₁.mul h₂, rfl⟩

lemma CylTest.mul_right (hf : CylTest f) (hg : CylSmooth g) :
    CylTest (f * g) :=
  ⟨hf.cylSmooth.mul hg, hf.hasCompactSupport.mul_right⟩

lemma CylTest.mul_left (hg : CylTest g) (hf : CylSmooth f) :
    CylTest (f * g) :=
  ⟨hf.mul hg.cylSmooth, hg.hasCompactSupport.mul_left⟩

lemma CylTest.mul (hf : CylTest f) (hg : CylTest g) : CylTest (f * g) :=
  hf.mul_right hg.cylSmooth

end

section
variable [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E]
    {f : TimeGroup K → A}

lemma CylSmooth.smul (hf : CylSmooth f) (hg : CylSmooth g) : CylSmooth (f • g) := by
  obtain ⟨q, ⟨f, h₁, rfl⟩, g, h₂, rfl⟩ := (hf.eventually.and hg.eventually).exists
  exact ⟨q, _, h₁.smul h₂, rfl⟩

lemma CylTest.smul_right (hf : CylTest f) (hg : CylSmooth g) :
    CylTest (f • g) :=
  ⟨hf.cylSmooth.smul hg, hf.hasCompactSupport.smul_right⟩

lemma CylTest.smul_left (hg : CylTest g) (hf : CylSmooth f) :
    CylTest (f • g) :=
  ⟨hf.smul hg.cylSmooth, hg.hasCompactSupport.smul_left⟩

lemma CylTest.smul (hf : CylTest f) (hg : CylTest g) : CylTest (f • g) :=
  hf.smul_right hg.cylSmooth

end

lemma CylSmooth.prodMk {g : TimeGroup K → F} (hf : CylSmooth f) (hg : CylSmooth g) :
    CylSmooth (fun z => (f z, g z)) := by
  obtain ⟨q, ⟨f, h₁, rfl⟩, g, h₂, rfl⟩ := (hf.eventually.and hg.eventually).exists
  exact ⟨q, _, h₁.prodMk h₂, rfl⟩

lemma cylSmooth_sum {ι : Type*} {s : Finset ι} {f : ι → TimeGroup K → E}
    (hf : ∀ i ∈ s, CylSmooth (f i)) : CylSmooth (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => CylSmooth.add) (cylSmooth_const _) hf

lemma cylTest_sum {ι : Type*} {s : Finset ι} {f : ι → TimeGroup K → E}
    (hf : ∀ i ∈ s, CylTest (f i)) : CylTest (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => CylTest.add) cylTest_zero hf

end OAI.NumberTheory.Langlands.TimeGroup

/-! ## Homomorphisms -/

open Topology

namespace OAI.NumberTheory.Langlands.TimeGroup

open Langlands

theorem _root_.OAI.NumberTheory.Langlands.ContinuousMonoidHom.exists_factor_quotient
    {G H K : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
    (f : G →ₜ* K) (p : G →ₜ* H) (hp : IsQuotientMap p)
    (h : p.toMonoidHom.ker ≤ f.toMonoidHom.ker) :
    ∃ g : H →ₜ* K, ∀ x, g (p x) = f x := by
  let g : H →* K := p.toMonoidHom.liftOfSurjective hp.surjective ⟨f.toMonoidHom, h⟩
  have e (x) : g (p x) = f x := MonoidHom.liftOfRightInverse_comp_apply
      p.toMonoidHom _ (rightInverse_surjInv hp.surjective) ⟨f.toMonoidHom, h⟩ x
  have e' : g ∘ p = f := funext e
  have hc : Continuous g := hp.continuous_iff.mpr (by rw [e']; exact map_continuous _)
  exact ⟨⟨g, hc⟩, e⟩

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable {G : Type*} [Group G] [TopologicalSpace G]

omit [IsTopologicalGroup K] in
theorem isQuotientMap_map [T2Space G] (p : K →ₜ* G) (hp : Surjective p) :
    IsQuotientMap (map p) :=
  (isProperMap_map p).isClosedMap.isQuotientMap (map_continuous _) (map_surjective hp)

/-- Factorization of a continuous homomorphism through a Lie level. -/
theorem exists_factor [IsLie G] (f : TimeGroup K →ₜ* G) :
    ∃ (q : LieQuotient K) (g : TimeGroup q.G →ₜ* G), ∀ z, g (map q.proj z) = f z := by
  let q := LieQuotient.ofHom (f.comp (ContinuousMonoidHom.inr _ _))
  refine ⟨q, f.exists_factor_quotient _ (isQuotientMap_map q.proj q.proj_surjective) ?_⟩
  rintro ⟨t, k⟩ (h : map q.proj (t, k) = 1)
  have ht : t = 1 := congrArg Prod.fst h
  subst t
  exact (q.proj_eq_one _).mp (congrArg Prod.snd h)

theorem cylSmooth_comp_hom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsMatrixLie G]
    {f : G → E} (hf : Smooth f) (φ : TimeGroup K →ₜ* G) :
    CylSmooth (fun z => f (φ z)) := by
  obtain ⟨q, g, hg⟩ := exists_factor φ
  exact ⟨q, _, hf.comp_hom g, funext fun z => congrArg f (hg z).symm⟩

theorem CylSmooth.comp_hom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : TimeGroup G → E} (hf : CylSmooth f) (φ : TimeGroup K →ₜ* TimeGroup G) :
    CylSmooth (fun z => f (φ z)) := by
  obtain ⟨q, g, hg, rfl⟩ := hf
  exact cylSmooth_comp_hom hg ((map q.proj).comp φ)

end OAI.NumberTheory.Langlands.TimeGroup
