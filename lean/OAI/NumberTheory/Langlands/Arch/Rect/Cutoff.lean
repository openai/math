module

public import OAI.NumberTheory.Langlands.Arch.Rect.Parabolic
public import OAI.Analysis.Langlands.SchwartzIntegral
public import OAI.NumberTheory.Langlands.Unimodular
public import OAI.NumberTheory.Langlands.ModularCharacter
public import OAI.Topology.Langlands.SubgroupSecondCountable
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Compact frame tests and a normalized cutoff
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open Analysis.Langlands

open _root_.MeasureTheory MGL Set _root_.Topology
open scoped ContDiff SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {m : ℕ}

/-- Test compactly supported in the frame locus. -/
structure Valid (Φ : Test m K) : Prop where
  compact : IsCompact (tsupport Φ)
  sub : tsupport Φ ⊆ locus m K

variable {Φ : Test m K}

lemma Valid.smaller (h : Valid Φ) (P : Test m K)
    (s : Function.support P ⊆ tsupport Φ) : Valid P :=
  have e : tsupport P ⊆ tsupport Φ := closure_minimal s (isClosed_tsupport _)
  ⟨h.compact.of_isClosed_subset (isClosed_tsupport _) e, e.trans h.sub⟩

lemma Valid.of_support {D : Set (Mat m K)} (d : IsCompact D) (s : D ⊆ locus m K)
    (h : Function.support Φ ⊆ D) : Valid Φ :=
  have e : tsupport Φ ⊆ D := closure_minimal h d.isClosed
  ⟨d.of_isClosed_subset (isClosed_tsupport _) e, e.trans s⟩

lemma plateau {C U : Set (Mat m K)} (c : IsCompact C) (u : IsOpen U) (cu : C ⊆ U)
    (hu : U ⊆ locus m K) :
    ∃ Φ : Test m K, Valid Φ ∧ tsupport Φ ⊆ U ∧
      (∀ X ∈ C, Φ X = 1) ∧ ∀ X, ∃ r : ℝ, 0 ≤ r ∧ Φ X = r := by
  obtain ⟨D,d,cd,du⟩ := exists_compact_between c u cu
  obtain ⟨f,sf,tf,bf⟩ := (isOpen_interior (s:=D)).exists_contDiff_support_eq (n:=⊤)
  obtain ⟨g,sg,tg,bg⟩ := c.isClosed.isOpen_compl.exists_contDiff_support_eq (n:=⊤)
  have fn X (hx : X ∈ C) : f X ≠ 0 := show X ∈ Function.support f by rw [sf]; exact cd hx
  have den X : 0 < f X + g X := by
    have a := (bf (mem_range_self X)).1
    have b := (bg (mem_range_self X)).1
    by_cases hx : X ∈ C
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne a (fn X hx).symm) b
    · have : X ∈ Function.support g := by rw [sg]; exact hx
      exact add_pos_of_nonneg_of_pos a (lt_of_le_of_ne b (Function.mem_support.mp this).symm)
  let p X : ℂ := ((f X / (f X + g X) : ℝ):ℂ)
  have hp : ContDiff ℝ ∞ p :=
    Complex.ofRealCLM.contDiff.comp (tf.div (tf.add tg) (fun X => (den X).ne'))
  have s : tsupport p ⊆ D := by
    refine closure_minimal (fun X hX => interior_subset ?_) d.isClosed
    rw [← sf]
    intro he
    exact hX (by simp [p,he])
  have pc : HasCompactSupport p := d.of_isClosed_subset (isClosed_tsupport _) s
  refine ⟨pc.toSchwartzMap hp, ⟨pc,(s.trans du).trans hu⟩,s.trans du,?_, fun X =>
    ⟨_, div_nonneg (bf (mem_range_self X)).1 (den X).le,rfl⟩⟩
  intro X hx
  have : g X = 0 := Function.notMem_support.mp (by rw [sg]; exact not_not.mpr hx)
  change p X = 1
  simp [p,this,fn X hx]

lemma Valid.pull (h : Valid Φ) (r : MGL m K) (g : MGL (m+1) K) :
    Valid (Rect.pull r g Φ) := by
  let e (x : Mat m K) := r.val * x * (g⁻¹).val
  have ce : Continuous e := by unfold e; fun_prop
  refine of_support (h.compact.image ce) ?_ (fun x hx => ?_)
  · rintro _ ⟨x,hx,rfl⟩
    exact mem_locus_right _ (mem_locus_left _ (h.sub hx))
  · refine ⟨_, subset_closure (show _ ∈ Function.support Φ from hx), ?_⟩
    exact (shift r g).symm_apply_apply _

lemma Valid.compact_left (h : Valid Φ) {X} (hx : X ∈ locus m K) :
    HasCompactSupport (fun r : MGL m K => Φ (r.val * X)) := by
  obtain ⟨S,s,hS⟩ := compact_transport isCompact_singleton (singleton_subset_iff.mpr hx)
    h.compact h.sub
  exact HasCompactSupport.of_support_subset_isCompact s
    (fun r hr => hS _ _ rfl (subset_closure hr))

omit [LocalFld K] [IsArch K] in
/-- Saturate on the right by a compact set. -/
lemma saturate {D : Set (MGL (m+1) K)} (d : IsCompact D)
    {C} (c : IsCompact C) (sub : C ⊆ locus m K) :
    ∃ R, IsCompact R ∧ R ⊆ locus m K ∧
      ∀ g ∈ D, ∀ x : Mat m K, x * g.val ∈ C → x ∈ R := by
  let f (p : Mat m K × MGL (m+1) K) := p.1 * (p.2⁻¹).val
  have cf : Continuous f := by unfold f; fun_prop
  refine ⟨_,(c.prod d).image cf,?_,fun g hg x h => ⟨(x*g.val,g), ⟨h,hg⟩,?_⟩⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact mem_locus_right _ (sub hp.1)
  · simp [f, Matrix.mul_assoc]

lemma lc_test {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {f : X → Test m K}
    (cf : Continuous f) (hf : HasCompactSupport f) : LCIntegrable f μ :=
  lcIntegrable_schwartz cf.aestronglyMeasurable fun n =>
    ((continuous_schwartzBound n).comp cf).integrable_of_hasCompactSupport
      (hf.comp_left (map_zero _))

variable [MeasurableSpace K] [BorelSpace K]

lemma average (h : Valid Φ) (dk : Measure (maxK (m+1) K)) [IsFiniteMeasure dk] :
    ∃ β : Test m K, Valid β ∧ ∀ x, β x = ∫ k, Φ (x * k.val.val) ∂dk := by
  have lc : LCIntegrable (fun k => pull 1 k.val Φ) dk :=
    lc_test (continuous_pull continuous_const continuous_subtype_val continuous_const)
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨β,b⟩ := lc.exists_integral
  have eq (x) : β x = ∫ k, Φ (x * k.val.val) ∂dk := by
    rw [b.eval]; simp only [pull_apply, inv_one, Units.val_one, Matrix.one_mul]
  obtain ⟨R,r,s,hr⟩ := saturate (isCompact_iff_compactSpace.mpr
    (inferInstance : CompactSpace (maxK (m+1) K))) h.compact h.sub
  refine ⟨β,Valid.of_support r s ?_, eq⟩
  intro x hx
  by_contra hn
  have z (k : maxK (m+1) K) : Φ (x * k.val.val) = 0 := by
    by_contra he
    exact hn (hr _ k.prop x (subset_closure he))
  exact hx (by rw [eq]; simp [z])

lemma re_integral_pos {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {f : X → ℂ}
    (cf : Continuous f) (hf : Integrable f μ)
    (nn : ∀ x, 0 ≤ (f x).re) (x : X) (hx : 0 < (f x).re) :
    0 < (∫ t, f t ∂μ).re := by
  change 0 < RCLike.re (_:ℂ)
  rw [← integral_re hf]
  exact integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp cf) hf.re nn hx.ne'

/-- The cutoff with orbit integral one. -/
lemma cutoff (m : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K] :
    ∃ β : Test m K, Valid β ∧ ∀ x ∈ locus m K,
      ∫ r, β (r.val * x) ∂(localHaar m K) = 1 := by
  let x := frame m K
  have xl : x ∈ locus m K := frame_mem
  obtain ⟨Φ,h,-,hx,hp⟩ := plateau isCompact_singleton isOpen_locus
    (singleton_subset_iff.mpr xl) Subset.rfl
  let dk : Measure (maxK (m+1) K) := Measure.haar
  obtain ⟨β,b,e⟩ := average h dk
  have fix (y) (k : maxK (m+1) K) : β (y * k.val.val) = β y := by
    rw [e,e]
    simp only [Matrix.mul_assoc]
    exact integral_mul_left_eq_self (μ := dk) (fun j => Φ (y * j.val.val)) k
  have cf y : Continuous (fun k : maxK (m+1) K => Φ (y * k.val.val)) := by fun_prop
  have fi y : Integrable (fun k => Φ (y * k.val.val)) dk :=
    (cf y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have nn y : 0 ≤ (Φ y).re := by obtain ⟨r,a,e⟩ := hp y; rw [e]; exact a
  have bn y : 0 ≤ (β y).re := by
    change 0 ≤ RCLike.re (_:ℂ)
    rw [e, ← integral_re (fi y)]
    exact integral_nonneg (fun _ => nn _)
  have bx : 0 < (β x).re := by
    rw [e]
    refine re_integral_pos (cf x) (fi x) (fun _ => nn _) 1 ?_
    simp [hx x rfl]
  let I := ∫ r, β (r.val * x) ∂(localHaar m K)
  have c : Continuous (fun r : MGL m K => β (r.val * x)) := by fun_prop
  have ip : 0 < I.re :=
    re_integral_pos c (c.integrable_of_hasCompactSupport (b.compact_left xl)) (fun _ => bn _) 1
      (by simpa using bx)
  have iz : I ≠ 0 := by intro z; simp [z] at ip
  refine ⟨I⁻¹ • β, b.smaller _ ?_, ?_⟩
  · intro y hy
    refine subset_closure (show y ∈ Function.support β from fun he => hy ?_)
    simp [he]
  intro y hy
  obtain ⟨k,h,rfl⟩ := locus_k hy
  simp_rw [smul_apply, smul_eq_mul, rows_eq]
  rw [integral_const_mul]
  have point (r : MGL m K) :
      β (r.val * (h.val * (x * k.val.val))) = β ((r*h).val * x) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fix]
    rfl
  change I⁻¹ * ∫ r, β (r.val * (h.val * (x * k.val.val))) ∂(localHaar m K) = 1
  have := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (localHaar m K)
  have := Unimodular.right (localHaar m K)
  simp_rw [point]
  rw [integral_mul_right_eq_self (fun r => β (r.val * x)) h]
  exact inv_mul_cancel₀ iz

end OAI.NumberTheory.Langlands.Arch.Rect
