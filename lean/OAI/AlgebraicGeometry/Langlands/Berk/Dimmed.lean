module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import OAI.AlgebraicGeometry.Langlands.Berk.Bright
public import OAI.AlgebraicGeometry.Langlands.Berk.IsCurve.Curve
public import OAI.AlgebraicGeometry.Langlands.Berk.Inner
import OAI.AlgebraicGeometry.Langlands.FiniteSurj
import OAI.AlgebraicGeometry.Langlands.CFF.Cyclic
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints

/-! # Preparing a parameter near a hypothetical chart obstruction -/

@[expose] public section

noncomputable section
open Set Filter Topology OAI.AlgebraicGeometry.Langlands.Affinoid

namespace OAI.AlgebraicGeometry.Langlands.Berk

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsAlgClosed K] [NormedField L] [NormedAlgebra K L] [CompleteSpace L]

variable (K L) in
/-- A chart obstruction with fixed residue field. -/
structure Dimmed where
  A : AffinoidAlg K
  curve : IsCurve A
  x : Berk A
  inner : x ∈ Berk.inner K A
  dark : ¬ Bright K x
  val : A →ₐ[K] L
  norm (a) : ‖val a‖ = x a
  dense : Dense {z | ∃ a b, x b ≠ 0 ∧ val a / val b = z}

variable (D : Dimmed K L)
section
omit [CompleteSpace L]

def Dimmed.Ready (t : D.A) : Prop :=
  ∃ z : D.A →ₐ[K] K, RingHom.ker D.val ≤ RingHom.ker z ∧
    t - algebraMap K D.A (z t) ∉ RingHom.ker z ^ 2

theorem Dimmed.continuous_val : Continuous D.val :=
  (AddMonoidHomClass.lipschitz_of_bound D.val (C := 1) (by
    intro a
    simpa [D.norm] using D.x.le_norm a)).continuous

theorem Dimmed.dense_ready : Dense {t | D.Ready t} := by
  obtain ⟨m,hm,h⟩ := Ideal.exists_le_maximal _
    (RingHom.ker_isPrime D.val).ne_top
  obtain ⟨z,rfl⟩ := exists_pt_of_maximal K m hm
  have := D.curve.1
  have hm0 : RingHom.ker z ≠ ⊥ :=
    fun e => D.curve.2 (Ring.isField_iff_maximal_bot.mpr (e ▸ hm))
  obtain ⟨a,ha,ha'⟩ := CFF.mem_diff_sq _ hm0 hm.ne_top
  change z a = 0 at ha
  intro t
  by_cases ht : t-algebraMap K D.A (z t) ∈ RingHom.ker z ^ 2
  swap
  · exact subset_closure ⟨z,h,ht⟩
  let p (c : K) := t + algebraMap K D.A c * a
  have htend : Tendsto p (𝓝[≠] 0) (𝓝 t) := by
    simpa [p] using (show Continuous p by fun_prop).continuousWithinAt
      (x := 0) (s := {0}ᶜ) |>.tendsto
  apply mem_closure_of_tendsto htend
  filter_upwards [self_mem_nhdsWithin] with c hc
  refine ⟨z,h, fun he => ha' ?_⟩
  simp [p,ha] at he
  have he' := (RingHom.ker z ^ 2).sub_mem he ht
  ring_nf at he'
  have := (RingHom.ker z ^ 2).mul_mem_left (algebraMap K D.A c⁻¹) he'
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at this
  exact this

end

theorem Dimmed.shrink {U : Set (Berk D.A)} (hu : U ∈ 𝓝 D.x) :
    ∃ (E : Dimmed K L) (f : D.A →ₐ[K] E.A),
      (∀ a, E.val (f a) = D.val a) ∧ (∀ y, map f y ∈ U) := by
  obtain ⟨V,hv,hvu,B,f,h,hc⟩ := D.curve.exists_region K hu
  obtain ⟨y,hy⟩ := h.surj (mem_of_mem_nhds hv)
  obtain ⟨g,hg,he⟩ := h.exists_factor_val (mem_of_mem_nhds hv)
  let val := (D.x.lift D.val D.norm).comp g
  have hval a : val (f a) = D.val a := by
    rw [AlgHom.comp_apply, ← AlgHom.comp_apply g f a, he, lift_val]
  rw [← hy] at hv
  refine ⟨⟨B,hc,y,mem_inner_dom h (hy ▸ D.inner) hv, fun hb =>
    D.dark (hy ▸ (bright_dom h hv).mpr hb), val, fun b => ?_, Dense.mono ?_ D.dense⟩,
    f,hval,fun z => hvu (h.mem z)⟩
  · rw [AlgHom.comp_apply,norm_lift,← norm_mapH f hy,← AlgHom.comp_apply,
      h.factor_val hy g hg he,norm_val]
  · rintro _ ⟨a,b,hb,rfl⟩
    rw [← hy] at hb
    exact ⟨f a,f b,hb,by rw [hval,hval]⟩

variable {ι : Type} [Finite ι]
include D

theorem Dimmed.approx {t : ι → L} {S : Set (ι → L)} (hs : S ∈ 𝓝 t) :
    ∃ (E : Dimmed K L) (a : ι → E.A), E.val ∘ a ∈ S := by
  obtain ⟨u,hu,h⟩ := mem_closure_iff_nhds.mp
    ((dense_pi univ (fun (_ : ι) _ => D.dense)) t) S hs
  choose p q hq he using fun i => h i trivial
  have hn : ∀ᶠ y in 𝓝 D.x, ∀ i, y (q i) ≠ 0 :=
    eventually_all.mpr fun i => (continuous_eval _).continuousAt.eventually_ne (hq i)
  obtain ⟨E,f,hf,hm⟩ := D.shrink hn
  have hq' i : IsUnit (f (q i)) := isUnit K (fun y => hm y i)
  refine ⟨E,fun i => f (p i) * Ring.inverse (f (q i)), ?_⟩
  convert hu using 1
  ext i
  rw [Function.comp_apply, ← he, ← hf, ← hf, eq_div_iff
    ((hq' i).map E.val).ne_zero, ← map_mul,mul_assoc,Ring.inverse_mul_cancel _ (hq' i),mul_one]

open MvPolynomial

section
omit D [Finite ι] [IsAlgClosed K] [IsUltrametricDist K] [CompleteSpace K]
variable {A : Type} [NormedCommRing A]

private theorem joint : Continuous fun z : A × Berk A => z.2 z.1 := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply ((continuous_eval z.1).comp continuous_snd |>.tendsto z).congr_dist
  apply squeeze_zero_norm (a := fun z' => dist z.1 z'.1)
  · intro z'
    simpa using z'.2.lipschitz.dist_le_mul z.1 z'.1
  · simpa using (continuous_const (y := z.1) |>.dist continuous_fst |>.tendsto z)

private theorem ca [NormedAlgebra K A] (p : MvPolynomial ι K) :
    Continuous fun t : ι → A => aeval t p := by
  induction p using MvPolynomial.induction_on with
  | C => simp [continuous_const]
  | add p q i j => simpa using! i.add j
  | mul_X p n i => simpa using! i.mul (continuous_apply n)

end

/-- Approximate with control both in L and uniformly (by polynomial norms).
Moreover each coordinate can serve as a parameter. -/
theorem Dimmed.prepare {t : ι → L} {S : Set (ι → L)} (hs : S ∈ 𝓝 t)
    {P : Set (MvPolynomial ι K → ℝ)} (hp : P ∈ 𝓝 (fun p => ‖aeval t p‖)) :
    ∃ (E : Dimmed K L) (a : ι → E.A), E.val ∘ a ∈ S ∧
      (∀ y : Berk E.A, (fun p => y (aeval a p)) ∈ P) ∧ (∀ i, E.Ready (a i)) := by
  obtain ⟨E,a,hs',hp'⟩ := D.approx (inter_mem (interior_mem_nhds.mpr hs)
    ((continuous_pi fun p => (ca p).norm).tendsto t (interior_mem_nhds.mpr hp)))
  have hx : (fun p => E.x (aeval a p)) ∈ interior P := by
    simp only [← E.norm, ← AlgHom.comp_apply E.val,comp_aeval]
    exact hp'
  obtain ⟨F,f,hv,h⟩ := E.shrink <| (continuous_pi fun p => continuous_eval (aeval a p)).tendsto
    _ (isOpen_interior.mem_nhds hx)
  let b := fun i => f (a i)
  have hs'' : F.val ∘ b ∈ interior S := by
    rwa [show F.val ∘ b = E.val ∘ a from funext fun i => hv _]
  have hc : Continuous (fun z : (ι → F.A) × Berk F.A => fun p : MvPolynomial ι K =>
      z.2 (aeval z.1 p)) :=
    continuous_pi fun p => joint.comp (((ca p).comp continuous_fst).prodMk continuous_snd)
  obtain ⟨u,v,hu,_,hu',hv',hp⟩ := generalized_tube_lemma
    (isCompact_singleton (x := b)) isCompact_univ ((isOpen_interior (s := P)).preimage hc)
    (by
      rintro ⟨_,y⟩ ⟨rfl : _ = _,_⟩
      change (fun p => y (aeval b p)) ∈ interior P
      unfold b
      rw [← comp_aeval]
      exact h y)
  obtain ⟨c,⟨hcu,hcs⟩,hr⟩ := mem_closure_iff_nhds.mp (dense_pi univ
    (fun _ _ => F.dense_ready) b) _ <| inter_mem (hu.mem_nhds (hu' rfl))
    ((continuous_pi fun i => F.continuous_val.comp (continuous_apply i)).tendsto b
      (mem_interior_iff_mem_nhds.mp hs''))
  exact ⟨F,c,hcs,fun y => interior_subset (hp (a := (c,y)) ⟨hcu,hv' trivial⟩),
    fun i => hr i trivial⟩

omit D

variable (K) in
/-- Local inverse criterion in the form used here. -/
def Emergence : Prop :=
  ∀ {L : Type} [NormedField L] [NormedAlgebra K L] [CompleteSpace L]
    (D : Dimmed K L) {B : Type} [NormedCommRing B] [NormedAlgebra K B]
    [IsUltrametricDist B] [CompleteSpace B] [Affinoid K B] (f : B →ₐ[K] D.A),
    IsCurve B →
    (∃ t, D.Ready (f t)) →
    (∀ J : IntermediateField K L, IsClosed (J : Set L) →
      (∀ a, D.val (f a) ∈ J) → (∀ x : L, x ∈ J)) →
    Bright K (map f D.x) → False

end OAI.AlgebraicGeometry.Langlands.Berk
