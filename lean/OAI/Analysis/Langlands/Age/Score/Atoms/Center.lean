module

public import OAI.Analysis.Langlands.Age.Note
public import OAI.Analysis.Langlands.Age.Score.Atom
public import OAI.NumberTheory.Langlands.UOpsDual
import OAI.NumberTheory.Langlands.FourierCorrelation
import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleComp
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.Analysis.Langlands.FourierBasic
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The pitch-fixed projection

Distance characterization: lower bound via density in the orthogonal
complement of vectors with vanishing central samples; upper bound via
finite pitch averages cancelling prescribed frequencies.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Real Topology RealInnerProductSpace OAI.Analysis.Langlands.Frobenius

namespace OAI.Analysis.Langlands.Age.Score.Atoms

open NumberTheory.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {M : Score G} {Z : UDual G → Measure ℝ}

private theorem projection_bound (f : Age G) (D₀ : Submodule ℝ (Age G))
    (shift : ∀ g : Age G, ∀ t, g.slide t - g ∈ D₀)
    (a : ℝ) (h : ∀ g ∈ D₀, a ≤ ‖M.vec (f - g)‖ ^ 2) :
    a ≤ ‖M.fixed.starProjection (M.vec f)‖ ^ 2 := by
  let D := Submodule.map M.vec D₀
  have e : Dᗮ ≤ M.fixed := by
    intro x hx g t
    have hd : M.vec (g.slide t - g) ∈ D := ⟨_,shift g t,rfl⟩
    have hz := hx _ hd
    rw [real_inner_comm, map_sub, inner_sub_right] at hz
    exact sub_eq_zero.mp hz
  have em : M.vec f - M.fixed.starProjection (M.vec f) ∈ D.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.orthogonal_le e (Submodule.sub_starProjection_mem_orthogonal _)
  rw [← sub_sub_cancel (M.vec f) (M.fixed.starProjection (M.vec f))]
  suffices closure (D : Set M.Space) ⊆ {x | a ≤ ‖M.vec f - x‖ ^ 2} from
    this em
  refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))

  rintro _ ⟨g,hg,rfl⟩
  rw [mem_ofPred, ← map_sub]
  exact h g hg

private theorem marginal_le {α : Type} (a b : α → ℝ → ℝ) (bp : ∀ x t, 0 ≤ b x t)
    {B} (s : HasSum (Function.uncurry b) B) (e : ∀ x, a x 0 = b x 0) :
    ∑' x, a x 0 ≤ B := by
  simp_rw [e]
  rw [← s.tsum_eq]
  have i : Function.Injective (fun x : α => (x, (0:ℝ))) := fun _ _ h => congrArg Prod.fst h
  exact Summable.tsum_le_tsum_of_inj _ i (fun _ _ => bp ..) (fun _ => le_rfl)
    (s.summable.comp_injective i) s.summable

private theorem projection_lower (h : M.Atoms Z) (f : Age G) :
    ∑' ρ, atom Z f ρ 0 ≤ ‖M.fixed.starProjection (M.vec f)‖ ^ 2 := by
  let D : Submodule ℝ (Age G) := {
    carrier := {g | ∀ ρ, g.sample ρ 0 = 0}
    zero_mem' := by simp
    add_mem' := fun hx hy ρ => by simp [hx ρ,hy ρ]
    smul_mem' := fun _ _ hx ρ => by simp [hx ρ] }
  refine projection_bound f D (fun g t ρ => by simp [sample_slide]) _ (fun g hg => ?_)
  refine marginal_le (atom Z f) (atom Z (f-g)) (atom_nonneg _ _) (h (f-g)) (fun ρ => ?_)
  have ez : g.sample ρ 0 = 0 := hg ρ
  simp [atom,ez]

private theorem projection_slide (f : Age G) (t) :
    M.fixed.starProjection (M.vec (f.slide t)) = M.fixed.starProjection (M.vec f) := by
  rw [← sub_eq_zero, ← map_sub]
  have h : M.vec (f.slide t) - M.vec f ∈ M.fixedᗮ :=
    fun x hx => by rw [inner_sub_right, hx f t, sub_self]
  exact (Submodule.starProjection_apply_eq_zero_iff _).mpr h

private theorem kill (f : Age G) (s : Finset ℝ) :
    ∃ g : Age G, M.fixed.starProjection (M.vec g) = M.fixed.starProjection (M.vec f) ∧
      (∀ ρ t, ‖g.sample ρ t‖ ≤ ‖f.sample ρ t‖) ∧
      (∀ ρ, g.sample ρ 0 = f.sample ρ 0) ∧
      ∀ ρ t, t ∈ s → t ≠ 0 → g.sample ρ t = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨f,rfl,by simp, by simp, by simp⟩
  | @insert t s _ ih =>
    obtain ⟨g,e,b,z,k⟩ := ih
    refine ⟨(2:ℝ)⁻¹ • (g + g.slide (π / t)), ?_, fun ρ x => ?_, fun ρ => ?_,
      fun ρ x hx hn => ?_⟩
    · simp only [map_add, map_smul, projection_slide, e, ← two_smul ℝ]
      rw [inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
    · rw [sample_smul, sample_add, sample_slide, norm_smul]
      refine le_trans ?_ (b _ _)
      refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (norm_nonneg _)).trans ?_
      rw [norm_smul]
      simp
      linarith
    · simp only [sample_smul, sample_add, sample_slide]
      simp [z, ← two_smul ℝ]
    · rw [sample_smul, sample_add, sample_slide]
      rcases Finset.mem_insert.mp hx with rfl|hx
      · rw [timeChar_apply, show (Multiplicative.ofAdd (π / x)).toAdd = π / x from rfl, Complex.ofReal_div]
        have : (x:ℂ) ≠ 0 := by exact_mod_cast hn
        rw [show Complex.I * x * (π / x : ℂ) = π * Complex.I by field_simp, Complex.exp_pi_mul_I]
        simp
      · simp [k ρ x hx hn]

theorem center (h : M.Atoms Z) (f : Age G) :
    ‖M.fixed.starProjection (M.vec f)‖ ^ 2 = ∑' ρ, atom Z f ρ 0 := by
  refine le_antisymm ?_ (projection_lower h f)
  choose g e b z k using kill (M := M) f
  let l (x : UDual G × ℝ) := if x.2 = 0 then atom Z f x.1 0 else 0
  have lim : Tendsto (fun s => ∑' x, Function.uncurry (atom Z (g s)) x) atTop (𝓝 (∑' x, l x)) := by
    refine tendsto_tsum_of_dominated_convergence (h f).summable ?_ (Eventually.of_forall ?_)
    · rintro ⟨ρ,t⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ({t} : Finset ℝ)] with s ht
      have hs := ht (Finset.mem_singleton_self _)
      by_cases hn : t = 0
      · simp [l,hn,atom,z]
      · simp [l,hn,atom,k s ρ t hs hn]
    · rintro s ⟨ρ,t⟩
      change ‖atom Z (g s) ρ t‖ ≤ atom Z f ρ t
      rw [Real.norm_of_nonneg (atom_nonneg ..)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b s ρ t) _) measureReal_nonneg
  have inj : Function.Injective (fun ρ : UDual G => (ρ,(0:ℝ))) := fun _ _ e => congrArg Prod.fst e
  rw [← inj.tsum_eq (by rintro ⟨ρ,t⟩; simp [l]; aesop)] at lim
  simp only [l, ite_true] at lim
  refine ge_of_tendsto' lim fun s => ?_
  rw [(h _).tsum_eq, ← e s]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le ..) _


open scoped ComplexConjugate

private theorem conj_zero (Y : UDual G) (j : C(G,ℂ)) (hj : Y.dual.fourier j = 0) :
    Y.fourier (fun g => conj (j g)) = 0 := by
  rw [← Y.proj_eq_zero]
  ext g
  have char (x) : Y.dual.char x = conj (Y.char x) :=
    (Y.char_dual x).trans (Y.urep.char_inv x)
  have e := Y.dual.proj_apply (integrable_haarProb_continuous j.continuous) g
  rw [Y.dual.proj_eq_zero.mpr hj] at e
  rw [Y.proj_apply (integrable_haarProb_continuous (by fun_prop))]
  simpa [← integral_conj, char] using congrArg (starRingEnd ℂ) e.symm

private theorem coeff_real_zero (X Y : UDual G) (ne : Y ≠ X) (nd : Y ≠ X.dual)
    (l : Module.Dual ℝ X.Mat) :
    Y.fourier (fun g => (l (X.ρ g):ℂ)) = 0 := by
  let c : Module.Dual ℂ X.Mat := Module.Dual.extendRCLike l
  let j : C(G,ℂ) := ∑ i, ∑ k, c (Matrix.single i k 1) • X.coeff i k
  have ej g : j g = c (X.ρ g) := by
    nth_rw 1 [Matrix.matrix_eq_sum_single (X.ρ g)]
    simp only [map_sum,j,ContinuousMap.sum_apply,ContinuousMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_mul,mul_comm,← smul_eq_mul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
    rfl
  have re g : (j g).re = l (X.ρ g) := by
    rw [ej]
    exact Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) l _
  have off (V : UDual G) (n : V ≠ X) : V.fourier j = 0 := by
    rw [← V.fourierCLM_apply]
    simp [j,map_sum,UDual.fourierCLM_apply,V.fourier_coeff_ne n]
  have e : (fun g => (l (X.ρ g):ℂ)) =
      (2:ℂ)⁻¹ • (⇑j + fun g => conj (j g)) := by
    funext g
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Complex.add_conj,re]
    push_cast; ring
  have n : Y.dual ≠ X := fun h => nd (by rw [← h,Y.dual_dual])
  rw [e, Y.fourier_smul, Y.fourier_add (integrable_haarProb_continuous j.continuous)
    (integrable_haarProb_continuous (by fun_prop)), off Y ne, conj_zero _ _ (off _ n)]
  simp

theorem atomLaw (h : M.Atoms Z) (X : UDual G) (b : ℝ)
    (hX : (Z X).real {0} = b * X.dim) (hd : (Z X.dual).real {0} = b * X.dim) :
    M.AtomLaw X.ρ b := by
  classical
  intro l f hf
  let j : C(G,ℂ) := ⟨_, Complex.continuous_ofReal.comp
    (l.continuous_of_finiteDimensional.comp X.urep.continuous_ρ)⟩
  have jg g : j g = (l (X.ρ g):ℂ) := rfl
  have samp (Y : UDual G) : f.sample Y 0 = Y.fourier j := by
    change _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample f.song Y 0 = _
    rw [_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.sample_eq_fourier_angFT f.int_song]
    congr 1
    funext g
    rw [angFT_zero,jg,← hf]
    exact integral_complex_ofReal
  let s : Finset (UDual G) := {X,X.dual}
  have off (Y : UDual G) (hy : Y ∉ s) : Y.fourier j = 0 := by
    simp [s] at hy
    exact coeff_real_zero X Y hy.1 hy.2 l
  have p := parseval_finite off
  simp_rw [jg, Complex.norm_real, Real.norm_eq_abs,sq_abs] at p
  rw [center h, tsum_eq_sum (s := s) (fun Y hy => by simp [atom,samp,off Y hy]),
    p,Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y hy => ?_
  rw [atom,samp]
  simp [s] at hy
  rcases hy with rfl|rfl
  · rw [hX]; ring
  · rw [hd,X.dim_dual]; ring

end OAI.Analysis.Langlands.Age.Score.Atoms
