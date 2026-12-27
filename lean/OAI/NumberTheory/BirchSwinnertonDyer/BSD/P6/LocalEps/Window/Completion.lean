module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window.Principal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window.Gauss
import Mathlib.Analysis.Normed.Module.Completion

/-! Pass to the completion for the two-ended Gauss norm. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window

open AddMonoidAlgebra

variable {Λ : Type} [AddCommMonoid Λ] [LinearOrder Λ]

structure Model (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (b : Band Λ) where
  R : Type
  [ring : NormedCommRing R]
  [ultra : IsUltrametricDist R]
  [one : NormOneClass R]
  [complete : CompleteSpace R]
  [alg : NormedAlgebra K R]
  ι : K[Λ] →ₐ[K] R
  norm_ι (f) : ‖ι f‖ = b.N f
  dense : DenseRange ι
  lift {B : Type} [NormedCommRing B] [NormedAlgebra K B] [CompleteSpace B]
      (φ : K[Λ] →ₐ[K] B) (hφ : ∀ f, ‖φ f‖ ≤ b.N f) :
    ∃ ψ : R →A[K] B, ∀ f, ψ (ι f) = φ f

attribute [instance] Model.alg Model.ring Model.ultra Model.one Model.complete

namespace Model

open UniformSpace UniformSpace.Completion


private lemma lift_compl {K : Type} [NontriviallyNormedField K]
    {A : Type} [NormedCommRing A] [NormedAlgebra K A]
    {B : Type} [NormedCommRing B] [NormedAlgebra K B] [CompleteSpace B]
    (φ : A →ₐ[K] B) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) :
    ∃ ψ : Completion A →A[K] B, ∀ x : A, ψ (x : Completion A) = φ x := by
  have hc : Continuous φ.toRingHom :=
    (φ.toLinearMap.mkContinuous 1 (fun x => (one_mul ‖x‖).symm ▸ hφ x)).continuous
  refine ⟨{
    __ := extensionHom φ.toRingHom hc
    commutes' := ?_
    cont := continuous_extension
  }, extensionHom_coe _ hc⟩
  intro x
  exact (extensionHom_coe _ hc (algebraMap K A x)).trans (φ.commutes x)

private lemma make {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {b : Band Λ}
    {A : Type} [NormedCommRing A] [NormedAlgebra K A] [CompleteSpace A]
    (i : K[Λ] →ₐ[K] A) (hi : ∀ f, ‖i f‖ = b.N f) (hd : DenseRange i)
    (hl : ∀ {B : Type} [NormedCommRing B] [NormedAlgebra K B] [CompleteSpace B],
      ∀ φ : K[Λ] →ₐ[K] B, (∀ f, ‖φ f‖ ≤ b.N f) →
      ∃ ψ : A →A[K] B, ∀ f, ψ (i f) = φ f) :
    Nonempty (Model K b) := by
  have : NormOneClass A := ⟨by simpa [b.N_one] using hi 1⟩
  have : IsUltrametricDist A := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    intro x y

    refine hd.induction_on₂ ?_ ?_ x y
    · exact isClosed_le ((continuous_fst.add continuous_snd).norm)
        (continuous_fst.norm.max continuous_snd.norm)
    · intro f g
      rw [← map_add, hi, hi, hi]
      exact b.N_add f g
  exact ⟨{
    R := A
    ι := i
    norm_ι := hi
    dense := hd
    lift := hl
  }⟩

theorem exists_model (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    (b : Band Λ) : Nonempty (Model K b) := by
  let : NormedCommRing K[Λ] :=
    { (b.ringNorm (K := K)).toNormedRing, (inferInstance : CommRing K[Λ]) with }
  let : NormedAlgebra K K[Λ] := ⟨fun a f => by
    rw [Algebra.smul_def]
    simpa only [b.N_algebraMap] using! b.N_mul (algebraMap K _ a) f⟩
  let i : K[Λ] →ₐ[K] Completion K[Λ] := { coeRingHom with commutes' := fun _ => rfl }
  exact make i norm_coe denseRange_coe lift_compl


variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {b : Band Λ} (M : Model K b)

lemma lower [IsOrderedCancelAddMonoid Λ] (x : M.R) (hx : x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : M.R, c * ‖y‖ ≤ ‖x * y‖ := by
  obtain ⟨f₀, hf₀⟩ := M.dense.exists_dist_lt x (norm_pos_iff.mpr hx)
  rw [dist_comm, dist_eq_norm] at hf₀
  have he := (M.norm_ι f₀).symm.trans (stable_norm hf₀)
  obtain ⟨c, hc, hc'⟩ := b.lower (f₀ := f₀) (by rw [he]; exact norm_pos_iff.mpr hx)
  have hh (z y : M.R) : b.N f₀ ≤ ‖z - M.ι f₀‖ ∨ c * ‖y‖ ≤ ‖z*y‖ := by
    refine M.dense.induction_on₂ ?_ ?_ z y
    · exact (isClosed_le continuous_const ((continuous_fst.sub continuous_const).norm)).union
        (isClosed_le (continuous_const.mul continuous_snd.norm)
          ((continuous_fst.mul continuous_snd).norm))
    · intro f g
      rw [← map_sub, ← map_mul, M.norm_ι, M.norm_ι, M.norm_ι]
      exact or_iff_not_imp_left.mpr fun h => hc' f g (lt_of_not_ge h)
  rw [norm_sub_rev, ← he] at hf₀
  exact ⟨c, hc, fun y => (hh x y).resolve_left hf₀.not_ge⟩

structure Point (K : Type) [NormedCommRing K] (b : Band Λ) where
  r : Radius Λ
  within : b.within r
  val : Multiplicative Λ →* K
  bound (i) : ‖val (.ofAdd i)‖ ≤ r.w i


section
variable {B : Type} [NormedCommRing B] [NormedAlgebra K B] [CompleteSpace B] [IsUltrametricDist B]
variable (x : Point B b)

private lemma eval_exists : ∃ ψ : M.R →A[K] B, ∀ f, ψ (M.ι f) =
    AddMonoidAlgebra.lift K B Λ x.val f :=
  M.lift _ fun f =>
    (x.r.eval_le x.val x.bound f).trans (b.bound_of_within x.within f)

@[no_expose] def eval : M.R →A[K] B := (M.eval_exists x).choose

lemma eval_ι (f) : M.eval x (M.ι f) = AddMonoidAlgebra.lift K B Λ x.val f :=
  (M.eval_exists x).choose_spec f

lemma eval_ι_le (f) : ‖M.eval x (M.ι f)‖ ≤ x.r.gauss f := by
  rw [M.eval_ι]
  exact x.r.eval_le _ x.bound f

lemma eval_le (z) : ‖M.eval x z‖ ≤ ‖z‖ := by
  refine M.dense.induction_on z (isClosed_le (M.eval x).continuous.norm continuous_norm) ?_
  intro f
  rw [M.norm_ι]
  exact (M.eval_ι_le x f).trans (b.bound_of_within x.within f)

private lemma eval_mul [CompleteSpace K] (x : Point K b) (z t : M.R) (h : ‖z*t - 1‖ < 1) :
    ‖M.eval x z‖ * ‖M.eval x t‖ = 1 := by
  have hh := (M.eval_le x _).trans_lt h
  rw [map_sub, map_one] at hh
  have he := stable_norm (y := 1) (hh.trans_eq norm_one.symm)
  rwa [map_mul, norm_mul, norm_one] at he

end

lemma unit [CompleteSpace K] [IsOrderedCancelAddMonoid Λ] {z : M.R} (hz : IsUnit z) :
    ∃ (i : Λ) (a : K), a ≠ 0 ∧ ∀ x : Point K b, ‖M.eval x z‖ = ‖a‖ * x.r.w i := by
  obtain ⟨t, ht⟩ := hz.exists_right_inv
  have ho : IsOpen {y | ‖z*y - 1‖ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨g, hg⟩ := M.dense.exists_mem_open ho ⟨t, by simp [ht]⟩
  have ho' : IsOpen {y | ‖y * M.ι g - 1‖ < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  obtain ⟨f, hf⟩ := M.dense.exists_mem_open ho' ⟨z, hg⟩
  have h : b.N (f*g - 1) < 1 := by
    rw [← M.norm_ι, map_sub, map_mul, map_one]
    exact hf
  obtain ⟨i, ha, hm⟩ := b.monomial h
  refine ⟨i, _, ha, fun x => ?_⟩
  have hfg := M.eval_mul x _ _ hf
  have hzg := M.eval_mul x _ _ hg
  obtain ⟨h1,h2⟩ := hm _ x.within
  rw [h2, ← sharp (norm_nonneg _) (M.eval_ι_le x f) (M.eval_ι_le x g) hfg.ge h1]
  exact mul_right_cancel₀ (right_ne_zero_of_mul (hfg.symm ▸ one_ne_zero))
    (hzg.trans hfg.symm)


def term (i : Λ) : M.R := M.ι (single i 1)

lemma eval_term {B : Type} [NormedCommRing B] [NormedAlgebra K B] [CompleteSpace B] [IsUltrametricDist B]
    (x : Point B b) (i : Λ) : M.eval x (M.term i) = x.val (.ofAdd i) := by
  rw [term, eval_ι, lift_single, one_smul]

lemma term_pow (i : Λ) (n : ℕ) : M.term i ^ n = M.term (n • i) := by
  rw [term, ← map_pow, single_pow, one_pow, term]

lemma term_inv {i j : Λ} (h : i + j = 0) : M.term i * M.term j = 1 := by
  rw [term, term, ← map_mul, single_mul_single, h, one_mul]
  exact map_one M.ι

lemma nontrivial : Nontrivial M.R :=
  ⟨1, 0, fun h => zero_ne_one' ℝ (by simpa using congr_arg norm h.symm)⟩

lemma criterion [IsOrderedCancelAddMonoid Λ] (i : Λ)
    (hi : ∀ j, ∃ n : ℕ, n • i = j ∨ n • i + j = 0) :
    Criterion K (M.term i) := by
  refine ⟨M.dense.mono ?_, M.lower⟩
  rintro _ ⟨f, rfl⟩
  change Fractional _ _ _
  induction f using AddMonoidAlgebra.induction_on with
  | of j =>
    change Fractional _ (M.term j) K
    obtain ⟨n, rfl | he⟩ := hi j
    · rw [← M.term_pow]
      exact .pow n
    · exact .inv_pow (n := n) (by rw [M.term_pow, M.term_inv he])
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | smul a f hf => rw [map_smul, Algebra.smul_def]; exact .mul (.constant a) hf

end Model

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window
