module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Spin
public import OAI.NumberTheory.Langlands.Reel.Tint

/-!
# Averaging on a painted subgroup

Reduction to scalars for continuous matrix fields under Haar integral.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open Test

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

lemma clopen_paint (C : Reel K) (i : C.mask.G) : IsClopen {x | C.paint x = i} :=
  (isClopen_discrete {i}).preimage C.paint.continuous

lemma prob_paint (C : Reel K) :
    (haarProb C.base.G).real {x | C.paint x = 1} = 1 / C.mask.d := by
  let := Fintype.ofFinite C.mask.G
  let μ := haarProb C.base.G
  let s (i) := {x | C.paint x = i}
  have m (i) : MeasurableSet (s i) := (clopen_paint C i).isClosed.measurableSet
  have e (i) : μ.real (s i) = μ.real (s 1) := by
    obtain ⟨y,rfl⟩ := C.paint_surjective i
    rw [← (measurePreserving_mul_left μ y).measureReal_preimage (m _).nullMeasurableSet,
      show (y*·) ⁻¹' s (C.paint y) = s 1 from by ext; simp [s]]
  have u : ⋃ i ∈ Finset.univ, s i = Set.univ := by ext; simp [s]
  rw [eq_div_iff (by exact_mod_cast C.mask.d_pos.ne'),mul_comm]
  calc
    _ = ∑ _i : C.mask.G, μ.real (s 1) := by
      simp [← C.mask.card_G, Nat.card_eq_fintype_card,μ,s]
    _ = ∑ i, μ.real (s i) := Finset.sum_congr rfl (fun i _ => (e i).symm)
    _ = 1 := by
      rw [← measureReal_biUnion_finset _ (fun i _ => m i),u]
      · simp [μ]
      · exact fun i _ j _ n => Set.disjoint_left.mpr fun _ a b => n (a.symm.trans b)

lemma integrate_linear {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : X → E} (hf : Integrable f μ) (φ : E → F)
    (a : ∀ x y, φ (x+y) = φ x + φ y) (s : ∀ (c : ℝ) x, φ (c • x) = c • φ x) :
    (∫ x, φ (f x) ∂μ) = φ (∫ x, f x ∂μ) := by
  let l : E →ₗ[ℝ] F := { toFun := φ, map_add' := a, map_smul' := s }
  exact l.toContinuousLinearMap.integral_comp_comm hf

lemma integrable_compact {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] {f : X → E} (h : Continuous f)
    {μ : Measure X} [IsFiniteMeasure μ] : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma through {X E F : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : X → E} (hf : Continuous f) (φ : E → F)
    (a : ∀ x y, φ (x+y) = φ x + φ y) (s : ∀ (c : ℝ) x, φ (c • x) = c • φ x) :
    (∫ x, φ (f x) ∂μ) = φ (∫ x, f x ∂μ) :=
  integrate_linear (integrable_compact hf) φ a s

namespace Tinting

variable {n : ℕ} {B : Movie K n 1} (h : B.τ.Arch)
include h

lemma spin {x} (hx : B.C.paint x = 1) : Spin (B.τ.T x) :=
  ⟨(h.unitary hx).1,(h.unitary hx).2⟩

lemma schur {M : Cub n}
    (c : ∀ x, B.C.paint x = 1 → B.τ.T x * M = M * B.τ.T x) :
    ∃ z : ℂ, M = z • 1 := by
  have all (A : Cub n) : A * M = M * A := by
    have mem : A ∈ Submodule.span ℂ (Set.range B.τ.T) := h.span.symm ▸ Submodule.mem_top
    induction mem using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨x,rfl⟩ := m
      by_cases p : B.C.paint x = 1
      · exact c x p
      · simp [h.T_zero p]
    | zero => simp
    | add _ _ _ _ e f => rw [add_mul,mul_add,e,f]
    | smul _ _ _ e => rw [smul_mul_assoc,mul_smul_comm,e]
  obtain ⟨z,hz⟩ := Matrix.mem_range_scalar_iff_commute_single.mpr (fun _ _ _ => all _)
  refine ⟨z,?_⟩
  rw [← hz]
  ext; simp [one_apply,scalar_apply,diagonal_apply]

lemma zero_mean {x} (p : B.C.paint x = 1) (ne : B.τ.T x ≠ 1) :
    (∫ y, B.τ.T y ∂haarProb B.C.base.G) = 0 := by
  let μ := haarProb B.C.base.G
  let M := ∫ y, B.τ.T y ∂μ
  have l y (hy : B.C.paint y = 1) : B.τ.T y * M = M := by
    simpa only [h.T_mul hy,
      through μ h.continuous (B.τ.T y * ·) (mul_add _) (fun _ _ => mul_smul_comm ..)]
      using integral_mul_left_eq_self (μ:=μ) B.τ.T y
  obtain ⟨z,e⟩ := schur h (M:=M) (by
    intro y hy
    rw [l y hy]
    symm
    simpa only [h.T_mul' _ hy,
      through μ h.continuous (· * B.τ.T y) (fun _ _ => add_mul ..) (fun _ _ => smul_mul_assoc ..)]
      using integral_mul_right_eq_self (μ:=μ) B.τ.T y)
  have : z = 0 := by
    have := l x p
    rw [e,mul_smul_comm,mul_one] at this
    by_contra hz
    exact ne (smul_right_injective _ hz this)
  exact e.trans (by rw [this,zero_smul])

lemma average [NeZero n] {f : B.C.base.G → Cub n} (cf : Continuous f)
    (adj : ∀ x, (f x)ᴴ = f x)
    (eqv : ∀ a, B.C.paint a = 1 → ∀ x, f (a*x) = wash (B.τ.T a) (f x)) :
    (∫ x, f x ∂haarProb B.C.base.G) =
      (∫ x, tr (f x) / n ∂haarProb B.C.base.G) • 1 := by
  let μ := haarProb B.C.base.G
  rw [integral_div, through μ cf tr tr_add tr_smul]
  let M := ∫ x, f x ∂μ
  change M = (tr M / _) • 1
  obtain ⟨z,e⟩ := schur h (M:=M) (by
    intro a p
    have m : wash (B.τ.T a) M = M := by
      simpa only [eqv a p,through μ cf (wash (B.τ.T a)) (wash_add _) (wash_smul _)]
        using integral_mul_left_eq_self (μ:=μ) f a
    calc
      _ = wash (B.τ.T a) M * B.τ.T a := by rw [wash,mul_assoc,(spin h p).left,mul_one]
      _ = _ := by rw [m])
  have symmetric : Mᴴ = M := by
    unfold M
    rw [← through μ cf conjTranspose conjTranspose_add
      (by intros; simp)]
    simp only [adj]
  have real : star z = z := by
    rw [e,conjTranspose_smul,conjTranspose_one] at symmetric
    simpa using congrArg (fun X : Cub n => X 0 0) symmetric
  obtain ⟨r,rfl⟩ := Complex.conj_eq_iff_real.mp real
  rw [e,Complex.coe_smul,tr_smul,tr_one,Fintype.card_fin,
    mul_div_cancel_right₀ _ (by exact_mod_cast NeZero.ne n)]

end Tinting

end OAI.NumberTheory.Langlands.BlochKato.SW
