module

public import OAI.NumberTheory.Langlands.ArchRS.Eventual
public import OAI.NumberTheory.Langlands.ArchRS.ArchRSFE
import OAI.NumberTheory.Langlands.Mellin
import OAI.NumberTheory.Langlands.MGL.UnipQLemmas
import OAI.NumberTheory.Langlands.AddCharacter.MatFourier

/-!
# Integral FE on principal series

Insert the rectangle, use its rank step identities, and the
Godement–Jacquet operator functional equation in expansion form.

Also nonvanishing, via spanning property of the operator with tests
restricted to those with certain divisibility. The induction for
nonvanishing is separate and works entirely at a point far to the right.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArchRS

open Arch MGL RS Arch.Rect GJ Filter _root_.MeasureTheory
open scoped SchwartzMap Matrix.Norms.Elementwise Topology
attribute [local instance low] archAlgebra LocalFld.finiteDimensional
set_option autoImplicit false

variable {n m : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K]

open scoped RecKit Toolkit

local notation "ψ" => stdCharacter K

/-- FE for equal-rank integrals. -/
def EFE (χ τ : Fin n → LocalChar K) : Prop :=
  ∀ Y ∈ model ψ χ, ∀ Z ∈ model ψ⁻¹ τ, ∀ f ∈ vecGauss n K,
    Has (unipLocalQ n K) (factor χ τ)
      (fun s => equalL Y f s Z)
      (fun s => equalL (tilde Y) (vecFT ψ f) s (tilde Z))

/-- FE for adjacent-rank integrals. -/
def UFE (χ : Fin (m+1) → LocalChar K) (τ : Fin m → LocalChar K) : Prop :=
  ∀ Z ∈ model ψ χ, ∀ X ∈ model ψ⁻¹ τ,
    Has (unipLocalQ m K) (factor χ τ)
      (fun s => adjL X s Z)
      (fun s => adjL (tilde X) s (tilde Z))

variable [RecKit]

theorem UFE.equal {χ : Fin (m+1) → LocalChar K} {τ : Fin m → LocalChar K}
    (ih : UFE χ τ) (a : LocalChar K) : EFE χ (Fin.snoc τ a) := by
  intro Y hy Z hz f hf
  let f' := vecFT ψ f
  refine has_span (equalL Y f) (fun s => (equalL (tilde Y) f' s).comp tildeL) ?_
    (snoc_span (neg_ne K) τ a hz)
  rintro _ ⟨X, hx, Φ, hΦ, rfl⟩
  obtain ⟨P, hp, hs⟩ := exists_rowSplit hΦ hf
  -- simultaneous expansion in the lower rank
  obtain ⟨_, _, _, hw, he⟩ := (pairFE χ hp a).whFE (pos_ne K) Y hy
  have h := has_combination (adjL X) (adjL (tilde X)) (fun i => ih _ (hw i) X hx) he
  rw [factor_snoc, Nat.add_sub_cancel, mul_assoc]
  refine (h.smul_dual _).transfer ?_ ?_
  · have hu := (uniform (neg_ne K) τ).equal (uniform (pos_ne K) χ) (inv_inv _) a
    exact hu.mono fun _ hh => hh X hx Y hy hs
  · have hu := (uniform_dual (neg_ne K) τ (inv_inv _)).equal
        (uniform_dual (pos_ne K) χ rfl) rfl a⁻¹
    have hs' : RowSplit (matFT ψ P) (matFT ψ Φ) f' := by
      intro x
      rw [coe_matFT (pos_ne K), coe_matFT (pos_ne K), coe_vecFT (pos_ne K)]
      exact AddCharacter.fourierMat_row _ hs _
    filter_upwards [hu] with s hh
    have hb := hh _ ⟨X, hx, rfl⟩ _ ⟨Y, hy, rfl⟩ hs'
    rw [LinearMap.comp_apply, show tildeL _ = _ from dual_D (neg_ne K) a hx Φ,
      inv_inv, map_smul]
    exact hb.smul _

private theorem vecFT_inv_gauss {f} (hf : f ∈ vecGauss m K) :
    vecFT ψ⁻¹ f ∈ vecGauss m K := by
  have : vecFT ψ⁻¹ f = vecFT ψ (vecFT ψ (vecFT ψ f)) := by
    ext
    rw [vecFT_inv (pos_ne K), vecFT_vecFT (pos_ne K)]
  rw [this]
  exact ft_vecGauss (ft_vecGauss (ft_vecGauss hf))

theorem EFE.adj {χ τ : Fin m → LocalChar K} (ih : EFE χ τ) (a : LocalChar K) :
    UFE (Fin.snoc χ a) τ := by
  intro Z hz Y hy
  refine has_span (adjL Y) (fun s => (adjL (tilde Y) s).comp tildeL) ?_
    (snoc_col_span (pos_ne K) χ a hz)
  rintro _ ⟨X, hx, P, hp, f, hf, Φ, hs, rfl⟩
  let f' := vecFT ψ⁻¹ f
  -- simultaneous expansion in the lower rank, with minus FT
  obtain ⟨_, _, _, hw, he⟩ := ((pairFE τ hp a).minus (pos_ne K)).whFE (neg_ne K) Y hy
  have h := has_combination (equalL X f') (equalL (tilde X) (vecFT ψ f'))
    (fun i => ih X hx _ (hw i) f' (vecFT_inv_gauss hf)) he
  rw [factor_snoc_left, mul_assoc]
  refine (h.smul_dual _).transfer ?_ ?_
  · have hu := (uniform (pos_ne K) χ).adj (uniform (neg_ne K) τ) rfl (.inl rfl) a
    exact hu.mono fun _ hh => hh X hx Y hy hs
  · have hu := (uniform_dual (pos_ne K) χ rfl).adj (uniform_dual (neg_ne K) τ rfl)
        rfl (.inr rfl) a⁻¹
    have hs' : ColSplit (matFT ψ⁻¹ Φ) (matFT ψ⁻¹ P) f' := by
      intro x
      rw [coe_matFT (neg_ne K), coe_matFT (neg_ne K), coe_vecFT (neg_ne K)]
      exact AddCharacter.fourierMat_col _ hs _
    filter_upwards [hu] with s hh
    have hb := hh _ ⟨X, hx, rfl⟩ _ ⟨Y, hy, rfl⟩ hs'
    rw [inv_inv] at hb
    rw [LinearMap.comp_apply, show tildeL _ = _ from dual_D (pos_ne K) a hx Φ, map_smul]
    exact hb.smul _

/-- Nonvanishing for equal-rank integrals, pointwise on some right half-plane. -/
def ENonzero (χ τ : Fin n → LocalChar K) : Prop :=
  ∀ᶠ s in comap Complex.re atTop,
    ∃ Y ∈ model ψ χ, ∃ Z ∈ model ψ⁻¹ τ, ∃ f ∈ vecGauss n K,
      ieq (unipLocalQ n K) Y Z f s ≠ 0

/-- Nonvanishing for adjacent-rank integrals, pointwise on some right half-plane. -/
def UNonzero (χ : Fin (m+1) → LocalChar K) (τ : Fin m → LocalChar K) : Prop :=
  ∀ᶠ s in comap Complex.re atTop,
    ∃ Z ∈ model ψ χ, ∃ X ∈ model ψ⁻¹ τ, iadj (unipLocalQ m K) Z X s ≠ 0

theorem ENonzero.adj {χ τ : Fin m → LocalChar K} (ih : ENonzero χ τ) (a : LocalChar K) :
    UNonzero (Fin.snoc χ a) τ := by
  obtain ⟨d, hd⟩ := snoc_mem (pos_ne K) χ a
  filter_upwards [ih, eventually_good τ (neg_ne K) a,
    (uniform (pos_ne K) χ).adj (uniform (neg_ne K) τ) rfl (.inl rfl) a] with s hs hg hb
  obtain ⟨X, hx, W, hw, f, hf, hn⟩ := hs
  by_contra! hz
  -- enough to get vanishing in the lower rank at W, then test on T-images
  suffices model ψ⁻¹ τ ≤ (vanish (unipLocalQ m K)).comap (equalL X f s) from hn (this hw).2
  refine (hg.spans d).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨P, hp, Y, hy, rfl⟩
  have hf' := ft_vecGauss hf
  obtain ⟨Φ, hΦ, hs⟩ := exists_colSplit (detGauss_le hp) hf'
  have hD := hd X hx Φ hΦ (hs.rectDiv hp hf')
  have hb' := hb X hx Y hy hs
  rw [vecFT_inv_vecFT (pos_ne K)] at hb'
  exact hb'.vanish (hz _ hD Y hy)

theorem UNonzero.equal {χ : Fin (m+1) → LocalChar K} {τ : Fin m → LocalChar K}
    (ih : UNonzero χ τ) (a : LocalChar K) : ENonzero χ (Fin.snoc τ a) := by
  obtain ⟨d, hd⟩ := snoc_mem (neg_ne K) τ a
  filter_upwards [ih, eventually_good χ (pos_ne K) a,
    (uniform (neg_ne K) τ).equal (uniform (pos_ne K) χ) (inv_inv _) a] with s hs hg hb
  obtain ⟨W, hw, X, hx, hn⟩ := hs
  by_contra! hz
  let V := (vanish (unipLocalQ m K)).comap (adjL X s)
  suffices model ψ χ ≤ V from hn (this hw).2
  refine (hg.spans d).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨P, hp, Y, hy, rfl⟩
  -- split P along rows, retaining divisibility for rectangle
  suffices detGauss (m+1) K d ≤ V.comap (TLinear (hg.converges Y hy)) from this hp
  refine detGauss_le_span.trans (Submodule.span_le.mpr ?_)
  rintro Q ⟨-, Φ, hΦ, hr, f, hf, hs⟩
  exact (hb X hx Y hy hs).vanish (hz Y hy _ (hd X hx Φ hΦ hr) f hf)

omit [MeasurableSpace K] [BorelSpace K] in
private lemma exists_model (χ : Fin n → LocalChar K) {θ : AddCharacter K} (h : θ ≠ 1) :
    ∃ Y ∈ model θ χ, Y 1 ≠ 0 := by
  have : KTools K := inferInstance
  obtain ⟨L, hL, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (PrincipalWh.ne_bot χ h)
  by_contra! hz
  apply hn
  ext v
  refine closure_minimal ?_ (isClosed_eq L.continuous (continuous_const (y := 0)))
    (dense_kSpace _ v)
  exact fun x hx => (coeff_one L x).symm.trans (hz _ (coeff_mem_K hL x (mem_kSpace.mp hx)))

section Zero

variable (χ τ : Fin 0 → LocalChar K)

omit [RecKit] [MeasurableSpace K] [BorelSpace K] in
private lemma zero_eq (X Y : MGL 0 K → ℂ) (f : 𝓢(Fin 0 → K, ℂ)) (s : ℂ) :
    equalL X f s Y = fun _ => X 1 * Y 1 * f 0 := by
  ext g
  change ieqFn X Y f s g = _
  rw [ieqFn, Subsingleton.elim g 1, map_one, mul_one, Subsingleton.elim (lastRow _) 0]

private lemma vecFT_zero (f : 𝓢(Fin 0 → K, ℂ)) : vecFT ψ f = f := by
  ext y
  rw [coe_vecFT (pos_ne K)]
  simp [AddCharacter.fourierVec, AddCharacter.fourierVecWith, dotProduct]
  rw [integral_unique, Subsingleton.elim default y, Measure.real, Measure.pi_univ]
  simp

private theorem zero_fe : EFE χ τ := by
  intro X _ Y _ f _
  have := finite_unipLocalQ_zero K
  have h (W : MGL 0 K → ℂ) : tilde W = W :=
    funext fun _ => congrArg W (Subsingleton.elim ..)
  simp_rw [factor_zero, h, vecFT_zero, zero_eq]
  let c := X 1 * Y 1 * f 0
  let μ := unipLocalQ 0 K
  have hp : Rep μ (fun _ _ => c) (Mer.const (μ.real Set.univ • c)) := by
    exact .of_forall fun _ => ⟨integrable_const _, Mer.const_mem_Reg .., (integral_const _).symm⟩
  exact ⟨_, hp, by rw [one_mul, Mer.reflect_const]; exact hp⟩

private theorem zero_ne : ENonzero χ τ := by
  obtain ⟨X, hx, hx'⟩ := exists_model χ (pos_ne K)
  obtain ⟨Y, hy, hy'⟩ := exists_model τ (neg_ne K)
  obtain ⟨f, hf, hf'⟩ := vecGauss_exists_tensor (n := 0) (K := K) (p := 0) (fun i => Fin.elim0 i)
  refine .of_forall fun s => ⟨X, hx, Y, hy, f, hf, ?_⟩
  change ∫ g, equalL X f s Y g ∂(unipLocalQ 0 K) ≠ 0
  rw [zero_eq, integral_const, hf', Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  refine smul_ne_zero ?_ (mul_ne_zero hx' hy')
  have := finite_unipLocalQ_zero K
  rw [Ne, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero]
  exact unipLocalQ_ne_zero _ _

end Zero

theorem equal_result (χ τ : Fin n → LocalChar K) : EFE χ τ ∧ ENonzero χ τ := by
  induction n with
  | zero => exact ⟨zero_fe _ _, zero_ne _ _⟩
  | succ n ih =>
    rw [← Fin.snoc_init_self χ, ← Fin.snoc_init_self τ]
    obtain ⟨hf, hn⟩ := ih (Fin.init χ) (Fin.init τ)
    exact ⟨(hf.adj _).equal _, (hn.adj _).equal _⟩

theorem adj_result (χ : Fin (m+1) → LocalChar K) (τ : Fin m → LocalChar K) :
    UFE χ τ ∧ UNonzero χ τ := by
  rw [← Fin.snoc_init_self χ]
  obtain ⟨hf, hn⟩ := equal_result (Fin.init χ) τ
  exact ⟨hf.adj _, hn.adj _⟩

variable (b : Balanced) (χ : Fin (b.rank m) → LocalChar K) (τ : Fin m → LocalChar K)

theorem hasFE {X} (hx : X ∈ model ψ χ) {Y} (hy : Y ∈ model ψ⁻¹ τ) {f} (hf : f ∈ vecGauss m K) :
    RS.HasFE b (unipLocalQ m K) X Y f ((stdCharacter K).fourierVec f) (factor χ τ) := by
  rw [← coe_vecFT (pos_ne K)]
  cases b
  · exact (equal_result χ τ).1 X hx Y hy f hf
  · exact (adj_result χ τ).1 X hx Y hy

theorem nonvanishing :
    ∀ᶠ s in comap Complex.re atTop,
      ∃ X ∈ model ψ χ, ∃ Y ∈ model ψ⁻¹ τ, ∃ f ∈ vecGauss m K,
        ∃ I : Mer, I s ≠ 0 ∧ RS.IsFEPair b (unipLocalQ m K) X Y f
          ((stdCharacter K).fourierVec f) (factor χ τ) I := by
  obtain ⟨r, hr⟩ := Uniform.integrable b (uniform (pos_ne K) χ) (uniform (neg_ne K) τ)
  have h : ∀ᶠ s in comap Complex.re atTop,
      ∃ X ∈ model ψ χ, ∃ Y ∈ model ψ⁻¹ τ, ∃ f ∈ vecGauss m K,
        bIntegral b (unipLocalQ m K) X Y f s ≠ 0 := by
    cases b
    · exact (equal_result χ τ).2
    · filter_upwards [(adj_result χ τ).2] with s hs
      obtain ⟨X, hx, Y, hy, hn⟩ := hs
      exact ⟨X, hx, Y, hy, 0, zero_mem _, hn⟩
  filter_upwards [eventually_re_gt r, h] with s hs hh
  obtain ⟨X, hx, Y, hy, f, hf, hn⟩ := hh
  obtain ⟨I, hi⟩ := hasFE b χ τ hx hy hf
  refine ⟨_, hx, _, hy, _, hf, I, ?_, hi⟩
  exact fun e => hn ((hi.1.agrees (hr X hx Y hy f) hs).2.symm.trans e)

/-- Also for representations reached by dense maps. -/
theorem integralOfRecKit : IntegralFE := by
  constructor
  · intro K _ _ _ _ _ b m π σ χ τ hχ hτ W hw Y hy f hf
    have : KTools K := inferInstance
    exact hasFE b χ τ (kWh_mono hχ hw) (kWh_mono hτ hy) hf
  · intro K _ _ _ _ _ b m π σ χ τ hχ hτ T hT ht S hS hs
    have : KTools K := inferInstance
    filter_upwards [nonvanishing b χ τ] with z hz
    obtain ⟨X, hx, Y, hy, hn⟩ := hz
    obtain ⟨v, hv, rfl⟩ := exists_coeff hχ (PrincipalWh.unique χ) (pos_ne K) hT ht hx
    obtain ⟨w, hw, rfl⟩ := exists_coeff hτ (PrincipalWh.unique τ) (neg_ne K) hS hs hy
    exact ⟨v, w, hv, hw, hn⟩

end OAI.NumberTheory.Langlands.ArchRS
