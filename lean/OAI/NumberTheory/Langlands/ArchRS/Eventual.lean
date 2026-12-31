module

public import OAI.NumberTheory.Langlands.ArchRS.Swap
public import OAI.NumberTheory.Langlands.ArchRS.GJ.Whittaker
public import OAI.NumberTheory.Langlands.Arch.Crude
public import OAI.NumberTheory.Langlands.Arch.DecayIntegral.Integral
public import OAI.NumberTheory.Langlands.Arch.Rect.RectGeneration
import OAI.NumberTheory.Langlands.Tilde
import OAI.NumberTheory.Langlands.MGL.BinaryTop

/-!
# Rank step identities on right half-planes

Deduce these from the pointwise results using absolute convergence.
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

/-- Bundle of inputs to the recursion. -/
class RecKit : Prop where
  toolkit : Toolkit
  unique : PrincipalWh
  crude : CrudeWh
  integral : DecayIntegral
  estimates : HasEstimates
  formulas : HasFormulas
  generation : HasGeneration

namespace RecKit
attribute [scoped instance] toolkit unique crude integral estimates formulas generation
end RecKit

open scoped RecKit Toolkit

/-- K-finite principal series model. -/
abbrev model (ψ : AddCharacter K) (χ : Fin n → LocalChar K) :=
  KWhittaker ψ (principal χ)

/-- Whittaker functions of uniform growth and GJ convergence. -/
structure Uniform (ψ : AddCharacter K) (V : Set (MGL n K → ℂ)) : Prop where
  ne : ψ ≠ 1
  bound : ∃ b : ℝ, 0 ≤ b ∧ ∀ W ∈ V, Input n ψ b W
  converges (a : LocalChar K) :
    ∀ᶠ s in comap Complex.re atTop, ∀ W ∈ V, Converges a W s

variable [RecKit] {ψ ψ' : AddCharacter K}

lemma uniform (h : ψ ≠ 1) (χ : Fin n → LocalChar K) :
    Uniform ψ (model ψ χ : Set (MGL n K → ℂ)) := by
  refine ⟨h, ?_, fun a => (eventually_good χ h a).mono fun _ => Good.converges⟩
  obtain ⟨b, hb, hd⟩ := CrudeWh.decay (principal χ)
  refine ⟨b, hb, fun W hW => ?_⟩
  have := kWhittaker_le hW
  exact ⟨CrudeWh.continuous this, isWhittaker_of_mem this, hd _ h _ this⟩

lemma uniform_dual (h : ψ ≠ 1) (χ : Fin n → LocalChar K) (e : ψ⁻¹ = ψ') :
    Uniform ψ' (tilde '' (model ψ χ : Set (MGL n K → ℂ))) := by
  subst ψ'
  refine ⟨inv_ne_one.mpr h, ?_, fun a => ?_⟩
  · obtain ⟨b, hb, hd⟩ := (uniform h χ).bound
    refine ⟨b, hb, ?_⟩
    rintro _ ⟨W, hw, rfl⟩
    have hi := hd W hw
    exact ⟨hi.continuous.comp (by fun_prop), hi.whit.tilde, CrudeWh.tilde hi.decay⟩
  · filter_upwards [eventually_good χ h a⁻¹] with s hs
    rintro _ ⟨W, hw, rfl⟩
    simpa using hs.converges_tilde W hw

private lemma decay_integrable (b : Balanced)
    {W : MGL (b.rank m) K → ℂ} {Y : MGL m K → ℂ}
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hW : Decay c W) (hY : Decay d Y) (hw : Measurable W) (hy : Measurable Y)
    (f : 𝓢(Fin m → K, ℂ)) {s : ℂ} (hs : c + d < s.re) :
    Integrable (bFn b W Y f s) (unipLocalQ m K) := by
  apply DecayIntegral.integrable b hc hd hW hY f hs
  cases b
  · unfold bFn ieqFn
    fun_prop
  · unfold bFn iadjFn
    fun_prop

lemma Uniform.integrable (b : Balanced)
    {U : Set (MGL (b.rank m) K → ℂ)} {V : Set (MGL m K → ℂ)}
    (hu : Uniform ψ U) (hv : Uniform ψ' V) :
    ∃ r : ℝ, ∀ W ∈ U, ∀ Y ∈ V, ∀ (f : 𝓢(Fin m → K, ℂ)) (s : ℂ), r < s.re →
      Integrable (bFn b W Y f s) (unipLocalQ m K) := by
  obtain ⟨c, hc, h⟩ := hu.bound
  obtain ⟨d, hd, h'⟩ := hv.bound
  exact ⟨c+d, fun W hw Y hy f s hs =>
    decay_integrable b hc hd (h _ hw).decay (h' _ hy).decay
      (h _ hw).continuous.measurable (h' _ hy).continuous.measurable f hs⟩

variable {U : Set (MGL m K → ℂ)}

private lemma d_abs (hu : Uniform ψ U) (a : LocalChar K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ X ∈ U, ∀ Φ, Decay c (fun g => (dAbs ψ Φ X a g : ℂ)) ∧
      Measurable (fun g => (dAbs ψ Φ X a g : ℂ)) := by
  obtain ⟨b, -, h⟩ := hu.bound
  obtain ⟨c, hc, hd⟩ := (estimates m hu.ne).decay_dAbs b a
  refine ⟨c, hc, fun X hx Φ => ⟨?_, ?_⟩⟩
  · simpa [Decay] using hd X (h _ hx) Φ
  · exact (measurable_dAbs ψ Φ a (h _ hx).continuous.measurable).complex_ofReal

omit [RecKit] in
lemma eventually_re_gt (c : ℝ) : ∀ᶠ s in comap Complex.re atTop, c < s.re :=
  tendsto_comap.eventually (eventually_gt_atTop c)

lemma Uniform.equal (hu : Uniform ψ U)
    {V : Set (MGL (m+1) K → ℂ)} (hv : Uniform ψ' V) (e : ψ⁻¹ = ψ') (a : LocalChar K) :
    ∀ᶠ s in comap Complex.re atTop, ∀ X ∈ U, ∀ Y ∈ V, ∀ {P Φ f}, RowSplit P Φ f →
      Balance (unipLocalQ _ K) (equalL Y f s (D ψ Φ X a))
        (unipLocalQ _ K) (adjL X s (T P a Y s)) := by
  subst ψ'
  obtain ⟨_, -, h⟩ := hu.bound
  obtain ⟨d, hd, h'⟩ := hv.bound
  obtain ⟨c, hc, ha⟩ := d_abs hu a
  filter_upwards [hv.converges a, eventually_re_gt (d+c)]
    with s hi hs X hx Y hy P Φ f hp
  have hy' := h' _ hy
  exact balance_equal (estimates m hu.ne) (h _ hx) hp hy'.whit hy'.continuous (hi _ hy)
    (decay_integrable .equal hd hc hy'.decay (ha _ hx Φ).1 hy'.continuous.measurable
      (ha _ hx Φ).2 f hs)

lemma Uniform.adj (hu : Uniform ψ U)
    {V : Set (MGL m K → ℂ)} (hv : Uniform ψ' V) (e : ψ⁻¹ = ψ')
    (hstd : ψ = stdCharacter K ∨ ψ = (stdCharacter K)⁻¹) (a : LocalChar K) :
    ∀ᶠ s in comap Complex.re atTop, ∀ X ∈ U, ∀ Y ∈ V, ∀ {Φ P f}, ColSplit Φ P f →
      Balance (unipLocalQ _ K) (adjL Y s (D ψ Φ X a))
        (unipLocalQ _ K) (equalL X (vecFT ψ⁻¹ f) s (T P a Y s)) := by
  subst ψ'
  obtain ⟨_, -, h⟩ := hu.bound
  obtain ⟨d, hd, h'⟩ := hv.bound
  obtain ⟨c, hc, ha⟩ := d_abs hu a
  filter_upwards [hv.converges a, eventually_re_gt (c+d)]
    with s hi hs X hx Y hy Φ P f hp
  have hy' := h' _ hy
  exact balance_adj hstd (estimates m hu.ne) (formulas m hu.ne) (h _ hx) hp
    hy'.whit hy'.continuous (hi _ hy)
    (decay_integrable .adj hc hd (ha _ hx Φ).1 hy'.decay (ha _ hx Φ).2
      hy'.continuous.measurable 0 hs)

variable (K) in
lemma pos_ne : stdCharacter K ≠ 1 :=
  @TriAux.std K _ inferInstance _ inferInstance _

variable (K) in
lemma neg_ne : (stdCharacter K)⁻¹ ≠ 1 := inv_ne_one.mpr (pos_ne K)

variable (hψ : ψ ≠ 1) (χ : Fin m → LocalChar K) (a : LocalChar K)

include hψ

lemma snoc_span :
    model ψ (Fin.snoc χ a) ≤ Submodule.span ℂ
      {Z | ∃ X ∈ model ψ χ, ∃ Φ ∈ matGauss m (m+1) K, Z = D ψ Φ X a} := by
  simpa [Function.comp_def] using (generates hψ (Fin.snoc χ a)).span

lemma snoc_mem :
    ∃ d : ℕ, ∀ X ∈ model ψ χ, ∀ Φ ∈ matGauss m (m+1) K, RectDiv d Φ →
      D ψ Φ X a ∈ model ψ (Fin.snoc χ a) := by
  obtain ⟨d, h⟩ := (generates hψ (Fin.snoc χ a)).mem
  simp only [Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last] at h
  refine ⟨d, ?_⟩
  rintro X hx Φ hm ⟨p, hp, hr, P, -, he⟩
  exact h X hx Φ hm p hp hr ⟨P, he⟩

lemma snoc_col_span :
    model ψ (Fin.snoc χ a) ≤ Submodule.span ℂ
      {Z | ∃ X ∈ model ψ χ, ∃ P ∈ matGauss m m K, ∃ f ∈ vecGauss m K,
        ∃ Φ, ColSplit Φ P f ∧ Z = D ψ Φ X a} := by
  refine (snoc_span hψ χ a).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨X, hx, Φ, hm, rfl⟩
  obtain ⟨_, -, h⟩ := (uniform hψ χ).bound
  let L := (estimates m hψ).lift a (h _ hx)
  have hz : L Φ ∈ (matGauss m (m+1) K).map L := ⟨_, hm, rfl⟩
  rw [matGauss_span_colSplit, Submodule.map_span] at hz
  refine Submodule.span_mono ?_ hz
  rintro _ ⟨Ψ, ⟨-, P, hp, f, hf, hs⟩, rfl⟩
  exact ⟨X, hx, P, hp, f, hf, Ψ, hs, rfl⟩

variable {χ}

lemma dual_D {X} (hx : X ∈ model ψ χ) (Φ) :
    tilde (D ψ Φ X a) = (a (-1) : ℂ) ^ m • D ψ⁻¹ (matFT ψ⁻¹ Φ) (tilde X) a⁻¹ := by
  obtain ⟨_, -, h⟩ := (uniform hψ χ).bound
  exact (formulas m hψ).tilde_D (h _ hx) Φ a

end OAI.NumberTheory.Langlands.ArchRS
