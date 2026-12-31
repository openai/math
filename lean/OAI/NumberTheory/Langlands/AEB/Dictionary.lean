module

public import OAI.NumberTheory.Langlands.AEB.Defs
public import OAI.NumberTheory.Langlands.SpectralConvention.Dictionary
public import OAI.NumberTheory.Langlands.UCusp.Satake
import OAI.NumberTheory.Langlands.LieUnits

/-!
# HC dictionary (specification)

Additional support for alternative readings of Paper 5.
All "cuspidal" representations and local components in the main results use
the spectral convention. Here we also cover the HC reading as specified below.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AEB

open Langlands

set_option autoImplicit false

open Filter Topology _root_.MeasureTheory Langlands.MGL
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

local notation "G" => MGL n (Adele F)
local notation "A" => ArchGL n F

def Unramified (f : G → ℂ) (v : FinPlace F) : Prop :=
  ∀ k ∈ maxK n v.Comp, right (single v k) f = f

def Spherical (W : Submodule ℂ (G → ℂ)) (v : FinPlace F) : Prop :=
  ∃ f ∈ W, f ≠ 0 ∧ Unramified f v

/-- Satake parameters by minuscule eigenvalues on fixed vectors. -/
structure HasParameters (W : Submodule ℂ (G → ℂ)) (v : FinPlace F) (roots : Multiset ℂ) :
    Prop where
  card : roots.card = n
  hecke (r : ℕ) (hr : r ≤ n) (f) (hf : f ∈ W) (h : Unramified f v) :
    ∑ c : Satake.Cell n v.Comp r, right (single v c.rep) f =
      Satake.eigen n v.Comp roots r • f

/-- Dictionary for a fixed maximal compact at infinity. -/
structure Specification (K : Subgroup A) : Prop where
  /-- Every HC space is obtained from a cusp realization of a unitary
  cuspidal representation and a real twist. -/
  model {W} : HC K W → ∃ (π : UCusp F n) (u : ℝ), Model K W π u

  /-- And conversely (even complex twists). -/
  hc {W π s} : Model K W π s → HC K W

  /-- Isomorphism classes are parametrized by pairs (π,u). -/
  isomorphic {W W' π π'} {u u' : ℝ} (h : Model K W π u) (h' : Model K W' π' u') :
    Isomorphic K W W' ↔ π = π' ∧ u = u'
  exists_model (π : UCusp F n) (s : ℂ) : ∃ W, Model K W π s

  /-- As in the centering lemma: the spectral label can also be taken
  centered provided we allow complex exponent. -/
  centered_model {W} : HC K W → ∃ (π : UCusp F n) (s : ℂ), Model K W π s ∧ π.Centered

  /-- The unitary ones are those labeled by (π,0). -/
  unitarizable {W π} {u : ℝ} (h : Model K W π u) :
    Unitarizable K W ↔ u = 0
  split_unitary {W π} {u : ℝ} (h : Model K W π u) :
    (∀ f ∈ W, ∀ t g, ‖f (split n F t * g)‖ = ‖f g‖) ↔ u = 0
  centered {W π} {u : ℝ} (h : Model K W π u) :
    Centered W ↔ π.Centered ∧ u = 0

  /-- Satake, including which places are spherical, matches that of
  the spectral representation (with parameters scaled if twisted). -/
  spherical {W π s} (h : Model K W π s) (v : FinPlace F) :
    Spherical W v ↔ (π.loc v).Spherical
  parameters {W π s} (h : Model K W π s) (v : FinPlace F) (hv : Spherical W v)
      (roots : Multiset ℂ) :
    HasParameters W v roots ↔ roots = (π.satake v).map ((v.q : ℂ) ^ (-s) * ·)

  /-- Supporting the charge input: actual vectors from the module
  have all the properties in `IsVector` except for normalization. -/
  vector {W π} (h : Model K W π 0) (hc : π.Centered) (f) (hf : f ∈ W) :
    ∃ Φ : AutoSpace n F → ℂ, Φ ∘ toAuto = f ∧ Continuous Φ ∧ IsCuspidal f ∧
      ∃ v : π.rep.ASmooth, ∀ g,
        l2Corr f g = ⟪π.rep.aVal v, π.rep.ρ g (π.rep.aVal v)⟫_ℂ
  /-- Normalization is also possible. -/
  normalized {W} (h : HC K W) (hc : Centered W) :
    ∃ Φ : AutoSpace n F → ℂ, Φ ∘ toAuto ∈ W ∧ Continuous Φ ∧
      ∫ x, conj (Φ x) * Φ x ∂((spaceMeasure n F Set.univ)⁻¹ • spaceMeasure n F) = 1
  /-- Also recording rapid decrease (up to expected determinant power),
  and uniform moderate growth (common exponent). -/
  rapid {W π s} (h : Model K W π s) (f) (hf : f ∈ W) (d : ℕ) :
    ∃ C : ℝ, ∀ g, ‖f g‖ * qheight (MGL.centered g) ^ d ≤ C * detNorm g ^ s.re
  uniform {W} (h : HC K W) :
    ∃ d : ℕ, ∀ f ∈ W, ∃ C : ℝ, 0 < C ∧ ∀ g, ‖f g‖ ≤ C * height g ^ d
  central {W π s} (h : Model K W π s) (f) (hf : f ∈ W) (z : Idele F) :
    right (scalar (Fin n) z) f =
      (nu s (scalar (Fin n) z) * (π.central.onIdele z : ℂ)) • f

  /-- `fin` is dense and contains all K-finite, finite-level vectors. -/
  dense (π : UCusp F n) : DenseRange (fun v : fin K π.rep => π.rep.aVal v.val)
  lift (π : UCusp F n) (x : π.rep)
      (hfin : π.rep.arch.KFinite K x)
      (hlev : ∀ᶠ k : FinGL n F in 𝓝 1, π.rep.ρ k.val x = x) :
    ∃ v ∈ fin K π.rep, π.rep.aVal v = x

  simple (π : UCusp F n) : Simple (step K π.rep) (fin K π.rep)
  realization (π : UCusp F n) (r : CuspRealization π.rep) :
    Function.Injective r.form ∧
    ∀ i v, r.form (step K π.rep i v) = act K i (r.form v)
  smooth (π : UCusp F n) (r : CuspRealization π.rep) (v) :
    ArchSmooth (r.form v) ∧ (KFinite K (r.form v) ↔ v ∈ fin K π.rep)
  /-- Schur's lemma here. -/
  scalar {W} (h : HC K W) (T : W →ₗ[ℂ] W) (hT : Respects (act K) (act K) T) :
    ∃ c : ℂ, ∀ w, T w = c • w

/-- Realizations and embeddings match on all smooth vectors in the centered case. -/
def Matches (π : UCusp F n) (r : CuspRealization π.rep)
    (T : π.rep →ₗᵢ[ℂ] Lp ℂ 2 (spaceMeasure n F)) : Prop :=
  ∀ v, ∃ f : AutoSpace n F → ℂ, Continuous f ∧
    T (π.rep.aVal v) =ᵐ[spaceMeasure n F] f ∧ f ∘ toAuto = r.form v

variable (n F) in
structure Dictionary : Prop where
  spec (K : Subgroup A) : MaxCompact K → Specification K
  std : MaxCompact (stdK n F)
  conjugate {K : Subgroup A} (hK : MaxCompact K) :
    ∃ a : A, ∀ g : A, g ∈ K ↔ a * g * a⁻¹ ∈ stdK n F
  /-- Integrability in the constant term used in `HC`. -/
  period (f : G → ℂ) (hf : Base f) (a b : ℕ) (h : a + b = n)
      (ha : 0 < a) (hb : 0 < b) (g : G) :
    Integrable (fun u : (Blocks.bin a b h).unipotent (Adele F) => f ((u : G) * g))
      ((Blocks.bin a b h).unipotentDHaar F)
  matches_embedding (π : UCusp F n) (hc : π.Centered) (r : CuspRealization π.rep) :
    ∃ T, SpectralConvention.Embedding π.rep T ∧ Matches π r T
  matches_realization (π : UCusp F n) (T) (hT : SpectralConvention.Embedding π.rep T) :
    ∃ r, Matches π r T

/-! ### Exponential-coordinate check -/

open _root_.NumberField
open scoped Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable (n F) in
/-- The directions for `D` (infinitesimal right translations) are exactly
matrix directions, with ordinary exponential. -/
theorem matrices : ∃ e : LieAlg A ≃L[ℝ] (∀ v : InfinitePlace F, Matrix (Fin n) (Fin n) v.Comp),
    ∀ X : LieAlg A, HasSum (fun j : ℕ => (j.factorial : ℝ)⁻¹ • (e X ^ j))
      (fun v => (LieAlg.exp X v).val) := by
  -- The same units identification as in AutoGrowth.Growth
  have c (v : InfinitePlace F) : Continuous (fun a : A => a v) := continuous_apply v
  let f : A →ₜ* (∀ v : InfinitePlace F, Matrix (Fin n) (Fin n) v.Comp)ˣ := {
    MulEquiv.piUnits.symm.toMonoidHom with
    continuous_toFun := Units.continuous_iff.mpr
      ⟨continuous_pi fun v => Units.continuous_val.comp (c v),
       continuous_pi fun v => Units.continuous_val.comp (c v).inv⟩ }
  let L := LinearEquiv.ofBijective (LieAlg.map f).toLinearMap
    ⟨LieAlg.map_injective f MulEquiv.piUnits.symm.injective,
      LieAlg.map_surjective f MulEquiv.piUnits.symm.surjective⟩
  let u := LieAlg.equivUnits (∀ v : InfinitePlace F, Matrix (Fin n) (Fin n) v.Comp)
  refine ⟨(L.trans u.toLinearEquiv).toContinuousLinearEquiv, fun X => ?_⟩
  change HasSum _ (f (LieAlg.exp X)).val
  rw [← LieAlg.exp_map, LieAlg.exp_units]
  exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (u (L X))

end OAI.NumberTheory.Langlands.AEB
