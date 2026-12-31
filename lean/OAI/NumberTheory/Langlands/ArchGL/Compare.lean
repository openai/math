module

public import OAI.NumberTheory.Langlands.ArchGL.RecognizeAPI
public import OAI.NumberTheory.Langlands.RecAPI
public import OAI.NumberTheory.Langlands.ArchGL.ArchGLBridge
public import OAI.NumberTheory.Langlands.ArchRS.Independent
import OAI.NumberTheory.Langlands.OpsBasic
import OAI.NumberTheory.Langlands.HilbRepCentral
import OAI.NumberTheory.Langlands.ArchGL.Block
import OAI.NumberTheory.Langlands.Decompose
import OAI.NumberTheory.Langlands.ArchOps
import OAI.NumberTheory.Langlands.ArchUnitary
import OAI.NumberTheory.Langlands.Param.Unitary

/-!
# Recognition by twisted gamma factors

Using principal expansions, and the 'bridge' argument (Bessel coefficient
transfer across zigzags of principal series).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL

open Langlands RepresentationTheory.Langlands

open Langlands.Arch Langlands.ArchRS

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}

variable (K) in
/-- The external combinatorics of gamma factors used here, and
basic facts on parameter expansions. -/
structure FactorProperties : Prop where
  singleton (χ : LocalChar K) :
    contents (fun _ : Fin 1 => χ) = expanded K χ.toParam.archBlocks
  det {n : ℕ} {x : Fin n → LocalChar K} {P : Param (LocalWeil K)} :
    contents x = expanded K P.archBlocks →
    P.detUnit = (∏ i, x i).comp (LocalWeil.classGeom K)
  gamma {n m : ℕ} {x : Fin n → LocalChar K} {y : Fin m → LocalChar K}
      {P Q : Param (LocalWeil K)} :
    contents x = expanded K P.archBlocks → contents y = expanded K Q.archBlocks →
    rawGamma x y = (P * Q).archGamma
  zigzag {n : ℕ} {x y : Fin n → LocalChar K} :
    (∀ χ : LocalChar K, χ.IsUnitary → ∀ s,
      (twistGamma x χ).ord s = (twistGamma y χ).ord s) →
    LocalChar.Zigzag x y
  separates {P Q : Param (LocalWeil K)} (hu : P.Unitary) (hv : Q.Unitary)
      (hd : P.dim = Q.dim) :
    (∀ χ : LocalChar K, χ.IsUnitary → ∀ s,
      (P * χ.toParam).archGamma.ord s = (Q * χ.toParam).archGamma.ord s) → P = Q

class Factors : Prop where
  props (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] : FactorProperties K

/-- Compatibility with twisting and center. -/
class TwistProperties : Prop where
  dense {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
      {π : HilbDual (MGL n K)} {x : Fin n → LocalChar K}
      (h : (principal x).SmoothTo π.rep) (χ : LocalChar K) (hu : χ.IsUnitary) :
    (principal fun i => x i * χ).SmoothTo (π.detTwist χ hu).rep
  generic {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
      {π : HilbDual (MGL n K)} (h : Generic π.rep) (χ : LocalChar K) (hu : χ.IsUnitary) :
    Generic (π.detTwist χ hu).rep
  center {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
      {π : HilbDual (MGL n K)} {x : Fin n → LocalChar K}
      (h : (principal x).SmoothTo π.rep) : π.central = ∏ i, x i

lemma valid_iff (P : Param (LocalWeil K)) :
    Valid K n P.archBlocks ↔ P.Unitary ∧ P.dim = n := by
  rw [P.unitary_iff_archBlocks, ← P.sum_dim_archBlocks]
  exact ⟨fun h => ⟨h.unitary, h.dim⟩, fun h =>
    ⟨fun _ => Param.degree_of_mem_archBlocks, h.1, h.2⟩⟩

omit [IsArch K] in
lemma unitary_line {χ : LocalChar K} (hu : χ.IsUnitary) : χ.toParam.Unitary :=
  (Param.unitary_lineUnit _).mpr fun _ => hu _

private lemma as_blocks {A} (h : Valid K n A) : ∃ P : Param (LocalWeil K), A = P.archBlocks :=
  ⟨_, (Param.archBlocks_eq _ h.degree rfl).symm⟩

section

variable [Factors]

private lemma twistGamma_eq_param {P : Param (LocalWeil K)} {x : Fin n → LocalChar K}
    (hx : contents x = expanded K P.archBlocks) (χ : LocalChar K) :
    twistGamma x χ = (P * χ.toParam).archGamma := by
  simpa [rawGamma_twist] using (Factors.props K).gamma hx ((Factors.props K).singleton χ)

lemma contents_const {χ : LocalChar K} {x : Fin 1 → LocalChar K}
    (h : contents x = expanded K χ.toParam.archBlocks) : x = fun _ => χ := by
  replace h := h.trans ((Factors.props K).singleton χ).symm
  simp [contents_sum] at h
  funext i
  fin_cases i
  exact h

variable [Bridge]

private lemma recognize_iso {π σ : HilbRep (MGL n K)} {P : Param (LocalWeil K)}
    (h : π.ArchRec P) (hu : σ.Unitary) (hi : σ.Irred) (hg : Generic σ)
    (y : Fin n → LocalChar K) (hy : (principal y).SmoothTo σ)
    (he : ∀ χ : LocalChar K, χ.IsUnitary → ∀ s,
      (twistGamma y χ).ord s = (P * χ.toParam).archGamma.ord s) :
    π.IsIso σ := by
  refine Bridge.compare h hu hi hg y hy (fun x hx => ?_)
  refine (Factors.props K).zigzag (fun χ hc s => ?_)
  rw [twistGamma_eq_param hx, he χ hc]

theorem wellDefined [Operations] [Irreducibility] : WellDefined where
  isIso := by
    intro K _ _ _ n π σ A h h'
    obtain ⟨P, rfl⟩ := as_blocks h.valid
    obtain ⟨hg,x,hx,hd⟩ := Bridge.presentation h'
    exact recognize_iso h h'.unitary h'.irred hg x hd (by
      intros; rw [twistGamma_eq_param hx])

theorem gammaComparison [GammaIndependent] : GammaComparison where
  pair := by
    intro K _ _ _ n m π τ P Q h h'
    obtain ⟨-,x,hx,dx⟩ := Bridge.presentation h
    obtain ⟨-,y,hy,dy⟩ := Bridge.presentation h'
    exact (pairGamma_eq dx dy).trans ((Factors.props K).gamma hx hy)

theorem injectivity [GammaIndependent] [Irreducibility] : Injectivity where
  unique := by
    intro K _ _ _ n π A B h h'
    obtain ⟨P,rfl⟩ := as_blocks h.valid
    obtain ⟨Q,rfl⟩ := as_blocks h'.valid
    obtain ⟨hu,hd⟩ := (valid_iff P).mp h.valid
    obtain ⟨hv,he⟩ := (valid_iff Q).mp h'.valid
    have : Nontrivial π := h.irred.nontrivial
    obtain ⟨-,x,hx,dx⟩ := Bridge.presentation h
    obtain ⟨-,y,hy,dy⟩ := Bridge.presentation h'
    refine congrArg Param.archBlocks ((Factors.props K).separates hu hv (hd.trans he.symm) ?_)
    intro χ _ s
    rw [← twistGamma_eq_param hx, ← twistGamma_eq_param hy, twistGamma_eq dx dy]

private lemma recover {π : HilbDual (MGL n K)} (hg : Generic π.rep)
    (P : Param (LocalWeil K)) (hu : P.Unitary) (hd : P.dim = n)
    (x : Fin n → LocalChar K) (hx : (principal x).SmoothTo π.rep)
    (he : ∀ χ : LocalChar K, χ.IsUnitary → ∀ s,
      (twistGamma x χ).ord s = (P * χ.toParam).archGamma.ord s) :
    π.ArchRec P :=
  let h := of_model ((valid_iff P).mpr ⟨hu,hd⟩)
  h.congr (recognize_iso h π.unitary π.irred hg x hx he)

variable [TwistProperties]

lemma rec_twist {π : HilbDual (MGL n K)} {P} (χ : LocalChar K) (hu : χ.IsUnitary)
    (h : π.ArchRec P) :
    (π.detTwist χ hu).ArchRec (P * χ.toParam) := by
  obtain ⟨hg,x,hx,dx⟩ := Bridge.presentation h
  obtain ⟨hv,hd⟩ := (valid_iff P).mp h.valid
  refine recover (TwistProperties.generic hg χ hu) _ (hv.mul (unitary_line hu)) (by simp [hd])
    _ (TwistProperties.dense dx χ hu) (fun a _ s => ?_)
  rw [mul_assoc, ← LocalChar.toParam_mul, ← twistGamma_eq_param hx]
  simp [twistGamma, mul_assoc]

theorem recognition [Correspondence] [PrincipalDense] [GammaIndependent] : Recognition where
  of_gamma := by
    intro K _ _ _ n π hg P hu hd h
    obtain ⟨x,dx⟩ := PrincipalDense.exists_dense π.rep π.unitary π.irred
    have ht : (HilbDual.trivial : HilbDual (MGL 1 K)).ArchRec (1 : LocalChar K).toParam :=
      Correspondence.trivial
    obtain ⟨-,y,hy,dy⟩ := Bridge.presentation ht
    obtain rfl := contents_const hy
    refine recover hg P hu hd x dx (fun χ hc s => ?_)
    rw [← h χ hc, pairGamma_eq (TwistProperties.dense dx χ hc) dy]
    simp [rawGamma, twistGamma]

end

/-! ## Correspondence -/

private lemma iso_scalar {G : Type} [Group G] [TopologicalSpace G] (π : HilbDual G)
    {σ : HilbRep G} (hu : σ.Unitary) (hi : σ.Irred) (c : G → ℂ)
    (h : ∀ g x, π.rep.ρ g x = c g • x)
    (h' : ∀ g x, σ.ρ g x = c g • x) :
    π.rep.IsIso σ := by
  have := hi.nontrivial
  obtain ⟨x,hx⟩ := exists_norm_eq π.rep zero_le_one
  obtain ⟨y,hy⟩ := exists_norm_eq σ zero_le_one
  refine HilbRep.isIso_of_coeff π.unitary hu π.irred hi (x := x) (y := y)
    (norm_ne_zero_iff.mp (by simp [hx])) fun g => ?_
  simp [h, h', inner_smul_right, inner_self_eq_norm_sq_to_K, hx, hy]

omit [LocalFld K] [IsArch K] in
private lemma scalar_one (π : HilbDual (MGL 1 K)) (g : MGL 1 K) (x) :
    π.rep.ρ g x = (π.central (MGL.det g) : ℂ) • x := by
  simpa only [MGL.scalar_det_fin_one] using π.ρ_scalar (MGL.det g) x

variable [Operations] [Irreducibility]

private lemma realize (P : Param (LocalWeil K)) (hu : P.Unitary) (hd : P.dim = n) :
    ∃ π : HilbDual (MGL n K), π.ArchRec P := by
  have h := of_model ((valid_iff P).mpr ⟨hu,hd⟩)
  exact ⟨HilbRep.mkDual _ h.unitary h.irred, h.congr (HilbRep.isIso_rep_mkDual ..)⟩

variable [Bridge] [Factors] [TwistProperties]

private lemma one (χ : LocalChar K) (hu : χ.IsUnitary)
    {σ : HilbRep (MGL 1 K)} (hv : σ.Unitary) (hi : σ.Irred)
    (h : ∀ g x, σ.ρ g x = (χ (MGL.det g) : ℂ) • x) :
    σ.ArchRec χ.toParam := by
  obtain ⟨π,hp⟩ := realize χ.toParam (unitary_line hu) χ.dim_toParam
  obtain ⟨-,x,hx,dx⟩ := Bridge.presentation hp
  obtain rfl := contents_const hx
  have he : π.central = χ := by simpa using TwistProperties.center dx
  rw [← he] at h
  exact hp.congr (iso_scalar π hv hi _ (scalar_one π) h)

theorem correspondence [WellDefined] [Injectivity] : Correspondence where
  valid := valid_iff
  archRec_iff π P := by
    constructor
    · intro h
      exact ⟨h.archTempered, by rw [HilbDual.archParam, h.archBlocks, P.sum_archBlocks]⟩
    · rintro ⟨ht,rfl⟩
      have h := ht.of
      have e : π.archParam.archBlocks = π.archBlocks := Param.archBlocks_eq _ h.valid.degree rfl
      exact show Of _ _ from e.symm ▸ h
  existsUnique P hu hd := by
    obtain ⟨π,h⟩ := realize P hu hd
    exact ⟨π,h,fun τ h' => HilbDual.eq_of_isIso (Of.isIso h' h)⟩
  detUnit h := by
    obtain ⟨-,x,hx,dx⟩ := Bridge.presentation h
    rw [TwistProperties.center dx]
    exact (Factors.props _).det hx
  detTwist := rec_twist
  dual {K _ _ _ n π P} h := by
    change Of _ P.dual.archBlocks
    rw [P.archBlocks_dual]
    exact h.conj.congr π.rep_dual.symm
  trivial {K _ _ _} := by
    have h : (HilbRep.trivial (MGL 1 K)).ArchRec (1 : LocalChar K).toParam :=
      one 1 .one HilbRep.trivial_unitary HilbRep.trivial_irred (by simp)
    exact h.congr (HilbRep.isIso_rep_mkDual ..)
  line χ hu := one χ hu (line_unitary _ hu) (line_irred _) (fun _ _ => rfl)
  small {K _ _ _ n} hn π := by
    interval_cases n
    · obtain ⟨τ,h⟩ := realize (0 : Param (LocalWeil K)) Param.unitary_zero
        (show _ = 0 by simp)
      have hi : τ.rep.IsIso π.rep := by
        apply iso_scalar τ π.unitary π.irred (fun _ => 1)
        all_goals intro g x; rw [Subsingleton.elim g 1]; simp
      exact (h.congr hi).archTempered
    exact (one _ π.central_unitary π.unitary π.irred (scalar_one π)).archTempered
  parInd s _ _ h := by
    unfold HilbRep.ArchRec
    rw [Param.archBlocks_sum]
    exact Operations.ind s h

end OAI.NumberTheory.Langlands.ArchGL
