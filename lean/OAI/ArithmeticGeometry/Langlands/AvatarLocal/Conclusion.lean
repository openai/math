module

public import OAI.ArithmeticGeometry.Langlands.AvatarLocal.Reduction
public import OAI.ArithmeticGeometry.Langlands.AvatarLocal.FrameBridge
public import OAI.ArithmeticGeometry.Langlands.Lubin.Character
import OAI.ArithmeticGeometry.Langlands.AvatarLocal.Split
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.LocalWeil.Dense
import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective

/-!
# Assembling local avatars
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.AvatarLocal

open NumberTheory.Langlands

open FRep Filter Topology LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {p : ℕ} [Fact p.Prime]

local notation "k" => QpBar p
local notation "E" => PEmbedding p K
local notation "Rep" => FRep k (AbsGal K)

open Module Multiplicative

private theorem ext_neg {M : Type} [Monoid M] {A B : LocalWeil K →* M}
    (he : ∀ v, (degree K v).toAdd = 1 → A v⁻¹ = B v⁻¹) : A = B := by
  obtain ⟨s,hs⟩ := surjective_degree K (ofAdd 1)
  replace hs : (degree K s).toAdd = 1 := congrArg toAdd hs
  let a := A.toHomUnits
  let b := B.toHomUnits
  have h v (hv : (degree K v).toAdd = 1) : a v = b v := inv_injective (by
    rw [← map_inv, ← map_inv]; exact Units.ext (he v hv))
  apply MonoidHom.ext
  intro w
  let n := 1 - (degree K w).toAdd
  have hw : (degree K (w * s^n)).toAdd = 1 := by
    rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hs, smul_eq_mul, mul_one]
    exact add_sub_cancel ..
  have H := h _ hw
  rw [map_mul, map_mul, map_zpow, map_zpow, h s hs] at H
  exact congrArg Units.val (mul_right_cancel H)

variable [PeriodRings] [LocalWDData] [PeriodRingFacts] [GeoFrameAPI]
  [Lang.HasModels] [MatrixCriterion]

private theorem unram (hp : (resChar K).val = p) {X : Rep}
    (hc : X.IsContinuous) (hu : X.Unramified) :
    X.LocalGeometric ∧
      (∀ τ, X.localHT τ = Multiset.replicate X.dim 0) ∧
      X.localWD.r.Iso (X.comp (toGalois K).toMonoidHom) ∧ X.localWD.N = 0 := by
  let b := Module.finBasis k X
  have hi g (hg : g ∈ AbsGal.inertia K) : X.toMatrix b g = 1 := by
    rw [← map_one (X.toMatrix b), toMatrix_apply, toMatrix_apply, hu _ hg, map_one X.ρ]
  obtain ⟨F⟩ := Lubin.unramified_frame hp (X.toMatrix b)
    ((isContinuous_iff_matrix b).mp hc) hi
  have hg := geometric F hc
  obtain ⟨hz,c,hc⟩ := MatrixCriterion.of_frame F hg
  refine ⟨hg, ht F hg 0 (fun _ => rfl), iso_of_toMatrix c b ?_, hz⟩
  apply ext_neg
  intro v hv
  rw [hc v hv]
  change X.toMatrix b (AbsGal.aFrob K)⁻¹ = X.toMatrix b (toGalois K v⁻¹)
  rw [map_inv (toGalois K)]
  let g := toGalois K v * (AbsGal.aFrob K)⁻¹
  have hi' : g ∈ AbsGal.inertia K := by
    change AbsGal.degree K (_ * _ ) = 1
    apply toAdd.injective
    rw [map_mul, map_inv, AbsGal.degree_aFrob, toAdd_mul, degree_toGalois, hv,

      Int.cast_one, toAdd_inv, toAdd_ofAdd, add_neg_cancel, toAdd_one]
  rw [show (AbsGal.aFrob K)⁻¹ = (toGalois K v)⁻¹ * g from (inv_mul_cancel_left ..).symm,
    map_mul, hi g hi', mul_one]

theorem unramifiedComparison : UnramifiedComparison where
  compare := unram

variable [Lubin.RawPeriods] [LocalReciprocity]

omit [PeriodRings] [PeriodRingFacts] [LocalWDData] [GeoFrameAPI] [MatrixCriterion]
  [Lang.HasModels] [Lubin.RawPeriods] [LocalReciprocity] in
private theorem mat_trace {G : Type} [Group G] (X : FRep k G) (b : Basis Unit k X) (g : G) :
    X.toMatrix b g default default = X.char g := by
  rw [char_eq_trace_toMatrix X b]
  simp [Matrix.trace]

theorem good_single (τ : E) {π : Kˣ} (hπ : IsUnif (π : K)) :
    ∃ X, Good X (single τ) ∧
      ∀ v, X.localWD.r.char v = τ.1 π ^ (degree K v).toAdd := by
  obtain ⟨χ,a,x,hc,ha,hx,hact,hf⟩ := Lubin.character τ.resChar_eq τ hπ
  let X := line χ
  let b : Basis Unit k X := Basis.singleton Unit k
  let A : Matrix Unit Unit k := Matrix.of fun _ _ => (τ.1 π)⁻¹
  obtain ⟨F⟩ := Lubin.character_frame τ.resChar_eq (X.toMatrix b) A (Lubin.delta τ) x a hx
    (fun g => by rw [mat_trace, hact, show X = line χ from rfl, char_line])
    (by rw [inv_pow, ha]; rfl)
  have hg := geometric F ((isContinuous_line_iff _).mpr hc)
  have ht := ht F hg (single τ) (fun _ => rfl)
  obtain ⟨-,c,he⟩ := MatrixCriterion.of_frame F hg
  have hd : X.dim = 1 := dim_line χ
  have hd' : X.localWD.r.dim = 1 := by
    rw [dim, finrank_eq_card_basis c, Fintype.card_unique]
  have hw v : X.localWD.r.char v = τ.1 π ^ (degree K v).toAdd := by
    rw [char_eq hd']
    apply Lubin.of_degree_one
    intro w hw
    apply inv_injective
    rw [← map_inv, ← char_eq hd', ← mat_trace _ c, he w hw]
    rfl

  refine ⟨X, ⟨hd,hg, fun σ => ?_, fun v => ?_⟩, hw⟩
  · rw [ht, hd, Multiset.replicate_one]
  · rw [hw, corr_single, show X = line χ from rfl, char_line, hf]

variable [LocalWDTheory] [GeoAPI] [GeoInertiaAPI]

theorem localAvatar : LocalAvatar := by
  let := unramifiedComparison
  apply localAvatar_of_single
  intro K _ _ _ p _ τ
  obtain ⟨X,h,-⟩ := good_single τ (isUnif_uniformizer K)
  exact ⟨X,h⟩

end OAI.ArithmeticGeometry.Langlands.AvatarLocal
