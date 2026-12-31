module

public import OAI.NumberTheory.Langlands.LocalWeil.LocalBasic
public import OAI.NumberTheory.Langlands.FRep.Unramified
public import OAI.NumberTheory.Langlands.FRep.ContinuousOpen
public import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective
import OAI.NumberTheory.Langlands.ZHat.Pow

/-!
# Potentially unramified lines
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.AvatarLocal

open NumberTheory.Langlands

open FRep Filter Topology

section

variable {k G : Type} [Field k] [Group G] {X Y : FRep k G}

theorem char_eq (h : X.dim = 1) (g : G) : X.char g = X.det g := by
  rw [(iso_line h).char, char_line]

theorem char_ne_zero (h : X.dim = 1) (g : G) : X.char g ≠ 0 := by
  rw [char_eq h]
  exact ((Group.isUnit g).map X.det).ne_zero

theorem dual_char (h : X.dim = 1) (g : G) : X.dual.char g = (X.char g)⁻¹ := by
  rw [char_dual, char_eq h, char_eq h, map_inv]

theorem iso_of_char (hx : X.dim = 1) (hy : Y.dim = 1) (h : ∀ g, X.char g = Y.char g) :
    X.Iso Y := by
  have e : X.det = Y.det := by
    ext g
    rw [← char_eq hx, ← char_eq hy, h]
  refine (iso_line hx).trans ?_
  rw [e]
  exact (iso_line hy).symm

theorem cancel (hx : X.dim = 1) (hy : Y.dim = 1) : ((X.tensor Y.dual).tensor Y).Iso X :=
  iso_of_char (by rw [dim_tensor, dim_tensor, dim_dual, hx, hy, mul_one, mul_one]) hx fun g =>
    by rw [char_tensor, char_tensor, Pi.mul_apply, Pi.mul_apply,
      dual_char hy, mul_assoc, inv_mul_cancel₀ (char_ne_zero hy g), mul_one]

end

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
open Multiplicative AbsGal

theorem exists_proj (g₀ : AbsGal K) (hd₀ : degree K g₀ = ofAdd 1) :
    ∃ σ : AbsGal K →ₜ* AbsGal K,
      (∀ g, degree K (σ g) = degree K g) ∧
      σ g₀ = g₀ ∧ ∀ g ∈ inertia K, σ g = 1 := by
  let s := ZHat.pow g₀
  have he : ∀ z : ZHat, degree K (s (ofAdd z)) = ofAdd z := by
    have : T2Space (Multiplicative ZHat) := inferInstanceAs (T2Space ZHat)
    intro z
    refine ZHat.denseRange_natCast.induction_on z ?_ ?_
    · exact isClosed_eq ((degree K).continuous.comp (s.continuous.comp continuous_ofAdd))
        continuous_ofAdd
    · intro n
      simp only [s, ZHat.pow_natCast, map_pow, hd₀, ← ofAdd_nsmul, nsmul_one]
  refine ⟨s.comp (degree K), fun g => he _, (show s _ = _ from hd₀.symm ▸ ZHat.pow_one _), fun g hg => ?_⟩
  change degree K g = 1 at hg
  change s (degree K g) = _
  rw [hg, map_one]

variable {K}

theorem lift_proj (σ : AbsGal K →ₜ* AbsGal K)
    (hd : ∀ g, degree K (σ g) = degree K g) :
    ∃ w, Continuous w ∧ w 1 = 1 ∧ ∀ g, LocalWeil.toGalois K (w g) = g * (σ g)⁻¹ := by
  have h g : (degree K (g * (σ g)⁻¹)).toAdd = ((0 : ℤ) : ZHat) := by
    rw [map_mul, map_inv, hd, mul_inv_cancel, toAdd_one, Int.cast_zero]
  choose w hw hw' using fun g => LocalWeil.exists_lift_na _ _ (h g)
  have hd' g : LocalWeil.degree K (w g) = 1 := toAdd.injective (hw' g)
  have h1 : w 1 = 1 := LocalWeil.injective_toGalois K
    (by rw [hw, map_one, map_one, inv_one, mul_one])
  have hc : Continuous w := by
    apply (LocalWeil.isClosedEmbedding_toGalois_degree K).isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def, hw, hd']
    exact (continuous_id.mul σ.continuous.inv).prodMk continuous_const
  exact ⟨w,hc,h1,hw⟩

variable {k : Type} [Field k] [TopologicalSpace k]
  {X : FRep k (AbsGal K)}

theorem split (hx : X.dim = 1) (hc : X.IsContinuous)
    (he : ∀ᶠ w in 𝓝 1, X.char (LocalWeil.toGalois K w) = 1) :
    ∃ Y Z : FRep k (AbsGal K), Y.OpenKer ∧ Z.IsContinuous ∧ Z.Unramified ∧
      (Y.tensor Z).Iso X := by
  obtain ⟨σ,hd,-,hσ⟩ := exists_proj K _ (degree_aFrob K)
  obtain ⟨w,hwc,h1,hw⟩ := lift_proj σ hd
  have ht : Tendsto w (𝓝 1) (𝓝 1) := h1 ▸ hwc.tendsto 1
  let Z := X.comp σ.toMonoidHom
  let Y := X.tensor Z.dual
  have hz : Z.dim = 1 := hx
  have hy : Y.dim = 1 := by rw [show Y = X.tensor Z.dual from rfl, dim_tensor, dim_dual, hz, hx, mul_one]
  refine ⟨Y,Z,?_, hc.comp _ σ.continuous, ?_, cancel hx hz⟩
  · rw [openKer_iff_eventually]
    filter_upwards [ht.eventually he] with g hg
    rw [ρ_of_dim_one hy, ← char_eq hy, show Y = X.tensor Z.dual from rfl, char_tensor,
      Pi.mul_apply, char_dual, show Z = X.comp σ.toMonoidHom from rfl, char_comp,
      char_eq hx, char_eq hx, map_inv σ.toMonoidHom, ← map_mul, ← char_eq hx]
    rw [hw] at hg
    change X.char (g * (σ g)⁻¹) • _ = _
    rw [hg, one_smul]
    rfl
  · intro g hg
    change X.ρ (σ g) = _
    rw [hσ g hg, map_one]

theorem eventual_of_finite [T1Space k] [IsTopologicalRing k]
    (hx : X.dim = 1) (hc : X.IsContinuous)
    (h : (X.ρ '' (inertia K : Set _)).Finite) :
    ∀ᶠ w in 𝓝 1, X.char (LocalWeil.toGalois K w) = 1 := by
  have hf : (X.char '' (inertia K : Set _)).Finite := by
    refine (h.image (LinearMap.trace k X)).subset ?_
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨_, ⟨g,hg,rfl⟩, rfl⟩
  have hs := ((hf.sdiff (t := {1})).isClosed.isOpen_compl.preimage
    (hc.continuous_char.comp (LocalWeil.toGalois K).continuous)).mem_nhds
      (x := 1) (by
        intro H
        apply H.2
        change X.char (LocalWeil.toGalois K 1) = 1
        rw [map_one, char_eq hx, map_one])
  have hd := ((isOpen_discrete ({1} : Set (Multiplicative ℤ))).preimage
    (LocalWeil.degree K).continuous).mem_nhds (x := 1) (map_one (LocalWeil.degree K))
  filter_upwards [hs, hd] with w hs (hd : LocalWeil.degree K w = 1)
  by_contra hn
  apply hs
  refine ⟨⟨_,?_,rfl⟩, hn⟩
  change degree K (LocalWeil.toGalois K w) = 1
  apply toAdd.injective
  rw [LocalWeil.degree_toGalois, hd, toAdd_one, Int.cast_zero, toAdd_one]

end OAI.ArithmeticGeometry.Langlands.AvatarLocal
