module

public import OAI.Analysis.AsymptoticField.ChangeOfChart
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
import OAI.Analysis.AsymptoticField.SpatialIntegral.Change


open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open AsymptoticField Set Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

open MovingDomain
variable [Scale]

/-! ## Pushforwards -/

section
variable {S K : Set AsymptoticVector3} {Y : AsymptoticVector3 → AsymptoticVector3}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E] {f : AsymptoticVector3 → E}

namespace SpatialIntegral.IsChange

lemma spaceIntegral_denPush {E₀ : ℕ → Type} [Model E E₀] [ModelVectorSpace E E₀]
    (h : IsChange S Y) (hk : Inset S K) (hr : NearlyInternalOn f S)
    (hi : Inside S K f) :
    spaceIntegral (denPush S Y f) = spaceIntegral (S.indicator f) := by
  obtain ⟨_, hc, ht, hs⟩ := hk
  refine (h.spaceIntegral_chartPush hc hs (h.reg_inv_abs_det.ni.smul hr)
    ((hi.weaken ht).smul _).support_inter).trans (congrArg spaceIntegral ?_)
  exact indicator_congr fun _ hx => smul_inv_smul₀ (abs_ne_zero.mpr (h.det _ hx)) _

variable {F : Type} [NormedAddCommGroup F] [NormedSpace 𝓡 F]
  {k : AsymptoticVector3 → E → F}

lemma spaceIntegral_test_denPush {F₀ : ℕ → Type} [Model F F₀] [ModelVectorSpace F F₀]
    (h : IsChange S Y) (hk : Inset S K)
    (hm : ∀ y (a : 𝓡) v, k y (a • v) = a • k y v)
    (hr : NearlyInternalOn (fun x => k (Y x) (f x)) S) (hi : Inside S K f) :
    spaceIntegral (fun y => k y (denPush S Y f y)) =
      spaceIntegral (S.indicator fun x => k (Y x) (f x)) := by
  have hz (y) : k y 0 = 0 := by simpa using hm y 0 0
  have e : denPush S Y (fun x => k (Y x) (f x)) = fun y => k y (denPush S Y f y) := by
    apply h.put_unique
    · intro x hx; rw [h.denPush_apply hx, hm]
    · intro y hy; rw [denPush_off hy, hz]
  rw [← e]
  exact h.spaceIntegral_denPush hk hr (hi.of_imp fun _ _ he => by rw [he, hz])

end SpatialIntegral.IsChange

lemma MovingDomain.Place.spaceIntegral_put {E₀ : ℕ → Type} [Model E E₀] [ModelVectorSpace E E₀]
    (h : Place S Y) (hk : Inset S K) (hr : NearlyInternalOn f S) (hi : Inside S K f) :
    spaceIntegral (put S Y f) = spaceIntegral (S.indicator f) := by
  rw [← h.denPush_eq]
  exact h.spaceIntegral_denPush hk hr hi

end

/-! ## Regular families with fixed compact support -/

namespace MovingDomain
variable {Ω K : Set AsymptoticVector3}

lemma Inside.zero_large {Y : Type} [Zero Y] {f : AsymptoticVector3 → Y} (hi : Inside Ω K f)
    {R : ℝ} (hR : ∀ z ∈ K, ‖z‖ ≤ R) (z) (hz : R < ‖z‖) :
    Ω.indicator f z = 0 :=
  hi.indicator.eq_zero trivial (fun hk => hz.not_ge (hR z hk))

namespace Inset

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

variable (h : Inset Ω K)
  {S : Set X} (ho : OpenRep S) (hw : OpenRep Ω)
  {f : X × AsymptoticVector3 → Y} (hf : RegularOn f (S ×ˢ Ω))
  (hi : ∀ x ∈ S, Inside Ω K (freeze f x))
include h ho hw hf hi

lemma extend :
    let g (p : X × AsymptoticVector3) := Ω.indicator (freeze f p.1) p.2
    RegularOn g (S ×ˢ univ) ∧ UniformSupportOn g S := by
  obtain ⟨R, hR⟩ := h.isBounded.exists_norm_le
  exact ⟨(Inlage.prod ho hw h).reg (hf.congr fun _ hp => indicator_of_mem hp.2 _)
    (fun _ hp hn => ⟨hp.1, (hi _ hp.1).indicator hp.2 hn⟩),
    R, fun x hx => (hi x hx).zero_large hR⟩

variable [FiniteDimensional 𝓡 X]

lemma reg_integral :
    RegularOn (fun x => spaceIntegral (Ω.indicator (freeze f x))) S :=
  let he := h.extend ho hw hf hi
  (RegOn.spaceIntegral_open he.1) he.2 ho.isOpen

lemma cds_integral {x} (hx : x ∈ S) (vs) :
    cds univ vs (fun x => spaceIntegral (Ω.indicator (freeze f x))) x =
      spaceIntegral (Ω.indicator (fun z => cds univ vs (fun t => f (t, z)) x)) := by
  obtain ⟨hr, hs⟩ := h.extend ho hw hf hi
  refine (RegOn.cds_spaceIntegral_open hr hs ho.isOpen hx vs).trans
    (congrArg spaceIntegral (funext fun z => ?_))
  by_cases hz : z ∈ Ω
  · simp only [indicator_of_mem hz, freeze]
  · simp only [indicator_of_notMem hz]
    cases vs with
    | nil => rfl
    | cons => exact cds_const _ (by simp)

end Inset

end MovingDomain

end AsymptoticField

end

end OAI.Analysis
