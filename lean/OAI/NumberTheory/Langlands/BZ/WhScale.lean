module

public import OAI.NumberTheory.Langlands.WhBasic
public import OAI.NumberTheory.Langlands.WhittakerScale
public import OAI.NumberTheory.Langlands.LocalFieldBasic
import OAI.NumberTheory.Langlands.AddCharacter.ScaleUltra

/-!
# Changing additive character
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BZ
open MGL

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}
  {π : SmRep (MGL n K)} {ψ : AddCharacter K}

def whScale (L : wh ψ π) (x : Kˣ) : wh (ψ.scale x) π :=
  ⟨L.val.comp (π.ρ (scaleDiag n x)), by
    rw [mem_wh']
    have h := (mem_wh' _).mp L.property
    intro u v
    rw [LinearMap.comp_apply, ← π.ρ_mul, scaleDiag_mul, π.ρ_mul, h, ψ.whit_scaleUnip]
    rfl⟩

lemma whFn_whScale (L : wh ψ π) (x : Kˣ) (v : π) (g : MGL n K) :
    whFn (whScale L x) v g = whFn L v (scaleDiag n x * g) := by
  rw [whFn_apply L, π.ρ_mul]; rfl

lemma whScale_ne {L : wh ψ π} (h : L ≠ 0) (x : Kˣ) : whScale L x ≠ 0 := by
  intro e
  apply h; ext v
  have : (whScale L x).val (π.ρ (scaleDiag n x)⁻¹ v) = 0 := by rw [e]; rfl
  change L.val (π.ρ _ _) = _ at this
  rwa [← π.ρ_mul, mul_inv_cancel, π.ρ_one] at this


variable [LocalFld K] [IsUltrametricDist K]

lemma wh_ne_bot_congr_ψ {ψ' : AddCharacter K} (h : ψ ≠ 1) (h' : ψ' ≠ 1)
    (hp : wh ψ π ≠ ⊥) : wh ψ' π ≠ ⊥ := by
  obtain ⟨x,rfl⟩ := AddCharacter.scale_surjective_ultra h ψ'
  have hx : x ≠ 0 := by rintro rfl; exact h' (ψ.scale_zero)
  obtain ⟨L,hL⟩ := wh_ne_bot_iff_exists.mp hp
  exact wh_ne_bot_iff_exists.mpr ⟨_, whScale_ne hL (Units.mk0 x hx)⟩

lemma Irr.generic_iff {x : Irr K} (h : ψ ≠ 1) :
    x.Generic ↔ wh ψ x.rep ≠ ⊥ := by
  refine ⟨?_, fun hx => ⟨ψ,h,hx⟩⟩
  rintro ⟨_,h',hp⟩
  exact wh_ne_bot_congr_ψ h' h hp

lemma Irr.generic_ofRep_iff (hi : π.Irred) (h : ψ ≠ 1) :
    (ofRep π).Generic ↔ wh ψ π ≠ ⊥ :=
  (generic_iff h).trans (wh_ne_bot_iff_of_iso (isIso_ofRep hi))

lemma Irr.generic_iff_at {x : Irr K} (h : ψ ≠ 1) (hx : x.rank = n) :
    x.Generic ↔ wh ψ (x.repAt hx) ≠ ⊥ := by subst n; exact generic_iff h

end OAI.NumberTheory.Langlands.BZ
