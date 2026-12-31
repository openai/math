module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Fanfare.DuetAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.HasStill.StationaryAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Synthesis
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
public import OAI.NumberTheory.Langlands.QuaternionicBasic
public import OAI.NumberTheory.Langlands.Gal
import OAI.NumberTheory.Langlands.BlochKato.TP.Backlight
import OAI.NumberTheory.Langlands.BlochKato.TP.Duet.RealMode
import OAI.NumberTheory.Langlands.BlochKato.TP.DuetSummon
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Permit

/-!
# Markers for arbitrary stationary modes

From the central frequency to real multiplicity (Bright), then use
Duet synthesis and concatenate for any finite list (cf. Fanfare.summonMore).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.RY

set_option autoImplicit false

open FundamentalCurve Fanfare
open scoped InnerProductSpace

variable {K : Type} [Group K] [TopologicalSpace K] {H : HilbRep (TimeGroup K)}

set_option backward.isDefEq.respectTransparency.types false in
private theorem copies (d : H.TimeDecomp) (p : TimeMode K) :
    ∃ F : (Fin (d.mult p) → ℂ) →ₗ[ℂ] p.Space →ₗ[ℂ] H, Function.Injective F ∧
      ∀ a z x, F a (p.act z x) = H.ρ z (F a x) := by
  let v (i : Fin (d.mult p)) : p.Space →ₗᵢ[ℂ] H := d.emb ⟨p, i⟩
  have hv : OrthogonalFamily ℂ _ v := d.sum.OrthogonalFamily.comp sigma_mk_injective
  let F : (Fin (d.mult p) → ℂ) →ₗ[ℂ] p.Space →ₗ[ℂ] H :=
    ∑ i, (LinearMap.proj i).smulRight (v i).toLinearMap
  have f a x : F a x = ∑ i, v i (a i • x) := by simp [F, LinearMap.sum_apply]
  refine ⟨F, (injective_iff_map_eq_zero _).mpr ?_, fun a z x => ?_⟩
  · have : Nontrivial p.Space := p.1.simple.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : p.Space)
    intro a h
    funext i
    have e := hv.inner_right_fintype (fun j => a j • x) i x
    rw [← f, h] at e
    simpa [inner_smul_right, hx] using e.symm
  rw [f, f, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_smul]
  exact d.emb_act ⟨p, i⟩ z _

set_option backward.isDefEq.respectTransparency.types false in
private theorem bright (d : H.TimeDecomp) (Q : QuatStr H)
    (hq : ∀ z x, Q.J (H.ρ z x) = H.ρ z (Q.J x))
    (U : UDual K) : Bright H U.ρ (d.mult (U, 0)) := by
  obtain ⟨F, inj, int⟩ := copies d (U, 0)
  have e a z x : F a (U.act z.2 x) = H.ρ z (F a x) := by
    simpa [TimeMode.act_apply] using int a z x
  let J := Q.actJ.toLinearEquiv.toLinearMap
  let G := ((LinearMap.restrictScalarsₗ ℝ ℂ _ _ ℝ).comp (F.restrictScalars ℝ)).compr₂ J
  refine (lit_of_simple U).bright F inj e G ?_ ?_ ?_
  · exact fun _ _ h => inj (LinearMap.ext fun x => Q.J.injective (LinearMap.congr_fun h x))
  · intro a z x
    change Q.J (F a (U.act z.2 x)) = _
    rw [e, hq]
    rfl
  · intro a x
    change Q.J (F a _) = _
    rw [map_smul, Q.J_I]
    rfl

variable [GalCompact K] [MeasurableSpace K] [Wave K] [Wave.Realizes H]

theorem markers (still : HasStill H) (Q : QuatStr H)
    (hq : ∀ z x, Q.J (H.ρ z x) = H.ρ z (Q.J x))
    {ι : Type} [Fintype ι] (U : ι → UDual K) :
    ∃ (d : Type) (_ : Fintype d) (χ : Chime K d) (q : LieQuotient K),
      χ.Born H q.proj ∧ χ.Spare ∧
      ∀ i, (realify 2 (U i).ρ).Sound ∧
        ∃ m : ℕ, Wave.freq (U i) {0} = m ∧
          Duet (modeI _) χ (realify 2 (U i).ρ).U (2 * m) := by
  classical
  have hu : H.Unitary := Wave.Realizes.unitary
  choose e fe x hx duet using fun i =>
    Duet.mode 2 hu (bright (Wave.decomp H) Q hq (U i))
  have sound i := Fanfare.sound 2 (lit_of_simple (U i))
  choose r hr using fun i => (action_of_sound (sound i)).level
  obtain ⟨w, s, hn, hw⟩ := still
  let q := s ⊔ Finset.univ.sup r
  let y : Option (Σ i, e i) → H
    | some ⟨i, j⟩ => x i j
    | none => w
  refine ⟨_, inferInstance, .byVectors y, q, Chime.born_byVectors _ hu _ ?_,
    ⟨none, ?_⟩, fun i => ⟨sound i, _, Wave.freq_eq_mult H (U i, 0),
      (duet i).relabel (fun j => some ⟨i, j⟩) (fun _ _ _ => rfl)⟩⟩
  · intro z hz
    have fixed {ℓ} (le : ℓ ≤ q) : ℓ.proj z.2 = ℓ.proj 1 := by
      simpa only [LieQuotient.projOfLE_proj] using congrArg (LieQuotient.projOfLE le) hz
    rintro (_ | ⟨i, j⟩)
    · exact hw z ((fixed le_sup_left).trans (map_one _))
    · have le : r i ≤ q := (Finset.le_sup (Finset.mem_univ i)).trans le_sup_right
      exact hx i z ((hr i _ _).mp (fixed le)) j
  · change ⟪w, H.ρ 1 w⟫_ℂ = 1
    simp [inner_self_eq_norm_sq_to_K, hn]

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.RY
