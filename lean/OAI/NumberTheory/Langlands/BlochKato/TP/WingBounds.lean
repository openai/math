module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Euchre
public import OAI.NumberTheory.Langlands.BlochKato.TP.WingArcs
import OAI.NumberTheory.Langlands.BlochKato.TP.Arcs.ArcsSlope
import OAI.NumberTheory.Langlands.BlochKato.TP.FieldSeed
import OAI.NumberTheory.Langlands.FRep.Invariants

/-!
# Upper bound on test slopes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open FRep Module CMP _root_.Matrix Local Filter

variable {p : ℕ} [Fact p.Prime]

lemma base_at : AtBase (base p) := fun σ =>
  (base_galMap_pGal p pSpot_resChar σ).symm

abbrev dPlus (X : FRep ℚ_[p] (AbsGal ℚ)) := (X.galRes archSpot.loc).h0

abbrev altitude [PeriodRings] (X : FRep ℚ_[p] (AbsGal ℚ)) :=
  finrank ℚ_[p] (X.selmerOver p ∅)

namespace BKF.Kit.Wing

variable {I : Type} [Fintype I] [DecidableEq I] {K : Kit p I}
    (W : K.Wing) (ρ : AbsGal ℚ →* Matrix I I ℤ_[p])

lemma seed : (W.ink ρ).Seed archSpot (dPlus (pRep ρ)) := by
  let X := (pRep ρ).galRes archSpot.loc
  obtain ⟨A,B,h,h'⟩ := primitive_columns (I := I) X.ρ.invariants _ X.homDim_one.le
  refine ⟨A, fun k => Matrix.ext fun i j => ?_, B, h'⟩
  let c : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  apply (show Function.Injective c from Subtype.val_injective)
  rw [mul_apply, map_sum]
  simp_rw [map_mul]
  exact congrFun ((X.ρ.mem_invariants _).mp (h j) k) i

private lemma center (σ : AbsGal (pSpot p).Comp) :
    (W.ink ρ).lens 1 ((pSpot p).loc.galMap σ⁻¹) = W.cocycle (pointGal p σ) := by
  have h1 : W.cocycle 1 = 0 := by
    rw [cocycle, map_one]
    refine Matrix.ext fun i j => ?_
    simp [toBlocks₁₂, one_apply]
  have hs (τ) : speaker p ((base p).galMap τ) = τ := by simpa using speaker_mul p 1 τ
  simp only [ink, speaker_one, inv_one, h1, sub_zero]
  rw [base_at _, hs, map_inv, inv_inv]

private lemma describes {S : Finset VPlace} (hp : (pSpot p).toPlace ∈ S) (n : ℕ) :
    ((W.ink ρ).l n).Describes ⟨_,hp⟩ ((W.arcs ρ).tips S n) where
  at_v σ t := by
    change digits.mat n ((W.arcs ρ).δ _ σ) t =
      digits.mat n ((W.ink ρ).lens 1 ((pSpot p).loc.galMap σ⁻¹)) t
    rw [Arcs.δ_here, W.center]
    rfl
  away v hv σ t := by
    change (((W.arcs ρ).δ v.val σ).map _) *ᵥ t = _
    rw [Arcs.δ_there _ (fun e => hv (Subtype.ext e.symm))]
    simp

variable {E : Point} {C : Nominal E.R} [PeriodRings]

theorem bound {B : Album C} (bench : B.Benchmark p)
    (hc : Continuous ρ) (h : Flutters (pRep ρ)) (r : W.Relevant)
    (hρ : ∀ g, ρ ((base p).galMap g) = K.ρ g) :
    ∀ᶠ S in atTop, (p = 2 ∨ B.Boot p S) → (W.ink ρ).Good S (pSpot p) →
      ∀ x, B.Throws S (W.ink ρ) x →
        x ≤ (altitude (pRep ρ) : ℝ) + dPlus (pRep ρ) := by
  let s := W.arcs ρ
  obtain ⟨N,hN⟩ := s.split hc
  obtain ⟨S₀,hb⟩ := bench N
  filter_upwards [eventually_ge_atTop S₀] with S hS
  rintro ok good x ⟨d,J,hp,hs,hJ,rfl⟩
  have a (n) : s.Hands n ((W.ink ρ).a n) := fun _ _ => rfl
  have hh (n) := hb S hS ok hs hJ (good.a n) (good.l n) (hN _ _ (a n)) (W.describes ρ hp n)
  obtain ⟨y,hy,ty⟩ := s.slope (W.arcs_on ρ h base_at hρ r) hp (hs.arch _) a (fun n => (hh n).1)
  refine le_trans (le_of_eq ?_) hy
  rw [Album.rate]
  apply Tendsto.limUnder_eq
  refine ty.congr' (Eventually.of_forall fun n => ?_)
  rw [Album.avg, (hh n).2]

end BKF.Kit.Wing
end OAI.NumberTheory.Langlands.BlochKato.TP
