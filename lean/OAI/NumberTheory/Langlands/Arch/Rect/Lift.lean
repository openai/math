module

public import OAI.NumberTheory.Langlands.Arch.PrincipalWh.Principal
public import OAI.NumberTheory.Langlands.Arch.Crude
public import OAI.NumberTheory.Langlands.Arch.Rect.Total
public import OAI.NumberTheory.Langlands.ArchIndCell
import OAI.NumberTheory.Langlands.Arch.Rect.Functional
import OAI.NumberTheory.Langlands.Arch.Rect.Nonzero
import OAI.NumberTheory.Langlands.Arch.Rect.RectCovariant
import OAI.NumberTheory.Langlands.HilbRep.SmoothPlot
import OAI.NumberTheory.Langlands.HilbRep.SmoothAction
import OAI.NumberTheory.Langlands.HilbRep.Iso
import OAI.LieTheory.Langlands.Ops

/-!
# Godement lift and existence of Whittaker functionals

We identify the cutoff-defined functional on test sections with the
rectangular integral and deduce covariance and nonvanishing.
-/

namespace OAI.NumberTheory.Langlands.Arch.Rect

open LieTheory.Langlands

open _root_.MeasureTheory MGL
open scoped Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  [MeasurableSpace K] [BorelSpace K] [HasArchRecur]
  {m : ℕ} (χ : LocalChar K)
  {σ : HilbRep (MGL m K)} {ψ : AddCharacter K} {T : σ.Smooth →L[ℂ] ℂ}

local notation "π" => lift σ χ

lemma descent_packet (T : σ.Smooth →L[ℂ] ℂ) (h : MGL m K)
    {Φ : Test m K} (p : Valid Φ) (v : σ.Smooth) {X} (hx : X ∈ locus m K) :
    T (carry σ χ h (descent σ χ X (packetSection σ χ p v.val))) =
      ∫ r, Φ ((r⁻¹).val * X) * (coeff T v (h*r) * cost m χ (h*r)) ∂(localHaar m K) := by
  let f (r : MGL m K) := Φ ((r⁻¹).val * X) • carry σ χ r v
  have hf : σ.SIntegrable (localHaar m K) f := by
    refine σ.sIntegrable_of_hasCompactSupport ?_ (p.compact_left_inv hx).smul_right
    change Continuous (fun r => Φ ((r⁻¹).val * X) • cost m χ r • σ.sρ r v)
    have := σ.continuous_sρ v
    unfold cost
    fun_prop
  have e : (descent σ χ X (packetSection σ χ p v.val)).val = send σ χ Φ v.val X := by
    obtain ⟨g,rfl⟩ := hx
    rw [descent_rows,testAt_val,sec_packet,smul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]
  have e' := HilbRep.Smooth.ext (e.trans (σ.val_sIntegral hf).symm)
  rw [e']
  change (T.comp (carry σ χ h)) _ = _
  rw [σ.map_sIntegral hf]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun r => ?_))
  dsimp only [ContinuousLinearMap.comp_apply, f]
  rw [map_smul,map_smul,← carry_mul,carry, smul_apply,map_smul,
    mul_comm (coeff T v _)]
  rfl

variable [Bounds] [IwasawaWeightIntegrable]

/-- The Godement lift, with test data identity. -/
public lemma godement_lift (ha : ((π).res (maxK (m+1) K)).Admissible)
    (hψ : ψ ≠ 1) {b : ℝ} (w : ∀ v, Input m ψ b (coeff T v)) (hne : T ≠ 0) :
    ∃ L ∈ wh ψ π, L ≠ 0 ∧
      ∀ Φ (p : Valid Φ) (v : σ.Smooth),
        coeff L (packetSection σ χ p v.val) = D ψ Φ (coeff T v) χ := by
  obtain ⟨β,hβ,eβ⟩ := cutoff m K
  have he := estimates m hψ
  have q := quant m hψ
  obtain ⟨L,eL⟩ := functional_lift χ he q (fun _ _ _ _ => (π).orbit_clm_smooth) w hβ
  have e (Φ) (p : Valid Φ) (v : σ.Smooth) :
      L (packetSection σ χ p v.val) = D ψ Φ (coeff T v) χ 1 := by
    obtain ⟨Ψ,s,eq⟩ := eL (packetSection σ χ p v.val)
    refine eq.trans (insert_cutoff χ he q (w v) hβ eβ p (fun h X => ?_))
    rw [s]
    by_cases hz : β X = 0
    · simp [hz]
    rw [descent_packet χ T h p v (hβ.sub (subset_tsupport _ hz))]
  have e' (Φ) (p : Valid Φ) (v : σ.Smooth) (g) :
      L ((π).sρ g (packetSection σ χ p v.val)) = D ψ Φ (coeff T v) χ g := by
    rw [sρ_packet,map_smul,e,smul_eq_mul,D_pull,one_mul]
  refine ⟨L,?_,?_,fun Φ p v => funext (e' Φ p v)⟩
  · intro u x
    have eq : L.comp ((π).sρ u.val) = ψ.whit u • L := by
      apply sub_eq_zero.mp
      refine packet_ext σ χ ha _ (fun Φ p v => ?_)
      rw [sub_apply,ContinuousLinearMap.comp_apply,
        smul_apply,e',e,smul_eq_mul, ← whit_D, mul_one, sub_self]
    exact DFunLike.congr_fun eq x
  · intro h0
    obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp hne
    let v := (T x)⁻¹ • x
    have hp : coeff T v 1 = 1 := by
      rw [coeff_apply, map_one]
      change T ((T x)⁻¹ • x) = _
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]
    obtain ⟨Φ,p,h⟩ := nonzero_D he (w v) (by simp [hp]) χ
    exact h (by rw [← e Φ p v,h0]; rfl)

variable [CrudeWh]

omit [MeasurableSpace K] [BorelSpace K] [HasArchRecur] [Bounds] [IwasawaWeightIntegrable] in
public lemma coeff_inputs (hψ : ψ ≠ 1) (hT : T ∈ wh ψ σ) :
    ∃ b : ℝ, ∀ v, Input m ψ b (coeff T v) := by
  obtain ⟨b,-,h⟩ := CrudeWh.decay σ
  exact ⟨b, fun v => ⟨CrudeWh.continuous (coeff_mem hT v), isWhittaker_coeff v hT,
    h ψ hψ _ (coeff_mem hT v)⟩⟩

variable [HasArchCell]

lemma principal_ne_bot (hψ : ψ ≠ 1) {n : ℕ} (η : Fin n → LocalChar K) :
    ∃ L ∈ wh ψ (principal η), L ≠ 0 := by
  induction n with
  | zero =>
    let s := Blocks.ones 0
    let τ := s.leviLine η
    have hs : Smooth (fun g => τ.ρ g (1 : ℂ)) := by
      have e (g) : τ.ρ g (1 : ℂ) = (1 : ℂ) := by
        rw [Subsingleton.elim g 1, map_one τ.ρ]; rfl
      simp only [e]
      exact isC_const
    obtain ⟨x,hx⟩ := (s.cellProps K).eval_surjective τ ⟨(1 : ℂ),hs⟩
    let L : (principal η).Smooth →L[ℂ] ℂ := τ.sVal.comp ((s.lowerSpec K).eval τ)
    have he : L x = 1 := congrArg HilbRep.Smooth.val hx
    refine ⟨L,?_,fun h => one_ne_zero (he.symm.trans (DFunLike.congr_fun h x))⟩
    intro u v
    rw [Subsingleton.elim u 1]
    simp
  | succ n ih =>
    obtain ⟨T,hT,hn⟩ := ih (η ∘ Fin.castSucc)
    obtain ⟨b,w⟩ := coeff_inputs hψ hT
    obtain ⟨L,hL,hne,-⟩ := godement_lift (σ:=principalTail η) (η (Fin.last n))
      (recur_admissible η) hψ w hn
    obtain ⟨e,he,-⟩ := HasArchRecur.recIso η
    let f := (HilbRep.smoothIso e he).toContinuousLinearMap
    have hd : DenseRange f := (HilbRep.smoothIso e he).surjective.denseRange
    exact ⟨L.comp f, comp_mem_wh hL (HilbRep.smoothIso_sρ e he),
      whExact_of_dense hd L hL hne⟩

public theorem principalWh_proof [PrincipalDetect] : PrincipalWh where
  unique := PrincipalDetect.unique
  ne_bot {K} _ _ _ {_} η {_} hψ := by
    borelize K
    exact (Submodule.ne_bot_iff _).mpr (principal_ne_bot hψ η)

end OAI.NumberTheory.Langlands.Arch.Rect
