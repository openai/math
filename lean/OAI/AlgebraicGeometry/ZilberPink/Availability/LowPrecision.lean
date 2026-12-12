module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.SampleDepth
import OAI.AlgebraicGeometry.ZilberPink.Availability.SubpowerShift
import OAI.AlgebraicGeometry.ZilberPink.Availability.ExternalMatrices
import OAI.AlgebraicGeometry.ZilberPink.Availability.InternalFiltration
import OAI.AlgebraicGeometry.ZilberPink.Availability.StandardRange
import OAI.AlgebraicGeometry.ZilberPink.Availability.InternalNorm
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Cast

/-! Precise on low picks. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence Groups Matrix
open Nonstandard Transport HodgeMetric FlagGeneration.GeometricDetection
open PeriodBounds MarkedSystems FormalFlags FlagInterpolation
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current]

namespace HodgeEstimate

open FlagGeneration.GrowthBounds (HeightBound)
variable {n : Type} [DecidableEq n] [Fintype n]

structure LowPrecision (X : HodgeEstimate n) (b : ℕ) (d : n → ℤ) (R : GL n ℚ) : Prop where
  labels : InScale b d
  price : HeightBound.withinBound .two b R
  weight (y) : X.weight y = framed (R.val.map (algebraMap ℚ ℂ)) d
  compare (y) : y ∈ X.S → ∀ (u t : ℝ) (z : ℝˣ), 1 ≤ u → X.bulkAt y ≤ Real.exp u →
    b * u ≤ t → 0 < t → z.val = Real.sqrt t →
    both ((X.gaugeAt y t)⁻¹ * stamped z R (fun i => X.V.w + d i)) ≤ (2*u)^b

private lemma baton {X : HodgeEstimate n} {b : ℕ} (s : X.Sharp b) :
    ∃ d R, X.LowPrecision b d R := by
  obtain ⟨-,h,R,p,W,a⟩ := s
  refine ⟨-h,R,?_,p.2,?_,?_⟩
  · intro i
    have : (h i).natAbs ≤ b := p.1 i
    rw [Pi.neg_apply]; omega
  · intro y
    funext i
    rw [weight,W,neg_neg]
    rfl
  · intro y hy u t z hu hb ht pos e
    obtain ⟨Δ,H,r⟩ := a _ hy u t hu hb ht
    have e' : weightDiag (fun i => X.V.w + (-h) i) z = Δ := by
      apply Units.ext
      rw [weightDiag_val,H]
      apply congrArg
      funext i
      rw [Units.val_zpow_eq_zpow_val,e,Real.sqrt_eq_rpow,← Real.rpow_intCast,
        ← Real.rpow_mul pos.le,Pi.neg_apply]
      congr 1
      push_cast
      ring
    rw [stamped,e']
    exact r

end HodgeEstimate

namespace EstimateFamily

omit [Tangent.Current] in
private lemma rat_map {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    {I : Type} [Fintype I] [DecidableEq I] (f : K →+* L) (R : GL I ℚ) :
    GeneralLinearGroup.map (Rat.castHom L) R =
      GeneralLinearGroup.map f (R.map (Rat.castHom K)) := by
  rw [show Rat.castHom L = f.comp (Rat.castHom K) from Subsingleton.elim ..]
  rfl

omit [Tangent.Current] in
private lemma rootRatio : ∀ᵂ M, ∀ {S : Scale}, S.Good →
    let z := (rootK (S.C*S.k))⁻¹ * rootK S.k
    Holds S.dust z.val ∧ Holds S.dust z⁻¹.val := by
  eventually M =>
  intro S h
  dsimp only
  simp only [Units.val_mul,Units.val_inv_eq_inv_val,rootK_eq h.k.one_le,rootK_eq h.Ck.one_le]
  have e : (sSqrt (S.C * S.k))⁻¹ * sSqrt S.k = (sSqrt S.C)⁻¹ := by
    have a := h.C_pos
    have b := h.k.pos
    transfer [a,b]
    rw [Real.sqrt_mul a.le,_root_.mul_inv, _root_.mul_assoc, inv_mul_cancel₀ (by positivity),
      _root_.mul_one]
  have f : (sSqrt S.C)⁻¹ = sSqrt S.C⁻¹ := by transfer; rw [Real.sqrt_inv]
  rw [e,Holds,Holds,abv_self,abv_self,inv_inv]
  exact ⟨f ▸ h.C_inv.sqrt.abs.subpower h.k,h.C.sqrt.abs.subpower h.k⟩

private lemma lowBaton : ∀ᵂ M, ∀ {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S : Scale}, S.Good →
    ∀ (y : X.Mark) (b : ℕ) (δ : iVec ℤ n.E) (A : iGL ℚ n.E),
      ☆(y ∈ X.S) → X.ReturnEstimates S y → ☆(X.LowPrecision (⬡((b : ★ℕ))) δ A) →
      ∀ (w : ℤ) (d : n.E → ℤ) (R : GL n.E ℚ),
        (w : ★ℤ) = ☆X.V.w →
        (fun i => (d i : ★ℤ)) = asVec ℤ n.E δ →
        asGL ℚ n.E A = R.map (Rat.castHom (★ℚ)) →
        GaugeClose S.dust (asGL ℝ n.E ✧(X.gaugeAt y (⬡(S.C*S.k))))
          (stamped (rootK (S.C*S.k)) R (fun i => w + d i)) := by
  eventually M =>
  intro n _ X S h y b δ A mem low baton w d R ew ed e
  obtain ⟨u,a,c,g⟩ : ∃ u, 1 ≤ u ∧ X.bulk y ≤ sExp u ∧ S.dust u := by
    refine ⟨_,le_max_right ..,?_, low.max (.one h.k)⟩
    transfer
    have t := bulk_pos X.B y
    exact le_trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))
      ((Real.log_le_iff_le_exp (by unfold HodgeEstimate.bulkAt; positivity)).mp (le_max_left ..))
  have z := zero_le_one.trans a
  have bound := (((Subpower.natCast h.k b).mul' g z h.k).lt h.k).le.trans h.le_Ck
  have cost := ((Subpower.ofNat h.k 2).mul' g z h.k).pow (by positivity) b h.k

  have lab : (fun i => ((w + d i : ℤ) : ★ℤ)) =
      asVec ℤ n.E ✧(fun i => X.V.w + δ i) := by
    funext i
    rw [Int.cast_add,ew,congrFun ed i]
    lin_transfer
    rfl
  have pos := h.Ck.pos
  obtain ⟨v,s⟩ : ∃ v : ★(ℝˣ), ☆v.val = sSqrt (S.C*S.k) := by
    transfer [pos]; exact ⟨Units.mk0 _ (by positivity),rfl⟩
  rw [GaugeClose,stamped,rat_map (algebraMap (★ℚ) (★ℝ)), ← e,
    ‡(asGL_weightDiag ℝ) n.E _ _ v _ lab ((rootK_eq h.Ck.one_le).trans s.symm)]
  lin_simp
  have := h.giant
  apply ‡(asGL_bound ℝ) ‡readsReal cost
  transfer [baton,mem,a,c,pos,s,bound]
  simpa [stamped,show Rat.castHom ℝ = algebraMap ℚ ℝ from Subsingleton.elim ..] using
    baton.compare y mem _ _ _ a c (by simpa using bound) pos s

lemma Cert.sharp : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    {X : EstimateFamily n} {S m x j}, X.Cert S m x j → S.Good → X.Sharp →
    ∃ W : ModuleFlag ℚ n.E, W.Good ∧
    (∀ y, W.vecScale (Rat.castHom (★ℂ)) = X.weight y) ∧
    ∀ p, X.ReturnEstimates S (X.landing (j p)) →
      Matches S.dust (rootK S.k) (W.tensor (FlagGeneration.dualF W)) (X.duo S j p) := by
  eventually M =>
  rintro _ _ n _ X S m x j c h ⟨_,⟨b,rfl⟩,s⟩
  obtain ⟨δ,A,t⟩ : ∃ (δ : iVec ℤ n.E) (A : iGL ℚ n.E),
      ☆(X.LowPrecision (⬡((b : ★ℕ))) δ A) := by
    transfer [s]
    exact HodgeEstimate.baton s
  obtain ⟨d,ed⟩ := ‡exists_dots n.E δ (standard_natCast b) (by transfer [t]; exact t.labels)
  obtain ⟨R,e⟩ := ‡price_gl n.E A (standard_natCast b) (by transfer [t]; exact t.price)
  have k := c.good
  obtain ⟨w,ew⟩ := ‡FlagGeneration.GrowthBounds.standard_int (x := ☆X.V.w) (standard_natCast m)
    (by transfer [k]; exact k.w_le)
  refine ⟨framed R.val d,ModuleFlag.frame_good (Units.isUnit _) _,?_,?_⟩
  · intro y
    rw [ModuleFlag.scale_frame]
    change push (GeneralLinearGroup.map (Rat.castHom (★ℂ)) R).val (FlagInterpolation.std d) = _
    rw [rat_map (algebraMap (★ℚ) (★ℂ)), ← e, ‡(asFlt_std ℂ) n.E _ _ ed]
    funext i
    unfold weight
    lin_transfer [t]
    intro t
    exact congrFun (t.weight y).symm _
  · intro p l
    have := h.giant
    obtain ⟨r,r'⟩ := ‡rootRatio h
    apply Matches.change_clock (x := rootK (S.C*S.k)) _ r r'
    apply Matches.unshift (w := w)
    exact ‡lowBaton h _ b δ A (by
      have f := (c.admits p).mem
      transfer [f]; exact f) l t w d R ew ed e

end EstimateFamily
end OAI.AlgebraicGeometry.ZilberPink.Availability
