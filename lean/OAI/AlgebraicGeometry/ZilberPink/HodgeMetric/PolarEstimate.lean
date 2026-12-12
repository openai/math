module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.FrameCalibration
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CircleEstimate
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Polarization
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.TurnBounds

/-!
# Using the audit and the polarization
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

/-- Keep the polarization normalized so its de Rham version is exactly J. -/
@[expose] def altar (V : PeriodVariation B n) (x) :=
  (V.P x)⁻¹.valᵀ * V.J.map (B.loc.pt (B.U.loc x)) * (V.P x)⁻¹.val

lemma reverse [Tangent.Current] {b : NearbyMark B} {V : PeriodVariation B n} (c : BoundaryVariation b V)
    (hv : V.Good) (x y) :
    (c.P y)⁻¹.val =
      (V.J.map (faceVal B y))⁻¹ * (c.P y).valᵀ * altar V x := by
  obtain ⟨a,ha⟩ := hv.pol
  have al : a.val • altar V x = V.pairing.Q := by
    rw [altar, ← Matrix.smul_mul, ← Matrix.mul_smul, ← ha, ← mul_assoc _ _ (V.P x).val,
      ← mul_assoc, ← transpose_mul,Units.mul_inv,transpose_one,one_mul,mul_assoc,
      Units.mul_inv,mul_one]
  have p : (c.P y).valᵀ * altar V x * (c.P y).val = V.J.map (faceVal B y) := by
    apply (smul_right_injective _ a.ne_zero)
    dsimp only
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, al]
    exact c.pol_rat _ (c.skew hv) ha y
  apply (c.P y).isUnit.mul_right_cancel
  rw [Units.inv_mul,mul_assoc _ _ (altar V x), mul_assoc, p]
  exact (nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (c.J_unit hv y))).symm

namespace UniformPeriod

open FlagGeneration.GrowthBounds _root_.Topology Filter
open Groups (FI)

variable [Tangent.Current]
variable {n : ℕ → FI} {b : NearbyMark B} {V : ∀ m, PeriodVariation B (n m)}
variable {c : ∀ m, BoundaryVariation b (V m)} {G : VariationBase B}
variable (h : UniformPeriod G c)
include h

lemma cp_inv : BoundExists fun t =>
    ∀ m, WithinBound ⟨m,.two⟩ ((V m).P G.cp)⁻¹.val t := by
  obtain ⟨y,t,a⟩ := h.audit
  obtain ⟨M,k⟩ := isCompact_univ.exists_bound_of_continuousOn
    (show Continuous (b.rim_arg y) from
      b.rim_arg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hc := isCompact_range (show Continuous (b.rim y) from
    b.rim_cont.comp (continuous_const.prodMk continuous_id))
  start_ticket
  intro m
  apply WithinBound.split (Nonempty (n m))
  swap
  · intro e
    exact WithinBound.mat (t := GrowthTerm.base) (fun i => (e ⟨i⟩).elim)
  intro ne
  let r : ThermalInput := ⟨m,.two⟩
  let P := (V m).P G.cp
  obtain ⟨z,hz⟩ := (c m).rim_bound y 0 (by rw [norm_zero]; exact (b.pos y).le)
  rw [(c m).zero] at hz
  obtain ⟨_,_,L⟩ := (h.on_compact G.cp hc).pay _ ⟨z,rfl⟩ m
  have W := h.chords.pay m ((WithinBound.fixed (r := r) (x := M)).of_norm_le
    (z := -b.rim_arg y z) ((norm_neg _).trans_le (k z (Set.mem_univ _))))
  have lP := h.cp_condition.pay m P (.inl rfl)
  have sd := lP.zbound (A := ‖P⁻¹.val‖ • P.val)
    (by simp [norm_smul])
  have s := (WithinBound.matMul (h.rank m) W (WithinBound.matMul (h.rank m) sd L.snd)).znorm
  rw [Matrix.smul_mul, ← Units.val_mul,mul_inv_cancel_left,Matrix.mul_smul,
    norm_smul,Real.norm_of_nonneg (norm_nonneg _)] at s
  have pow : WithinBound r ((2:ℝ)^t.eval m) t := by
    change |_| ≤ _
    rw [abs_of_nonneg (by positivity)]
    exact le_rfl
  apply (pow.mul s).zbound
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (norm_nonneg _) ((a m ne).trans
    (mul_le_mul_of_nonneg_left hz (by positivity)))

lemma altar_price : BoundExists fun t =>
    ∀ m, WithinBound ⟨m,.two⟩ (altar (V m) G.cp) t := by
  start_ticket; intro m
  have p := h.cp_inv.pay m
  unfold altar
  apply WithinBound.matMul (h.rank m)
  · apply WithinBound.matMul (h.rank m)
    · exact WithinBound.mat (fun i j => p.entry j i)
    · exact WithinBound.mat (fun i j => (afford_eval B).pay
        (x := B.loc.pt (B.U.loc G.cp)) .fixed ((h.J m).entry i j))
  · exact p

end UniformPeriod
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
