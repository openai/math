module
public import OAI.NumberTheory.HeckeWeil.T.Apply.Transfer
public import OAI.NumberTheory.HeckeWeil.T.Volume.Determinant

/-!
# Coarse volume upper and extension in the matrix
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Arith
open Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {H : ExactPrice Site K} {t : ℝ} {ht : 0 < t}

open Gen

namespace Thermal
variable (τ : Thermal H big ht)
variable {v : Place K} {R : Type} [Finite R] {g : Gen K R}

/-- Bound volume excess plus the extra rent by mass. -/
lemma coarse [Nonempty R] (r : ℝ) (hg : g.Full) :
    ↑((τ.localLaw v).vol r (g.map (emb v)) - H.law.vol r g +
      (localTariff v ht).c * Real.log (Nat.card R)) ≤
    (localTariff v ht).mass (emb v ∘ g.tensor) := by
  have h := hg.map (emb v)
  have hm : (localTariff v ht).mass (emb v ∘ g.tensor) ≠ ⊥ :=
    mt (localTariff v ht).mass_eq_bot.mp h.tensor_ne_zero
  obtain ⟨z, ez⟩ := WithBot.ne_bot_iff_exists.mp hm
  rw [← ez, WithBot.coe_le_coe]
  refine le_of_tendsto' ((((τ.localLaw v).net_lim r h).sub (H.law.net_lim r hg)).add_const _)
    (fun J => ?_)
  have pay : (τ.localLaw v).hubReal r (g.map (emb v)) J ≤ H.hubReal r g J + z := by
    refine (τ.localLaw v).avg_le (Price.hub_bnd ..) (fun P hp => ?_)
    rw [← WithBot.coe_le_coe, P.hub_coe r h.tensor_ne_zero, WithBot.coe_add,
      H.hub_coe r hg.tensor_ne_zero, ez]
    exact (τ.compatible v P hp).lift_score (Ctx.sep_place ..) _ g.tensor
  rw [Law.net, Law.net, rent, rent, Tariff.c_nonarch (Tariff.cold K) not_false,
    show H.law.hubReal r g J = H.hubReal r g J from rfl]
  linarith

lemma upper_fin (hv : ¬ v.IsInf) (hg : g.Full)
    (h : ∀ i x, v.abv (g.T i x) ≤ 1) (r : ℝ) :
    (τ.localLaw v).vol r (g.map (emb v)) ≤ H.law.vol r g := by
  cases isEmpty_or_nonempty R
  · rw [Law.v_empty, Law.v_empty]
  have q := (τ.coarse (v := v) r hg).trans ((big v).mass_fin hv ht g.tensor (fun p => h p.1 p.2))
  rw [Tariff.c_nonarch _ hv, zero_mul, add_zero, ← WithBot.coe_zero,
    WithBot.coe_le_coe, sub_nonpos] at q
  exact q

variable [Fintype R] [DecidableEq R] [Nonempty R]

omit [NumberField K] in
lemma cold_det (a : K) : (Tariff.cold K).amount a = 0 := by
  unfold Tariff.amount
  by_cases ha : a = 0
  · simp [ha]
  simp [Tariff.cold, OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV, ha]

open scoped OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Coarse bound applied after row operation; extend by density. -/
lemma matrix_upper (hv : DenseRange (emb v)) (hg : g.Full) (r : ℝ)
    (A : Matrix R R (Kv v)) :
    ↑((τ.localLaw v).total r (g.map (emb v)) - H.law.total r g +
      Nat.card R * ((localTariff v ht).c * Real.log (Nat.card R))) +
      (localTariff v ht).scalar A.det ≤
    Nat.card R • (localTariff v ht).mass (((g.map (emb v)).left A).tensor) := by
  have dense : DenseRange (fun B : Matrix R R K => B.map (emb v)) :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => hv
  induction A using dense.induction_on with
  | hp =>
    have cs : Continuous (localTariff v ht).scalar :=
      (localTariff v ht).continuous_charge.comp continuous_norm
    refine isClosed_le (continuous_const.add (cs.comp continuous_id.matrix_det)) ?_
    have cm : Continuous (fun A : Matrix R R (Kv v) =>
        fun p : R × g.X => ((g.map (emb v)).left A).tensor p) := by
      unfold Gen.tensor left
      dsimp only [Matrix.mul_apply]
      fun_prop
    exact ((Tariff.continuous_mass cs).comp cm).const_smul (Nat.card R)
  | ih B =>
    by_cases h : (B.map (emb v)).det = 0
    · simp [h]
    have h' : B.det ≠ 0 := fun e => h (((emb v).map_det B).symm.trans (by rw [e, map_zero]))
    have eq : (g.left B).map (emb v) = (g.map (emb v)).left (B.map (emb v)) := by
      simp [Gen.map, left, Matrix.map_mul]
      rfl
    rw [← eq]
    refine (add_le_add le_rfl ((localTariff v ht).scalar_le_amount _)).trans
      (le_trans ?_ (nsmul_le_nsmul_right (τ.coarse (v := v) r (hg.left_det h')) (Nat.card R)))
    have l := (τ.localLaw v).t_left r (hg.map (emb v)) h
    have b := H.law.t_left r hg h'
    rw [← WithBot.coe_add, ← WithBot.coe_nsmul, WithBot.coe_le_coe, nsmul_eq_mul, eq]
    rw [cold_det] at b
    unfold Law.total at *
    linarith

end Thermal

end OAI.NumberTheory.HeckeWeil.T
