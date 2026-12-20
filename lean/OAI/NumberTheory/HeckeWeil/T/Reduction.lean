module
public import OAI.NumberTheory.HeckeWeil.T.Cool.Far

/-!
# Tangent lower comparison; Reduction API
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis (View scaleBot)
open Filter Topology
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedField K] [IsUltrametricDist K]

variable {C : Tariff K}
variable {X : Type} [Finite X]

namespace Cool

variable (hc : ¬ C.arch) (hn : ∀ x, C.abv x = ‖x‖)

private lemma res_zero (r : integers K) :
    IsLocalRing.residue _ r = 0 ↔ ‖(r : K)‖ < 1 := by
  simpa using red_eq (Local.norm_coe_le_one r) (show ‖(0 : K)‖ ≤ 1 by simp)

include hn in
private lemma scalar_good {r : integers K} (hr : IsLocalRing.residue _ r ≠ 0) :
    C.scalar (r : K) = 0 := by
  have h := (Local.norm_coe_le_one r).antisymm (not_lt.mp (mt (res_zero r).mpr hr))
  rw [Tariff.scalar, hn, h, C.charge_one]

private lemma ruin {w : WithBot ℝ} (hw : w < 0) :
    Tendsto (fun t => scaleBot t⁻¹ w) (𝓝[>] 0) (𝓝 ⊥) := by
  cases w with
  | bot => simp
  | coe w =>
    refine tendsto_order.mpr ⟨fun x h => (not_lt_bot h).elim, fun x h => ?_⟩
    obtain ⟨x, rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_of_gt h)
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop (x / w))] with t ht
    rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, WithBot.coe_lt_coe]
    exact (div_lt_iff_of_neg (WithBot.coe_lt_coe.mp hw)).mp ht

/-- Reduction at zero. -/
def near (hc : ¬ C.arch) (hn : ∀ x, C.abv x = ‖x‖) :
    Quench (integers K) C (Residue K) .near where
  nonarch := hc
  i := (integers K).subtype
  j := IsLocalRing.residue _
  surj := IsLocalRing.residue_surjective
  scalar r := by
    change Tendsto (fun t => scaleBot t⁻¹ (C.scalar (r : K))) _ _
    by_cases hr : IsLocalRing.residue _ r = 0
    · rw [hr, Tariff.scalar_zero]
      refine ruin ?_
      rw [Tariff.scalar, hn, ← C.charge_one, ← not_le,
        C.charge_le_charge zero_le_one (norm_nonneg _)]
      exact not_le.mpr ((res_zero r).mp hr)
    · simp_rw [Tariff.cold_scalar hr, scalar_good hn hr, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_zero]
      exact tendsto_const_nhds

lemma val_near (P : Price E C) (L : Layout E X) (T : X → integers K) :
    (near hc hn).val P L ((near hc hn).j ∘ T) ≤ P.val L ((near hc hn).i ∘ T) := by
  let := Fintype.ofFinite X
  rw [val_diff P L _ hc, (near hc hn).val_of_lift P L T rfl, Quench.quoteLim]
  refine add_le_add ?_ (WithBot.coe_le_coe.mpr
    (csInf_le (diff_below ..) ⟨1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩))
  rw [Tariff.mass_eq, C.mass_eq, C.c_nonarch hc, (Tariff.cold _).c_nonarch not_false]
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono le_rfl fun x => ?_
  by_cases hx : ((near hc hn).j ∘ T) x = 0
  · simp only [hx, Tariff.scalar_zero]; exact bot_le
  rw [Tariff.cold_scalar hx]
  exact (scalar_good hn hx).ge

lemma score_near (P : Price E C) {V : View E X} (hv : V.Separates) {s} (hs : V.Score s)
    (T : X → K) (hi : ∀ x, ‖T x‖ ≤ 1) :
    ((near hc hn).cold P).score V s (red ∘ T) ≤ P.score V s T := by
  let D := near hc hn
  refine (D.cold P).sc_pair P (fun a b => ∃ r, D.j r = a ∧ D.i r = b)
    ⟨0, map_zero _, map_zero _⟩ ⟨1, map_one _, map_one _⟩ ?_ ?_ hv hs _ _ ?_
  · rintro _ _ _ _ ⟨r, rfl, rfl⟩ ⟨s, rfl, rfl⟩
    exact ⟨r * s, map_mul _ _ _, map_mul _ _ _⟩
  · intro Y _ L t u h
    choose w hj hi using h
    rw [← show D.j ∘ w = t from funext hj, ← show D.i ∘ w = u from funext hi]
    exact val_near hc hn P L w
  · intro x
    exact ⟨⟨T x, hi x⟩, (red_coe _).symm, rfl⟩

/-- Near quench compares from below. -/
def nearLower (hc : ¬ C.arch) (hn : ∀ x, C.abv x = ‖x‖) : Lower C where
  price := (near hc hn).ice
  price_score_le P _ _ _ hv _ hs := score_near hc hn P hv hs
  law := (near hc hn).law
  law_exact := (near hc hn).law_exact
  law_avg _ _ := rfl
  law_vol_le := by
    intro L r R _ g hg hg' hi
    refine L.mono ((Price.vol_bnd r hg').comp (near hc hn).cold)
      (Price.vol_bnd r hg) fun P _ => ?_
    refine Price.v_cross _ P ?_ hg' hg fun J => score_near hc hn P (Gen.Ctx.sep_place g r (hub J))
      (Gen.Ctx.sc_place ..) g.tensor (fun i => hi i.1 i.2)
    rw [C.c_nonarch hc, (Tariff.cold _).c_nonarch not_false]

end Cool

instance : ReductionAPI where
  exists_lower _ hc hn := ⟨Cool.nearLower hc hn⟩
  exists_upper _ hc := ⟨Cool.farUpper hc⟩

end OAI.NumberTheory.HeckeWeil.T
