module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Frequency
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree

/-!
# Periods of grouped colors

The decomposition fraction gives exact equality of masses of two
directions: pin and pool.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

lemma Sector.width_pos (s : Sector) : 0 < s.pole.width := by
  cases s
  · simp [Sector.pole]
  · rw [Sector.pole,Cell.width_pole]
    exact Cell.mass_pos _

namespace Route
open scoped Classical
variable {K : Level}

private def fiber (v : FPlace K) (g : K.G) : Finset K.G :=
  (Set.toFinite {b | b • v = g • v}).toFinset

private lemma card_fiber (v : FPlace K) (g : K.G) :
    (fiber v g).card = (Place.finite (g • v)).localDegree := by
  rw [← Place.relDegree_rat,← Place.card_stabilizer,← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    (Equiv.subtypeEquiv (Equiv.mulRight g⁻¹) fun b => by
      simp [fiber,MulAction.mem_stabilizer_iff,mul_smul,Place.smul_finite])

variable (a : Route) (x : ℝ)

private def PoolSpec (P : Pole) : Prop :=
  (∀ y, P (.inl y) = 0) ∧
  (∀ z, P (.inr z) = if z.t ∈ Set.Ico x (x+logPeriod a.prime) ∧ z.g ∈ a.group then
    (logPeriod a.prime)⁻¹ else 0) ∧
  P.width = a.target.pole.width ∧
  ∀ F, a.tint.Good F → P.AtLevel F

private lemma pool_exists : ∃ P : Pole, PoolSpec a x P := by
  let l := logPeriod a.prime
  have hp : 0 < l := logPeriod_pos _
  cases a with
  | whole p =>
    refine ⟨l⁻¹ • Pole.band x (x+l), by simp, ?_, ?_, fun _ _ => (Pole.atLevel_band ..).smul _⟩
    · simp [Pole.band_inr,group,l]
    · simp [target,Sector.pole,hp.le,hp.ne']
  | single K v g =>
    let c (b : K.G) : TimeCell := ⟨K,b,x,x+l,by simpa⟩
    refine ⟨l⁻¹ • ∑ b ∈ fiber v g, (c b).pole, by simp, ?_, ?_, fun F hf => ?_⟩
    · intro z
      rw [Pole.smul_apply,Pole.sum_apply]
      split
      · rename_i h
        have hz : K.res z.g ∈ fiber v g := by simpa [fiber,group] using h.2
        rw [Finset.sum_eq_single_of_mem _ hz]
        · simp [TimeCell.pole_inr,TimeCell.mem_set,c,l,h.1]
        · intro b _ hb
          simp [TimeCell.pole_inr,TimeCell.mem_set,c,hb.symm]
      · rename_i h
        rw [Finset.sum_eq_zero,mul_zero]
        intro b hb
        rw [TimeCell.pole_inr,_root_.ite_eq_right]
        intro bad
        rw [TimeCell.mem_set] at bad
        have e : K.res z.g = b := bad.2
        rw [← e] at hb
        exact h ⟨bad.1,by simpa [fiber,group] using hb⟩
    · simp [c,TimeCell.mass,TimeCell.dur,target,Sector.pole,Cell.mass,Level.mass,card_fiber]
      rw [← mul_div_assoc,← mul_div_assoc,mul_left_comm,inv_mul_cancel₀ hp.ne',mul_one]
    · exact (((Pole.AtLevel.sum fun b _ => (c b).atLevel).mono hf).smul _)

private lemma pool_spec : PoolSpec a x (a.pool x) := by
  obtain ⟨P,h⟩ := pool_exists a x
  have : a.pool x = P := by
    apply Pole.ofFun_eq
    rintro (y|z)
    · exact h.1 y
    · exact h.2.1 z
  exact this.symm ▸ h

lemma pool_isAnchor : (a.pool x).IsAnchor := (pool_spec a x).1

lemma pool_inr (z) :
    a.pool x (.inr z) =
      if z.t ∈ Set.Ico x (x+logPeriod a.prime) ∧ z.g ∈ a.group then
        (logPeriod a.prime)⁻¹ else 0 :=
  (pool_spec a x).2.1 z

lemma pool_width : (a.pool x).width = a.target.pole.width :=
  (pool_spec a x).2.2.1

lemma pool_atLevel (h : a.tint.Good K) : (a.pool x).AtLevel K :=
  (pool_spec a x).2.2.2 K h

lemma pool_nonneg : 0 ≤ a.pool x := by
  rintro (y|z)
  · exact (a.pool_isAnchor x y).ge
  · rw [pool_inr]
    exact ite_nonneg (inv_nonneg.mpr (logPeriod_pos _).le) le_rfl

lemma pool_pos : 0 < a.pool x := by
  refine lt_of_le_of_ne (pool_nonneg a x) fun e => a.target.width_pos.ne' ?_
  rw [← a.pool_width x,← e,Pole.width_zero]

lemma target_width_le : a.target.pole.width ≤ 1 := by
  let b := Route.whole a.prime
  suffices (a.pool 0).width ≤ (b.pool 0).width by
    simpa [pool_width,b,target,Sector.pole]
  apply Pole.width_le_width
  rintro (y|z)
  · rw [pool_isAnchor,pool_isAnchor]
  · rw [pool_inr]
    split
    · rename_i h
      rw [pool_inr,_root_.ite_eq_left ⟨h.1,trivial⟩]; exact le_rfl
    · exact b.pool_nonneg 0 _

end Route
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
