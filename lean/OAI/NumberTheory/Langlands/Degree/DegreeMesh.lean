module

public import OAI.NumberTheory.Langlands.DegreeFuel
public import OAI.NumberTheory.Langlands.Degree.HNSlice
public import OAI.NumberTheory.Langlands.FlagScore
public import OAI.NumberTheory.Langlands.Degree.HN2
import OAI.NumberTheory.Langlands.FlagReadout
public import OAI.NumberTheory.Langlands.FlagSlice
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.RankedMoments

/-!
A chain through tight cuts gives exact subdivision. On a slope mesh
through optimizers the mean slopes are antitone.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {n : ℕ} (D : Degree L) (C : FlagChain L n)

section Tight

variable (hc : ∀ k, D.Tight (C.cut k))

include hc

theorem chainFuel_tight : C.chainFuel D.rawP D.rawD = D.energy := by
  rw [FlagChain.chainFuel, energy, C.law_sum_slice, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cellFuel_eq_energy _ (C.le i) (hc _).ne_bot (hc _).ne_bot, energy,
    hn_slice (C.le i) (hc _) (hc _)]

theorem mean_hn_cell (i) :
    (D.hn.slice (C.le i)).mean = D.rawD (C.hi i) - D.rawD (C.lo i) := by
  rw [← hn_slice (C.le i) (hc _) (hc _), mean_hn, total_slice]
  rfl

variable (h : D.hn.L2)

include h

theorem pair_point_hn {s} (hs : Antitone s) :
    (C.point s).pair D.hn = C.readout D.rawD s := by
  rw [← hn2_eq _ h, C.pair_point_left _ hs, hn2_eq _ h]
  simp_rw [D.mean_hn_cell C hc]
  rfl

theorem dist_sq_point_hn2 {s} (hs : Antitone s) :
    dist (C.point s) D.hn2 ^ 2 = D.energy.toReal - C.reward D.rawD s := by
  rw [Score2.dist_eq, hn2_eq _ h, Score.d2_sq (C.point s).l2 h,
    C.pair_point_self hs, D.pair_point_hn C hc h hs,
    FlagChain.reward, Score.pair_self_eq_integral, energy_real]
  ring

end Tight

/-- The mean score in each cell of a chain. -/
def meshSlope (i) := (D.rawD (C.hi i) - D.rawD (C.lo i)) / C.mass i

/-- A chain through optimizers, up to endpoints. -/
def Mesh : Prop :=
  ∀ k, C.cut k = ⊥ ∨ C.cut k = ⊤ ∨ ∃ t, D.IsOpt t (C.cut k)

omit [CutOK L] in
theorem meshSlope_mul (i) :
    D.meshSlope C i * C.mass i = D.rawD (C.hi i) - D.rawD (C.lo i) := by
  by_cases h : C.mass i = 0
  · rw [h, mul_zero]
    have : ¬ C.lo i < C.hi i := by rw [← C.mass_pos, h]; exact lt_irrefl _
    rw [(C.le i).eq_or_lt.resolve_right this, sub_self]
  exact div_mul_cancel₀ _ h

omit [CutOK L] in
theorem readout_meshSlope :
    C.readout D.rawD (D.meshSlope C) = C.normSq (D.meshSlope C) := by
  simp_rw [FlagChain.readout, FlagChain.normSq, pow_two, mul_assoc, meshSlope_mul]

omit [CutOK L] in
theorem reward_meshSlope :
    C.reward D.rawD (D.meshSlope C) = C.normSq (D.meshSlope C) := by
  rw [FlagChain.reward, readout_meshSlope]
  ring

omit [CutOK L] in
theorem reward_le_mesh (s) :
    C.reward D.rawD s ≤ C.normSq (D.meshSlope C) := by
  unfold FlagChain.reward FlagChain.readout FlagChain.normSq
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← meshSlope_mul]
  linarith [mul_nonneg (sq_nonneg (D.meshSlope C i - s i)) (C.mass_nonneg i)]

variable {D C}

namespace Mesh

variable (m : D.Mesh C)

include m

theorem tight (k) : D.Tight (C.cut k) := by
  rcases m k with e|e|⟨t, h⟩
  · rw [e]; exact D.tight_bot
  · rw [e]; exact D.tight_top
  · exact h.tight

theorem antitone_pos {i j} (hi : 0 < C.mass i) (hj : 0 < C.mass j) (hij : i < j) :
    D.meshSlope C j ≤ D.meshSlope C i := by
  have e := C.hi_le_lo hij
  obtain ⟨t, ht⟩ : ∃ t, D.IsOpt t (C.hi i) := by
    rcases m i.succ with h|h|h
    · exact ((C.mass_pos.mp hi).not_ge (h.le.trans bot_le)).elim
    · exact ((C.mass_pos.mp hj).not_ge (le_top.trans (h.ge.trans e))).elim
    · exact h
  have hreal {x y} (hx : D.Tight x) (hy : D.Tight y)
      (hle : D.net t x ≤ D.net t y) :
      D.rawD x - t * rk x ≤ D.rawD y - t * rk y := by
    rwa [← EReal.coe_le_coe_iff, EReal.coe_sub, EReal.coe_sub,
      D.coe_rawD hx.ne_bot, D.coe_rawD hy.ne_bot]
  apply le_trans (b := t)
  · have h := ht.le_inf_above (a := C.lo j) (m.tight _) (C.le j)
    rw [sup_eq_right.mpr e, inf_eq_right.mpr (C.le j)] at h
    rw [meshSlope, div_le_iff₀ hj, FlagChain.mass]
    have hr := hreal (x := C.hi j) (y := C.lo j) (m.tight _) (m.tight _) h
    linarith
  · have h : D.net t (C.lo i) ≤ D.net t (C.hi i) :=
      (D.net_le_profit t _).trans_eq ht.symm
    rw [meshSlope, le_div_iff₀ hi, FlagChain.mass]
    have hr := hreal (x := C.lo i) (y := C.hi i) (m.tight _) (m.tight _) h
    linarith

theorem antitone (hc : StrictMono C.cut) :
    Antitone (D.meshSlope C) := by
  have hp (i) : 0 < C.mass i := C.mass_pos.mpr (hc (by exact Nat.lt_succ_self _))
  intro i j h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  · exact m.antitone_pos (hp _) (hp _) h

end Mesh

end OAI.NumberTheory.Langlands.Degree
