module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Ledger
public import OAI.NumberTheory.Langlands.BlochKato.HS.Holder
public import OAI.NumberTheory.Langlands.BlochKato.HS.LayerBound.Tail
public import OAI.NumberTheory.Langlands.Concave.ConcaveSame

public import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.ScoreComplete
public import OAI.NumberTheory.Langlands.Degree.Linearity
public import OAI.NumberTheory.Langlands.Concave.MoreauSlope
import OAI.NumberTheory.Langlands.RankedMoments
/-!
# Grid load bounds and layer extension on bounded slope balls

For a ledger with fixed positive coefficients a,b the mixed potential
is that of one degree. We will use the slope calculus of that degree;
here we derive continuous extension of finite probe sums under a slope
bound.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Ledger

open _root_.Filter Topology Set
open scoped NNReal ENNReal
variable {L H : Type} [CompleteLattice L] [Ranked L] [CutOK L]

structure Load (L H : Type) [CompleteLattice L] [Ranked L] [CutOK L]
    [NormedAddCommGroup H] extends Ledger L H where
  a : ℝ≥0
  b : ℝ≥0
  apos : 0 < a
  bpos : 0 < b
  valid : toLedger.Valid

namespace Load

variable [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

omit [Degree.EnergyAPI] in
private lemma at_zero {D : Degree L} (h : D.hn.L2)
    {t : ℝ≥0} (ht : 0 < t) :
    2 * t * D.potential.M t 0 = (t • D).energy.toReal := by
  have e : (0 : Score L).degree = 0 := by
    ext x
    rw [Score.degree_apply_of_exists]
    · simp
    · exact ⟨0, by simp⟩
  simpa [e] using (D.pf h).moreau ht 0

omit [Degree.EnergyAPI] in
private lemma reserve_le_energy {D E : Degree L} (hd : D.hn.L2) (he : E.hn.L2)
    {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    {r} (hr : (D.pairWith E).HasReserve r) :
    2 * (a:ℝ) * b * r ≤
      (a • D + b • E).energy.toReal := by
  let M := a • D + b • E
  have hM : M.hn.L2 :=
    (Degree.pf _ ((D.pf hd).smul_l2 a)).add_l2 ((E.pf he).smul_l2 b)
  have h := hr (a := a) (b := b) ha hb 0
  rw [DegreePair.surplus, ((D.pf hd).pair_mix he ha hb).M] at h
  change _ ≤ M.potential.M 1 0 - a * D.potential.M a 0 - b * E.potential.M b 0 at h
  have e := at_zero hM one_pos
  rw [NNReal.coe_one, one_smul] at e
  change _ ≤ M.energy.toReal
  linarith only [h,e,at_zero hd ha,at_zero he hb,
    ENNReal.toReal_nonneg (a := (a • D).energy),
    ENNReal.toReal_nonneg (a := (b • E).energy)]

variable [NormedAddCommGroup H] (r : Load L H)

def D := r.mix r.a r.b
def F := r.pair.mix r.a r.b

omit [Degree.GridAPI] in
lemma h_l2 : r.h.hn.L2 := (r.valid.h_reg r.valid.reg_bot).hn_l2
omit [Degree.GridAPI] in
lemma v_l2 : r.v.hn.L2 := (r.valid.v_reg r.valid.reg_bot).hn_l2
omit [Degree.GridAPI] [Degree.EnergyAPI] in
lemma regular {x} : r.D.Regular x ↔ r.Regular x := r.valid.mixed r.apos r.bpos x
omit [Degree.GridAPI] in
lemma l2 : r.D.hn.L2 := (r.regular.mpr r.valid.reg_bot).hn_l2

lemma same : r.F.Same r.D.potential :=
  (r.h.pf r.h_l2).pair_mix r.v_l2 r.apos r.bpos

omit [Degree.GridAPI] [Degree.EnergyAPI] in
lemma slice {x y : L} (h : x ≤ y) (hx : r.Regular x) (hy : r.Regular y) :
    r.D.slice' h = r.a • r.h.slice' h + r.b • r.v.slice' h := by
  have j := (r.valid.h_reg hx).finite
  have k := (r.valid.h_reg hy).finite
  have l := (r.valid.v_reg hx).finite
  have m := (r.valid.v_reg hy).finite
  unfold D mix
  rw [Degree.slice'_add _ _ _ (r.h.smul_finite j _) (r.h.smul_finite k _)
    (r.v.smul_finite l _) (r.v.smul_finite m _), r.h.slice'_smul _ j k, r.v.slice'_smul _ l m]

lemma grid_budget {n} (C : FlagChain L n) {k}
    (hk : 0 ≤ k) (he : r.D.gridEnergy C ≤ ENNReal.ofReal k) :
    pathEnergy r.d C ≤ k/(r.a * r.b) - 2*r.c := by
  have hg := (r.D.ef.grid_finite C).mp (he.trans_lt ENNReal.ofReal_lt_top)
  have hc := fun i => r.regular.mp (hg i)
  obtain ⟨z,hz,hw⟩ := r.valid.grid C hc
  have e : 2 * (r.a:ℝ) * r.b * ∑ i, z i ≤ k := by
    apply le_trans _ (show (r.D.gridEnergy C).toReal ≤ k from
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hk))
    rw [Degree.gridEnergy, ENNReal.toReal_sum, Finset.mul_sum]
    · refine Finset.sum_le_sum fun i _ => ?_
      rw [r.D.sliceEnergy_eq (C.le i) (hg _).finite (hg _).finite,
        r.slice (C.le i) (hc _) (hc _)]
      exact reserve_le_energy
        ((r.valid.h_reg (hc _)).hn_slice (r.valid.h_reg (hc _)) _)
        ((r.valid.v_reg (hc _)).hn_slice (r.valid.v_reg (hc _)) _)
        r.apos r.bpos (hz i)
    · exact fun i _ => ((hg _).sliceEnergy_lt (hg _) _).ne
  have ab : 0 < (r.a:ℝ)*r.b := mul_pos r.apos r.bpos
  have := mul_le_mul_of_nonneg_left hw ab.le
  rw [le_sub_iff_add_le, le_div_iff₀ ab]
  unfold pathEnergy
  linarith only [this, e]


lemma bound (s : ℝ) (hs : 0 ≤ s) :
    ∃ K, LayerBound r.d {x | r.F.SlopeLe x s} K := by
  let B := s^2+1
  have hb : 0 < B := by unfold B; positivity
  let E := 9*B/(r.a * r.b) - 2*r.c
  refine ⟨_, layerBound_of_energy (D := r.D) ?_ r.valid.d_bot hb
    (le_max_left 0 E) ?_ ?_⟩
  · intro L _ _ _ D
    simpa [Canopy.both, Canopy.sell, Degree.loss] using D.ef.energy_eq
  · intro x hx n C hc
    exact (((r.D.sf r.l2).grid_iff x hs).mp (r.same.slopeLe hx) C hc).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  · intro n C hc
    exact (r.grid_budget C (by positivity) hc).trans (le_max_right _ E)


lemma point_regular {n} (C : FlagChain L n) (hc : ∀ k, r.Regular (C.cut k))
    {s} (hs : Antitone s) :
    r.F.Regular (C.point s) := by
  refine ⟨_, r.same.symm.slopeLe ((r.D.sf r.l2).point_le C hs
    (Real.sqrt_nonneg (r.D.gridEnergy C).toReal) ?_)⟩
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
  exact ((r.D.ef.grid_finite C).mpr (fun k => r.regular.mpr (hc k))).ne

variable [InnerProductSpace ℝ H] [CompleteSpace H]

lemma layer_tendsto {ι : Type*} {l : Filter ι} {u : ι → Score2 L} {x}
    (hu : Tendsto u l (𝓝 x)) {p : ι → ℝ} {s} (hp : Tendsto p l (𝓝 s))
    (he : ∀ᶠ i in l, r.F.SlopeLe (u i) (p i)) :
    Tendsto (fun i => layer r.d (u i)) l (𝓝 (layer r.d x)) := by
  rcases l.eq_or_neBot with rfl|hl
  · simp
  have hx := Concave.slopeLe_of_tendsto hu hp he
  obtain ⟨_,h⟩ := r.bound (s+1) (by linarith [hx.nonneg])
  apply (h.continuous x (hx.mono (by linarith))).tendsto.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨hu, ?_⟩
  filter_upwards [he, hp.eventually (ge_mem_nhds (show s < s+1 by linarith))] using
    fun _ h k => h.mono k

