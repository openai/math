module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Ledger.Load.Cost
public import OAI.NumberTheory.Langlands.BlochKato.HS.Clock
public import OAI.NumberTheory.Langlands.Concave.MoreauLimit
public import OAI.NumberTheory.Langlands.Concave.MoreauTime

/-!
# Gap stability at regular points
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS.Ledger.Load

open _root_.Filter Topology

variable {L H : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [NormedAddCommGroup H]
    (R : Load L H)

private lemma distant (x y : Score2 L) :
    Tendsto (fun t => (R.pack x).obj.prox t y) atTop (𝓝 (R.z x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  suffices h : Tendsto (fun t => dist ((R.pack x).obj.prox t y) (R.z x) ^ 2) atTop (𝓝 0) by
    simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using h.sqrt
  apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _
    (tendsto_const_nhds.div_atTop tendsto_id
      (a := dist y (R.z x) ^ 2))
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [id_eq]
  let p := (R.pack x).obj.prox t y
  have mem : p ∈ R.F.dom := (R.pack x).obj.prox_mem ht y
  have mz : R.z x ∈ (R.pack x).obj.dom := R.F.prox_mem one_pos x
  have lo := (R.pack x).obj.le_M ht y mz
  have mid := (R.pack x).obj.M_le_val_prox ht y
  have hi := R.F.gap one_pos x mem
  rw [mul_one, ← R.obj, R.base] at hi
  rw [dist_comm]
  unfold z at *
  rw [div_mul_eq_div_div_swap] at lo
  dsimp only [p] at hi
  linarith only [lo,mid,hi]

variable [InnerProductSpace ℝ H] [CompleteSpace H]
  [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]


private lemma reach (x y : Score2 L) (hy : R.F.Regular y)
    {l z} (ht : ∀ᶠ t in l, 0 < t)
    (hu : Tendsto (fun t => (R.pack x).obj.prox t y) l (𝓝 z)) :
    Tendsto (fun t => layer R.d ((R.pack x).obj.prox t y)) l (𝓝 (layer R.d z)) := by
  have a : (R.pack x).obj.Regular y := by
    obtain ⟨_,s⟩ := hy
    exact ((s.debit zero_le_one _).debit (show 0 ≤ (R.pack x).τ from (R.pack x).tax)
      _).regular
  obtain ⟨b,hb⟩ := a
  refine R.layer_tendsto hu (((((tendsto_const_nhds (x := 0)).dist hu).const_mul
    (R.pack x).τ).const_add b).add ((tendsto_const_nhds (x := x)).dist hu)) ?_
  filter_upwards [ht] with t h
  have k := ((R.pack x).obj.slopeLe_prox h y).mono (hb.speed_le h)
  have i : 0 ≤ (R.pack x).τ := (R.pack x).tax
  unfold Pack.obj at k
  have e := (k.undebit i).undebit zero_le_one
  rw [one_mul] at e; exact e

def error (x y) := miss R.pair R.a R.b x y
def limit (x y) := 4 * R.error x y * (R.σ x + R.error x y / ((R.a:ℝ)*R.b))

private lemma gap_bounded (x y : Score2 L) (hx : x.Bounded) (hy : R.F.Regular y) :
    dist (layer R.d y) (layer R.d (R.z x)) ^ 2 ≤ R.limit x y := by
  let g := (R.pack x).obj
  have c : Clock.Bounds (2 * R.σ x) ((R.a:ℝ)*R.b)⁻¹ g.prox
      (layer R.d) y (fun t => 2 * g.M t y) := {
    ann := mul_nonneg zero_le_two (R.σ_nonneg x)
    bnn := inv_nonneg.mpr R.ab.le
    gain := fun hs ht => by linarith only [g.M_time_le (hs.trans_le ht) hs y]
    resolvent := fun hs ht => g.prox_resolvent hs ht y
    nonexp := fun ht => g.dist_prox ht
    secant := fun hs z _ h => R.secant x y z hx hs h
  }
  have mem : y ∈ g.dom := hy.choose_spec.mem
  apply le_trans (c.endpoints (e := 2 * R.error x y) ?_
      (R.reach x y hy self_mem_nhdsWithin (g.tendsto_prox_zero mem))
      (R.reach x y hy (eventually_gt_atTop _) (R.distant x y)))
  · unfold limit
    exact le_of_eq (by ring)
  · intro s t hs ht
    have hi : g.M t y ≤ R.F.M 1 x := by
      apply (g.M_le_val_prox ht y).trans
      rw [show g = (R.pack x).obj from rfl, R.obj]
      exact R.base_le x (g.prox_mem ht y)
    change _ ≤ 2 * (R.F.M 1 x - R.F y + dist x y ^ 2 / 2)
    have eq : g y = _ := R.obj x y
    linarith only [g.le_M_self hs mem,hi,eq]

lemma gap (x y) (hy : R.F.Regular y) :
    dist (layer R.d y) (layer R.d (R.z x)) ^ 2 ≤ R.limit x y := by
  have cl : Continuous (fun z => R.limit z y) := by
    have : Continuous (fun z => R.error z y) :=
      ((R.F.continuous_M one_pos).sub continuous_const).add (by fun_prop)
    exact (this.const_mul _).mul (R.continuous_σ.add (this.div_const _))
  exact (isClosed_le ((continuous_const.dist R.continuous_wz).pow 2) cl).closure_subset
    (closure_mono (fun z hz => R.gap_bounded z y (Score.FiniteStep.bounded hz) hy) (dense x))
