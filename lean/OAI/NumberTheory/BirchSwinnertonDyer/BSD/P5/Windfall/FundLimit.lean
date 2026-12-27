module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FundLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Complete
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.EvalRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic

/-!
# Rank limits and construction of the plot

Complete in the cash case (denominator tameness). Use ordinary
completion, then the shrink rule to get the in-range estimate.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol
open _root_.CategoryTheory CategoryTheory Filter Topology Real

private theorem tail {s : ℝ} (hs : 1 ≤ s) {z : ℕ → ℝ}
    (t : Tendsto z atTop (𝓝 0)) (h : ∀ n, z n ≤ z (n+1) + exp (-s * n))
    (n : ℕ) : z (n+1) ≤ exp (-s * n) := by
  have mono : Monotone (fun i : ℕ => z (i+1) - exp (-s * i)) := by
    refine monotone_nat_of_le_succ fun i => ?_
    have k := h (i+1)
    have gap : 2 * exp (-s * ((i+1:ℕ) : ℝ)) ≤ exp (-s * i) := by
      calc
      _ ≤ exp s * _ := by
        gcongr
        linarith [add_one_le_exp s]
      _ = _ := by rw [← exp_add]; push_cast; ring_nf
    linarith
  rw [← sub_nonpos]
  refine ge_of_tendsto (t.comp (tendsto_add_atTop_nat 1)) ?_
  filter_upwards [eventually_ge_atTop n] with i hi
  exact (mono hi).trans (sub_le_self _ (exp_pos _).le)

universe u

variable {P : Probe.{u}} [P.Saturated]
variable {I : Type} {b : Budget I} {X Y : I → Lat P}
variable {G : ∀ i, ℕ → (X i ⟶ Y i)}

/-- Ordinary and subquadratic completion. Complete in the single overall budget.
Then, for the sharp estimates in range and any exponential precision, we may
approximate by a fixed term. -/
theorem Currency.limit
    (h : Currency true b.bump (fun p => G p.1 p.2))
    (low : ∀ i n, (G i (n+1) - G i n).rank ≤ exp (-scale (b.T i) * n)) :
    ∃ F, Currency true b F ∧
      ∀ i, Tendsto (fun n => (G i n - F i).rank) atTop (𝓝 0) := by
  -- Complete.
  have hG : Lat.ScaledTame (Budget.basic b.u).bump (fun p => G p.1 p.2) :=
    Lat.ScaledTame.basic_iff.mpr (h.tame.mono (Lat.bump_u_poly b))
  obtain ⟨F, hF, t, _⟩ :=
    Lat.ScaledTame.exists_limit_rank (F := G) hG (fun i n => (low i n).trans (by
      rw [Budget.basic_T, Pi.zero_apply, scale_zero]
      gcongr
      exact one_le_scale _))
  rw [Lat.ScaledTame.basic_iff] at hF
  have ho : Ordinary b.u F := ordinary_iff_weight.mpr hF.weight
  refine ⟨F, ⟨ho, ?_, fun _ => hF.denom⟩, t⟩
  -- Approximate.
  intro J r hr
  refine Affordable.rescale ?_ (b.comp r).scale_lin hr.lin
  refine Affordable.of_approx ((ho.reindex r).mild hr.lin.poly) fun L => ?_
  let n := ⌈2*L⌉₊
  have hn : Highlight b (fun i => G i (n+1)) :=
    (h.highlight.reindex (fun i => (i,n+1))).mono
      (Budget.bump_le .rfl (Poly.const _ (Nat.cast (n+1))))
  refine ⟨(fun j => G (r j) (n+1)),
    (hn r hr).rescale hr.lin (b.comp r).scale_lin,
    Eventually.of_forall fun j => ?_⟩
  let i := r j
  let E := F i - G i (n+1)
  have sh : CanShrink E E.rank :=
    Ban.canShrink (X i).finite E.arch
  refine sh.mono ?_
  have ht : Tendsto (fun m => (F i - G i m).rank) atTop (𝓝 0) := by
    simpa only [Lat.rank_sub_comm _ (F i)] using t i
  let S := scale (b.T i)
  have hS : 1 ≤ S := one_le_scale _
  refine (tail hS ht (fun m => ?_) n).trans (exp_le_exp.mpr ?_)
  · exact (Lat.rank_triangle _ (G i (m+1)) _).trans
      (add_le_add le_rfl (low i m))
  · change -S * n ≤ -L * pace S
    rw [pace, abs_of_nonneg (by linarith)]
    have : 2*L ≤ n := Nat.le_ceil _
    nlinarith

open P2

variable (R : Realization)

private theorem complete : Complete (mintPlot (R.W.act.comp (ore R)) true) (tested R) := by
  intro I b x hx low
  simp only [tested_scalar, R.rankΛ_scalar, map_sub] at low
  obtain ⟨f, hf, t⟩ := Currency.limit
    (G := fun i n => (R.W.act (ore R (x (i,n)))).coeHom) hx low
  let y i := R.W.mkΛ (f i) (hf.tame.single i)
  have lim i : Tendsto (fun n => R.rankΛ.scalar (ore R (x (i,n)) - y i)) atTop (𝓝 0) := by
    simpa [y, R.rankΛ_scalar] using t i
  have mem i : y i ∈ alloy R :=
    alloy_closed R _ (fun _ => ore_mem R _) (lim i)
  refine ⟨fun i => ⟨y i, mem i⟩, ?_, fun i => ?_⟩
  · change Currency true b (fun i => (R.W.act (y i)).coeHom)
    simpa [y] using hf
  · simp only [tested_scalar, map_sub]; exact lim i

variable (cash : Bool)

theorem trust_provision : Nonempty (Trust R cash) :=
  ⟨{
    L := mintPlot (R.W.act.comp (ore R)) cash
    tame := (terms_iff_currency ..).symm
    points := ⟨fun x => Currency.of_scaledTame (R.W.plot_tame_iff.mp
      (R.W.plot_tame_const _ (ore R x)))⟩
    complete := fun h => h ▸ complete R
    accepts := fun hx => Currency.of_scaledTame (R.W.plotA_tame_iff.mp hx)
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
