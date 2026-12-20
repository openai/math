module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Ultra
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs
import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCut

/-!
# Optimizer recovery for bundle limits

Given any representatives of a regular target, we can recover
by optimizing degree minus a penalty times distance to those reps
(optimizing in the termwise bundles).
-/

namespace OAI.NumberTheory.BSD.RADCOM.Diag.BareProof
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR

variable {ι : Type*} {U : Ultrafilter ι} [FreeUl U]

private lemma slow {d : ι → ℝ} (hd : Tendsto d U (𝓝 0)) :
    ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ Tendsto t U atTop ∧
      Tendsto (fun i => t i * d i) U (𝓝 0) := by
  have h (n : ℕ) : ∀ᶠ i in U, ‖n * d i‖ ≤ 1 / (n + 1 : ℝ) := by
    have h := (hd.const_mul (n : ℝ)).norm
    rw [mul_zero, norm_zero] at h
    exact h.eventually (ge_mem_nhds (by positivity))
  obtain ⟨k, hk, he⟩ := FreeUl.diagonal h
  refine ⟨fun i => k i, fun i => Nat.cast_nonneg _,
    tendsto_natCast_atTop_atTop.comp hk, ?_⟩
  exact squeeze_zero_norm' he (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk)

private lemma compare {V : Coh} [V.Metric] {A : V.C.Ob} {u x y : V.G.Cut} {t : ℝ}
    (h : V.Reg A y) (opt : (V.D A).POpt (.single (t+t) u) t x) :
    V.deg A y - t * dist y u ≤ V.deg A x - t * dist x u := by
  have a := sub_le_sub_left (h.bundle.good.feasible.pObj_le_of_popt opt h) (t * len u)
  rw [Deg.pinCost_pObj, Deg.pinCost_pObj] at a
  simp only [D_deg] at a
  rw [Cut.dist_eq, Cut.dist_eq]
  unfold d1
  linarith

variable [Small.{1} ι] [UPTheory]
variable {W : ι → Coh} {V : Coh} [∀ i, (W i).Metric]
  {L : Ultra U W V}

/-- With suitably chosen costs `t`, any termwise optimizer recovers. -/
public theorem pin (a : L.BLink) {w} {x : V.G.Cut} (hw : a.g.Cut w x)
    (hx : V.Reg a.tgt x) :
    ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ ∀ y, (∀ᶠ i in U,
      ((W i).D (a.src i)).POpt (.single (t i + t i) (w i)) (t i) (y i)) →
        a.Recover y x := by
  -- charge little on a known recovering sequence
  obtain ⟨r, hr⟩ := a.exists_recover hx
  have near := hr.cut.dist hw
  rw [dist_self] at near
  obtain ⟨t, pos, top, cheap⟩ := slow near
  let bill i := (W i).deg (a.src i) (r i) - t i * dist (r i) (w i)
  have lim : Tendsto bill U (𝓝 (V.deg a.tgt x)) := by
    simpa using hr.lim.sub cheap
  refine ⟨t, pos, ?_⟩
  intro y opt
  have reg : ∀ᶠ i in U, (W i).Reg (a.src i) (y i) :=
    opt.mono fun _ h => h.1
  have cost : ∀ᶠ i in U, bill i ≤ (W i).deg (a.src i) (y i) - t i * dist (y i) (w i) := by
    filter_upwards [hr.ev, opt] with i ri oi
    exact compare ri oi
  -- uniform upper bound on degree implies bounded cost;
  -- hence any optimizer represents x
  obtain ⟨C, hc⟩ := a.relax.bdd
  have close : Tendsto (fun i => dist (y i) (w i)) U (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
      ((lim.const_sub C).div_atTop top)
    filter_upwards [hc, cost, reg, top.eventually (eventually_gt_atTop 0)] with i ci ki yi ti
    rw [le_div_iff₀' ti, le_sub_comm]
    exact ki.trans (sub_le_sub (ci yi) le_rfl)
  have cut : a.g.Cut y (a.g.cut y) := by
    apply a.g.cut_self
    filter_upwards [reg, a.eta_src] with i yi ei
    rw [← ei]
    exact yi.le
  have eq : a.g.cut y = x :=
    dist_eq_zero.mp (tendsto_nhds_unique (cut.dist hw) close)
  rw [eq] at cut
  refine a.recover_iff.mpr (a.relax.recover_of_ge cut reg lim ?_)
  filter_upwards [cost] with i ki
  exact ki.trans (sub_le_self _ (mul_nonneg (pos i) dist_nonneg))

end OAI.NumberTheory.BSD.RADCOM.Diag.BareProof
