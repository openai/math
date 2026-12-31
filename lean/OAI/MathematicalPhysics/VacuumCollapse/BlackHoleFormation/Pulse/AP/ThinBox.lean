module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveUniform
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveReduced
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spacelike thin boxes at scri

The speed factors as the depth times a regular function. Thus
exponentially narrowing boxes work, with no smallness assumptions
on the field at scri. The choice can be made once for a compact
family; there is slack for small constant enlargements as well.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Reg
open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Regular factor in the speed. -/
def State.depthRate (s : State) (w l : ℝ) : ℝ :=
  l * ((s.Yw w l).re - w * Complex.normSq (s.Zw w))

lemma State.speed_eq (s : State) (w l : ℝ) :
    s.speed w l = w * s.depthRate w l := by
  rw [speed, Y_depth, Z_depth, depthRate, map_mul, Complex.normSq_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma State.continuousAt_depthRate {s : State} {w l : ℝ} (h : s.Good w l) :
    ContinuousAt (fun z : State × ℝ × ℝ => z.1.depthRate z.2.1 z.2.2) (s, w, l) := by
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
  unfold depthRate
  ap_reg
  · exact h
  · exact h.2.ne'

namespace ThinBox

variable {Y : Type*} [TopologicalSpace Y] {K : Set Y} {B : Box}

private lemma bound (hK : IsCompact K) (hB : B.Tidy)
    {c : Y → Pt → ℝ} (rad : ∀ᶠ y in 𝓝ˢ K, RadialSpin (c y))
    (cont : ∀ z ∈ K ×ˢ B.set, ContinuousAt (Function.uncurry c) z) :
    ∃ M > 0, ∃ r > 0, ∀ᶠ y in 𝓝ˢ K, ∀ p ∈ (B.grow r).set, -M ≤ c y p := by
  have loc : ∀ z ∈ K ×ˢ B.set, ∀ᶠ x in atTop ×ˢ 𝓝 z,
      ∀ r : ℝ, 0 < r → -x.1 ≤ c x.2.1 (x.2.2.turn r) := by
    intro z hz
    obtain ⟨b, hb⟩ := exists_lt (c z.1 z.2)
    have near := (cont z hz).eventually (lt_mem_nhds hb)
    have rr := continuousAt_fst (p := z) |>.eventually
      (mem_nhdsSet_iff_forall.mp rad z.1 hz.1)
    have nz := continuousAt_snd (p := z) |>.snd.eventually_ne hz.2.2.2
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (-b)),
      tendsto_snd.eventually ((near.and nz).and rr)] with x hb h r hr
    obtain ⟨⟨hn, nz⟩, rr⟩ := h
    rw [rr _ nz r hr]
    exact (neg_le.mp hb).trans hn.le
  obtain ⟨r, hr, h⟩ :=
    (eventually_mem_nhdsWithin.and
      (hB.uniform (P := fun M y p => -M ≤ c y p) hK loc)).exists
  obtain ⟨M, hM, h⟩ := ((eventually_gt_atTop 0).and h.curry).exists
  change 0 < r at hr
  exact ⟨M, hM, r, hr, h.mono fun _ hy p hp => hy p (B.grow_subset_fatten hr.le hp)⟩

/-- Exponentially narrow boxes for an arbitrary depth-speed
factor continuous at scri. -/
theorem feasible (hK : IsCompact K) (v : B.lo < B.hi) (b : B.bot = 0) (t : B.top = 0)
    {c : Y → Pt → ℝ} (rad : ∀ᶠ y in 𝓝ˢ K, RadialSpin (c y))
    (cont : ∀ z ∈ K ×ˢ B.set, ContinuousAt (Function.uncurry c) z)
    {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℝ → ℝ, ∃ δ ∈ Ioo 0 ε,
      let T := { B with top := f }
      T.Good ∧ (T.grow δ).Good ∧
      (∀ v ∈ Icc B.lo (B.hi + δ), f v + δ < ε) ∧
      ∀ᶠ y in 𝓝ˢ K, ∀ p ∈ (T.grow δ).set, deriv f p.v < p.w * c y p := by
  have hB : B.Tidy := by
    refine ⟨v.le, ?_, ?_⟩
    · rw [b]; exact fun _ _ => .of_forall fun _ => contDiffAt_const
    · rw [t]; exact fun _ _ => .of_forall fun _ => contDiffAt_const
  obtain ⟨M, hM, r, hr, h⟩ := bound hK hB rad cont
  let a := min ε r / 2
  have ha : 0 < a := half_pos (lt_min he hr)
  let f := fun x => a * Real.exp (-(2 * M) * (x - B.lo))
  have fp x : 0 < f x := mul_pos ha (Real.exp_pos _)
  have ant : Antitone f := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (sub_le_sub h le_rfl)
        (neg_nonpos.mpr (mul_nonneg zero_le_two hM.le)))) ha.le
  have cd : ContDiff ℝ ∞ f :=
    contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const)).exp
  let T := { B with top := f }
  have b' (x) : T.bot x = 0 := congrFun b x
  have tg : T.Good := ⟨v, fun x _ => (b' x).trans_lt (fp x), hB.cd_bot,
    fun _ _ => .of_forall fun _ => cd.contDiffAt⟩
  obtain ⟨δ, tδ, d0, d⟩ :=
    (tg.grow.and (eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (lt_min ha (fp (B.hi + r))))))).exists
  change 0 < δ at d0
  obtain ⟨da, df⟩ := lt_min_iff.mp d
  have aa : a + a = min ε r := add_halves _
  have w x (hx : B.lo ≤ x) : f x + δ < min ε r := by
    have : f x ≤ a := by simpa [f] using ant hx
    rw [← aa]
    exact add_lt_add_of_le_of_lt this da
  obtain ⟨de, dr⟩ := lt_min_iff.mp
    ((lt_add_of_pos_left δ (fp B.lo)).trans (w _ le_rfl))
  refine ⟨f, δ, ⟨d0, de⟩, tg, tδ, fun v hv => (lt_min_iff.mp (w _ hv.1)).1, ?_⟩
  filter_upwards [h] with y hy p hp
  have vx : p.v ≤ B.hi + r :=
    hp.1.2.trans (add_le_add (le_refl B.hi) dr.le)
  have pm : p ∈ (B.grow r).set := by
    have hw : p.w ≤ r := hp.2.1.2.trans (lt_min_iff.mp (w _ hp.1.1)).2.le
    refine ⟨⟨hp.1.1, vx⟩, ⟨hp.2.1.1, ?_⟩, hp.2.2⟩
    change _ ≤ B.top _ + r
    simpa [t] using hw
  have hw : p.w < 2 * f p.v := by
    rw [two_mul]
    exact hp.2.1.2.trans_lt (add_lt_add_of_le_of_lt le_rfl (df.trans_le (ant vx)))
  have pw : 0 ≤ p.w := (b' _).ge.trans hp.2.1.1
  calc
    deriv f p.v = (2 * f p.v) * -M := by
      rw [show deriv f p.v = _ from (((((hasDerivAt_id' p.v).sub_const B.lo).const_mul
        (-(2 * M))).exp.const_mul a).deriv)]
      unfold f; ring
    _ < p.w * -M := mul_lt_mul_of_neg_right hw (neg_neg_of_pos hM)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hy p pm) pw

/-- A common spacelike top near scri. In fact in the whole thin box
the inequality between the derivative of this top and the bulk
speed holds. -/
theorem exists_top (hK : IsCompact K) (v : B.lo < B.hi)
    (b : B.bot = 0) (t : B.top = 0)
    {l : Y → Pt → ℝ} {s : Y → Pt → State}
    (spin : ∀ᶠ y in 𝓝ˢ K, IsInv (l y) ∧ IsEquiv (s y))
    (cont : ∀ z ∈ K ×ˢ B.set,
      ContinuousAt (Function.uncurry l) z ∧ ContinuousAt (Function.uncurry s) z ∧
      (s z.1 z.2).Good z.2.w (l z.1 z.2))
    {ε : ℝ} (he : 0 < ε) :
    ∃ f : ℝ → ℝ, ∃ δ ∈ Ioo 0 ε,
      let T := { B with top := f }
      T.Good ∧ (T.grow δ).Good ∧
      (∀ v ∈ Icc B.lo (B.hi + δ), f v + δ < ε) ∧
      ∀ᶠ y in 𝓝ˢ K, ∀ p ∈ (T.grow δ).set,
        deriv f p.v < (s y p).speed p.w (l y p) := by
  let c y p := (s y p).depthRate p.w (l y p)
  have rad : ∀ᶠ y in 𝓝ˢ K, RadialSpin (c y) := by
    filter_upwards [spin] with y hy p hp r hr
    have rs : RadialSpin (s y) := hy.2.radialSpin
    unfold c
    rw [hy.1.radialSpin p hp r hr, rs p hp r hr]
    rfl
  have cc : ∀ z ∈ K ×ˢ B.set, ContinuousAt (Function.uncurry c) z := by
    intro z hz
    obtain ⟨cl, cs, g⟩ := cont z hz
    exact (State.continuousAt_depthRate g).comp
      (f := fun z : Y × Pt => (s z.1 z.2, z.2.w, l z.1 z.2))
      (cs.prodMk (continuousAt_snd.fst.snd.prodMk cl))
  simp_rw [State.speed_eq]
  exact feasible hK v b t rad cc he

end ThinBox

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
