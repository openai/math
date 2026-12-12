module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Growth
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.ModerateGrowth
public import Mathlib.Analysis.Meromorphic.Basic
public import OAI.NumberTheory.Transcendence.Geo.SA.Arithmetic

/-!
# Moderate estimate on a turn
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open Filter _root_.Topology Coefficients PurePeriod Function.Periodic
open scoped Matrix.Norms.Operator

open Geo PeriodBounds MarkedSystems

private lemma piece {u : Ultrafilter ℂ} (hu : (u : Filter ℂ) ≤ 𝓝[≠] 0)
    {p : ℂ → Prop} (hp : ∀ᶠ w in 𝓝[≠] 0, p w) :
    ∃ s : ℂ → Prop, SA Set.univ s ∧ (∀ᶠ w in (u : Filter ℂ), s w) ∧
      ContinuousOn iq {w | s w} ∧ ∀ w, s w → p w := by
  obtain ⟨r,pos,pr⟩ := (Metric.nhds_basis_ball.inf_principal _).eventually_iff.mp hp
  let d (w : ℂ) := dist w 0 < r ∧ w ≠ 0
  have sa : SA Set.univ d :=
    (SA.self.dist SA.zero |>.lt SA.const_univ).and (SA.self.eq SA.zero).not
  have ev : ∀ᶠ w in (u : Filter ℂ), d w := hu (inter_mem
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ pos)) self_mem_nhdsWithin)
  have slit : SA Set.univ (fun w => w ∈ Complex.slitPlane) :=
    (SA.zero.lt SA.self.re).or (SA.self.im.eq SA.zero).not
  by_cases h : Complex.slitPlane ∈ u
  · exact ⟨_,sa.and slit,ev.and h, fun _ hw =>
      continuousWithinAt_const.mul (continuousWithinAt_id.clog hw.2),
      fun _ hw => pr hw.1⟩
  refine ⟨_,sa.and slit.not,ev.and (Ultrafilter.compl_mem_iff_notMem.mpr h),
    fun w hw => continuousWithinAt_const.mul ?_,fun _ hw => pr hw.1⟩
  have info {v : ℂ} (hv : d v ∧ v ∉ Complex.slitPlane) :
      v.re < 0 ∧ v.im = 0 := by
    have := hv.2
    change ¬(0 < v.re ∨ v.im ≠ 0) at this
    push Not at this
    exact ⟨this.1.lt_of_ne (fun e => hv.1.2 (Complex.ext e this.2)), this.2⟩
  exact (Complex.continuousWithinAt_log_of_re_neg_of_im_zero (info hw).1 (info hw).2).mono
    (fun _ hv => (info hv).2.ge)

lemma mer_soft {f : ℂ → ℂ} (m : MeromorphicAt f 0) :
    Soft (𝓝[≠] 0) (cost ∘ iq) f := by
  obtain ⟨n,h⟩ := m
  simp only [sub_zero,smul_eq_mul] at h
  have inv : Soft (𝓝[≠] 0) (cost ∘ iq) (fun w => w⁻¹) := by
    refine Soft.self.of_le ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [norm_inv,Function.comp_apply,cost,q_iq hw]
  refine ((inv.pow n).mul (Soft.of_tendsto (h.continuousAt.continuousWithinAt.tendsto))).congr ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n hw)]

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]

def Simple (a : ℂ → H.Mark) : Prop :=
  ∀ x : H.A, ∃ f : ℂ → ℂ, MeromorphicAt f 0 ∧ SA Set.univ f ∧
    ∀ᶠ z in high, H.eval (a z) x = f (q z)

lemma Simple.soft {a : ℂ → H.Mark} (s : Simple a)
    {P : H.Mark → GL n ℂ} (m : Moderate P)
    (c : ∀ᶠ z in high, ContinuousAt a z) :
    Soft turn cost (fun z => (P (a z)).val) ∧
      Soft turn cost (fun z => ((P (a z))⁻¹).val) := by
  obtain ⟨t,gen⟩ := Algebra.FiniteType.out (R := H.E) (A := H.A)
  let F (w) := P (a (iq w))
  let B := cost ∘ iq
  have two : ∀ᶠ w in 𝓝[≠] 0, 2 ≤ B w :=
    turn_le_high (high_cost (eventually_ge_atTop 2))
  choose f mer sa eq using s
  choose k hk using fun x => (Soft.iff two).mp (mer_soft (mer x))
  have all : ∀ᶠ w in 𝓝[≠] 0, ∀ x : t,
      H.eval (a (iq w)) x = f x w ∧ ‖f x w‖ ≤ B w ^ k x := by
    refine eventually_all.mpr (fun x => ?_)
    have e : Tendsto iq (𝓝[≠] 0) high := turn_le_high
    filter_upwards [e.eventually (eq x), hk x, self_mem_nhdsWithin] with w h b hw
    exact ⟨h.trans (congrArg _ (q_iq hw)), b⟩

  suffices ∀ (u : Ultrafilter ℂ), (u : Filter ℂ) ≤ 𝓝[≠] 0 →
      Soft u B (fun w => (F w).val) ∧ Soft u B (fun w => ((F w)⁻¹).val) from
    ⟨Soft.map_iff.mpr (Soft.ultra (fun u h => (this u h).1)),
     Soft.map_iff.mpr (Soft.ultra (fun u h => (this u h).2))⟩
  intro u hu
  have ca : ∀ᶠ w in 𝓝[≠] 0, ContinuousAt a (iq w) := turn_le_high c
  obtain ⟨r,sr,ev,cr,h⟩ := piece hu (two.and (ca.and all))
  have := SASpace.subtype sr
  let g : Growth (Subtype r) := ⟨fun w => B w, fun w => (h w w.prop).1⟩
  let p (w : Subtype r) := a (iq w)
  have hv (x : H.A) :
      SA Set.univ (fun w => H.eval (p w) x) ∧ g.Bound (fun w => H.eval (p w) x) := by
    have hx : x ∈ Algebra.adjoin H.E (t : Set H.A) := by rw [gen]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      have ex (w : Subtype r) := (h w w.prop).2.2 ⟨x,hx⟩
      refine ⟨((sa x).comp SA.self.val).congr (fun w => (ex w).1.symm), k x, fun w => ?_⟩
      exact (congrArg norm (ex w).1).le.trans (ex w).2
    | algebraMap x =>
      have ex (w : Subtype r) : H.eval (p w) (algebraMap H.E H.A x) =
          algebraMap H.E ℂ x := Sol.commutes _ _
      simp_rw [ex]
      exact ⟨SA.const_univ,Growth.const _⟩
    | add _ _ _ _ a b => simp_rw [map_add]; exact ⟨a.1.add b.1,a.2.add b.2⟩
    | mul _ _ _ _ a b => simp_rw [map_mul]; exact ⟨a.1.mul b.1,a.2.mul b.2⟩
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun w =>
    (h w w.prop).2.1.comp (f := fun w : Subtype r => iq w) cr.domRestrict.continuousAt
  obtain ⟨pos,neg⟩ := m p cp (fun x => (hv x).1) g (fun x => (hv x).2)
  obtain ⟨k,b⟩ := Growth.mat_iff_bound.mp pos
  obtain ⟨l,d⟩ := Growth.mat_iff_bound.mp neg
  simp only [Soft.iff (two.filter_mono hu)]
  exact ⟨⟨k,ev.mono (fun w hw => b ⟨w,hw⟩)⟩, ⟨l,ev.mono (fun w hw => d ⟨w,hw⟩)⟩⟩
