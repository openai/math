module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Transport.Replace
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stove
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Transport.Feedback
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TilePassenger
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.ClimateBasic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Passive.Statement
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Shield.Kernel
import OAI.Analysis.Calculus.JetBounds.Integral
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Real

/-! # Funding the estimates

Proxy (far part of Biot–Savart) and local compensation;
bounds in environment units. The constants/assumptions paid
once and for all at Caps scales are collected in `Wallet`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

open Set Filter
open scoped FastVector Analysis.NormEstimates.FastNormed FastVorticity

namespace VorticityPreparation.LocalizedVorticity.Shield

open Analysis.AsymptoticField Transport
open scoped Finance

open scoped ContDiff

/-! ## Proxy adequacy -/

section
open _root_.MeasureTheory Metric

section Weak

variable {L r C w ρ A : ℝ} {f : VF}

private theorem weak_bound (hw : WeakSize L f w) (hρ : 0 < ρ) (hle : ρ ≤ 1)
    {g : R3 → C3 →L[ℝ] C3} (hp : IsPer L g) (hj : JetBoundOn 1 2 ρ g univ A) (x : R3) :
    ‖∫ y in perBox L, g (x - y) (f y)‖ ≤ A / ρ * w := by
  have hj' : JetBoundOn 1 2 ρ (fun y => g (x - y)) univ A := by
    intro y _
    simp only [sub_eq_add_neg]
    exact ((hj.shift x) _ trivial).precomp (-ContinuousLinearMap.id ℝ R3) (by simp)
  refine hw (g := fun y => g (x - y)) ?_ (by simpa using hj'.contDiff) ?_ ?_
  · intro i y
    simp only [← sub_sub, hp.sub_period]
  · intro y
    pay [(hj' y trivial).norm_le, hρ, hle]
  · exact fun y => (hj' y trivial).fderiv_le hρ le_rfl

private theorem nonneg (hw : WeakSize L f w) : 0 ≤ w := by
  have hj : JetBoundOn 1 2 1 (fun _ : R3 => (0 : C3 →L[ℝ] C3)) univ 1 :=
    fun _ _ => JetBoundAt.zero.weaken zero_le_one
  have h := weak_bound hw zero_lt_one le_rfl (fun _ _ => rfl) hj 0
  simpa using (norm_nonneg _).trans h

open ContinuousMultilinearMap

private theorem direction {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hρ : 0 < ρ) {g : R3 → X} {n : ℕ} (hj : JetBoundOn (1 + n) 2 (4 * ρ) g univ A)
    (m : Fin n → R3) :
    JetBoundOn 1 2 ρ (fun y => iteratedFDeriv ℝ n g y m) univ
      ((∏ i, ‖m i‖) * (A / jetWeight 2 ρ n)) := by
  intro y _
  have ht := (hj y trivial).iter_shrink (by positivity) (t := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) ^ max (1 : ℝ) 2 * (4 * ρ) = ρ by norm_num; ring] at ht
  let F := apply ℝ _ X m
  refine (ht.map F).weaken (mul_le_mul_of_nonneg_right ?_ ht.nonneg)
  exact F.opNorm_le_bound (by positivity) fun p => (p.le_opNorm m).trans_eq (mul_comm ..)

private theorem iter_tail_bound {g : R3 → C3 →L[ℝ] C3}
    (hw : WeakSize L f w) (hρ : 0 < ρ) (hle : ρ ≤ 1)
    (hp : IsPer L g) (n : ℕ) (hj : JetBoundOn (1 + n) 2 (4 * ρ) g univ A) (x : R3)
    (hi : IntegrableOn (fun y => iteratedFDeriv ℝ n (fun z => g (z - y) (f y)) x) (perBox L)) :
    ‖∫ y in perBox L, iteratedFDeriv ℝ n (fun z => g (z - y) (f y)) x‖ ≤
      A / ρ * w * (1 / ρ) ^ n * (n.factorial : ℝ) ^ (2 : ℝ) := by
  have hw₀ := nonneg hw
  have hA := (hj 0 trivial).nonneg
  refine opNorm_le_bound (by positivity) fun m => ?_
  rw [integral_apply hi]
  have he y : iteratedFDeriv ℝ n (fun z => g (z - y) (f y)) x m =
      iteratedFDeriv ℝ n g (x - y) m (f y) := by
    simp only [sub_eq_add_neg]
    rw [iteratedFDeriv_comp_add_right (f := fun z => g z (f y)),
      iteratedFDeriv_clm_apply_const_apply hj.contDiff (by norm_cast; omega)]
  simp_rw [he]
  refine (weak_bound hw hρ hle ?_ (direction hρ hj m) x).trans ?_
  · exact (hp.iteratedFDeriv n).comp (· m)
  · simp only [jetWeight, max_eq_right hρ.le,
      max_eq_right (by norm_num : (1 : ℝ) ≤ 2), div_pow, div_div_eq_mul_div]
    exact le_of_eq (by ring)

/-- Weak-to-jet estimate. After differentiation, apply weak size
directly to the directional derivative of the (smooth) kernel. -/
theorem Kernel.weak {g : R3 → C3 →L[ℝ] C3} (h : Kernel ℂ C L r g)
    (hc : 1 ≤ C) (hr : 0 < r) (hr' : r ≤ 1)
    (hf : SpatiallyPeriodic 0 L f) (hw : WeakSize L f w) (k : ℕ) :
    JetBoundOn k 2 (r / (8 * C)) (biotSavart L f - biotSavart r f) univ
      (2 * (((C / r) ^ 2 / ((r / C) / 4)) * w)) := by
  have hx := hf.1.continuous
  have hi : SpatialContDiffOn k (fun y x => g (x - y) (f y)) (closure (perBox L) ×ˢ univ) :=
    ((cxOn_id.sub (cxOn_param continuousOn_fst)).postcomp g (h.jets k).contDiff).clm_apply
      (cxOn_param (hx.comp continuous_fst).continuousOn)
  rw [show biotSavart L f - biotSavart r f = _ from funext (h.integral hx hf.2)]
  intro x _
  have hij := SpatialContDiffOn.integralJetAt (hf := hi)
    (volume.restrict (perBox L)) (isCompact_closure_perBox L)
    (x := x) univ_mem
  rw [Measure.restrict_restrict isClosed_closure.measurableSet,
    inter_eq_self_of_subset_right subset_closure] at hij
  refine jetAt_of_growth hij.smooth (B := 1 / ((r / C) / 4)) (by norm_num)
    (by pay [hr, hc]) (by pay [hr, hc]) (by pay [hr, hc]) fun n hn => ?_
  rw [hij.eq n hn]
  refine iter_tail_bound hw (by pay [hr, hc]) (by pay [hr, hc, hr']) h.periodic n ?_ x
    (hij.int n hn)
  rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  exact h.jets _

end Weak

open scoped Finance

open SDK

variable [KernelTheory]

theorem test_bs {r L M : ℝ} (hr : 0 < r) (hL : 0 < L) {m} {f : ℂ → VF}
    (hf : ∀ z ∈ disk, SpatiallyPeriodic 0 L (f z)) (hb : ∀ z ∈ disk, SupLe (f z) M)
    (ht : TestVF m f) :
    TestVF m (fun z => biotSavart r (f z)) := by
  cases m with
  | real => exact TestVF.real_iff.mpr fun z hz => (TestVF.real_iff.mp ht z hz).bs _
  | hol => exact TestVF.hol_iff.mpr (Flux.hol_bs hr hL isOpen_ball hf ⟨M, hb⟩
      (TestVF.hol_iff.mp ht))

private theorem law {c : Caps} [c.Funds] {C} (h : KernelLaw C)
    (hC : 1 ≤ C) (hb : C ≤ c.M ^ (1 / 2 : ℝ)) : ProxyLaw c := by
  obtain ⟨g, hg⟩ := h ℂ (by pay [] : 0 < c.proxyRad) (L := c.L) (by pay [])
  have jet {f w} (hf : SpatiallyPeriodic 0 c.L f) (hw : WeakSize c.L f w) (k : ℕ) :
      JetBoundOn k 2 (c.proxyRad / c.M) (c.project f) univ (c.E0 ^ (1e-20 : ℝ) * w) :=
    ((hg.weak hC (by pay []) (by pay []) hf hw k).shrink (by pay [hC, hb])).weaken
      (by pay [hC, hb, nonneg hw])
  have hL : 0 < c.L := by pay []
  have hr : 0 < c.proxyRad := by pay []
  have main {I J w} (hf : CxRPer ∞ c.L J I) (hw : ∀ t ∈ I, WeakSize c.L (J t) w) :
      c.IsProxy I (c.proxyOf J) (c.E0 ^ (1e-10 : ℝ) * w) := by
    have ha := hf.biotSavart hL
    have hb := hf.lin0 hL (BUCLin.biotSavart hr)
    refine ⟨ha.sub hb hL, fun t ht => ?_, fun t ht x _ => ?_⟩
    · have hc : ContDiff ℝ 1 (J t) := (hf.slice t ht).1.of_le (by decide)
      exact ((well_bs (hf.slice t ht) hL).toSol.sub
        ⟨(hb.slice t ht).smooth, coordDivergence_biotSavart hc (.inl hr)⟩).div
    · have hx := jet ((hf.slice t ht).of_le (by decide)) (hw t ht) 1 x trivial
      refine ⟨hx.smooth, ?_⟩
      rw [jetNorm_one]
      pay [hx.norm_le, hx.fderiv_le (by pay []) le_rfl, nonneg (hw t ht)]

  exact
    { jet := jet
      weak := main
      sub := fun hf hg => by
        unfold Caps.project
        rw [biotSavart_sub hf.1.continuous hg.1.continuous (.inl hL),
          biotSavart_sub hf.1.continuous hg.1.continuous (.inl hr), sub_sub_sub_comm]
      test := fun hf hb ht => (test_bs hL hL hf hb ht).sub (test_bs hr hL hf hb ht) }

theorem proxy_law : ForCaps ProxyLaw := by
  intro _ c hc
  obtain ⟨C, hC, h⟩ := kernel_exists
  filter_upwards [hc.funds, hc.huge_M C (by norm_num : (0 : ℝ) < 1 / 2)] with i _ hb
  exact law h hC hb

end

/-! ## Accounts -/

@[expose] public noncomputable section

abbrev rate (c : Caps) := c.E0 ^ (-0.000001 : ℝ)

class Wallet (c : Caps) : Prop extends c.Funds where
  projection : ProxyLaw c
  scissors : c.Scissors
  replace : Replace.Large c.V
  flux : Flux.HolderLaw (c.V ^ 2)
  fare : Fares.Fare c
  law : Passive.Law (rate c) c.V
  direction : 0 < directionC ∧ directionC ≤ c.M
  impulse : 0 < impulseC ∧ impulseC ≤ c.M

theorem wallet [ImpulseTheory] [Chamber.ExistCore] [Chamber.TameTheory]
    [Passive.Theory] [Passive.DepartureTheory] :
    ForCaps Wallet := by
  intro _ c h
  have ht := h.grows_V.tendsto
  have h2 : Tendsto (fun i => (c i).V ^ 2) ultra atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht
  have hp : Ev i, Passive.Law (rate (c i)) (c i).V :=
    Passive.Theory.eventual _ _ (h.funds.mono fun _ _ => by pay [])
      (h.grows_E0.shrinks (by norm_num)) h.poly
  have cash (d : ℝ) := h.grows_M.tendsto.eventually (eventually_ge_atTop d)
  filter_upwards [h.funds, proxy_law h, forCaps_scissors h,
    ht.eventually Replace.eventually_large, h2.eventually Flux.eventually_holder,
    hp, Fares.fares h, cash directionC, cash impulseC]
    with i hf hj hs hr hfl hp hd hv hi
  exact ⟨hj, hs, hr, hfl, hd, hp, ⟨directionC_pos, hv⟩, ⟨impulseC_pos, hi⟩⟩

/-! ## Charges for auxiliary rides -/

/-- Auxiliary replacement ride along the tame frame G. The velocity is
the guide plus the environment plus q (either self-field or supplied proxy).
We charge the total perturbation of the guide. -/
structure Tame (c : Caps) (S : MotionSchedule) (G : Motion)
    (e : Env) (q : ℝ → VF) (g : ℝ) : Prop where
  rail : Rail c S G
  lo : c.V ^ (-0.3 : ℝ) ≤ g
  budget : g ≤ c.E0 ^ (-0.00001 : ℝ)
  charge : (e.blow q).Charged c.toRoom univ (c.E0 ^ (-0.0001 : ℝ))
    (rate c ^ 80 / c.V) (2 * g) S.I

variable {c : Caps} [hW : Wallet c] {S : MotionSchedule} {A : Set R3} {e : Env} {f : VF}
  {G : Motion} {g : ℝ}

omit hW in
theorem Stage.le (hs : Stage c S A) : S.a ≤ S.b :=
  hs.performs.1

private theorem tame {q} (hG : Rail c S G) (he : Breeze c S.I e)
    (lo : c.V ^ (-0.3 : ℝ) ≤ g) (budget : g ≤ c.E0 ^ (-0.00001 : ℝ))
    (reg : CxRPer ∞ c.L q S.I) (hd : ∀ t ∈ S.I, coordDivergence (q t) = 0)
    (cost : Gentle univ (c.E0 ^ (-0.0001 : ℝ) / c.V) g S.I q) :
    Tame c S G e q g :=
  ⟨hG, lo, budget, (he.bias (he.bias_blow reg hd (by pay []) cost)).weaken
    le_rfl (by pay []) (by simpa [two_mul] using add_le_add_left lo g)⟩

theorem Wide.tame {q} (hq : Wide c S.I q) (hG : Rail c S G) (he : Breeze c S.I e) :
    Tame c S G e q (c.V ^ (-0.3 : ℝ)) :=
  Shield.tame hG he le_rfl (by pay []) hq.reg hq.div
    ((Gentle.of_bc (by pay []) (fun t ht => (hq.reg.slice t ht).of_le (by decide))
      (fun t ht => (hq.bc t ht).sup_le univ_nonempty)).weaken (by pay []) (by pay []))

abbrev self (c : Caps) (S : MotionSchedule) (e : Env) (f : VF) (t : ℝ) :=
  biotSavart c.L (run c.toRoom S e f t)

namespace Solo

variable (h : Solo c S e f) (hs : Stage c S A)
include h hs

theorem speed : Replace.Speed c.V (wind c.toRoom S e f) S.a S.b := by
  intro t ht x
  change ‖S.drift e t x + biotSavart c.L (run _ _ _ _ t) x‖ ≤ _
  pay [hs.performs.regular.drift_speed h.breeze.shine t ht x, (h.through t ht).speed x]

theorem «prefix» : RunPrefix c.toRoom S e f S.b :=
  ⟨h.plays, by pay [], right_mem_Icc.mpr hs.le,
    hs.performs.regular.reg, hs.performs.regular.div, h.breeze.toRegular, h.breeze.shine.near.visc⟩

variable [KernelTheory]

/-- Local gradient bound from passenger sup. Split the singular integral
at an extremely short length and pay the Hölder cost there. The margin
between global and local sup here avoids needing a second cutoff. -/
theorem grad {s t R m} {x : R3} {u w}
    (hw : Ride c.L e.ν (wind c.toRoom S e f) S.a S.b u w)
    (h0 : s ∈ S.I) (ht : t ∈ S.I) (hst : s < t)
    (hr : 0 < R) (hrL : R ≤ c.L)
    (small : ∀ y ∈ Metric.closedBall x R, ‖w t y‖ ≤ m)
    (global' : ∀ r ∈ S.I, SupLe (w r) (c.V ^ 20 * m)) :
    ‖fderiv ℝ (biotSavart R (w t)) x‖ ≤ c.M ^ 10 * m * linger (t - s) := by
  have sub : Icc s t ⊆ S.I := Icc_subset_Icc h0.1 ht.2
  have sol := hw.mono h0.1 hst.le ht.2
  have d := sub_pos.mpr hst
  have d1 := (sub_le_sub ht.2 h0.1).trans hs.duration
  have hh := (hW.flux (V := c.V) sol.course.pos (by pay []) (by pay [])
    h.breeze.ν h.breeze.shine.viscosity
    hst.le sol.course.reg (fun _ ht => h.speed hs _ (sub ht))
    sol.toAdvects (fun _ ht => global' _ (sub ht))).late d
  let l := linger (t - s)
  have hl : 1 ≤ l := linger_one_le d
  have hm := (norm_nonneg _).trans (small x (Metric.mem_closedBall_self hr.le))
  refine (gradient_discount (K := c.V * l) (by pay []) hW.direction.2 (by pay [hl]) hr
    (by pay [hrL, hl]) small (hh.weaken ?_)).trans ?_
  · unfold l linger; pay [d, d1, hm]
  · rw [Real.log_mul (by pay []) (by pay [hl])]
    pay [hl, hm, Real.log_nonneg hl, Real.log_le_self (by pay [hl] : 0 ≤ l)]

theorem global_grad {u w m g}
    (hw : Ride c.L e.ν (wind c.toRoom S e f) S.a S.b u w)
    (hb : ∀ t ∈ S.I, SupLe (w t) m)
    (le : c.M ^ 10 * m ≤ g)
    {s t} (h0 : s ∈ S.I) (ht : t ∈ S.I) (hst : s < t) (x) :
    ‖fderiv ℝ (biotSavart c.L (w t)) x‖ ≤ g * linger (t - s) :=
  (h.grad hs hw h0 ht hst hw.course.pos le_rfl (fun _ _ => hb t ht _)
    (fun r hr => (hb r hr).mono (by pay [(hb t ht).nonneg]))).trans
      (mul_le_mul_of_nonneg_right le (linger_nonneg (sub_pos.mpr hst)))

theorem tame (hG : Rail c S G) : Tame c S G e (self c S e f) (c.E0 ^ (-0.00001 : ℝ)) := by
  have r := (h.prefix hs).ride
  have hL := r.course.pos
  exact Shield.tame hG h.breeze (by pay []) le_rfl
    ((r.reg.biotSavart hL).cxRPer hL isCompact_Icc)
    (fun t ht => (well_bs (r.reg.slice t ht) hL).div)
    ⟨fun t ht => (h.through t ht).speed,
      h.global_grad hs r (fun _ ht => (h.through _ ht).size) (by pay []),
      fun _ _ _ _ hn => (hn trivial).elim⟩

end Solo

end

end VorticityPreparation.LocalizedVorticity.Shield

end OAI.MathematicalPhysics.NavierStokes
