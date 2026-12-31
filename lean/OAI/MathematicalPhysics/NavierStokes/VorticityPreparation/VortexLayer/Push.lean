module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Roadmap
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Envelope
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FrameAnalysis
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.BasicEstimates
import OAI.Analysis.Calculus.JetBounds.Series
import OAI.Analysis.Calculus.JetBounds.Mollify
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.Calculus.JetBounds.Taylor

/-!
# Direct planar initialization

We start with the targets of the direct preparation. They come with
separate horizontal and vertical budgets. Here we derive an auxiliary
mixed budget and so can apply `Envelope.postage`. Then we build the
Euler and viscous initial data.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-!
## Fitting the mixed-derivative budget
-/

namespace VorticityPreparation.VortexLayer
open Analysis.AsymptoticField Set
open scoped FastVector

private lemma mixed (k : ℕ) :
    ∃ C : ℝ, ∀ B r : ℝ, 0 < r → ∀ f : R3 → ℂ,
      (∀ z, JetBoundOn (k + 3) 1 r (fun x => f (put x z)) univ B) →
      (∀ x, JetBoundOn (k + 3) 1 r (fun z => f (put x z)) univ B) →
      ZPer r f →
      JetBoundOn k 1 r f univ (C * B) := by
  obtain ⟨C, h⟩ := jetOn_periodic (E := R2) k
  refine ⟨C, fun B r hr f hh hv hp => ?_⟩
  let g (y : R2 × ℝ) := f (put (r • y.1) (r * y.2))
  have j : JetBoundOn k 1 1 g univ (C * B) := by
    apply h
    · exact fun z x _ =>
        ((hh (r * z) _ trivial).precomp_smul hr.le (mul_one _).le).order (by omega)
    · exact fun x z _ =>
        ((hv (r • x) _ trivial).precomp_smul hr.le (mul_one _).le).order (by omega)
    · intro x z
      change f (put _ (r * (z + 1))) = _
      rw [mul_add, mul_one]
      exact hp.slice _ _
  let L := hor.prod (EuclideanSpace.proj 2)
  have hL : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one (fun x => by
      rw [one_mul]; exact max_le (norm_hor_le x) (PiLp.norm_apply_le x 2))
  have eq : f = fun y => g (r⁻¹ • L y) := by
    funext y
    change _ = f (put (r • r⁻¹ • hor y) (r * (r⁻¹ * y 2)))
    rw [smul_inv_smul₀ hr.ne', mul_inv_cancel_left₀ hr.ne', put_hor]
  rw [eq]
  intro x _
  exact ((j _ trivial).precomp_smul (inv_nonneg.mpr hr.le) (inv_mul_cancel₀ hr.ne').le).precomp
    L (mul_le_of_le_one_left hr.le hL)

def MixedBudget (p : Param) (h : ℕ) (σ : ℝ) : Prop :=
  ∀ {Λ : Carriers} {f : Target}, f.Good Λ p h σ →
    ∀ a ∈ Λ.base, JetBoundOn (din h) 1 1 (f a) univ p.S

private lemma mixedBudget [Scale] {p : RepresentativeSequence Param} (hp : Scales p) (h : ℕ) (σ : ℝ) :
    Ev i, MixedBudget (p i) h σ := by
  let k := din h
  have growth := SoftCost.pow hp.P k
  obtain ⟨M, _, hw⟩ := hp.wallet growth
  obtain ⟨C, hm⟩ := mixed k
  let B := ((k + 3 : ℕ) + 1 : ℝ) ^ |σ|
  filter_upwards [hw, hp.huge_G C, hp.huge_G B] with i wi hC hB Λ f hf
  let q := p i
  obtain ⟨r, hP⟩ := wi
  have hκ : 1 ≤ q.κ := by pay []
  have hb : 0 < B := by unfold B; positivity
  have hr : q.κ⁻¹ ≤ q.κ ^ (-0.98051 : ℝ) / B := by pay [hb, hB]
  intro a ha
  have j : JetBoundOn k 1 q.κ⁻¹ (f a) univ (C * Real.sqrt q.S) := by
    refine hm _ _ (by positivity) _ (fun z => ?_) (fun X => ?_) (hf.per a ha)
    · refine (((hf.horiz a ha z (k + 3)).orderChange (abs_nonneg σ)
        ((le_abs_self σ).trans (le_add_of_nonneg_left (by positivity)))).shrink hr).weaken ?_
      pay [one_le_pow₀ (n := (Λ.probe a).natAbs) q.one_A]
    · exact (hf.vertical a ha X).mono (Nat.le_succ _) le_rfl (inv_le_one_of_one_le₀ hκ)
  have g := j.scale hκ
  rw [mul_inv_cancel₀ q.κ_pos.ne'] at g
  refine g.weaken ?_
  pay [hC, hP, pow_le_pow_left₀ q.κ_pos.le q.κ_P k, pow_nonneg q.κ_pos.le k]

namespace Issue

open Envelope

def deg (h : ℕ) := h + 83

def stepZ (p : Param) := (p.S ^ 2)⁻¹

@[trop_rule] lemma stepZ_eq (p : Param) : stepZ p = (p.S ^ 2)⁻¹ := rfl

/-- Launch estimates for any of the targets. -/
def Book (p : Param) (M : ℝ) (h : ℕ) (σ : ℝ) : Prop :=
  ∀ {Λ}, CarrierOK Λ p.κ p.P p.length → ∀ {f : Target}, f.Good Λ p h σ →
    Delivery (h + 82) p.κ p.A p.cap (M ^ (0.01 : ℝ)) (stepZ p) Λ f

lemma budget [Scale] {p : RepresentativeSequence Param} (hp : Scales p) (h : ℕ) {σ : ℝ} (hσ : 2 ≤ σ) :
    ∃ M : RepresentativeSequence ℝ, M ≼ 1 ∧ Ev i, Rich (p i) (M i) ∧ Book (p i) (M i) h σ := by
  obtain ⟨C, post⟩ := postage (h + 82) hσ
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp post
  obtain ⟨M, mg, hw⟩ := hp.wallet (SoftCost.pow (SoftCost.pow hp.P 2) C)
  refine ⟨M, mg, ?_⟩
  have cp : Ev i, (p i).cap ^ C ≤ (p i).κ ^ (0.0001 : ℝ) := hp.G_pow 10 C (by norm_num)
  filter_upwards [hp.huge_G B, hw, cp, mixedBudget hp h σ] with i large wi band mix
  obtain ⟨r, power⟩ := wi
  let u := p i
  refine ⟨r, ?_⟩
  intro Λ hc f hf
  exact hB u.cap (by pay [large]) u.κ_pos u.κ_P u.one_A (by pay [u.cash])
    band (by pay [power, u.cash]) hc (Nat.ceil_pos.mpr (by positivity))
    ⟨hf.horiz, fun a ha => (mix hf a ha).order (by unfold din; omega)⟩
    (by pay []) (by pay []) (by pay [])

/-!
## Flat launch and stationary state

We use a planar impulse at each launch. At the viscous launch it is a
fine smoothing in flat coordinates. This gives smooth initial data and
does not disturb the coarse jet bounds. Both launches remain very close
in frame variables. The reference state, which corresponds to the
Euler launch, has the desired local spectral budget.
-/

open Set Filter
open Spec hiding wave
open scoped Topology ContDiff FastVector

/-- A flat launch profile; we don't yet distinguish reference vs smoothed. -/
structure Scroll (p : Param) (M : ℝ) (h : ℕ) (u : R3 → ℝ) : Prop where
  per : ZPer p.κ⁻¹ u
  support : Function.support u ⊆ p.strip 2
  jet : DJetOn (deg h) (stepZ p) u univ (M ^ (0.01 : ℝ))

/-- Graph state at launch, using basis positions of components not
seeing the zeroth-order damping. -/
def stat (u : R3 → ℝ) (x : R3) : GS :=
  embed (letter u x)

lemma stat_power (u : R3 → ℝ) (x : R3) (i : Fin 10) :
    GS.power i * stat u x i = 0 := by
  rcases weighted_slot i with h | h
  · rw [h.1, zero_mul]
  · rw [stat, h.2, mul_zero]

private lemma regularD {k : ℕ} {d A : ℝ} {u : R3 → ℝ}
    (hu : DJetOn k d u univ A) (hd : d ≠ 0) : ContDiff ℝ k u :=
  contDiff_iff_contDiffAt.mpr (fun x => (hu x trivial).smooth hd)

private lemma stat_jet {d A : ℝ} {u : R3 → ℝ}
    (hu : DJetOn 5 d u univ A) (hd : d ≠ 0) :
    DJetOn 4 d (stat u) univ (11 * A) := by
  have j {i : Fin 3} (hi : i ≠ 2) : DJetOn 4 d (partialDeriv i u) univ (5 * A) := by
    intro x _
    unfold DJetAt
    rw [← funext (Cap.pd_vert ((regularD hu hd).differentiable (by simp)) hi d x)]
    refine (JetBoundAt.dir (k := 4) (hu x trivial) zero_lt_one _).weaken ?_
    norm_num

  have nonneg := (hu 0 trivial).nonneg
  unfold stat
  rw [letter_def]
  refine (((((j (by decide)).map _).add ((j (by decide)).map _)).add
    ((hu.order (by decide)).map _)).map embed).weaken ?_
  simp only [norm_neg, ink_norm]
  exact le_trans (mul_le_of_le_one_left (by positivity) embed_le) (by apply le_of_eq; ring)

variable {p : Param} {M : ℝ} {h : ℕ} {σ : ℝ} {Λ : Carriers}

lemma stepZ_pos (p : Param) : 0 < stepZ p := by unfold stepZ; positivity

lemma Scroll.reg {u} (hu : Scroll p M h u) : ContDiff ℝ (deg h) u :=
  regularD hu.jet (stepZ_pos p).ne'

lemma Scroll.differentiable {u} (hu : Scroll p M h u) : Differentiable ℝ u :=
  hu.reg.differentiable (by simp [deg])

variable [Rich p M]

lemma Scroll.statJet {u} (hu : Scroll p M h u) :
    DJetOn 4 (p.d .euler 0) (stat u) univ (M ^ (0.02 : ℝ)) :=
  ((stat_jet (hu.jet.order (by unfold deg; omega)) (stepZ_pos p).ne').resize (by pay []))
    |>.weaken (by pay [p.cash])

private lemma stat_near {u v} (hu : Scroll p M h u) (hv : Scroll p M h v)
    (hj : DJetOn 5 (stepZ p) (fun x => v x - u x) univ (p.eps 12 ^ 2))
    (x : R3) : ‖stat v x - stat u x‖ ≤ p.eps 12 := by
  have he : stat (fun y => v y - u y) x = stat v x - stat u x := by
    have he := letter_line (-1) hv.differentiable hu.differentiable
    rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at he
    change stat (v - u) x = _
    rw [stat, he, Pi.sub_apply, map_sub]
    rfl
  rw [← he]
  exact (stat_jet hj (stepZ_pos p).ne' x trivial).norm_le.trans (by pay [])

variable {f : Target}

omit [Rich p M] in
private lemma profile_support (hf : f.Good Λ p h σ) :
    Function.support (profile Λ f) ⊆ p.strip 1 := by
  intro x hx
  by_contra h
  exact hx (profile_zero fun a ha => not_ne_iff.mp (fun hn => h (hf.support a ha hn)))

omit [Rich p M] in
lemma Book.scroll (b : Book p M h σ) (hc : CarrierOK Λ p.κ p.P p.length)
    (hf : f.Good Λ p h σ) : Scroll p M h (VortexLayer.profile Λ f) where
  per x := Finset.sum_congr rfl fun a ha => by rw [hf.per a ha x]; simp [wave]
  support := (profile_support hf).trans (p.strip_mono (by norm_num))
  jet := (b hc hf).profile

private lemma reduceProxy {w : Weight} {y u B}
    (r : Proxy w (stepZ p) (h + 82) y u B) :
    Proxy w (p.d .euler 0) (h + 2) y (fun x => embed (u x)) (‖embed‖ * B) := by
  obtain ⟨v, hv, eq, cost⟩ := r.map embed
  exact ⟨v, hv.of_le (by norm_cast; omega), eq,
    (cost.vert_le (by omega)).vert_shrink (by positivity) (by pay [p.two_S])⟩

lemma Book.stationary (b : Book p M h σ)
    (hc : CarrierOK Λ p.κ p.P p.length)
    (hf : f.Good Λ p h σ) (y : R3) (quiet : Bool)
    (hq : quiet = true → f.Silent Λ (hor y)) {w} (hw : Matches p Λ quiet w) :
    Proxy w (p.d .euler 0) (h + 2) y (stat (VortexLayer.profile Λ f)) (M ^ (0.02 : ℝ)) := by
  refine (reduceProxy ((b hc hf).proxy hw.cap.le (hw.allows.mono (by pay [])) y ?_)).weaken
    (by pay [embed_le, p.cash])
  intro a ha
  by_cases active : quiet = true → a = 0
  · left
    intro j hj
    exact (hw.carrier ha active hj).trans (mul_le_mul_of_nonneg_right (by pay [p.cash])
      (pow_nonneg p.A_pos.le _))
  · right
    obtain ⟨q, ha0⟩ := Classical.not_imp.mp active
    intro x hx
    have hxy : ‖hor x - hor y‖ < 100 := by
      rw [← map_sub]
      exact (hor_le_of_mem_box hx).trans_lt (by norm_num)
    filter_upwards [(hor.continuous.sub continuous_const).norm.continuousAt
      (ge_mem_nhds hxy)] with z hz using hq q a ha ha0 hz

/-! ## The viscous scroll

Mollify at a very fine scale after normalizing the vertical units. The
operation is linear on good targets, so may be extended to a linear rule.
-/

private lemma rescale_jet {k : ℕ} {d A : ℝ} {u : R3 → ℝ}
    (hu : DJetOn k d u univ A) : JetBoundOn k 1 1 (fun x => u (vertScale d x)) univ A := by
  intro x _
  simpa only [zero_add] using
    (DJetAt.center (x := 0) (y := x) (hu _ trivial))

private lemma unscale_jet {k : ℕ} {d A : ℝ} {v : R3 → ℝ}
    (hv : JetBoundOn k 1 1 v univ A) (hd : d ≠ 0) :
    DJetOn k d (fun x => v (vertScale d⁻¹ x)) univ A := by
  intro x _
  unfold DJetAt
  simp only [map_add, vertScale_inv_cancel hd]
  exact (hv _ trivial).shift

lemma Book.viscous (b : Book p M h σ) (hc : CarrierOK Λ p.κ p.P p.length) :
    ∃ v : Target →ₗ[ℝ] (R3 → ℝ), ∀ f : Target, f.Good Λ p h σ →
      Scroll p M h (v f) ∧ ContDiff ℝ ∞ (v f) ∧
      ∀ x, ‖stat (v f) x - stat (VortexLayer.profile Λ f) x‖ ≤ p.eps 12 := by
  let d := stepZ p
  have hd : d ≠ 0 := (stepZ_pos p).ne'
  obtain ⟨L, hL⟩ := exists_linear_mollify (E := R3) (F := ℝ) (p.eps_pos 15)
  let pre : Target →ₗ[ℝ] (R3 → ℝ) :=
    { toFun := fun f x => VortexLayer.profile Λ f (vertScale d x)
      map_add' := fun f g => by funext; rw [profile_add]; rfl
      map_smul' := fun c f => by funext; rw [profile_smul]; rfl }
  let post : (R3 → ℝ) →ₗ[ℝ] (R3 → ℝ) :=
    { toFun := fun u x => u (vertScale d⁻¹ x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨post.comp (L.comp pre), ?_⟩
  intro f hf
  let u := VortexLayer.profile Λ f
  have hu : Scroll p M h u := b.scroll hc hf
  have j : JetBoundOn (deg h) 1 1 (pre f) univ _ := rescale_jet hu.jet
  have hi := j.contDiff.continuous.locallyIntegrable
    (μ := MeasureTheory.volume)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hL _ hi]
  have he := p.eps_pos 15

  have hv : Scroll p M h (post (mollify (p.eps 15) (pre f))) := by
    refine ⟨?_, ?_, unscale_jet (j.mollify_univ he) hd⟩
    · intro x
      change mollify _ _ (vertScale d⁻¹ _) = _
      have heq : (fun y => pre f (y + vertScale d⁻¹ (p.κ⁻¹ • ez))) = pre f := by
        funext y
        change u (vertScale d _) = _
        rw [map_add, vertScale_cancel_inv hd]
        exact hu.per _
      rw [map_add, mollify_translate, heq]
      rfl
    · intro x hx
      by_contra hs
      apply hx
      refine (mollify_congr (g := fun _ => 0) he.le (fun y hy => ?_)).trans
        (by rw [mollify_const])
      by_contra hn
      have hw := profile_support hf (show vertScale d y ∈ _ from hn)
      have hdiff : x - vertScale d y ∈ p.strip 1 := by
        change ‖hor (x - vertScale d y)‖ ≤ _
        rw [← vertScale_cancel_inv hd x, ← map_sub, vertScale_apply, hor_put, one_mul]
        apply (norm_hor_le _).trans
        rw [← dist_eq_norm_sub, dist_comm]
        exact (Metric.mem_closedBall.mp hy).trans ((p.eps_lt_one _).le.trans p.one_le_sqrtκ)
      have := p.strip_add hw hdiff
      rw [add_sub_cancel, one_add_one_eq_two] at this
      exact hs this
  refine ⟨hv, (contDiff_mollify he hi).comp (vertScale d⁻¹).contDiff, stat_near hu hv ?_⟩
  have diff := unscale_jet
    ((j.order (show 5 + 1 ≤ deg h by unfold deg; omega)).mollify_error zero_lt_one he) hd
  have eq (x) : pre f (vertScale d⁻¹ x) = u x :=
    congrArg u (vertScale_cancel_inv hd x)
  simp only [Pi.sub_apply, eq] at diff
  exact diff.weaken (by norm_num; pay [p.two_V, p.cash])

end Issue
end VorticityPreparation.VortexLayer

/-!
## From flat to physical initial data

In flat coordinates take impulse `u dz`. We check pushforward through the
chart and periodic extension. We use chart axes to read the quantitative
bounds and covariance of curl for the frame values.

Finally we assemble the launch rule. The reference states at the two
values of the step parameter are obtained just by combining the states for
the requested target and its direction. This keeps the bounds on the
reference pair (including their local spectral representatives) and on
the magnified difference, as the latter is just the value on the direction.
The small discrepancy from the physical viscous launch is allowed by
`Line.Ready`.
-/

namespace VorticityPreparation.VortexLayer.Issue

open Set Filter
open scoped Topology FastVector ContDiff

abbrev init (s : Schedule) := Blueprint.init s.c s.L

variable {p : Param} {M : ℝ} {h : ℕ} {s : Schedule} {t : ℝ} {u : R3 → ℝ} {x y : R3}

private lemma Scroll.blue (hu : Scroll p M h u) (hs : s.Good p) (ht : t ∈ Icc 0 1) :
    Blueprint s.c (Icc 0 1) p.geom s.L t (p.strip 2) u :=
  ⟨hs.chart, hs.fits, ht, hs.interior (by norm_num), hu.support, by rw [hs.per]; exact hu.per⟩

private lemma reg {m : R3 → R3} {f : Fluid} (hm : GoodInit p s f h M m) :
    ContDiff ℝ 1 m :=
  hm.crude.contDiff.of_le (by exact_mod_cast show 1 ≤ h + 83 by omega)

section Budget

variable [Rich p M]

private lemma init_jet (hs : s.Good p) (ht : t ∈ Icc 0 p.ts) (hu : Scroll p M h u)
    (hd : ((deg h : ℝ) + 1) ^ 2 ≤ p.G) :
    JetBoundOn (deg h) 1 ((M ^ (0.1 : ℝ) * p.R t)⁻¹) (init s t u) univ
      (M ^ (0.1 : ℝ) / p.R t ^ 2) := by
  intro y _
  have ht' : t ∈ Icc 0 1 := ⟨ht.1, ht.2.trans p.ts_lt_one.le⟩
  have j := (hu.blue hs ht').jet (by rw [hs.depth]; pay [p.early ht])
    (hu.jet.resize (by rw [hs.depth]; pay [p.early ht])) y trivial
  rw [hs.depth] at j
  exact ((j.lower 1).shrink (by pay [hd, p.cash, p.R_pos t])).weaken (by pay [p.cash, p.R_pos t])

include M in
private lemma crude_cost (hd : ((deg h : ℝ) + 1) ^ 2 ≤ p.G) :
    p.V ^ (deg h) ≤ (p.eps 1)⁻¹ := by
  rw [Param.eps, ← Real.exp_neg, neg_neg, ← Real.log_le_iff_le_exp (by positivity),
    Real.log_pow]
  pay [hd]

lemma Scroll.good (hu : Scroll p M h u) (hs : s.Good p) (hd : ((deg h : ℝ) + 1) ^ 2 ≤ p.G)
    (f : Fluid) : GoodInit p s f h M (init s (p.start f) u) := by
  have ht := p.I_subset f (p.start_mem_I f)
  have he : p.start f ∈ Icc 0 p.ts := ⟨ht.1, by cases f; exact le_rfl; exact p.ts_pos.le⟩
  have hr := p.early he
  have hj := init_jet hs he hu hd
  refine ⟨(hu.blue hs ht).per, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun y hy => of_not_not fun hn => hy ((hu.blue hs ht).outside hn).self_of_nhds
  · exact fun y hy => of_not_not fun hn =>
      hy ((curl_op.congr ((hu.blue hs ht).outside hn)).trans (curl_op.const _ _))
  · exact fun y => (hj y trivial).norm_le.trans (by pay [hr])
  · intro y
    apply (((hj y trivial).order (show 0 + 1 ≤ deg h by unfold deg; omega)).curl
      (by pay [hr])).norm_le.trans
    norm_num [pdCost]
    pay [hr]
  · intro y hy
    refine (((hj y hy).scale (show 1 ≤ p.V by pay [])).shrink (by pay [hr])).weaken ?_
    pay [hr, crude_cost hd, pow_nonneg p.V_pos.le (deg h)]

lemma viscous_size [KernelTheory] (hC : TailBS.C ≤ p.G) (hs : s.Good p)
    {m : R3 → R3} (hm : GoodInit p s .visc h M m) :
    (∀ x, ‖m x‖ ≤ p.V ^ (-4 / 3 : ℝ)) ∧
    (∀ x, ‖biotSavart s.L (curl m) x‖ ≤ p.V ^ (-4 / 3 : ℝ)) ∧
    (∀ x, ‖curl m x‖ ≤ p.V ^ (-2 / 3 : ℝ)) := by
  have hR : p.R (p.start .visc) = p.V ^ (0.68 : ℝ) := p.R_zero
  refine ⟨fun x => (hm.small x).trans (by pay [hR]), ?_,
    fun x => (hm.curl_small x).trans (by pay [hR])⟩
  have hr : 0 < (p.R 0)⁻¹ := by positivity
  have hrL : (p.R 0)⁻¹ ≤ s.L := by
    pay [(le_div_iff₀ (show (0 : ℝ) < 10 by norm_num)).mp (hs.r_one.trans hs.room)]
  have hlo := Real.log_nonneg ((one_le_div hr).mpr hrL)
  have hhi : Real.log (s.L / (p.R 0)⁻¹) ≤ Real.log p.V :=
    Real.log_le_log (div_pos hs.L_pos hr) (by pay [hs.L_pos, hs.cost])
  intro x
  apply (norm_le_norm_sub_add _ (biotSavart (p.R 0)⁻¹ (curl m) x)).trans
  apply (add_le_add (TailBS.jetNorm hr hrL (reg hm) (fun y _ => hm.small y) 0).norm_le
    (TailBS.near_le hr (fun y _ => hm.curl_small y))).trans
  pay [hC, TailBS.one_le, hlo, hhi, hR]

end Budget

/-! ## Exact frame values -/

open Blueprint (whirl)

/-- Frame state of an initial datum, at time t. -/
def readout (p : Param) (s : Schedule) (t : ℝ) (f : Fluid) (m : R3 → R3) (x : R3) : GS :=
  (p.frame s f).state t x (m (s.c.F t x)) (curl m (s.c.F t x)) 0 0

lemma Scroll.read (hu : Scroll p M h u) (hs : s.Good p) (ht : t ∈ Icc 0 1)
    (hc : ContDiff ℝ 1 (init s t u)) (hx : x ∈ s.c.dom) (f : Fluid) :
    readout p s t f (init s t u) x = stat u x := by
  refine ((hu.blue hs ht).state (F := p.frame s f) rfl hu.differentiable hc hx).trans ?_
  simp [GS.pack, whirl, stat, embed_apply, letter]

lemma readout_pair {m n : R3 → R3} {a : ℝ} {f : Fluid}
    (hm : ContDiff ℝ 1 m) (hn : ContDiff ℝ 1 n) :
    readout p s t f (fun y => m y + a • n y) x =
      readout p s t f m x + a • readout p s t f n x := by
  have dm := hm.differentiable (by simp) (s.c.F t x)
  have dn := hn.differentiable (by simp) (s.c.F t x)
  have pack (v w) : GS.pack v w 0 0 = GS.packL (v, w, 0, 0) := rfl
  simp only [readout, Frame.state, Frame.pullM, Frame.pullW, mul_zero, map_zero, smul_zero,
    curl_op.add (g := fun y => a • n y) dm (dn.const_smul a), curl_op.const_smul,
    pack, map_smul, map_add, smul_add]
  rw [← map_smul GS.packL, ← map_add GS.packL]
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, smul_comm a]

/-! ## Choosing the rule and taking pairs -/

section

open Spec Envelope

private def both (p : Param) (v w : R3 → GS) (b : Bool) (x : R3) :=
  v x + p.step b • w x

private lemma delta (p : Param) (v w : R3 → GS) (x : R3) :
    p.factor • (both p v w true x - both p v w false x) = w x := by
  simp [both, Param.factor, Param.step, (p.eps_pos 5).ne']

private lemma step_le (p : Param) (b : Bool) : |p.step b| ≤ 1 := abs_le.mpr (p.step_mem b)

variable [Rich p M]

private lemma pair_spec {v w : R3 → GS} {W : Weight} {d : ℝ} {q : ℕ}
    (hv : Proxy W d q y v (M ^ (0.02 : ℝ))) (hw : Proxy W d q y w (M ^ (0.02 : ℝ))) :
    ∃ a : Bool → R3 → GS,
      (∀ b, Continuous (a b)) ∧
      (∀ b, EqOn (a b) (both p v w b) (box y 1 4)) ∧
      ((Vert W d q).pair p.factor).Bounds (Function.uncurry a) M := by
  obtain ⟨v', cv, ev, sv⟩ := hv
  obtain ⟨w', cw, ew, sw⟩ := hw
  refine ⟨both p v' w', fun b => cv.continuous.add (cw.continuous.const_smul (p.step b)),
    fun b x hx => by rw [both, ev hx, ew hx]; rfl,
    Gauge.pair_iff.mpr ⟨fun b => ?_, ?_⟩⟩
  · exact (sv.add (sw.csmul (p.step b))).mono (by pay [step_le p b, p.cash])
  · exact (sw.mono (by pay [p.cash])).congr (fun x => (delta p v' w' x).symm)

private lemma pair_jet {v : R3 → ℝ} (hu : Scroll p M h u) (hv : Scroll p M h v) :
    DJets 4 (p.d .euler 0) p.factor (both p (stat u) (stat v)) (p.strip 10) M := by
  refine ⟨fun b => ?_, ?_⟩
  · exact ((hu.statJet.add (hv.statJet.const_smul (p.step b))).subset
      (subset_univ _)).weaken (by pay [step_le p b, p.cash])
  · rw [show p.factor • (both _ _ _ _ - both _ _ _ _) = stat v from funext (delta _ _ _)]
    exact (hv.statJet.subset (subset_univ _)).weaken (by pay [p.cash])

include M in
private lemma pair_near {a b c d : GS} (h₁ : ‖a - b‖ ≤ p.eps 12) (h₂ : ‖c - d‖ ≤ p.eps 12)
    (e : Bool) : ‖a + p.step e • c - (b + p.step e • d)‖ ≤ p.eps 10 := by
  rw [add_sub_add_comm, ← smul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  pay [h₁, h₂, step_le p e]

end

private lemma rule [Rich p M] [KernelTheory] {σ : ℝ} {Λ : Carriers}
    (b : Book p M h σ) (hd : ((deg h : ℝ) + 1) ^ 2 ≤ p.G)
    (hC : TailBS.C ≤ p.G) (hs : s.Good p) (hc : CarrierOK Λ p.κ p.P p.length) :
    ∃ r : Rule, r.InitialBounds p s Λ h σ ∧
      ∀ q : Request, q.Good p s Λ h σ RightReg →
        (r.line p s Λ q).OK h σ M ∧ (r.line p s Λ q).Prepared h Λ (q.silent Λ) M := by
  obtain ⟨v, hv⟩ := b.viscous hc
  let r : Rule := (init s 0).comp v

  have good {a : Target} (ha : a.Good Λ p h σ) (f : Fluid) :
      GoodInit p s f h M (r.initial p s Λ a f) := by
    cases f
    · exact (b.scroll hc ha).good hs hd _
    · exact (hv _ ha).1.good hs hd _

  refine ⟨r, fun a ha => ?_, ?_⟩
  · have u := hv a ha
    have g := good ha .visc
    exact ⟨⟨(u.1.blue hs (left_mem_Icc.mpr zero_le_one)).smooth u.2.1, g.per⟩, g.support,
      viscous_size hC hs g⟩

  have near {a : Target} (ha : a.Good Λ p h σ) (f : Fluid) {x} (hx : x ∈ s.c.dom) :
      ‖readout p s (p.start f) f (r.initial p s Λ a f) x -
        stat (profile Λ a) x‖ ≤ p.eps 12 := by
    have ht := p.I_subset f (p.start_mem_I f)
    have hreg := reg (good ha f)
    cases f
    · change ‖readout _ _ _ _ (init s (p.start .euler) (profile Λ a)) _ - _‖ ≤ _
      rw [(b.scroll hc ha).read hs ht hreg hx, sub_self, norm_zero]
      positivity
    · change ‖readout _ _ _ _ (init s (p.start .visc) (v a)) _ - _‖ ≤ _
      rw [(hv a ha).1.read hs ht hreg hx]
      exact (hv a ha).2.2 x

  intro q hq
  have h₁ := hq.target
  have h₂ := hq.dir
  have hM : 1 ≤ M := by pay [p.cash]
  refine ⟨⟨hM, hs, hq.env, hq.denv, good h₁, good h₂⟩,
    both p (stat (profile Λ q.f)) (stat (profile Λ q.df)),
    hc, ?_, ?_, pair_jet (p := p) (b.scroll hc h₁) (b.scroll hc h₂), ?_⟩
  · intro e x i
    rw [both, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, stat_power,
      mul_left_comm, stat_power, mul_zero, add_zero]
  · intro f e x hx
    have hx' := hs.strip_subset_dom (by norm_num) hx
    change ‖readout p s (p.start f) f (fun y => r.initial p s Λ q.f f y +
      p.step e • r.initial p s Λ q.df f y) x - _‖ ≤ _
    rw [readout_pair (reg (good h₁ f)) (reg (good h₂ f))]
    exact pair_near (near h₁ f hx') (near h₂ f hx') e
  · intro y _ quiet hs _ hw
    exact pair_spec (p := p)
      (b.stationary hc h₁ y quiet (fun h => (hs h).1) hw)
      (b.stationary hc h₂ y quiet (fun h => (hs h).2) hw)

public theorem launchAPI [KernelTheory] : LaunchAPI where
  rule hp h _ σ hσ := by
    obtain ⟨M, hg, hb⟩ := budget hp h hσ
    refine ⟨M, hg, ?_⟩
    filter_upwards [hb, hp.huge_G (((deg h : ℝ) + 1) ^ 2), hp.huge_G TailBS.C] with i hi hd hC
    obtain ⟨r, b⟩ := hi
    exact fun _ hs _ hc => rule b hd hC hs hc

end VorticityPreparation.VortexLayer.Issue

end

end OAI.MathematicalPhysics.NavierStokes
