module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyDistance
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Masks for the sector estimate

Construction of exterior patch cutoffs and further localization
in sectors inside that patch: either outside both stripes,
or inside one of them. In the latter case we allow decoration
by a patch-scale coefficient. The main point is that despite
the thinness of the stripes, the localization preserves angular
regularity.

We also prove the alignment estimate for ray labels.
No lower bound on incidence is needed;
we construct a potential of size equal to the stripe thickness.

Navigation:

* Calculus for the patch-scale class `Ink`.
* Periodic patch cutoff and the nested cutoffs we use (`floorCut`, `door`,
  `awning`). `Space.room`.
* Two-scale estimates. `twirl` is the turn on a slice. We can insert
  fast factors of comparable regularity on the thinner stripe scale,
  provided they are turn-invariant (`Quick`); we can decorate with
  a patch-scale coefficient `Slow`.
* Stripe cutoffs are quick. We obtain the mask estimates, `Space.cover`,
  `Compass.decorate` for inside a stripe, and `Space.off` for outside both.
* Thin stripes along rays. `spike` and `spike_vine` are the basic mechanism
  with a potential. Applied on the stripe, this shows the angle between
  stripe and ray direction has L² budget at most square root of the thickness:
  `Compass.vine`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped FilterAll Ultra.Grow

section

open Filter Topology Ultra Gauge Years RM Leak Leak.Rays
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {b : Budget} {R S a : Hy ℝ} {n : ℕ∞ω} {x : Hy ESU} {f : Hy (ESU → E)}
namespace Ink

lemma prodMk (h : Ink b R n a f x) {g : Hy (ESU → F)} (k : Ink b R n a g x) :
    Ink b R n a (fun y => (f y, g y)) x :=
  ((h.clm (.inl ..)).add (k.clm (.inr ..))).congr (.of_forall (by simp))

lemma smul {d : Hy ℝ} {g : Hy (ESU → ℝ)} (h : Ink b R n d g x) (k : Ink b R n a f x) :
    Ink b R n (d * a) (fun y => g y • f y) x :=
  h.bilin k (ContinuousLinearMap.lsmul ℝ ℝ)

lemma scale (h : Ink b R n a f x) (p : Ev (0 < S)) (w : S ≲[b] R) :
    Ink b S n a f x where
  cm := h.cm
  cost l k := (h.cost l k).trans (by ugrow [p.mono (fun p => pow_pos p l.length), w.pow l.length])

lemma by_deriv (hc : Ev (CmAt ESU n f x)) (v : ‖f x‖ ≲[b] a)
    (h : ∀ i (m : ℕ), (m : ℕ∞ω) + 1 ≤ n → Ink b R m (a/R) (Ederiv i f) x) :
    Ink b R n a f x where
  cm := hc
  cost l k := by
    induction l using List.reverseRecOn with
    | nil => simpa
    | append_singleton l i =>
      simp only [List.length_append, List.length_singleton, pow_succ', ← div_div,
        Ederivs, frDs_snoc]
      exact (h i l.length (by simpa using k)).cost l le_rfl

end Ink

omit [NormedSpace ℝ E] in
lemma near_price {y : Hy E} {z : E} (h : Ultra.Near (𝓝 z) y) : ‖y‖ ≲[b] 1 :=
  let ⟨_,_,k⟩ := h.bounded
  b.of_bound (.of_at _ (k.mono fun h => by simpa using le_of_lt h))

lemma Ink.post {m : ℕ} (h : Ink b R m 1 f x) {z : E} (w : Ultra.Near (𝓝 z) (f x))
    {g : E → F} (k : ContDiffAt ℝ m g z) : Ink b R m 1 (fun y => g (f y)) x := by
  induction m using Nat.strong_induction_on generalizing F with
  | h m ih =>
    have kx : Ev (ContDiffAt ℝ m g (f x)) := w.mem (k.eventually (by simp))
    refine Ink.by_deriv (filter_all _ => (¡h.cm).postcomp ¡kx)
      (near_price (w.map_nhds k.continuousAt)) ?_
    intro i n hn
    have nm : n < m := by exact_mod_cast hn
    have lo : 1 ≤ (m : ℕ∞ω) := by exact_mod_cast show 1 ≤ m by omega
    have kg := ih n nm (h.lesser (Nat.cast_le.mpr nm.le)) (k.fderiv_right hn)
    have d := kg.bilin (h.deriv i hn) (ContinuousLinearMap.id ..)
    simp only [one_mul] at d
    refine d.congr ?_
    filter_upwards [h.cm,kx] with _ hf hg
    filter_upwards [hf.eventually ESU.reg (by simp),
      hf.continuousAt.eventually (hg.eventually (by simp))] with y u v
    exact frD_postcomp _ (u.of_le lo) ((v.of_le lo).differentiableAt one_ne_zero) _

lemma Ink.post_two (h : Ink b R 2 1 f x) {z : E} (w : Ultra.Near (𝓝 z) (f x))
    {g : E → F} (k : ContDiffAt ℝ 2 g z) : Ink b R 2 1 (fun y => g (f y)) x :=
  h.post (m := 2) w k

lemma Ink.post_smooth (h : Ink b R ∞ 1 f x) {z : E} (w : Ultra.Near (𝓝 z) (f x))
    {g : E → F} (k : ContDiff ℝ ∞ g) : Ink b R ∞ 1 (fun y => g (f y)) x where
  cm := h.cm.mono (·.postcomp k.contDiffAt)
  cost l r := ((h.lesser r).post w (k.contDiffAt.of_le r)).cost l le_rfl

lemma ink_lip (h : ∀ y, Ink b R 1 a f y) (y z : Hy ESU) :
    ‖f y - f z‖ ≲[b] a * dist y z / R := by
  obtain ⟨K,hK,_,hx⟩ := b.uniform (fun _ => True)
    (fun u => ∑ i, ‖Ederiv i f u‖) (fun _ => a / R)
    (fun u _ => softer fun i => ((h u).deriv i (m := 0) (by simp)).val)
  have hc : Ev (Cm ESU 1 f) := ev_forall.mpr fun u => (h u).cm
  apply Budget.Bound.norm_of_le (x := 9 * (K * |a/R|) * dist y z) _ (by ugrow [b.bound_one.mpr hK])
  filter_upwards [hx,hc] with _ h₁ h₂
  rw [← dist_eq_norm]
  refine ESU.dist_le_of_Ederiv h₂ (fun i u => le_trans ?_ ((le_abs_self _).trans (h₁ u trivial))) _ _
  exact Finset.single_le_sum (f := fun i => ‖Ederiv i f u‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma film [Request] [Design] [Scene] (p : Ev (Per f)) (h : ∀ y, Ink faint R 1 a f y) :
    Film R a f where
  per := p
  cont := (show Ev (Cm ESU 1 f) from ev_forall.mpr fun y => (h y).cm).mono Cm.continuous
  price y := (h y).val
  lip := ink_lip h

lemma Ink.shift (s : Hy ℝ) (h : Ink b R n a f (ESU.shift s x)) :
    Ink b R n a (fun y => f (ESU.shift s y)) x where
  cm := h.cm.mono (·.comp x (ESU.cd_shift s).cdAt)
  cost l k := by simpa only [Ederivs_shift] using h.cost l k

lemma ink_smooth {z : ESU} (p : Ultra.Near (𝓝 z) x)
    {g : ESU → E} (h : Cm ESU ∞ g) : Ink b 1 ∞ 1 g x where
  cm := .of_forall h.cmAt
  cost l _ := by simpa using (near_price (b := b) (p.map_nhds (h.Ederivs l).continuous.continuousAt))

lemma ink_spatial {g : S3 → E} (h : Cm S3 ∞ g) (x : Hy ESU) :
    Ink b 1 ∞ 1 (fun z => g z.2) x := by
  obtain ⟨q,k⟩ := exists_near_of_compactSpace x.2
  have t : Ultra.Near (𝓝 ((0:ℝ),q)) (ESU.shift (-x.1) x) :=
    ((Ultra.Near.const _).prodMk k).congr (.of_forall (by simp [ESU.shift]))
  exact (ink_smooth t (h.comp (cd_snd S3.reg))).shift _

lemma Ink.smaller (h : Ink b R n a f x) (p : Ev (0 < S)) (w : S ≲[b] R)
    (d : Hy ℝ) (dd : a/R ≲[b] d/S) (v : ‖f x‖ ≲[b] d) :
    Ink b S n d f x :=
  by_deriv h.cm v fun i _ k => ((h.deriv i k).scale p w).trans dd

lemma Ink.divide (h : Ink b R n a f x) :
    Ink b R n 1 (fun y => a⁻¹ • f y) x :=
  ((Ink.const (z := a⁻¹) (a := a⁻¹) (by ugrow [])).smul h).trans (by ugrow [])

end

section

open Filter Topology Ultra Gauge Years RM Leak Leak.Rays
open scoped ContDiff

/-! ## Patch cutoff -/

abbrev Target := ℝ × V 4

def aim [Period] (c z : ESU) : Target :=
  (fold (z.1 - c.1), z.2.1 - c.2.1)

lemma norm_aim [Period] (c z : ESU) : ‖aim c z‖ = cdist z c := by
  simp [aim,Prod.norm_def,cdist,arc,Subtype.dist_eq,dist_eq_norm]

lemma aim_per [Period] (c : ESU) : Per (aim c) := by
  intro z; dsimp [aim,ESU.shift]
  rw [add_sub_right_comm,fold_periodic]

lemma aim_eq [Period] (c z : ESU) (h : cdist z c ≤ 1) :
    aim c =ᶠ[𝓝 z] (fun y => ESU.incl (ESU.shift (-z.1) y) +
      (- ESU.incl (ESU.shift (-z.1) z) + aim c z)) := by
  filter_upwards [continuous_fst.continuousAt (Metric.ball_mem_nhds z.1 zero_lt_one)] with y d
  ext
  · dsimp [aim,ESU.incl,ESU.shift]
    rw [show y.1 - c.1 = (y.1-z.1) + (z.1-c.1) by ring, ← fold_add_fold,fold_self]
    · ring
    · have k : |fold (z.1 - c.1)| ≤ 1 := (le_max_left ..).trans h
      rw [Set.mem_preimage,Metric.mem_ball,Real.dist_eq] at d
      linarith [four_le_len, abs_add_le (y.1-z.1) (fold (z.1 - c.1))]
  · dsimp [aim,ESU.incl,ESU.shift]
    abel

lemma cdist_cts [Period] (c : ESU) : Continuous (fun z => cdist z c) :=
  have k : LipschitzWith 1 (fun t => arc t c.1) := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq] using (arc_sub_arc_le x y c.1).trans (arc_le ..)
  Continuous.max (k.continuous.comp continuous_fst) (continuous_snd.dist continuous_const)

structure Ring extends ContDiffBump (0 : Target) where
  inner : 0.0002 ≤ rIn
  outer : rOut ≤ 0.001

namespace Ring

section
variable [Period] (a : Ring) {c z : ESU} {R : ℝ}

def wash (c : ESU) (R : ℝ) (z : ESU) : ℝ :=
  a.toContDiffBump (R⁻¹ • aim c z)

def cut (c : ESU) (R : ℝ) (z : ESU) : ℂ :=
  a.wash c R z

lemma nonneg (c : ESU) (R : ℝ) (z : ESU) : 0 ≤ a.wash c R z := a.toContDiffBump.nonneg

lemma wash_one (p : 0 < R) (h : cdist z c ≤ a.rIn * R) : a.wash c R z = 1 :=
  a.toContDiffBump.one_of_mem_closedBall (by
    simpa [norm_smul,norm_aim,abs_of_pos p,inv_mul_le_iff₀ p,mul_comm R] using h)

lemma one (p : 0 < R) (h : cdist z c ≤ a.rIn * R) : a.cut c R z = 1 := by
  simp [cut,a.wash_one p h]

lemma wash_site (p : 0 < R) (h : a.wash c R z ≠ 0) : cdist z c < a.rOut * R := by
  change R⁻¹ • aim c z ∈ Function.support a.toContDiffBump at h
  rw [ContDiffBump.support_eq] at h
  simpa [norm_smul,norm_aim,abs_of_pos p,inv_mul_lt_iff₀ p,mul_comm R] using h

lemma site (p : 0 < R) (h : a.cut c R z ≠ 0) : cdist z c < a.rOut * R :=
  a.wash_site p (by simpa [cut] using h)

end

variable [Request] [Design] [Scene] {R : Hy ℝ} {c z : Hy ESU} (a : Ring)

lemma aim_ink (p : Ev (0 < R)) (t : Ev (R ≤ 1)) (w : Near c R z) :
    Ink faint R ∞ R (aim c) z := by
  have v : Ev (‖aim c z‖ ≤ R) := filter_all _ => by rw [norm_aim]; linarith [¡w, ¡p]
  have k : ‖aim c z‖ ≲[faint] R := .norm_of_le v .rfl
  obtain ⟨q,h⟩ := exists_near_of_compactSpace z.2
  have u : Ultra.Near (𝓝 ((0:ℝ),q)) (ESU.shift (-z.1) z) :=
    ((Ultra.Near.const _).prodMk h).congr (.of_forall (by simp [ESU.shift]))
  have i := (ink_smooth (b := faint) u ESU.cm_incl).shift _
  refine Ink.smaller (R := 1) (a := 1) ?_ p (by ugrow [t,p]) _ (by ugrow [p]) k
  have e := (show Ev (cdist z c ≤ 1) from filter_all _ => by linarith [¡w, ¡t]).mono (aim_eq _ _)
  refine (i.add (Ink.const ?_)).congr e
  exact Budget.Bound.norm_add (by simpa using i.val) (by ugrow [p,t,k])

lemma away (p : Ev (0 < R)) (w : ¬ Near c R z) : Ev (a.wash c R =ᶠ[𝓝 z] 0) := by
  filter_upwards [p,ev_not.mpr w] with _ h k
  filter_upwards [(cdist_cts c).continuousAt.eventually (lt_mem_nhds (lt_of_not_ge k))] with y hy
  exact not_ne_iff.mp fun ny => (a.wash_site h ny).not_ge
    ((mul_le_mul_of_nonneg_right a.outer h.le).trans hy.le)

lemma ink (p : Ev (0 < R)) (t : Ev (R ≤ 1)) (c z : Hy ESU) :
    Ink faint R ∞ 1 (a.wash c R) z := by
  by_cases w : Near c R z
  swap; · exact Ink.zero.congr (a.away p w)
  have k : Ev (‖R⁻¹ • aim c z‖ ≤ 0.001) := by
    filter_upwards [p,w] with _ p h
    simpa [norm_smul,norm_aim,abs_of_pos p,inv_mul_le_iff₀ p,mul_comm R] using h
  obtain ⟨_,u⟩ := exists_near_of_norm_le k
  exact (aim_ink p t w).divide.post_smooth u a.toContDiffBump.contDiff

lemma backdrop (p : Ev (0 < R)) (t : Ev (R ≤ 1)) (c : Hy ESU) :
    Backdrop c R (a.cut c R) where
  here z w := (a.away p w).mono fun h => h.mono fun y e => by simp [cut,e]
  ink z _ := (a.ink p t c z).clm Complex.ofRealCLM
  per := .of_forall (fun z => by rw [cut,cut,wash,wash,aim_per c z])
  plateau z h := filter_all _ =>
    a.one ¡p ((¡h).trans (mul_le_mul_of_nonneg_right a.inner (¡p).le))

lemma pads (b : Ring) (h : a.rOut ≤ b.rIn) (p : Ev (0 < R)) (c : Hy ESU) :
    Pads (a.cut c R) (b.cut c R) := by
  filter_upwards [p] with _ p z nz
  have w := (a.site p nz).trans_le (mul_le_mul_of_nonneg_right h p.le)
  filter_upwards [(cdist_cts c).continuousAt.eventually (gt_mem_nhds w)] with y hy
  exact b.one p hy.le

end Ring

def awning : Ring :=
  ⟨⟨0.0008, 0.001, by norm_num, by norm_num⟩, by norm_num, le_rfl⟩

def door : Ring :=
  ⟨⟨0.0006, 0.0008, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

def floorCut : Ring :=
  ⟨⟨0.0004, 0.0006, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

variable [Request] [Design] [Scene] {R δ Q : Hy ℝ} {c : Hy ESU}

lemma Space.backdrop (h : Space c R δ Q) (a : Ring) : Backdrop c R (a.cut c R) :=
  a.backdrop h.posR (h.edge.mono Rays.Edge.top) c

lemma Space.room (h : Space c R δ Q) : Room c R δ Q := ⟨h,_,h.backdrop awning⟩

lemma Space.gate [Stripe] [ZAPI] (h : Space c R δ Q) : Gate c R (door.cut c R) where
  here := (h.backdrop door).here
  price _ := ((h.backdrop door).localInk _).val
  pad := ⟨_,h.backdrop awning,door.pads awning le_rfl h.posR c⟩
  film k i := by
    apply film
    · filter_upwards [(h.backdrop door).per, clearZ k] with _ f g z
      simp only [f z,g.per z]
    · intro z
      have p := (h.backdrop door).times (fun x hx =>
        (inkZi h.edge hx k i).clm Complex.ofRealCLM)
      simpa [mul_comm] using (p.localInk z).lesser (show 1 ≤ ∞ by simp)

lemma Space.near (h : Space c R δ Q) {z : Hy ESU} (k : zone c R z) : Near c R z :=
  filter_all _ => by linarith [¡h.posR, ¡k]

end

section

open Filter Topology Ultra Gauge Years RM Leak Leak.Rays
open scoped ContDiff

/-! ## Two scales

We combine a patch-scale factor (two derivatives) with a fast one
(modulated on the stripe scale), the latter exactly invariant
under turn derivatives. -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma one_two : (1 : ℕ∞ω) ≤ 2 := by norm_num
lemma two_inf : 2 ≤ ∞ := WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞)))

lemma Ink.first {b : Budget} {f : Hy (ESU → E)} {R a : Hy ℝ} {z : Hy ESU}
    (hc : Ev (CmAt ESU 1 f z)) (v : ‖f z‖ ≲[b] a)
    (d : ∀ i, ‖Ederiv i f z‖ ≲[b] a / R) : Ink b R 1 a f z where
  cm := hc
  cost w k := by
    have l : w.length ≤ 1 := by exact_mod_cast k
    match w with
    | [] => simpa
    | [i] => simpa using! d i
    | _::_::_ => simp at l

def twirl (c : ESU) (R : ℝ) (i : Fin 3) (f : ESU → E) (z : ESU) : E :=
  turn c R i (row z.1 f) z.2

section
variable {c z : ESU} {R : ℝ}

lemma twirl_eq {f : ESU → E} (h : CmAt ESU 1 f z) (i : Fin 3) :
    twirl c R i f z = ∑ j, Y c R i z.2 j • Ederiv j.succ f z := by
  simp only [twirl, turn, ← Ederiv_space h]

lemma twirl_const (a : E) (i : Fin 3) : twirl c R i (fun _ => a) = 0 := by
  funext z
  rw [twirl_eq cmAt_const]
  simp [Ederiv,frD_const]

lemma twirl_congr {f g : ESU → E} (e : f =ᶠ[𝓝 z] g) (i : Fin 3) :
    twirl c R i f =ᶠ[𝓝 z] twirl c R i g := by
  filter_upwards [e.eventuallyEq_nhds] with y h
  have s : row y.1 f =ᶠ[𝓝 y.2] row y.1 g := h.comp_tendsto (tendsto_const_nhds.prodMk_nhds tendsto_id)
  simp only [twirl,turn,Qderiv,frD_congr S3.frame _ s]

lemma twirl_pair {f g : ESU → ℂ} (hf : CmAt ESU 1 f z) (hg : CmAt ESU 1 g z)
    (i : Fin 3) (h : twirl c R i g =ᶠ[𝓝 z] 0) :
    twirl c R i (f*g) =ᶠ[𝓝 z] twirl c R i f * g := by
  filter_upwards [hf.eventually ESU.reg (by simp), hg.eventually ESU.reg (by simp),h] with y a b e
  calc
    _ = twirl c R i f y * g y + f y * twirl c R i g y := by
      change twirl c R i (fun y => f y * g y) y = _
      rw [twirl_eq (a.mul b), twirl_eq a, twirl_eq b]
      simp only [Ederiv, frD_mul _ a b, smul_add, Finset.sum_add_distrib,
        Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    _ = _ := by simp [e]

end

variable [Request] [Design] [Scene] {c z : Hy ESU} {R δ Q : Hy ℝ}

lemma Space.inkY [Angular] (h : Space c R δ Q) (near : Near c R z) (i : Fin 3) :
    Ink faint R 1 R (fun z => Y c R i z.2) z := by
  have hc : Ev (CmAt ESU 1 (fun z => Y c R i z.2) z) :=
    .of_forall ((Angular.cm c R i).one.comp (cd_snd S3.reg)).cmAt
  refine Ink.first hc ?_ ?_
  · obtain ⟨C,k⟩ := Angular.cost []
    exact .norm_of_le (filter_all _ =>
      (k _ _ ¡h.edge i z.2).2 ((le_max_right ..).trans ¡near)) (by ugrow [])
  intro j
  apply Budget.Bound.trans (y := 1) _ (by ugrow [h.posR])
  cases j using Fin.cases with
  | zero =>
    refine (Budget.Bound.norm_ev_eq ?_).trans .norm_zero_bound
    filter_upwards [hc] with _ hc
    simpa using Ederiv_time hc
  | succ j =>
    apply (Budget.Bound.norm_ev_eq (hc.mono fun h => Ederiv_space h j)).trans
    exact price_pi fun k => by
      have v : Qderiv j (Y c R i) z.2 k ≲[faint] 1 := cheapY h.edge [j] i k z.2
      ugrow [v]

lemma Ink.turn [Angular] {n m : ℕ∞ω} {f : Hy (ESU → E)}
    (hf : Ink faint R n 1 f z) (h : Space c R δ Q) (near : Near c R z)
    (hi : m + 1 ≤ n) (lo : m ≤ 1) (i : Fin 3) :
    Ink faint R m 1 (twirl c R i f) z := by
  have a := hf.lesser ((show 1 ≤ m+1 from le_add_self).trans hi)
  refine Ink.congr ?_ (a.cm.mono fun k =>
    (k.eventually ESU.reg (by simp)).mono fun _ v => twirl_eq v _)
  refine summing (P := fun f => Ink faint R m 1 f z) Ink.zero Ink.add fun j _ => ?_
  exact ((((h.inkY near i).clm (.proj j)).lesser lo).smul (hf.deriv j.succ hi)).trans (by ugrow [])

structure Fast (c : Hy ESU) (R d : Hy ℝ) (f : Signal) (z : Hy ESU) : Prop where
  cm : Ev (CmAt ESU 2 f z)
  ink : Ink faint (R*d) 1 1 f z
  still (i : Fin 3) : Ev (twirl c R i f =ᶠ[𝓝 z] 0)

structure Dye (c : Hy ESU) (R d : Hy ℝ) (f : Signal) (z : Hy ESU) : Prop where
  cm : Ev (CmAt ESU 2 f z)
  ink : Ink faint (R*d) 1 1 f z
  once (i : Fin 3) : ‖twirl c R i f z‖ ≲[faint] 1
  twice (i j : Fin 3) : ‖twirl c R i (twirl c R j f) z‖ ≲[faint] 1

variable {f g : Signal} {d : Hy ℝ}

lemma Fast.mul (u : Fast c R d f z) (v : Fast c R d g z) :
    Fast c R d (f*g) z where
  cm := filter_all _ => (¡u.cm).mul ¡v.cm
  ink := by simpa using! u.ink.mul v.ink
  still i := by
    filter_upwards [u.ink.cm,v.ink.cm,u.still i,v.still i] with _ a b k l
    exact (twirl_pair a b i l).trans (k.mono fun y e => by simp [e])

lemma Fast.zero_dye (u : Fast c R d f z) : Dye c R d f z where
  cm := u.cm
  ink := u.ink
  once i := (Budget.Bound.norm_ev_eq ((u.still i).mono (·.eq_of_nhds))).trans .norm_zero_bound
  twice i j := by
    refine (Budget.Bound.norm_ev_eq ?_).trans .norm_zero_bound
    filter_upwards [u.still j] with _ e
    rw [(twirl_congr e i).eq_of_nhds]
    exact congrFun (twirl_const 0 i) z

lemma dye_zero (e : Ev (f =ᶠ[𝓝 z] 0)) : Dye c R d f z := by
  refine Fast.zero_dye ⟨(Ink.zero (b := faint) (a := 1) (R := R) |>.congr e).cm,
    Ink.zero.congr e, fun i => e.mono fun h => (twirl_congr h i).trans ?_⟩
  exact (twirl_const 0 i).eventuallyEq

lemma Fast.const {a : Hy ℂ} (h : ‖a‖ ≲[faint] 1) : Fast c R d (fun _ => a) z :=
  ⟨.of_forall cmAt_const,.const h,fun i => .of_forall (twirl_const _ i).eventuallyEq⟩

lemma Space.pitch_pos (h : Space c R δ Q) : Ev (0 < R * δ^8) :=
  filter_all _ => mul_pos ¡h.posR (pow_pos ¡h.pos _)

lemma dye_mul [Angular] (h : Space c R δ Q) (near : Near c R z)
    (u : Ink faint R 2 1 f z) (v : Fast c R (δ^8) g z) : Dye c R (δ^8) (f*g) z := by
  have w := u.lesser one_two
  have k (i : Fin 3) := u.turn h near (by norm_num) le_rfl i
  have e (i : Fin 3) : Ev (twirl c R i (f*g) =ᶠ[𝓝 z] twirl c R i f * g) := filter_all _ =>
    twirl_pair ¡w.cm ¡v.ink.cm i ¡(v.still i)
  refine ⟨filter_all _ => (¡u.cm).mul ¡v.cm,
    ((w.scale h.pitch_pos (by ugrow [h.le])).mul v.ink).trans (by ugrow []), ?_, ?_⟩
  · intro i
    apply (Budget.Bound.norm_ev_eq ((e i).mono (·.eq_of_nhds))).trans
    simp only [Pi.mul_apply,norm_mul]
    exact (k i).val.mul_left v.ink.val
  · intro i j
    refine (Budget.Bound.norm_ev_eq (filter_all _ =>
      ((twirl_congr ¡(e j) i).trans
        (twirl_pair ¡((k j).cm) ¡v.ink.cm i ¡(v.still i))).eq_of_nhds)).trans ?_
    simp only [Pi.mul_apply,norm_mul]
    exact ((k j).turn h near (m := 0) (by simp) zero_le_one i).val.mul_left v.ink.val

lemma Space.tint (h : Space c R δ Q) (per : Ev (Per f)) (p : Pads f (door.cut c R))
    (k : ∀ z : Hy ESU, Dye c R (δ^8) f z) : Tint c R δ f := by
  have fm := film per fun y => (k y).ink
  refine ⟨⟨_, (h.backdrop door).toPigment,p⟩,fm.price, ⟨per,fm.cont,
    fun y => (fm.price y).trans (by ugrow [h.pos,h.le]),
    fun y z => (fm.lip y z).trans (by ugrow [])⟩,
    fun {p} l => ⟨fm.cont,fun u => ?_⟩⟩
  have s : Ev (Cm ESU 2 f) := ev_forall.mpr fun z => (k z).cm
  refine ⟨s.mono (fun h => row_cm h two_inf u), fun y => fm.price _, ?_,
    fun i y => (k (u,y)).once i, fun i j y => (k (u,y)).twice i j⟩
  intro j y
  have a := (k (u,y)).ink
  apply (Budget.Bound.norm_ev_eq (a.cm.mono fun k => (Ederiv_space k j).symm)).trans
  unfold LitBand at l
  exact (a.deriv _ (m := 0) (by simp)).val.trans (by ugrow [l,h.le])

structure Slow (c : Hy ESU) (R : Hy ℝ) (f : Signal) : Prop where
  per : Ev (Per f)
  ink (z : Hy ESU) : Near c R z → Ink faint R 2 1 f z

structure Quick (c : Hy ESU) (R δ : Hy ℝ) (g : Signal) : Prop where
  per : Ev (Per g)
  fast (z : Hy ESU) : Near c R z → Fast c R (δ^8) g z

lemma Slow.const {a : Hy ℂ} (h : ‖a‖ ≲[faint] 1) : Slow c R (fun _ => a) :=
  ⟨.of_forall (fun _ => rfl),fun _ _ => Ink.const h⟩

lemma Quick.const {a : Hy ℂ} (h : ‖a‖ ≲[faint] 1) : Quick c R δ (fun _ => a) :=
  ⟨.of_forall (fun _ => rfl),fun _ _ => Fast.const h⟩

lemma Quick.mul (u : Quick c R δ f) (v : Quick c R δ g) : Quick c R δ (f*g) :=
  ⟨filter_all _ => fun z => congrArg₂ (· * ·) ((¡u.per) z) ((¡v.per) z),
    fun z n => (u.fast z n).mul (v.fast z n)⟩

lemma Space.pad (h : Space c R δ Q) (g : Signal) : Pads (floorCut.cut c R * g) (door.cut c R) :=
  (floorCut.pads door le_rfl h.posR c).mono fun k z e => k z (left_ne_zero_of_mul e)

lemma Space.sector [Angular] (h : Space c R δ Q) (u : Slow c R f) (v : Quick c R δ g) :
    Tint c R δ (floorCut.cut c R * g * f) := by
  rw [show (fun [UIdx] => floorCut.cut c R * g * f) = (fun [UIdx] => floorCut.cut c R * f * g)
    from funext fun _ => mul_right_comm ..]
  have b := h.backdrop floorCut
  apply h.tint
  · exact filter_all _ => fun z =>
      congrArg₂ (· * ·) (congrArg₂ (· * ·) ((¡b.per) z) ((¡u.per) z)) ((¡v.per) z)
  · simpa only [mul_assoc] using h.pad (f*g)
  · intro z
    by_cases near : Near c R z
    · refine dye_mul h near ?_ (v.fast z near)
      exact (((b.localInk z).lesser two_inf).mul (u.ink z near)).trans (by ugrow [])
    refine dye_zero ((b.here z near).mono ?_)
    exact fun k => k.mono fun y e => by simp [e]

lemma Space.dress [Angular] (h : Space c R δ Q) (v : Quick c R δ g) :
    Tint c R δ (floorCut.cut c R * g) := by
  have u : Slow c R 1 := Slow.const (by ugrow [])
  simpa using h.sector u v

end

section

open Filter Topology Ultra Gauge Years RM Leak Leak.Rays
open scoped ContDiff

/-! ## Stripe cutoffs -/

variable [Request] [Design] [Scene] {c z : Hy ESU} {R δ Q : Hy ℝ}
variable [Stripe]

structure Compass (c : Hy ESU) (R δ Q : Hy ℝ) : Prop extends Space c R δ Q where
  polar : Ev (Polar c R)

namespace Compass
lemma axis_lo (h : Compass c R δ Q) (near : Near c R z) : Ev (R / 200 ≤ Rays.axis z) :=
  filter_all _ => (Stripe.polar ¡h.edge ¡near).1 ¡h.polar

lemma pole (h : Compass c R δ Q) (near : Near c R z) : Ev (0 < axis z) :=
  filter_all _ => by linarith [¡h.posR, ¡(h.axis_lo near)]

lemma unit (h : Compass c R δ Q) (near : Near c R z) (a : Sense) : Ev (rad (nun a z) = 1) :=
  (h.pole near).mono (Stripe.nun_rad a)

lemma nun_ink (h : Compass c R δ Q) (near : Near c R z) (a : Sense) :
    Ink faint R ∞ 1 (nun a) z where
  cm := (h.pole near).mono fun k => (Stripe.cm a k).2.2
  cost w _ := by
    obtain ⟨C,k⟩ := Stripe.cost w
    have k₁ : Ev (axis z ^ w.length * ‖Ederivs w (nun a) z‖ ≤ C) :=
      (h.pole near).mono fun hz => (k a z hz).1
    have k₂ : R ≲[faint] axis z := by ugrow [h.axis_lo near,h.posR]
    ugrow [k₁,k₂.pow w.length,(h.pole near).mono (fun p => pow_pos p w.length),
      h.posR.mono (fun p => pow_pos p w.length)]

end Compass

omit [Request] [Design] [Scene] in
lemma stripe_deriv_price {b : Budget} (p : Ev (0 < axis z)) (a : Sense) (i : Fin 4) :
    ‖Ederiv i (su a) z‖ ≲[b] 1 ∧ ‖Ederiv i (cu a) z‖ ≲[b] 1 := by
  obtain ⟨C,k⟩ := Stripe.cost []
  have h : Ev (‖Ederiv i (su a) z‖ + ‖Ederiv i (cu a) z‖ ≤ C) :=
    p.mono fun hz => by simpa using! (k a z hz).2 i
  constructor <;> ugrow [h]

section
omit [Request] [Design] [Scene]
variable {c z : ESU} {R : ℝ} [Angular]

omit [Stripe] [Angular] in
lemma axis_cts : Continuous axis :=
  continuous_rad.comp ((S3.cm_xyz (k := 1)).continuous.comp continuous_snd)

lemma stripe_turn (p : Polar c R) (u : 0 < axis z) (a : Sense) (i : Fin 3) :
    twirl c R i (su a) z = 0 := by
  rw [twirl_eq (Stripe.cm a u).1.one]
  simp only [(Stripe.deriv a u _).1,vecT_succ,Pi.neg_apply,mul_neg,smul_eq_mul,
    Finset.sum_neg_distrib]
  simp only [mul_left_comm _ (cu a z), ← Finset.mul_sum]
  rw [← dotProduct, Angular.perp p, mul_zero, neg_zero]

lemma stripe_turn_comp (p : Polar c R) (u : 0 < axis z) (a : Sense) {g : ℝ → ℂ}
    (hg : ContDiff ℝ 1 g) (i : Fin 3) :
    twirl c R i (fun z => g (su a z)) =ᶠ[𝓝 z] 0 := by
  filter_upwards [axis_cts.continuousAt.eventually (lt_mem_nhds u)] with y uy
  have h := (Stripe.cm a uy).1.one
  have k : twirl c R i (fun z => g (su a z)) y = _ :=
    twirl_eq (f := fun z => g (su a z)) (h.postcomp hg.contDiffAt) i
  rw [k]
  simp only [Ederiv,frD_postcomp _ h (hg.contDiffAt.differentiableAt one_ne_zero),
    ← map_smul, ← map_sum]
  rw [show ∑ j, Y c R i y.2 j • frD ESU ESU.frame j.succ (su a) y = 0 from
    (twirl_eq h i).symm.trans (stripe_turn p uy a i), map_zero]
  rfl

end

omit [Request] [Design] [Scene] [Stripe] in
lemma ink_glyph {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget}
    {g : ℝ → E} (hg : ContDiff ℝ 1 g) {B : ℝ} {v : E} (hv : ∀ x, B ≤ |x| → g x = v)
    {f : Hy (ESU → ℝ)} (hf : Ev (CmAt ESU 1 f z))
    (d : ∀ i, ‖Ederiv i f z‖ ≲[b] 1) (p : Ev (0 < R)) :
    Ink b R 1 1 (fun y => g (R⁻¹ • f y)) z := by
  by_cases k : Ev (‖R⁻¹ • f z‖ ≤ B)
  · obtain ⟨_,u⟩ := exists_near_of_norm_le k
    simp only [norm_smul] at k
    have i : Ink b R 1 R f z := .first hf (by ugrow [k,p])
      (fun i => by ugrow [d i,p])
    exact i.divide.post (m := 1) u hg.contDiffAt
  refine (Ink.const (z := v) (.const _)).congr ?_
  filter_upwards [hf,ev_not.mpr k] with _ h k
  filter_upwards [((h.continuousAt.const_smul R⁻¹).norm).eventually
    (lt_mem_nhds (lt_of_not_ge k))] with y hy
  exact hv _ hy.le

abbrev pitch (R δ : ℝ) := R * δ^8
def traceSu (R δ : ℝ) (a : Sense) (z : ESU) : ℝ :=
  (pitch R δ)⁻¹ • su a z

lemma Compass.quick [Angular] (h : Compass c R δ Q) (a : Sense)
    {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) {B : ℝ} {v : ℂ} (hv : ∀ x, B ≤ |x| → g x = v) :
    Quick c R δ (fun z => g (traceSu R δ a z)) where
  per := .of_forall fun z => by simp only [traceSu,(Stripe.periodic a).1 z]
  fast z near := by
    have p := h.pole near
    have k : Ev (ContDiff ℝ 2 (fun x => g ((pitch R δ)⁻¹ • x))) :=
      .of_forall (hg.comp (contDiff_id.const_smul _))
    exact
      ⟨filter_all _ => ((Stripe.cm a ¡p).1.of_le two_inf).postcomp (¡k).contDiffAt,
        ink_glyph (hg.of_le one_two) hv (p.mono fun p => (Stripe.cm a p).1.one)
          (fun i => (stripe_deriv_price p a i).1) h.pitch_pos,
        fun i => filter_all _ => stripe_turn_comp ¡h.polar ¡p a ((¡k).of_le one_two) i⟩

omit [Request] [Design] [Scene] [Stripe] in
lemma traceSu_le {R δ k : ℝ} {z : ESU} {a : Sense} (p : 0 < pitch R δ) :
    |traceSu R δ a z| ≤ k ↔ |su a z| ≤ k * pitch R δ := by
  rw [traceSu,smul_eq_mul,abs_mul,abs_inv,abs_of_pos p, inv_mul_le_iff₀ p,mul_comm]

def innerScale : ContDiffBump (0:ℝ) := ⟨2,4, by norm_num, by norm_num⟩
def outerScale : ContDiffBump (0:ℝ) := ⟨0.25,0.5, by norm_num, by norm_num⟩

/-- On stripe. Used only when polar. -/
def Inside (c : Hy ESU) (R δ : Hy ℝ) (a : Sense) : Region :=
  fun z => zone c R z ∧ Ev (|su a z| ≤ 2 * pitch R δ)

/-- Off stripes. -/
def Outside (c : Hy ESU) (R δ : Hy ℝ) : Region :=
  fun z => zone c R z ∧ (Ev (Polar c R) → ∀ a, Ev (0.5 * pitch R δ ≤ |su a z|))

omit [Stripe] in
lemma Space.cover (h : Space c R δ Q) (k : zone c R z) :
    Outside c R δ z ∨ ∃ a, Compass c R δ Q ∧ Inside c R δ a z := by
  by_cases w : Outside c R δ z
  · exact .inl w
  simp only [Outside,k,true_and] at w
  push Not at w
  obtain ⟨p,a,w⟩ := w
  exact .inr ⟨a,⟨h,p⟩,k,filter_all _ =>
    le_trans (le_of_not_ge ¡(ev_not.mpr w))
      (mul_le_mul_of_nonneg_right (by norm_num) (¡h.pitch_pos).le)⟩

def inQuick (R δ : ℝ) (a : Sense) (z : ESU) : ℂ :=
  innerScale (traceSu R δ a z)

def outQuick (R δ : ℝ) (a : Sense) (z : ESU) : ℂ :=
  1 - outerScale (traceSu R δ a z)

lemma Compass.inQuick [Angular] (h : Compass c R δ Q) (a : Sense) :
    Quick c R δ (inQuick R δ a) :=
  h.quick a (g := fun x => innerScale x)
    (Complex.ofRealCLM.contDiff.comp (innerScale.contDiff (n := 2)))
    (B := innerScale.rOut) (v := 0)
    (fun x k => by rw [innerScale.zero_of_le_dist (by simpa), Complex.ofReal_zero])

lemma Compass.outQuick [Angular] (h : Compass c R δ Q) (a : Sense) :
    Quick c R δ (outQuick R δ a) :=
  h.quick a (g := fun x => 1 - (outerScale x : ℂ))
    (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp (outerScale.contDiff (n := 2))))
    (B := outerScale.rOut) (v := 1)
    (fun x k => by rw [outerScale.zero_of_le_dist (by simpa), Complex.ofReal_zero, sub_zero])

end

section

open Filter Topology Ultra Gauge Years RM Leak Leak.Rays
open scoped ContDiff

def mask [Period] (c : ESU) (R δ : ℝ) (a : Sense) : ESU → ℂ :=
  floorCut.cut c R * inQuick R δ a

variable [Request] [Design] [Scene] {c z : Hy ESU} {R δ Q : Hy ℝ} {a : Sense}

lemma Space.mask_one (h : Space c R δ Q) (w : Inside c R δ a z) : Ev (mask c R δ a z = 1) := by
  filter_upwards [(h.backdrop floorCut).plateau z w.1,w.2,h.pitch_pos] with _ e k p
  rw [mask,Pi.mul_apply,e,one_mul,inQuick,
    innerScale.one_of_mem_closedBall _, Complex.ofReal_one]
  simpa using! (traceSu_le p).mpr k

lemma Space.floor_near (h : Space c R δ Q) (k : Ev (floorCut.cut c R z ≠ 0)) : Near c R z :=
  filter_all _ => (floorCut.site ¡h.posR ¡k).le.trans
    (mul_le_mul_of_nonneg_right floorCut.outer (¡h.posR).le)

lemma Space.mask_site (h : Space c R δ Q) (k : Ev (mask c R δ a z ≠ 0)) :
    Near c R z ∧ Ev (awning.wash c R z = 1) ∧ Ev (|su a z| ≤ 4 * pitch R δ) := by
  have f : Ev (floorCut.cut c R z ≠ 0) := k.mono (fun v => left_ne_zero_of_mul v)
  have t : floorCut.rOut ≤ awning.rIn := by norm_num [awning,floorCut]
  refine ⟨h.floor_near f,filter_all _ => awning.wash_one ¡h.posR
    ((floorCut.site ¡h.posR ¡f).le.trans (mul_le_mul_of_nonneg_right t (¡h.posR).le)), ?_⟩
  filter_upwards [k,h.pitch_pos] with _ k p
  apply (traceSu_le p).mp
  by_contra! v
  exact k (by simp [mask, inQuick,innerScale.zero_of_le_dist (x := traceSu R δ a z)
    (by simpa using! v.le)])

lemma Compass.mask [Stripe] [Angular] (h : Compass c R δ Q) (a : Sense) :
    Tint c R δ (mask c R δ a) :=
  h.dress (h.inQuick a)

lemma Compass.decorate [Stripe] [Angular] (h : Compass c R δ Q) (a : Sense)
    {f : Signal} (u : Slow c R f) : Tint c R δ (Edge.mask c R δ a * f) :=
  h.sector u (h.inQuick a)

lemma outQuick_one (h : Space c R δ Q) (k : Ev (0.5 * pitch R δ ≤ |su a z|)) :
    Ev (outQuick R δ a z = 1) := by
  filter_upwards [h.pitch_pos,k] with _ p k
  rw [outQuick,outerScale.zero_of_le_dist _,Complex.ofReal_zero,sub_zero]
  rw [Real.dist_eq,sub_zero,traceSu,smul_eq_mul,abs_mul,abs_inv,
    abs_of_pos (show 0 < pitch R δ from p),le_inv_mul_iff₀ (show 0 < pitch R δ from p),
    mul_comm]
  exact k

lemma outQuick_site (h : Space c R δ Q) (k : Ev (outQuick R δ a z ≠ 0)) :
    pitch R δ ≲[faint] su a z := by
  have v : Ev (0.25 * pitch R δ ≤ |su a z|) := by
    filter_upwards [h.pitch_pos,k] with _ p k
    by_contra! w
    exact k (by rw [outQuick,outerScale.one_of_mem_closedBall _,Complex.ofReal_one,sub_self]
                simpa using! (traceSu_le p).mpr w.le)
  unfold pitch at *
  ugrow [v,h.pitch_pos]

lemma Space.outMask [Angular] [Stripe] [ZAPI] (h : Space c R δ Q) :
    ∃ m : Signal, Tint c R δ m ∧ (∃ χ, Gate c R χ ∧ Pads m χ) ∧
      (∀ z : Hy ESU, Outside c R δ z → Ev (m z = 1)) ∧
      ∀ z : Hy ESU, Ev (m z ≠ 0) → ∀ a, pitch R δ ≲[faint] su a z := by
  by_cases p : Ev (Polar c R)
  · have w : Compass c R δ Q := ⟨h,p⟩
    refine ⟨_, h.dress ((w.outQuick .pos).mul (w.outQuick .neg)),
      ⟨_, h.gate,h.pad _⟩, ?_, ?_⟩
    · intro z k
      filter_upwards [(h.backdrop floorCut).plateau z k.1, outQuick_one h (k.2 p .pos),
        outQuick_one h (k.2 p .neg)] with _ x y z
      simp [x,y,z]
    · intro z k a
      apply outQuick_site h
      cases a
      · exact k.mono fun k => left_ne_zero_of_mul (right_ne_zero_of_mul k)
      · exact k.mono fun k => right_ne_zero_of_mul (right_ne_zero_of_mul k)
  have q : Quick c R δ 1 := .const (by ugrow [])
  refine ⟨_, h.dress q, ⟨_, h.gate,h.pad _⟩, ?_, ?_⟩
  · intro z k; simpa using (h.backdrop floorCut).plateau z k.1
  · intro z k a
    have n := h.floor_near (z := @z) (by simpa using k)
    have b : Ev (R/20 ≤ |su a z|) :=
      filter_all _ => (Stripe.polar ¡h.edge ¡n).2 ¡(ev_not.mpr p) a
    unfold pitch
    ugrow [h.le,h.posR,b]

omit [Request] [Design] [Scene] in
lemma pickFinite {ι : Type*} [Finite ι] {P : Hy (ι → Prop)} (h : Ev (∃ i, P i)) :
    ∃ i, Ev (P i) := by
  by_contra! v
  have k : Ev (∀ i, ¬P i) := eventually_all.mpr fun i => ev_not.mpr (v i)
  exact (k.and h).exists_point.elim fun _ m => m.2.elim fun _ hi => m.1 _ hi

open Front Action

variable [RakeData] {p u t : Hy ℝ}

lemma freq_rad [RakeBasic] (h : RakeScale p R) (ht : Ev (t ∈ dTime R u))
    (s : Sense) (j : HLetter p R u) {b : Budget} :
    rad ((rake p R u).freq t s j) ≐[b] p := by
  let ξ : Hy (V 3) := (rake p R u).freq t s j
  change rad ξ ≐[b] p
  have h₁ : Ev (p / 2 ^ 44 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ 2 ^ 44 * p) := by
    filter_upwards [ht,RakeBasic.structured h u,h.R_pos] with _ k v r
    change |t - u| ≤ _ at k
    exact v.freq_band t (by linarith) s j
  have h₂ : Ev (‖ξ‖ ≤ rad ξ ∧ rad ξ ≤ √(↑(3 : ℕ)) * ‖ξ‖) :=
    .of_forall ⟨norm_le_rad _,rad_le _⟩
  ugrow [h₁,h₂,h.p_pos]

variable [Stage]

lemma boosts_spin (s : Sense) (j : HLetter p R u) (t : Hy ℝ) :
    ‖boosts ((rake p R u).site t s j) ((rake p R u).cov t s j)‖ ≲[faint]
      ∑ k, ‖spin (Z k) t s j‖ := by
  refine price_pi fun i => Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  intro
  apply le_trans _ (Finset.single_le_sum (f := fun k => ‖spin (Z k) t s j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (.boost i)))
  simp [boosts, spin, dotProduct_comm]

lemma Space.off [RakeBasic] [RayShape] [Stripe] [Angular] [ZAPI]
    (h : Space c R δ Q) : Off c R δ (Outside c R δ) where
  sub _ w := w.1
  escape := by
    obtain ⟨m,e,pad,one,k⟩ := h.outMask
    refine ⟨m, ⟨e,?_,pad⟩, one⟩
    intro p sc s j t ht on
    let y : Hy ESU := (rake p R c.1).site t s j
    obtain ⟨a,v⟩ := pickFinite (P := fun a =>
      |su a y| * rad ((rake p R c.1).freq t s j) ≤
        100 * ‖boosts y ((rake p R c.1).cov t s j)‖)
      (RayShape.align.mono fun g => g.stripe y s _)
    apply Budget.Bound.trans _ (boosts_spin s j t)
    have w := k y on a
    unfold pitch at w
    have hn : Ev (0 ≤ rad ((rake p R c.1).freq t s j)) := .of_forall (rad_nonneg _)
    ugrow [v,w,freq_rad (b := faint) sc ht s j,hn]

end

section

open Filter Topology Ultra Gauge Years RM Leak Leak.Rays
open scoped ContDiff

open MeasureTheory

/-! ## Thin stripes along rays

For a function of time with small value and a lower bound on
the derivative, we control the total variation. Applied to
a potential sensing the stripe along the ray, this shows
that energy in the stripe must be aligned.
-/

def early (R u : ℝ) := u - 0.001 * R
def late (R u : ℝ) := u + 0.001 * R

lemma dTime_eq (R u : ℝ) : dTime R u = Set.Icc (early R u) (late R u) := by
  ext t; simp [dTime,abs_le,early,late,add_comm]

lemma early_late {R : ℝ} (h : 0 < R) (u : ℝ) : early R u ≤ late R u := by
  unfold early late; linarith

open Set in
lemma vine_FTC {R u : ℝ} (p : 0 < R) {f g : ℝ → ℝ}
    (h : ∀ t ∈ dTime R u, HasDerivAt f (g t) t)
    (v : ∀ t ∈ dTime R u, 0 ≤ g t) :
    L2 (postvol R u) (fun t => √(g t)) √(f (late R u) - f (early R u)) := by
  unfold postvol
  rw [dTime_eq] at *
  have hs := intervalIntegral.integrableOn_deriv_of_nonneg
    (fun _ k => (h _ k).continuousAt.continuousWithinAt)
    (fun _ k => h _ (Ioo_subset_Icc_self k)) (fun _ k => v _ (Ioo_subset_Icc_self k))
  have eq : (fun t => ‖√(g t)‖ ^ 2) =ᵐ[volume.restrict (Icc (early R u) (late R u))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa using Real.sq_sqrt (v t ht)
  have e := early_late p u
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le e])
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le e).mpr hs),
    intervalIntegral.integral_of_le e, ← integral_Icc_eq_integral_Ioc,
    ← integral_congr_ae eq]
  exact ball.lof_integrable_sq
    (((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hs).integrable.congr eq.symm)

variable [Request] [Design] [Scene] {R w : Hy ℝ} {f : Hy (ℝ → ℝ)}

/-- Bounds for a potential at a time. -/
structure Stem (R w : Hy ℝ) (f : Hy (ℝ → ℝ)) (t : Hy ℝ) : Prop where
  price : f t ≲[faint] R*w
  diff : Ev (DifferentiableAt ℝ f t)
  neg : max 0 (-deriv f t) ≲[faint] w

lemma vine (p : Ev (0 < R)) (q : Ev (0 < w)) (u : Hy ℝ)
    (h : ∀ t, Stem R w f t) :
    Major (postvol R u) fun t z => deriv f t ≲[faint] R*w*z^2 ∧ w ≲[faint] R*w*z^2 := by
  obtain ⟨C,hC,gC,v⟩ := faint.uniform (fun _ => True)
    (fun t => max 0 (-deriv f t)) (fun _ => w) (fun t _ => (h t).neg)
  let F : Hy (ℝ → ℝ) := fun t => f t + (t-u)*((C+1)*w)
  let g : Hy (ℝ → ℝ) := fun t => deriv f t + (C+1)*w
  have k : Ev (∀ t, w ≤ g t) := by
    filter_upwards [v,q] with _ v q t
    have i := (le_max_right ..).trans ((le_abs_self _).trans (v t trivial))
    rw [abs_of_pos q] at i; dsimp [g]; linarith
  have d : Ev (∀ t, HasDerivAt F (g t) t) :=
    ev_forall.mpr fun t => (h t).diff.mono fun h =>
      by simpa using! h.hasDerivAt.add (((hasDerivAt_id' t).sub_const u).mul_const _)
  have K := faint.bound_one.mpr hC
  have fe : F (early R u) ≲[faint] R*w := by
    dsimp [F]
    rw [show (fun [UIdx] => f (early R u) + (early R u-u)*((C+1)*w)) =
      (fun [UIdx] => f (early R u) + -(0.001*R)*((C+1)*w)) by funext; unfold early; ring]
    ugrow [(h (early R u)).price,K]
  have fl : F (late R u) ≲[faint] R*w := by
    dsimp [F]
    simp only [late,add_sub_cancel_left]
    ugrow [(h (u+0.001*R)).price,K]
  have a : Wind R u (fun t => √(g t)) √(R*w) :=
    ⟨_,filter_all _ => vine_FTC ¡p (fun t _ => (¡d) t)
      (fun t _ => (¡q).le.trans ((¡k) t)),by ugrow [fe,fl,p,q]⟩
  majorize [a.major] with t z ht
  have kt := k.mono (fun k => k t)
  have s : w ≲[faint] R*w*z^2 := by ugrow [kt,ht,q,p]
  refine ⟨?_,s⟩
  have e : Ev (deriv f t = g t - (C+1)*w) := .of_forall (by simp [g])
  ugrow [e,K,s,ht,kt,q,p]

structure Spike (R w : Hy ℝ) (f : Hy (ℝ → ℝ)) (t : Hy ℝ)
    (on : Prop) (θ : Hy ℝ) : Prop extends Stem R w f t where
  angle : on → θ^2 ≲[faint] |deriv f t| + w

lemma spike_vine (p : Ev (0 < R)) (q : Ev (0 < w)) (u : Hy ℝ)
    {on : Hy ℝ → Prop} {θ : Hy (ℝ → ℝ)}
    (h : ∀ t : Hy ℝ, Spike R w f t (on t) (θ t)) :
    Major (postvol R u) fun t z =>
      1 ≲[faint] √R * z ∧ (on t → θ t ≲[faint] √(R*w) * z) := by
  majorize [vine p q u (fun t => (h t).toStem)] with t z ht
  exact ⟨by ugrow [ht,p,q],fun k => by ugrow [ht,p,q,(h t).angle k]⟩

def arcPot (h x : ℝ) := h * Real.arctan (x/h)
def bell (h x : ℝ) := 1 / (1 + (x/h)^2)

omit [Request] [Design] [Scene] in
lemma arcPot_deriv {h : ℝ} (p : h ≠ 0) (x : ℝ) : HasDerivAt (arcPot h) (bell h x) x := by
  convert! (((hasDerivAt_id' x).div_const h).arctan.const_mul h) using 1
  unfold bell
  field_simp

lemma pot_price (h x : Hy ℝ) : arcPot h x ≲[faint] h := by
  unfold arcPot
  have t : Ev (-(Real.pi / 2) < Real.arctan (x/h) ∧ Real.arctan (x/h) < Real.pi / 2) :=
    .of_forall ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩
  ugrow [t]

omit [Request] [Design] [Scene] in
lemma bell_pos (h x : ℝ) : 0 < bell h x := by unfold bell; positivity

lemma bell_le (h x : Hy ℝ) : bell h x ≲[faint] 1 := by
  unfold bell; ugrow []

lemma bell_mul (h x : Hy ℝ) (p : Ev (0 < h)) :
    bell h x * |x| ≲[faint] h := by unfold bell; ugrow [p]

lemma bell_lower (h x : Hy ℝ) (k : x ≲[faint] h) : 1 ≲[faint] bell h x := by
  unfold bell; ugrow [k]

def stroke (h : ℝ) (m u : ℝ → ℝ) (t : ℝ) := m t * arcPot h (u t)
variable {t : Hy ℝ}

/-- If a square is paid by the weighted derivative `m u'` up to
an error of size `|u|+w`, we detect it on a stripe where `|u|` costs
`R*w`. Use the potential `m (A ∘ u)`, with `A'` a bell on that scale.
The potential is small and its derivative is nearly nonnegative.
The payment may have an activation factor `B`, only required to be
large in the region of interest. -/
lemma spike (p : Ev (0 < R)) (q : Ev (0 < w)) (r : R ≲[faint] 1)
    {m u : Hy (ℝ → ℝ)} {dm du B θ E : Hy ℝ} {on : Prop}
    (m' : Ev (HasDerivAt m dm t)) (u' : Ev (HasDerivAt u du t))
    (a : m t ≲[faint] 1) (d : dm ≲[faint] 1/R) (b : Ev (0 ≤ B))
    (e : E ≲[faint] |u t| + w)
    (pay : Ev (B * θ^2 ≤ m t * du + E))
    (high : on → 1 ≲[faint] B ∧ u t ≲[faint] R*w) :
    Spike R w (stroke (R*w) m u) t on θ := by
  have s := pot_price (R*w) (u t)
  let D : Hy ℝ := bell (R*w) (u t)
  have db : Ev (0 < D) := .of_forall (bell_pos ..)
  have de : D * E ≲[faint] w := by
    unfold D
    ugrow [e,bell_mul (R*w) (u t) (filter_all _ => mul_pos ¡p ¡q),
      bell_le (R*w) (u t), r]
  let f : Hy (ℝ → ℝ) := stroke (R*w) m u
  have df : Ev (HasDerivAt f (dm * arcPot (R*w) (u t) + m t * (D*du)) t) :=
    filter_all _ => (¡m').mul ((arcPot_deriv (mul_pos ¡p ¡q).ne' _).comp t ¡u')
  let v : Hy ℝ := D * E - dm * arcPot (R*w) (u t)
  have ve : v ≲[faint] w := by unfold v; ugrow [de,d,s]
  have lo : Ev (0 ≤ D*B*θ^2 ∧ D*B*θ^2 ≤ deriv f t + v) := by
    filter_upwards [df,db,b,pay] with _ h db b k
    refine ⟨by positivity, ?_⟩
    rw [h.deriv]; unfold v
    linarith only [mul_le_mul_of_nonneg_left k db.le]
  refine ⟨⟨a.mul_left s, df.mono (·.differentiableAt), ?_⟩, ?_⟩
  · have i : Ev (0 ≤ max 0 (-deriv f t) ∧ max 0 (-deriv f t) ≤ |v|) :=
      filter_all _ => ⟨le_max_left .., max_le (abs_nonneg _) (by linarith [¡lo,le_abs_self v])⟩
    ugrow [i,ve]
  intro k; obtain ⟨x,y⟩ := high k
  have db' : 1 ≲[faint] D := bell_lower _ _ y
  ugrow [lo,x,db',ve,q]

lemma spike_null {on : Prop} {θ : Hy ℝ} (off : ¬on) (e : Ev (f =ᶠ[𝓝 t] 0)) :
    Spike R w f t on θ where
  angle k := (off k).elim
  price := (Budget.Bound.of_ev_eq (e.mono (·.eq_of_nhds))).trans .zero
  diff := e.mono fun e => (differentiableAt_const 0).congr_of_eventuallyEq e
  neg := by
    refine (Budget.Bound.of_ev_eq ?_).trans .zero
    filter_upwards [e] with _ e; simp [e.deriv_eq]

end

section

open Filter Topology Ultra Gauge Years RM Leak Leak.Rays
open scoped ContDiff

open Front Action

/-! ### Capture at polar stripe -/

structure Course (y : ℝ → ESU) (n : ℝ → V 4) : Prop where
  cont : Continuous y
  deriv (t : ℝ) {f : ESU → ℝ} (h : CmAt ESU 1 f (y t)) :
    HasDerivAt (f ∘ y) (n t ⬝ᵥ fun i => Ederiv i f (y t)) t

variable [Request] [Design] [Scene] {c : Hy ESU} {R δ Q t : Hy ℝ} {a : Sense}

structure CourseOK (y : Hy (ℝ → ESU)) (n : Hy (ℝ → V 4)) : Prop where
  course : Ev (Course y n)
  price (t : Hy ℝ) : ‖n t‖ ≲[faint] 1

def along (y : ℝ → ESU) (n : ℝ → V 4) (f : ESU → ℝ) (t : ℝ) :=
  n t ⬝ᵥ fun i => Ederiv i f (y t)

variable {y : Hy (ℝ → ESU)} {n : Hy (ℝ → V 4)} {f : Hy (ESU → ℝ)}

lemma CourseOK.step (h : CourseOK y n) {S A : Hy ℝ} (i : Ink faint S 1 A f (y t)) :
    Ev (HasDerivAt (f ∘ y) (along y n f t) t) ∧ along y n f t ≲[faint] A/S :=
  ⟨filter_all _ => (¡h.course).deriv _ ¡i.cm,
    by
      unfold along dotProduct
      apply softer
      intro j
      have k : Ev (‖n t j‖ ≤ ‖n t‖) := .of_forall (norm_le_pi_norm _ _)
      ugrow [k,h.price t,(i.deriv j (m := 0) (by simp)).val]⟩

def plume [Period] (c : ESU) (R : ℝ) (a : Sense) (z : ESU) : ℝ :=
  awning.wash c R z * cu a z

variable [Stripe] {z : Hy ESU}

lemma cu_price (a : Sense) (z : Hy ESU) : cu a z ≲[faint] 1 := by
  have k : Ev (su a z ^ 2 + cu a z ^ 2 = 1) := .of_forall (Stripe.su_sq ..)
  ugrow [k]

lemma Compass.plume_ink (h : Compass c R δ Q) (near : Near c R z) (a : Sense) :
    Ink faint R 1 1 (plume c R a) z := by
  have i : Ink faint R 1 1 (cu a) z :=
    .first ((h.pole near).mono fun k => (Stripe.cm a k).2.1.one)
      (cu_price a z).abs
      (fun j => (stripe_deriv_price (h.pole near) a j).2.trans (by ugrow [h.top,h.posR]))
  exact ((((awning.ink h.posR (h.edge.mono Rays.Edge.top) c z).lesser (by simp)).smul i).trans
    (by ugrow []))

lemma Space.plume_one (h : Space c R δ Q) (on : Ev (mask c R δ a z ≠ 0)) :
    1 ≲[faint] plume c R a z * cu a z ∧ su a z ≲[faint] R*δ^8 := by
  obtain ⟨_,i,j⟩ := h.mask_site on
  unfold pitch at j
  have k : Ev (su a z ^ 2 + cu a z ^ 2 = 1) := .of_forall (Stripe.su_sq ..)
  unfold plume
  constructor
  · ugrow [k,i,j,h.top,h.small,strict_N]
  · ugrow [j]

omit [Request] [Design] [Scene] in
lemma plume_cross [Period] (c : ESU) (R : ℝ) {y : ℝ → ESU} {n : ℝ → V 4} {a : Sense} {t θ : ℝ}
    (p : 0 < axis (y t))
    (k : θ^2 / 10 ≤ vecT 1 (-nun a (y t)) ⬝ᵥ n t + |su a (y t)|) :
    let m := plume c R a (y t)
    let A := m * cu a (y t)
    0 ≤ A ∧ A / 10 * θ^2 ≤ m * along y n (su a) t + A * |su a (y t)| := by
  intro m A
  have h : 0 ≤ A := by
    dsimp [A,m,plume]
    rw [mul_assoc]
    exact mul_nonneg (awning.nonneg ..) (mul_self_nonneg _)
  have e : along y n (su a) t = cu a (y t) * (vecT 1 (-nun a (y t)) ⬝ᵥ n t) := by
    unfold along
    rw [dotProduct_comm]
    simp only [dotProduct,(Stripe.deriv a p _).1,Finset.mul_sum,mul_assoc]
  refine ⟨h, ?_⟩
  rw [e,← mul_assoc]
  change _ ≤ A * _ + _
  linarith only [mul_le_mul_of_nonneg_left k h]

lemma sweep (h : Compass c R δ Q) (hy : CourseOK y n) {θ : Hy ℝ}
    (cross : Ev (0 < axis (y t) → θ^2 / 10 ≤ vecT 1 (-nun a (y t)) ⬝ᵥ n t + |su a (y t)|)) :
    Spike R (δ^8) (stroke (R*δ^8) (plume c R a ∘ y) (su a ∘ y)) t
      (Ev (mask c R δ a (y t) ≠ 0)) θ := by
  by_cases near : Near c R (y t)
  swap
  · refine spike_null (fun on => near (h.mask_site on).1) ?_
    filter_upwards [hy.course, awning.away h.posR near] with _ g k
    filter_upwards [g.cont.continuousAt.eventually k] with u e
    simp [stroke,plume,e]
  have i := h.plume_ink near a
  obtain ⟨d,j⟩ := hy.step i
  have p := h.pole near
  let A : Hy ℝ := plume c R a (y t) * cu a (y t)
  have k : Ev (0 ≤ A) := filter_all _ => (plume_cross c R ¡p ((¡cross) ¡p)).1
  refine spike h.posR (h.pos.mono (fun p => pow_pos p _)) h.top d
    (du := along y n (su a) t) (filter_all _ =>
      (¡hy.course).deriv _ (Stripe.cm a ¡p).1.one) ?_ j
    (B := A/10) (filter_all _ => div_nonneg ¡k (by norm_num))
    (E := A*|su a (y t)|) ?_
    (filter_all _ => (plume_cross c R ¡p ((¡cross) ¡p)).2) ?_
  · simp only [Function.comp_apply]; ugrow [i.val]
  · simp only [Function.comp_apply,A]
    ugrow [i.val,cu_price a (y t)]
  intro on
  obtain ⟨k,e⟩ := h.plume_one on
  unfold A; exact ⟨by ugrow [k],e⟩

end

open Filter Topology Ultra Gauge Years RM Leak Leak.Rays
open scoped ContDiff

open Front Action

section
variable [RakePt] {p R u : ℝ}

abbrev trail (s : Sense) (j : Letter p R u) (t : ℝ) := (rake p R u).site t s j
abbrev stalk (s : Sense) (j : Letter p R u) (t : ℝ) := (rake p R u).freq t s j

def face (s : Sense) (j : Letter p R u) (t : ℝ) : V 3 :=
  s.val • dir (stalk s j t)

def velocity [StagePt] (s : Sense) (j : Letter p R u) (t : ℝ) :=
  rootRay (bothMetric (trail s j t)) s (stalk s j t)

end

variable [Request] [Design] [Scene] [RakeData] [Stage]

class Trails : Prop where
  ok {p R : Hy ℝ} (sc : RakeScale p R) (u : Hy ℝ) (s : Sense) (j : HLetter p R u) :
    CourseOK (trail s j) (velocity s j)

variable {c : Hy ESU} {p R δ Q : Hy ℝ}

lemma Compass.vine [Trails] [LabelAPI] [Stripe] [RayShape]
    (h : Compass c R δ Q) (a : Sense) (sc : RakeScale p R) (u : Hy ℝ)
    (s : Sense) (j : HLetter p R u) :
    Major (postvol R u) fun t z =>
      Ev (Edge.mask c R δ a (trail s j t) ≠ 0) →
        ‖face s j t - nun a (trail s j t)‖ ≲[faint] √R * δ^4 * z := by
  have hy := Trails.ok sc u s j
  have k := spike_vine h.posR (h.pos.mono fun p => pow_pos p 8) u
    (θ := fun t => ‖face s j t - nun a (trail s j t)‖)
    (on := fun t => Ev (Edge.mask c R δ a (trail s j t) ≠ 0))
    (fun t => sweep h hy (filter_all _ => fun p =>
      (¡RayShape.align).cross _ p a s _ ((¡(LabelAPI.labels sc u)).freq_ne _ s j)))
  majorize [k] with t z ht
  intro e
  exact (ht.2 e).trans (by ugrow [h.posR])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Edge
