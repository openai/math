module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Feel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Recur.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNStrongExtension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Construction on a tuned cycle (Nf)

This file proves the cyclic recurrence theorem (see the contract in
`Feel` and the data definitions in `Bank`). We use the abstract
recurrence theorem and the extension prepared earlier.
-/

/-!
# The return on the center

We use the global extension, with its abstract recurrence estimates.
Through a single period:

* Bound derivatives: each scalar update on the center is identity plus
  a small increment (through three derivatives).
* Detect the quadratic drop. Use a longitudinal measuring stick on the
  graph of central solutions at each corner: displacement against
  the tuned contact form, divided by the partial multiplier. As we
  go from corner to corner this quantity drops, by a sum of two
  Taylor losses (cf. the itinerary barriers). Near zero the drop
  has order precisely ε times the square of longitudinal displacement.
  Sum these drops at arbitrary infinitesimal scale (so in particular
  the unit slope on return is exact).

Together, these give longitudinal estimates on the center including
the strict curvature bound on return.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Loop

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped RealArith Ultra.Grow

open Code Hb Recur Set Filter Ultra
open scoped Matrix Topology ContDiff FastInstances FastInstances.Normed

/-- Parameters used in the extension and abstract recurrence estimates. -/
structure Spec where
  b : Clips
  K : ℝ
  δ : ℝ
  C : ℝ
  σ : ℝ
  D : ℝ
  K_one : 1 ≤ K
  C_one : 1 ≤ C
  law : Recur.Law K δ C σ

section
variable (W : Loop) (P : Spec)

abbrev o := W.ops P.b

structure Running : Prop extends W.Ready P.b P.K where
  small : P.K * W.ε ≤ P.δ
  reg : (W.o P).Reg P.D
  label (s i z) : ‖z.2‖ ≤ P.b.big.r →
    ‖fderiv ℝ ((W.o P).label s i) z - ContinuousLinearMap.fst ℝ ℝ (V 2)‖ ≤ 1/2

structure Live (W : Hy Loop) (P : Spec) : Prop extends Feels W where
  running : Ev (W.Running P)

theorem Family.launch [Recur.API] {A : Hy (Set Loop)} (h : Family A) :
    ∃ P : Spec, ∀ W : Hy Loop, Ev (W ∈ A) → Live W P := by
  obtain ⟨b,K,hK,hr⟩ := h.ready
  obtain ⟨δ,hδ,C,hC,σ,_,law⟩ := API.law hK
  obtain ⟨D,hD⟩ := law.reg K
  obtain ⟨γ,hγ,hlabel⟩ := law.label K b.big.r (by norm_num : (0:ℝ) < 1/2)
  refine ⟨⟨b,K,δ,C,σ,D,hK,hC,law⟩, fun W hw => ⟨h W hw, ?_⟩⟩
  have hs : Ev (K * W.ε ≤ δ) := by ugrow [(h W hw).small,hδ]
  have hs' : Ev (K * W.ε ≤ γ) := by ugrow [(h W hw).small,hγ]
  filter_upwards [hr W hw,hs,hs'] with _ r s s'
  exact ⟨r,s,hD (r.strong s) r.high,hlabel (r.strong s) r.high s'⟩

/-! ## Center and local center -/

/-- Throughgoing longitude (at corner `i`, anchored at 0). -/
def lon (i : ℤ) (t : ℝ) := ((W.o P).center 0 i t).1

/-- Local center, with longitude anchored at `i`. -/
abbrev hub (i : ℤ) := (W.o P).center i i

/-- Edge from `i` to `i+1`, in local center coordinates. -/
def rod (i : ℤ) (t : ℝ) : Edge :=
  (W.hub P i t, ((W.o P).center i (i+1) t).2)

def inc (i : ℤ) (t : ℝ) := (W.o P).F i (W.rod P i t)

end

namespace Running
variable {W : Loop} {P : Spec} (h : W.Running P)
include h

theorem strong : (W.o P).Strong P.K P.δ (P.K * W.ε) :=
  h.toReady.strong h.small

theorem core : (W.o P).Core P.K P.C P.σ (P.K * W.ε) :=
  P.law.core h.strong

theorem center_zero (k i) : (W.o P).center k i 0 = 0 :=
  h.core.center_eq (h.sol_zero _) k i

theorem lon_zero (i) : W.lon P i 0 = 0 :=
  congrArg Prod.fst (h.center_zero 0 i)

theorem lon_self : W.lon P 0 = id :=
  funext (h.core.center_self 0)

theorem lon_strict (i) : StrictMono (W.lon P i) :=
  h.core.increasing 0 i

theorem lon_onto (i) : Function.Surjective (W.lon P i) :=
  fun t => ⟨_, (congrArg Prod.fst (h.core.center_comp i 0 i t)).trans (h.core.center_self i t)⟩

theorem hub_fst (i t) : (W.hub P i t).1 = t := h.core.center_self i t

theorem hub_zero (i) : W.hub P i 0 = 0 := h.center_zero i i

theorem rod_zero (i) : W.rod P i 0 = 0 := by
  rw [rod,h.hub_zero,h.center_zero]; rfl

theorem move (i j t) : (W.o P).center i j (W.lon P i t) = W.hub P j (W.lon P j t) :=
  (h.core.center_comp 0 i j t).trans (h.core.center_comp 0 j j t).symm

theorem hub_periodic : Function.Periodic (W.hub P) W.s.N :=
  fun i => h.core.center_shift h.core (h.shift _) i i

theorem lon_step (i) :
    W.lon P (i+1) = W.lon P i + W.inc P i ∘ W.lon P i := by
  funext t
  have hs := (h.core.center_sol i (W.lon P i t)).step (mem_univ i) (mem_univ _)
  rw [h.core.center_self] at hs
  conv_lhs at hs => rw [h.move,h.hub_fst]
  exact hs

theorem lon_cd (i) : ContDiff ℝ 3 (W.lon P i) := (h.reg.center_cd _ _).fst

theorem rod_cd (i) : ContDiff ℝ 3 (W.rod P i) :=
  (h.reg.center_cd _ _).prodMk (h.reg.center_cd _ _).snd

theorem hub_lip (i t u) : ‖W.hub P i t - W.hub P i u‖ ≤ P.C * |t-u| :=
  h.core.center_lip (by rw [abs_le]; omega) t u

theorem rod_size (i t) : ‖W.rod P i t‖ ≤ P.C * |t| := by
  have hh j (hj : |j-i| ≤ 2) : ‖(W.o P).center i j t‖ ≤ P.C * |t| := by
    simpa only [h.center_zero,sub_zero] using h.core.center_lip hj t 0
  exact max_le (hh i (by rw [abs_le]; omega)) ((norm_snd_le ((W.o P).center i _ t)).trans (hh (i+1) (by rw [abs_le]; omega)))

end Running

/-! ## Derivatives along one period -/

def Spec.M (P : Spec) := 6 * P.K * (max 1 P.D)^3

theorem Spec.M_nonneg (P : Spec) : 0 ≤ P.M := by
  have := zero_le_one.trans P.K_one
  unfold M; positivity

namespace Running
variable {W : Loop} {P : Spec} (h : W.Running P)
include h

theorem rod_jet (i t) (k : ℕ) (hk : k ∈ Icc 1 3) :
    ‖iteratedFDeriv ℝ k (W.rod P i) t‖ ≤ P.D := by
  have hk' : (k : WithTop ℕ∞) ≤ 3 := Nat.cast_le.mpr hk.2
  have ha := (h.reg.center_cd i i).contDiffAt (x := t)
  have hb := (h.reg.center_cd i (i+1)).contDiffAt (x := t)
  unfold rod hub
  rw [iteratedFDeriv_prodMk ha hb.snd hk', ContinuousMultilinearMap.opNorm_prod]
  refine max_le (h.reg.center_jet (by simp) t k hk) ?_
  have he := congrArg norm (iteratedFDeriv_prodMk hb.fst hb.snd hk')
  rw [ContinuousMultilinearMap.opNorm_prod] at he
  exact le_trans (le_max_right ..) (he.ge.trans (h.reg.center_jet (by rw [abs_le]; omega) t k hk))

theorem inc_jet (i t) : BoundAt 3 (P.M * W.ε) (W.inc P i) t := by
  have hg := h.F i (W.rod P i t)
  have hd : ContDiffAt ℝ 3 ((W.o P).F i) (W.rod P i t) := hg.cd.of_le (by decide)
  have hf := (h.rod_cd i).contDiffAt (x := t)
  refine ⟨hd.comp t hf, (jnorm_comp' (k := 3) hd hf (le_max_left 1 P.D) ?_).trans ?_⟩
  · intro j hj hj'
    exact ((h.rod_jet i t j ⟨hj,hj'⟩).trans (le_max_right ..)).trans
      (le_self_pow₀ (le_max_left ..) (by omega))
  · rw [show P.M * W.ε = 6 * (P.K * W.ε) * (max 1 P.D)^3 by unfold Spec.M; rarith,
      show ((3:ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial]]
    gcongr
    exact (jnorm_mono (by decide : 3 ≤ 4)).trans hg.jet

end Running

private theorem jet_step {f g : ℝ → ℝ} {x A D : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hf : ContDiffAt ℝ 3 f x) (hg : BoundAt 3 A g (f x))
    (hb : ∀ k ∈ Icc (1:ℕ) 3, ‖iteratedFDeriv ℝ k f x‖ ≤ D^k)
    (k : ℕ) (hk : k ∈ Icc 1 3) :
    ‖iteratedFDeriv ℝ k (f + g ∘ f) x‖ ≤ (D * Real.exp (6*A))^k := by
  have hk' : (k : WithTop ℕ∞) ≤ 3 := Nat.cast_le.mpr hk.2
  have hh := norm_iteratedFDeriv_comp_le_at (hg.cd.of_le hk') (hf.of_le hk')
    (fun _ hj => (iteratedFDeriv_le_jnorm (hj.trans hk.2)).trans hg.jet)
    (fun _ hj hj' => hb _ ⟨hj,hj'.trans hk.2⟩)
  rw [iteratedFDeriv_add_apply (hf.of_le hk') ((hg.cd.comp x hf).of_le hk'), mul_pow]
  apply ((norm_add_le ..).trans (add_le_add (hb k hk) hh)).trans
  rw [add_comm, ← add_one_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hD _)
  apply le_trans _ ((Real.add_one_le_exp (6*A)).trans
    (le_self_pow₀ (Real.one_le_exp (by positivity)) (by have := hk.1; omega)))
  gcongr
  exact_mod_cast Nat.factorial_le hk.2

def rate (W : Loop) (P : Spec) (i : ℤ) := Real.exp (6*(P.M*W.ε) * i)

namespace Running
variable {W : Loop} {P : Spec} (h : W.Running P)
include h

theorem lon_jet (t) {i : ℤ} (hi : 0 ≤ i) :
    ∀ k ∈ Icc (1:ℕ) 3, ‖iteratedFDeriv ℝ k (W.lon P i) t‖ ≤ W.rate P i ^ k := by
  induction i using Int.inductionOn' (b := 0) with
  | zero =>
    intro k hk
    rw [h.lon_self, rate, Int.cast_zero, mul_zero, Real.exp_zero, one_pow]
    obtain _|k := k
    · cases hk.1
    by_cases he : k = 0
    · subst k; rw [norm_iteratedFDeriv_one]; simp
    · rw [iteratedFDeriv_succ_eq_comp_right]
      simp [iteratedFDeriv_const_of_ne he]
  | succ i hi' ih =>
    have he : W.rate P (i+1) = W.rate P i * Real.exp (6*(P.M*W.ε)) := by
      unfold rate
      rw [Int.cast_add, Int.cast_one, mul_add, mul_one, Real.exp_add]
    rw [he,h.lon_step]
    exact jet_step (mul_nonneg P.M_nonneg h.ε_pos.le) (Real.exp_pos _).le
      (h.lon_cd i).contDiffAt (h.inc_jet _ _) (ih hi')
  | pred => omega

theorem lon_size {i : ℤ} (hi : 0 ≤ i) (t) :
    |W.lon P i t| ≤ W.rate P i * |t| := by
  nth_rw 1 [← sub_zero (W.lon P i t), ← h.lon_zero i]
  conv_rhs => rw [← sub_zero t]
  apply convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => (h.lon_cd i).differentiable (by decide) _) _ (mem_univ _) (mem_univ _)
  intro u _
  simpa only [pow_one,norm_iteratedFDeriv_one] using h.lon_jet u hi 1 (by decide)

end Running

/-- Index on a single period, including both end vertices. -/
abbrev Lap (W : Hy Loop) (i : Hy ℤ) := Ev (i ∈ Icc 0 W.s.N)

namespace Live
variable {W : Hy Loop} {P : Spec} (h : Live W P)
include h

theorem last : Lap W W.s.N := h.tuned.mono fun t => right_mem_Icc.mpr t.N_pos.le

variable {i : Hy ℤ}

theorem rate_bd (hi : Lap W i) : W.rate P i ≲ 1 := by
  have hb : Int.cast i ≲ Int.cast W.s.N :=
    Bound.of_le (hi.mono fun a => Int.cast_nonneg a.1)
      (hi.mono fun a => Int.cast_le.mpr a.2)
  unfold rate
  have ha : 6*(P.M*W.ε) * Int.cast i ≲ 1 := by ugrow [hb,h.length]
  obtain ⟨C,_,hc⟩ := ha
  simp only [abs_one,mul_one] at hc
  refine ⟨_,Real.exp_pos C,hc.mono fun a => ?_⟩
  rw [abs_one,mul_one,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans a)

theorem lon_size (hi : Lap W i) (t : Hy ℝ) :
    W.lon P i t ≲ t := by
  have hb : Ev (|W.lon P i t| ≤ W.rate P i * |t|) := by
    filter_upwards [h.running,hi] with _ r a using r.lon_size a.1 t
  ugrow [hb,h.rate_bd hi]

end Live

theorem jet_of_high {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {B : Hy ℝ} {f : Hy (E → F)} {x : Hy E}
    (hv : ‖f x‖ ≲ 1) (hb : B ≲ 1) (hd : Ev (ContDiffAt ℝ k f x ∧
      ∀ j ∈ Icc (1:ℕ) k, ‖iteratedFDeriv ℝ j f x‖ ≤ B)) :
    JetAt.FiniteJet k 1 f x := by
  apply JetAt.of_bound (Budget.bound_base.mpr (hv.add hb.abs))
  filter_upwards [hd] with _ d
  refine ⟨d.1, jnorm_le_iff.mpr fun j hj => ?_⟩
  rcases j with _|j
  · rw [norm_iteratedFDeriv_zero]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · exact (d.2 _ ⟨Nat.succ_pos _,hj⟩).trans
      ((le_abs_self _).trans (le_add_of_nonneg_left (norm_nonneg _)))

namespace Live
variable {W : Hy Loop} {P : Spec} (h : Live W P)
include h

variable {i : Hy ℤ}

theorem lon_jet (hi : Lap W i) {t : Hy ℝ} (ht : t ≲ 1) :
    JetAt.FiniteJet 3 1 (W.lon P i) t := by
  apply jet_of_high ((h.lon_size hi t).abs.trans ht) (B := W.rate P i ^ 3)
  · ugrow [h.rate_bd hi]
  filter_upwards [h.running,hi] with _ r a
  have hr : 1 ≤ W.rate P i := Real.one_le_exp (mul_nonneg
    (mul_nonneg (by norm_num) (mul_nonneg P.M_nonneg r.ε_pos.le)) (Int.cast_nonneg a.1))
  exact ⟨(r.lon_cd i).contDiffAt,
    fun k hk => (r.lon_jet t a.1 k hk).trans (pow_le_pow_right₀ hr hk.2)⟩

theorem rod_size (i : Hy ℤ) (t : Hy ℝ) : ‖W.rod P i t‖ ≲ t :=
  ⟨P.C,lt_of_lt_of_le zero_lt_one P.C_one, h.running.mono fun r =>
    (abs_of_nonneg (norm_nonneg _)).le.trans (r.rod_size i t)⟩

theorem rod_jet (i : Hy ℤ) {t : Hy ℝ} (ht : t ≲ 1) :
    JetAt.FiniteJet 3 1 (W.rod P i) t :=
  jet_of_high ((h.rod_size i t).trans ht) (.const P.D)
    (h.running.mono fun r => ⟨(r.rod_cd i).contDiffAt,r.rod_jet i t⟩)

theorem hub_size (i : Hy ℤ) (t : Hy ℝ) : ‖W.hub P i t‖ ≐ t := by
  have he : Ev ((W.rod P i t).1.1 = t) :=
    h.running.mono fun r => r.hub_fst i t
  change ‖(W.rod P i t).1‖ ≐ t
  vgrow [he,h.rod_size i t]

end Live

/-! ## Longitudinal measuring stick and exact loss identity -/

section
variable (W : Loop)

/-- Incoming angle on reference solution. -/
def angle (i : ℤ) := (W.rcv (i-1) (W.c (i-1))).2

def mark (i : ℤ) (z : Q) := (z.1 - W.angle i ⬝ᵥ z.2) / W.m i

def gauge (P : Spec) (i : ℤ) (t : ℝ) := W.mark i (W.hub P i t)

end

namespace Tuned
variable {W : Loop} (h : W.Tuned)
include h

theorem mark_periodic : Function.Periodic W.mark W.s.N := by
  intro i
  have hc : Function.Periodic W.c W.s.N :=
    fun j => (W.cast_zero _).symm.trans
      ((congrFun (h.cast_periodic j) 0).trans (W.cast_zero _))
  funext z
  unfold mark angle m rcv
  rw [show i+W.s.N-1 = i-1+W.s.N by omega,h.e_periodic (i-1),hc (i-1),Int.add_emod_right]

theorem angle_small (i) : ‖W.angle i‖ ≤ W.ε^100 :=
  (h.leg_est _ (h.fit_ref _).1).land_small

private theorem jump (i : ℤ) (z : Q) {q : Ends}
    (hd : q.1 = step (W.T (W.t i)) (W.incoming i z)) :
    pair (W.snd i (W.c i)) (q - W.c i) =
      W.bend (W.t i) * (z.1 - W.angle i ⬝ᵥ z.2) -
        W.ε * loss (W.g i) (W.n i) (W.incoming i z) := by
  have hm := (W.join (h.paired (i-1))).match_angle
  rw [h.arrival,sub_add_cancel] at hm
  have hc : (W.c i).1 = step (W.T (W.t i)) (W.n i) := rfl
  rw [Strings.bend, angle, ← (mismatch_zero_iff _).mp hm z,
    ← h.jump_loss, pair, Prod.fst_sub, hd,hc]
  simp only [step, loss, incoming, Prod.fst_sub, Prod.snd_sub, Prod.snd_add,
    add_sub_cancel_left]
  rarith

private theorem bridge (i : ℤ) (z : Q) {q : Ends}
    (ha : W.p i q = W.incoming (i+1) z) :
    z.1 - W.angle (i+1) ⬝ᵥ z.2 =
      W.stretch (W.t i) * pair (W.snd i (W.c i)) (q - W.c i) -
        loss (W.e i) (W.c i) q := by
  have hc : W.p i (W.c i) = W.n (i+1) := h.arrival i
  rw [angle,add_sub_cancel_right, Strings.stretch,
    ← leg_formula (h.lu_pos (h.leg i) (h.fit_ref i).1).ne',
    show z = W.p i q - W.p i (W.c i) by rw [ha,hc,incoming,add_sub_cancel_left]]
  simp only [p, rcv, land_fst, Prod.fst_sub, Prod.snd_sub, loss]
  rarith

theorem drop (i : ℤ) (z z' : Q) {q : Ends}
    (hd : q.1 = step (W.T (W.t i)) (W.incoming i z))
    (ha : W.p i q = W.incoming (i+1) z') :
    (W.mark i z - W.mark (i+1) z') * W.m (i+1) =
      W.stretch (W.t i) * W.ε * loss (W.g i) (W.n i) (W.incoming i z) +
        loss (W.e i) (W.c i) q := by
  rw [mark, mark, sub_mul, div_mul_cancel₀ _ (W.m_pos _).ne', h.m_next i,
    ← mul_assoc, div_mul_cancel₀ _ (W.m_pos _).ne',
    h.bridge i z' ha, h.jump i z hd]
  rarith

end Tuned

namespace Running
variable {W : Loop} {P : Spec} (h : W.Running P)
include h

theorem gauge_periodic : Function.Periodic (W.gauge P) W.s.N := by
  intro i; funext t
  unfold gauge
  rw [h.hub_periodic i,h.mark_periodic i]

theorem gauge_zero (i) : W.gauge P i 0 = 0 := by
  rw [gauge,h.hub_zero]; simp [mark]

theorem gauge_inc (i t u) :
    |(W.gauge P i t - W.gauge P i u) * W.m i - (t-u)| ≤
      2 * W.ε^100 * (P.C * |t-u|) := by
  rw [gauge,gauge,mark,mark,h.hub_fst,h.hub_fst, ← sub_div, div_mul_cancel₀ _ (W.m_pos _).ne',
    sub_sub_sub_comm t, ← dotProduct_sub, ← Prod.snd_sub, sub_right_comm,
    sub_self, zero_sub, abs_neg]
  apply (small_dot ..).trans
  gcongr
  · apply h.angle_small
  · exact (norm_snd_le _).trans (h.hub_lip i t u)

theorem arrive (i t) (hb : ‖W.rod P i (W.lon P i t)‖ ≤ P.b.big.r) :
    W.p i (W.castEdge i (W.rod P i (W.lon P i t))) =
      W.incoming (i+1) (W.hub P (i+1) (W.lon P (i+1) t)) := by
  rw [← h.move i (i+1)]
  exact W.arrival P.b hb
    ((h.core.center_sol i (W.lon P i t)).step (mem_univ i) (mem_univ _))

end Running

namespace Live
variable {W : Hy Loop} {P : Spec} (h : Live W P)
include h

theorem gauge_inc (i : Hy ℤ) (t u : Hy ℝ) :
    W.gauge P i t - W.gauge P i u - (t-u) ≺₀ t-u := by
  let x : Hy ℝ := W.gauge P i t - W.gauge P i u
  let y : Hy ℝ := t-u
  have hb : Ev (|x * W.m i - y| ≤ 2 * W.ε^100 * (P.C * |y|)) :=
    h.running.mono fun r => r.gauge_inc i t u
  have hx : x ≲ y := by ugrow [hb,h.small,(h.m_close i).same]
  have hd : x * W.m i - x ≺₀ y := by
    simp only [← mul_sub_one]
    ugrow [hx,(h.m_close i).tiny]
  change x-y ≺₀ y
  have hz : x * W.m i - y ≺₀ y := by ugrow [hb,h.small]
  simpa only [sub_sub_sub_cancel_left] using hz.sub hd

theorem gauge_close (i : Hy ℤ) (t : Hy ℝ) : W.gauge P i t - t ≺₀ t := by
  have hz : Ev (W.gauge P i 0 = 0) := h.running.mono fun r => r.gauge_zero i
  have hb := h.gauge_inc i t 0
  simp only [sub_zero] at hb
  exact (Bound.of_ev_eq (hz.mono fun he => by rw [he,sub_zero])).trans_little hb

end Live

theorem jet_inc {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f : Hy (E → F)}
    (hf : ∀ z : Hy E, ‖z‖ ≲ 1 → JetAt.FiniteJet (k+1) 1 f z)
    {x y : Hy E} (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≲ 1) :
    ‖f x - f y‖ ≲ ‖x-y‖ := by
  obtain ⟨C,hC,h⟩ := uniform_jet (k+1)
    (fun z => z ∈ hull x y) (fun _ => 1) (fun _ => f) (fun z => z)
    (fun z hz => ⟨.of_forall zero_le_one, hf z (hull_bound hx hy hz)⟩)
  simp only [mul_one] at h
  refine ⟨C,hC,h.mono fun b => ?_⟩
  rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)]
  exact BoundAt.lipOn b (convex_hull ..) (hull_l ..) (hull_r ..)

namespace Feels
variable {W : Hy Loop} (h : Feels W)
include h

theorem cast_size (i : Hy ℤ) {e : Hy Edge} (he : ‖e‖ ≲ 1) :
    ‖W.castEdge i e - W.c i‖ ≲ ‖e‖ := by
  simpa only [cast_zero,sub_zero] using jet_inc (k := 3)
    (fun _ => h.cast_jet i) he (y := 0) (by vgrow [])

theorem leg_loss (i : Hy ℤ) {e : Hy Edge} (he : ‖e‖ ≲ 1) :
    loss (W.e i) (W.c i) (W.castEdge i e) ≲ W.ε^100 * ‖e‖^2 := by
  have hb : Ev (|loss (W.e i) (W.c i) (W.castEdge i e)| ≤
      W.ε^100 * ‖W.castEdge i e - W.c i‖^2) := by
    filter_upwards [h.tuned,h.within (h.cast_jet i he).size_base] with _ t hn
    exact t.leg_loss i (t.fit_ref i).1 hn
  ugrow [hb,h.cast_size i he]

theorem strict_loss (i : Hy ℤ) {z : Hy Q} (hz : ‖z‖ ≺ 1) :
    Ev (0 ≤ loss (W.g i) (W.n i) (W.incoming i z)) ∧
    loss (W.g i) (W.n i) (W.incoming i z) ≐ ‖z‖^2 := by
  obtain ⟨δ,c,hδ,hc,hd,_⟩ := (h.corner i).gap
  have hh : Ev (‖z‖ ≤ δ) := by ugrow [hz,hδ]
  have hb : Ev (c/2 * ‖z‖^2 ≤ loss (W.g i) (W.n i) (W.incoming i z)) := by
    filter_upwards [h.tuned,hd,hh] with _ t d hu
    have hv : Convex ℝ {v | ‖v - W.n i‖ ≤ δ} := by
      simpa [Metric.closedBall,dist_eq_norm] using convex_closedBall (W.n i) δ
    have he : W.incoming i z - W.n i = z := add_sub_cancel_left ..
    obtain ⟨p,hp,eq⟩ := loss_taylor hv
      (show ‖W.n i - W.n i‖ ≤ δ by rw [sub_self,norm_zero]; exact hδ.le)
      (show ‖W.incoming i z - W.n i‖ ≤ δ by rwa [he])
      (fun x _ => (t.cd_g i x).of_le (by decide))
    rw [eq,he]
    rarith [d p hp z]
  refine ⟨hb.mono (fun b => le_trans (by positivity) b), ?_, by ugrow [hb,hc]⟩
  simpa only [incoming, add_sub_cancel_left] using
    h.g_loss i (h.note i) (h.incoming_jet i hz.bound).size_base

theorem stretch_close (i : Hy ℤ) : Oneish (W.stretch (W.t i)) :=
  h.lu_close i (h.within (h.chord i))

end Feels

/-- The measuring stick along the throughgoing center. -/
def stick (W : Loop) (P : Spec) (t : ℝ) (i : ℤ) := W.gauge P i (W.lon P i t)

namespace Live
variable {W : Hy Loop} {P : Spec} (h : Live W P)
include h

variable {i : Hy ℤ} {t : Hy ℝ}

theorem drop (hu : W.lon P i t ≺ 1) :
    Ev (0 ≤ W.stick P t i - W.stick P t (i+1)) ∧
    W.stick P t i - W.stick P t (i+1) ≐ W.ε * W.lon P i t ^ 2 := by
  let u : Hy ℝ := W.lon P i t
  let e : Hy Edge := W.rod P i u
  let x : Hy ℝ := W.stick P t i - W.stick P t (i+1)
  let y : Hy ℝ := W.stretch (W.t i) * W.ε *
    loss (W.g i) (W.n i) (W.incoming i (W.hub P i u))
  change u ≺ 1 at hu
  have he : ‖e‖ ≲ u := h.rod_size i u
  have ha : Ev (‖e‖ ≤ P.b.big.r) := by ugrow [he,hu,P.b.big.pos]
  have herr : x * W.m (i+1) - y ≺₀ W.ε * u^2 := by
    have hd : Ev (x * W.m (i+1) - y = loss (W.e i) (W.c i) (W.castEdge i e)) := by
      filter_upwards [h.running,ha] with _ r hb
      exact sub_eq_of_eq_add' (r.drop i _ _ (by rfl) (r.arrive i t hb))
    ugrow [hd,h.leg_loss i (he.trans hu.bound),he,h.small]
  have hz := h.hub_size i u
  obtain ⟨hp,hs⟩ := h.strict_loss i (hz.1.trans_strict hu)
  have hys : y ≐ W.ε * u^2 := by unfold y; ugrow [hs,hz,(h.stretch_close i).same]
  have hyp : Ev (0 ≤ y) := by
    unfold y
    ugrow [hp,h.pos,(h.stretch_close i).high zero_lt_one]
  change Ev (0 ≤ x) ∧ x ≐ W.ε * u^2
  constructor <;> ugrow [herr,hyp,hys,(h.m_close (i+1)).tiny]

end Live

/-! ## Summing the drops -/

private theorem falls {n : ℤ} (hn : 0 ≤ n) (f : ℤ → ℝ) :
    ∃ i ∈ Icc (0:ℤ) n, n * (f i - f (i+1)) ≤ f 0 - f n := by
  rcases hn.eq_or_lt with e|hn
  · subst n
    exact ⟨0,⟨le_rfl,le_rfl⟩,by simp⟩
  by_contra! h
  let g (i : ℤ) := n * f i + i * (f 0 - f n)
  have ha : StrictAntiOn g (Icc 0 n) := by
    refine strictAntiOn_of_succ_lt ordConnected_Icc (fun i _ hi _ => ?_)
    simp only [g, Order.succ_eq_add_one,Int.cast_add,Int.cast_one]
    rarith [h i hi]
  have := ha (left_mem_Icc.mpr hn.le) (right_mem_Icc.mpr hn.le) hn
  simp only [g,Int.cast_zero] at this
  rarith [this]

namespace Live
variable {W : Hy Loop} {P : Spec} (h : Live W P)
include h

variable {i : Hy ℤ} {t : Hy ℝ}

omit h in
private theorem lower (hi : Lap W i) (f : Hy (ℤ → ℝ)) :
    ∃ j : Hy ℤ, Lap W j ∧ Ev (i * (f j - f (j+1)) ≤ f 0 - f i) := by
  obtain ⟨j,hj⟩ := ev_exists.mp (hi.mono fun a => falls a.1 f)
  refine ⟨j,?_,hj.right⟩
  filter_upwards [hi,hj.left] with _ a b using ⟨b.1,b.2.trans a.2⟩

omit h in
private theorem upper (hi : Lap W i) (f : Hy (ℤ → ℝ)) :
    ∃ j : Hy ℤ, Lap W j ∧ Ev (f 0 - f i ≤ i * (f j - f (j+1))) := by
  obtain ⟨j,hj,hb⟩ := lower hi (fun k => -f k)
  exact ⟨j,hj,hb.mono fun b => by rarith [b]⟩

theorem stick_early (t : Hy ℝ) : W.stick P t 0 - t ≺₀ t := by
  have he : Ev (W.stick P t 0 - t = W.gauge P 0 t - t) :=
    h.running.mono fun r => by rw [stick,r.lon_self, id_eq]
  exact (Bound.of_ev_eq he).trans_little (h.gauge_close 0 t)

theorem summed (hi : Lap W i) (ht : t ≺ 1) :
    W.stick P t 0 - W.stick P t i ≲ t^2 := by
  have h0 : Ev (0 ≤ W.stick P t 0 - W.stick P t i) := by
    obtain ⟨j,hj,hb⟩ := lower hi (W.stick P t)
    filter_upwards [hi,hb,(h.drop ((h.lon_size hj t).trans_strict ht)).1] with _ a b d
    exact (mul_nonneg (Int.cast_nonneg a.1) d).trans b
  obtain ⟨j,hj,hb⟩ := upper hi (W.stick P t)
  have hs := h.lon_size hj t
  have hi' : Int.cast i ≲ Int.cast W.s.N :=
    Bound.of_le (hi.mono fun a => Int.cast_nonneg a.1)
      (hi.mono fun a => Int.cast_le.mpr a.2)
  apply (Bound.of_le h0 hb).trans
  ugrow [hi',hs,(h.drop (hs.trans_strict ht)).2,h.length]

theorem lon_close (hi : Lap W i) (ht : t ≺ 1) :
    W.lon P i t - t ≺₀ t := by
  have hx : W.stick P t i - W.lon P i t ≺₀ t :=
    (h.gauge_close i _).trans_bound (h.lon_size hi t)
  have hy : W.stick P t 0 - W.stick P t i ≺₀ t := by ugrow [h.summed hi ht,ht]
  simpa using (((h.stick_early t).sub hy).sub hx)

theorem return_drop (ht : t ≺ 1) :
    Ev (0 ≤ t - W.lon P W.s.N t) ∧ t - W.lon P W.s.N t ≐ t^2 := by
  let x : Hy ℝ := W.stick P t 0 - W.stick P t W.s.N
  obtain ⟨j,hj,hb⟩ := lower h.last (W.stick P t)
  obtain ⟨hd,hs⟩ := h.drop ((h.lon_size hj t).trans_strict ht)
  have hp : Ev (0 ≤ W.s.N * (W.stick P t j - W.stick P t (j+1))) := by
    filter_upwards [hd,h.last] with _ d a using mul_nonneg (Int.cast_nonneg a.1) d
  have h0 : Ev (0 ≤ x) := by filter_upwards [hp,hb] with _ p b using p.trans b
  have hx : x ≐ t^2 := by
    refine ⟨h.summed h.last ht, Bound.trans ?_ (Bound.of_le hp hb)⟩
    ugrow [h.lon_close hj ht,hs,h.length]
  have he : x - (t - W.lon P W.s.N t) ≺₀ t - W.lon P W.s.N t := by
    apply (Bound.of_ev_eq ?_).trans_little (h.gauge_inc 0 t (W.lon P W.s.N t))
    filter_upwards [h.running] with _ r
    have he := r.gauge_periodic 0
    rw [zero_add] at he
    dsimp only [x,stick]
    rw [he,r.lon_self,id_eq]
  constructor <;> ugrow [hx,he,h0]

end Live

/-! ## Taylor consequences -/

private theorem scalar_taylor {f : ℝ → ℝ} (hd : ContDiff ℝ 3 f)
    (hz : f 0 = 0) (t : ℝ) :
    ∃ x, |x| ≤ |t| ∧
      (deriv f 0 - 1) * t + (t - f t) = -deriv (deriv f) x * t^2 / 2 := by
  obtain ⟨x,hx,he⟩ := loss_taylor (convex_Icc (-|t|) |t|)
    (abs_le.mp (show |(0:ℝ)| ≤ |t| by simp)) (abs_le.mp le_rfl)
    (fun _ _ => hd.contDiffAt.of_le (by decide))
  refine ⟨x,abs_le.mpr hx,?_⟩
  have h₁ := ((hd.fderiv_right (m := 1) (by decide)).differentiable
    (by decide) x).hasFDerivAt
  have hd₂ : deriv (deriv f) x = fderiv ℝ (fderiv ℝ f) x 1 1 :=
    (((ContinuousLinearMap.apply ℝ ℝ (1:ℝ)).hasFDerivAt.comp _ h₁).hasDerivAt).deriv
  rw [loss,hz,sub_zero] at he
  conv at he =>
    lhs; lhs; rhs; rw [← toSpanSingleton_deriv]
  conv at he =>
    rhs; rw [show t = t • (1:ℝ) by simp,map_smul, map_smul,
      smul_apply, ← hd₂]
  simp only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul] at he
  rarith [he]

theorem jet_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f : Hy (ℝ → F)} {x : Hy ℝ} (hf : JetAt.FiniteJet (k+1) 1 f x) :
    JetAt.FiniteJet k 1 (deriv f) x :=
  (JetAt.fderiv (k := k) hf).map (.apply ℝ F 1)

theorem jet_tiny {f : Hy (ℝ → ℝ)} {k : ℕ}
    (hf : ∀ z : Hy ℝ, z ≲ 1 → JetAt.FiniteJet (k+1) 1 f z)
    {t : Hy ℝ} (ht : t ≺ 1) :
    f t - f 0 ≺ 1 := by
  have hb := jet_inc (fun z hz => hf z (by ugrow [hz])) ht.bound.abs
    (y := 0) (by ugrow [])
  ugrow [hb,ht]

def bulge (W : Loop) (P : Spec) (i : ℤ) (t : ℝ) := -deriv (deriv (W.lon P i)) t

namespace Live
variable {W : Hy Loop} {P : Spec} (h : Live W P)
include h

variable {i : Hy ℤ} {t : Hy ℝ}

theorem bulge_jet (hi : Lap W i) (ht : t ≲ 1) :
    JetAt.FiniteJet 1 1 (W.bulge P i) t :=
  (jet_deriv (k := 1) (jet_deriv (h.lon_jet hi ht))).neg

theorem bulge_close (hi : Lap W i) (ht : t ≺ 1) :
    W.bulge P i t - W.bulge P i 0 ≺ 1 :=
  jet_tiny (k := 0) (fun _ => h.bulge_jet hi) ht

theorem taylor (hi : Lap W i) (ht : t ≺ 1) :
    ∃ x : Hy ℝ, x ≺ 1 ∧ W.bulge P i x ≲ 1 ∧
      Ev ((deriv (W.lon P i) 0 - 1) * t + (t - W.lon P i t) =
        W.bulge P i x * t^2 / 2) := by
  obtain ⟨x,hx⟩ := ev_exists.mp (h.running.mono fun r =>
    scalar_taylor (r.lon_cd i) (r.lon_zero i) t)
  have hs : x ≺ 1 := (Bound.of_abs_le hx.left).trans_strict ht
  exact ⟨x,hs,by ugrow [(h.bulge_jet hi hs.bound).size_base],hx.right⟩

theorem slope (hi : Lap W i) (ht : t ≺ 1) :
    Oneish (deriv (W.lon P i) t) := by
  obtain ⟨x,_,hx,he⟩ := h.taylor hi h.small
  have ha : deriv (W.lon P i) 0 - 1 ≺ 1 := by
    have hc : W.ε - W.lon P i W.ε ≺₀ W.ε :=
      (Bound.of_abs_le (.of_forall (abs_sub_comm ..).le)).trans_little (h.lon_close hi h.small)
    ugrow [hx,he,hc,h.pos,h.small]
  have hb := jet_tiny (k := 1) (fun _ hz => jet_deriv (h.lon_jet hi hz)) ht
  exact Oneish.of_tiny (by simpa using hb.add ha)

theorem linear : Ev (deriv (W.lon P W.s.N) 0 = 1) := by
  let a : Hy ℝ := deriv (W.lon P W.s.N) 0 - 1
  have ha : a ≺ 1 := (h.slope h.last (by ugrow [])).tiny
  have ht : a^2 ≺ 1 := by ugrow [ha]
  obtain ⟨x,_,hx,he⟩ := h.taylor h.last ht
  change Ev (a * _ + _ = _) at he
  have hz : Ev (a = 0) := by ugrow [ha,hx,he,(h.return_drop ht).2]
  exact hz.mono fun b => sub_eq_zero.mp b

theorem bulge_return (ht : t ≺ 1) :
    Ev (0 < W.bulge P W.s.N t) ∧ W.bulge P W.s.N t ≐ 1 := by
  obtain ⟨x,hx,_,he⟩ := h.taylor h.last h.small
  have hb : Ev (W.ε - W.lon P W.s.N W.ε = W.bulge P W.s.N x * W.ε^2 / 2) := by
    filter_upwards [he,h.linear] with _ e l
    rwa [l,sub_self,zero_mul,zero_add] at e
  have hd : W.bulge P W.s.N t - W.bulge P W.s.N x ≺ 1 := by
    simpa using (h.bulge_close h.last ht).sub (h.bulge_close h.last hx)
  obtain ⟨hp,hs⟩ := h.return_drop h.small
  constructor <;> ugrow [hb,hd,hp,hs,h.pos]

end Live
/-!
# The spindle

The center map, center edges and banks. We use each half-line
solution at a given outer vertex. Among such solutions we use a change
of coordinates: trade vertex longitude for the label of the center
shadow. Next we develop the exact theory:

* define the spindle;
* check periodicity, stitching under label shifts, and center identities;
* check dependence on parameters.

The estimates, including smallness to stay inside clip radii where
required for stitching, follow below.
-/

/-! ## Two ends of an edge -/

/-- Index of the outer end of edge `i`. -/
def outIndex (s : End) (i : ℤ) := match s with
  | .stable => i
  | .unstable => i+1

def inIndex (s : End) (i : ℤ) := match s with
  | .stable => i+1
  | .unstable => i

/-- Make an edge from outer and inner vertices. -/
def edge (s : End) (z w : Q) : Edge := match s with
  | .stable => (z,w.2)
  | .unstable => (w,z.2)

theorem edge_bound (s : End) {z w : Q} {R : ℝ}
    (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) : ‖edge s z w‖ ≤ R := by
  cases s
  · exact max_le hz ((norm_snd_le w).trans hw)
  · exact max_le hw ((norm_snd_le z).trans hz)

attribute [local simp] outIndex.eq_1 outIndex.eq_2 inIndex.eq_1 inIndex.eq_2

theorem in_tail (s i) : inIndex s i ∈ tail s (outIndex s i) := by
  cases s <;> simp [tail]

theorem in_near (s i) : |inIndex s i - outIndex s i| ≤ 2 := by
  cases s <;> simp only [inIndex,outIndex,abs_le] <;> omega

theorem out_add (s i d) : outIndex s (i+d) = outIndex s i + d := by
  cases s <;> simp only [outIndex]; omega

theorem in_add (s i d) : inIndex s (i+d) = inIndex s i + d := by
  cases s <;> simp only [inIndex]; omega

/-! ## Construction -/

section
variable (W : Loop) (P : Spec)

/-- Label change, fixing the transverse coordinate. -/
def turn (s : End) (k : ℤ) (z : Q) := ((W.o P).label s k z, z.2)

def untwist (s : End) (k : ℤ) := Function.invFun (W.turn P s k)

/-- Longitude target at the outer vertex. -/
def aim (s : End) (i : ℤ) := W.lon P (outIndex s (i % W.s.N))

/-- Longitude target at the inner vertex. -/
def goal (s : End) (i : ℤ) := W.lon P (inIndex s (i % W.s.N))

def next (s : End) (i : ℤ) := (W.o P).half s (outIndex s i) (inIndex s i)

def target (s : End) (i : ℤ) (p : Pos) : Q :=
  (W.aim P s i p.1, p.2 - (W.n (outIndex s i)).2)

def rim (s : End) (i : ℤ) (p : Pos) := W.untwist P s (outIndex s i) (W.target P s i p)

def inner (s : End) (i : ℤ) (p : Pos) := W.next P s i (W.rim P s i p)

def spanEdge (s : End) (i : ℤ) (p : Pos) := edge s (W.rim P s i p) (W.inner P s i p)

/-- The spindle. -/
def spindle : Spindle where
  f := W.lon P W.s.N
  center i t := W.castEdge i (W.rod P i (W.aim P .stable i t))
  bank s i p := W.castEdge i (W.spanEdge P s i p)

abbrev center := (W.spindle P).center
abbrev shiftBy := (W.spindle P).shift W.s.N
abbrev bank := (W.spindle P).bank
abbrev root := (W.spindle P).root
abbrev feed := (W.spindle P).feed
abbrev w := (W.spindle P).w W.toStrings W.j

theorem outer_castEdge (s i z w) :
    outer s (W.castEdge i (edge s z w)) = (W.n (outIndex s i)).2 + z.2 := by
  cases s <;> rfl

theorem hand_castEdge (s i z w) :
    hand s (W.castEdge i (edge s z w)) = (W.n (inIndex s i)).2 + w.2 := by
  cases s <;> rfl

theorem feed_eq (s i p) : W.feed P s i p = (W.n (inIndex s i)).2 + (W.inner P s i p).2 :=
  W.hand_castEdge ..

end

/-! ## Label change -/

def Tube (P : Spec) (z : Q) := ‖z.2‖ < P.b.big.r

theorem Tube.eventually {P : Spec} {z : Q} (hz : Tube P z) :
    ∀ᶠ x in 𝓝 z, Tube P x :=
  continuous_snd.norm.continuousAt.eventually (eventually_lt_nhds hz)

theorem Tube.le {P : Spec} {z : Q} (hz : Tube P z) : ‖z.2‖ ≤ P.b.big.r := le_of_lt hz

namespace Running
variable {W : Loop} {P : Spec} (h : W.Running P)
include h

theorem label_size (s i z) :
    |(W.o P).label s i z - z.1| ≤ P.K * W.ε * P.C * (‖z.2‖ + P.K) :=
  h.core.label_bound h.strong.nonneg (zero_le_one.trans P.C_one) s i z

theorem turn_surj (s i) : Function.Surjective (W.turn P s i) := by
  rintro ⟨t,x⟩
  let f (u : ℝ) := (W.o P).label s i (u,x)
  let b := P.K * W.ε * P.C * (‖x‖ + P.K)
  have hc : Continuous f :=
    (h.reg.label_cd s i).continuous.comp (continuous_id.prodMk continuous_const)
  have hb (u) : |f u - u| ≤ b := h.label_size s i (u,x)
  have hn : 0 ≤ b := (abs_nonneg _).trans (hb 0)
  obtain ⟨u,_,he⟩ := intermediate_value_Icc
    (show t-b ≤ t+b by rarith [hn]) hc.continuousOn
    (show t ∈ Icc _ _ from ⟨by rarith [(abs_le.mp (hb (t-b))).2],
      by rarith [(abs_le.mp (hb (t+b))).1]⟩)
  exact ⟨(u,x), Prod.ext he rfl⟩

theorem right (s i z) : W.turn P s i (W.untwist P s i z) = z :=
  Function.invFun_eq (h.turn_surj s i z)

theorem untwist_snd (s i z) : (W.untwist P s i z).2 = z.2 :=
  (congrArg Prod.snd (h.right s i z) : (W.turn P s i (W.untwist P s i z)).2 = z.2)

theorem turn_cd (s i) : ContDiff ℝ 1 (W.turn P s i) :=
  (h.reg.label_cd s i).prodMk contDiff_snd

theorem turn_d (s i z) :
    ‖fderiv ℝ (W.turn P s i) z - ContinuousLinearMap.id ℝ Q‖ ≤
      ‖fderiv ℝ ((W.o P).label s i) z - ContinuousLinearMap.fst ℝ ℝ (V 2)‖ := by
  have hd := ((h.reg.label_cd s i).differentiable (by decide) z).hasFDerivAt
  unfold turn
  rw [(hd.prodMk (hasFDerivAt_snd (𝕜 := ℝ))).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => max_le ?_ ?_
  · exact ContinuousLinearMap.le_opNorm (_ - ContinuousLinearMap.fst ℝ ℝ (V 2)) v
  · change ‖v.2 - v.2‖ ≤ _
    rw [sub_self,norm_zero]; positivity

theorem turn_half (s i) {z} (hz : Tube P z) :
    ‖fderiv ℝ (W.turn P s i) z - ContinuousLinearMap.id ℝ Q‖ ≤ 1/2 :=
  (h.turn_d s i z).trans (h.label s i z hz.le)

theorem turn_inj (s i) : InjOn (W.turn P s i) {z | Tube P z} := by
  intro x hx y hy he
  have hc : Convex ℝ {z | Tube P z} := by
    have hb : Convex ℝ {v : V 2 | ‖v‖ < P.b.big.r} := by
      simpa [Metric.ball] using convex_ball (0 : V 2) P.b.big.r
    exact hb.linear_preimage (LinearMap.snd ℝ ℝ (V 2))
  have hd := hc.norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => (h.turn_cd s i).differentiable (by decide) z)
    (fun _ hz => h.turn_half s i hz) hy hx
  rw [he, sub_self, zero_sub, norm_neg, ContinuousLinearMap.id_apply] at hd
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by rarith [hd]))

theorem left (s i) {z} (hz : Tube P z) :
    W.untwist P s i (W.turn P s i z) = z := by
  refine h.turn_inj s i ?_ hz (h.right ..)
  change ‖(W.untwist P s i _).2‖ < _
  rw [h.untwist_snd]; exact hz

theorem turn_invertible (s i) {z} (hz : Tube P z) :
    (fderiv ℝ (W.turn P s i) z).IsInvertible := by
  refine ⟨.ofUnit (Units.ofNearby 1 (fderiv ℝ (W.turn P s i) z) ?_),rfl⟩
  rw [inv_one,Units.val_one,norm_one,inv_one]
  exact (h.turn_half s i hz).trans_lt (by norm_num)

/-- The change back from label to longitude is smooth on the tube.
This also works in converging families. -/
theorem untwist_tends {ι : Type*} {l : Filter ι} {Z : ι → Loop}
    (hr : ∀ᶠ a in l, (Z a).Running P)
    (s i) (ht : ∀ x, TendsCAt 1 l (fun a => (Z a).turn P s i) (W.turn P s i) x)
    {z} (hz : Tube P z) :
    TendsCAt 1 l (fun a => (Z a).untwist P s i) (W.untwist P s i) z := by
  have hx : Tube P (W.untwist P s i z) := by
    unfold Tube; rw [h.untwist_snd]; exact hz
  rw [← h.right s i z]
  refine (ht _).inverse le_rfl (h.turn_invertible s i hx) ?_
    (hx.eventually.mono fun _ hq => h.left s i hq)
  exact eventually_prod_iff.mpr ⟨_,hr,_,hx.eventually,
    fun {_} r {_} hq => r.left s i hq⟩

theorem rim_label (s i p) :
    (W.o P).label s (outIndex s i) (W.rim P s i p) = W.aim P s i p.1 :=
  (congrArg Prod.fst (h.right s (outIndex s i) (W.target P s i p)) :
    (W.turn P s _ (W.rim P s i p)).1 = (W.target P s i p).1)

theorem rim_snd (s i p) : (W.rim P s i p).2 = p.2 - (W.n (outIndex s i)).2 :=
  h.untwist_snd ..

theorem outer_bank (s i p) : outer s (W.bank P s i p) = p.2 := by
  change outer s (W.castEdge i (W.spanEdge P s i p)) = _
  rw [spanEdge,W.outer_castEdge,h.rim_snd,add_sub_cancel]

theorem note_transverse (i) : ‖(W.n i).2‖ ≤ W.k.R / 2 :=
  (norm_snd_le (W.n i)).trans (h.note_bound (W.t i)).le

theorem target_tube (s i) {p} (hp : p ∈ W.patch) :
    Tube P (W.target P s i p) := by
  apply (norm_sub_le p.2 (W.n (outIndex s i)).2).trans_lt
  rarith [hp.2,h.note_transverse (outIndex s i),h.big,h.R_pos]

/-! ## Periodicity -/

theorem rod_periodic : Function.Periodic (W.rod P) W.s.N := by
  intro i; funext t
  unfold rod
  rw [h.hub_periodic i, add_right_comm i,
    h.core.center_shift h.core (h.shift P.b) i (i+1)]

omit h in
theorem aim_periodic (W : Loop) (P : Spec) (s) :
    Function.Periodic (W.aim P s) W.s.N := by
  intro i
  rw [aim,aim,Int.add_emod_right]

theorem center_periodic : Function.Periodic (W.center P) W.s.N := by
  intro i; funext t
  simp only [center, spindle]
  rw [h.cast_periodic i,h.rod_periodic i,aim_periodic W P _ i]

theorem center_chord (i) : W.center P i 0 = W.c i := by
  simp only [center, spindle, aim, h.lon_zero,h.rod_zero,W.cast_zero]

theorem rim_periodic (s) : Function.Periodic (W.rim P s) W.s.N := by
  intro i; funext p
  unfold rim target untwist turn
  rw [out_add,h.n_periodic (outIndex s i),aim_periodic W P s i,
    h.core.label_shift h.core (h.shift P.b) s _]

theorem inner_periodic (s) : Function.Periodic (W.inner P s) W.s.N := by
  intro i; funext p
  unfold inner Loop.next
  rw [h.rim_periodic s i,out_add,in_add,h.core.half_shift h.core (h.shift P.b) (in_tail s i)]

theorem bank_periodic (s) : Function.Periodic (W.bank P s) W.s.N := by
  intro i; funext p
  simp only [bank, spindle, spanEdge]
  rw [h.cast_periodic i,h.rim_periodic s i,h.inner_periodic s i]

/-! ## Longitude targets -/

theorem target_move (s i t) :
    (W.o P).center (outIndex s i) (inIndex s i) (W.aim P s i t) =
      W.hub P (inIndex s i) (W.goal P s i t) := by
  let f (j : ℤ) : Prop :=
    (W.o P).center (outIndex s j) (inIndex s j) (W.aim P s i t) =
      W.hub P (inIndex s j) (W.goal P s i t)
  have hp : Function.Periodic f W.s.N := by
    intro j; unfold f
    rw [out_add,in_add,h.hub_periodic (inIndex s j),
      h.core.center_shift h.core (h.shift P.b) _ _]
  have hb : f (i%W.s.N) := h.move _ _ t
  change f i
  have he := hp.zsmul (i/W.s.N) (i%W.s.N)
  rw [zsmul_eq_mul,Int.cast_id,Int.emod_add_ediv_mul] at he
  exact he.symm ▸ hb

theorem inner_label (s i p) :
    (W.o P).label s (inIndex s i) (W.inner P s i p) = W.goal P s i p.1 := by
  rw [Loop.inner, Loop.next, h.core.label_comp (in_tail s i),
    h.rim_label,h.target_move,h.hub_fst]

theorem shift_aim (i t) :
    W.aim P .stable (i+1) (W.shiftBy P i t) = W.goal P .stable i t := by
  let j := i % W.s.N + 1
  have he : (i+1) % W.s.N = j % W.s.N := (Int.emod_add_emod ..).symm
  change W.lon P ((i+1) % W.s.N)
    (if (i+1) % W.s.N = 0 then W.lon P W.s.N t else t) = W.lon P j t
  rw [he]
  have h0 : 0 < j := by have := Int.emod_nonneg i h.N_pos.ne'; omega
  have h1 : j ≤ W.s.N := by have := Int.emod_lt_of_pos i h.N_pos; omega
  rcases h1.eq_or_lt with e|e
  · rw [e,Int.emod_self,ite_eq_left rfl,h.lon_self,id_eq]
  · rw [Int.emod_eq_of_lt h0.le e,ite_eq_right h0.ne']

theorem shift_goal (i t) :
    W.goal P .unstable (i+1) (W.shiftBy P i t) = W.aim P .unstable i t :=
  h.shift_aim i t

theorem center_edge (s i t) :
    W.center P i t = W.castEdge i (edge s
      (W.hub P (outIndex s i) (W.aim P s i t))
      (W.hub P (inIndex s i) (W.goal P s i t))) := by
  simp only [center, spindle, rod]
  rw [show (W.o P).center i (i+1) (W.aim P .stable i t) = _ from
    h.target_move .stable i t]
  cases s <;> rfl

theorem root_snd (s i t) :
    (W.root P s i t).2 = (W.n (outIndex s i)).2 +
      (W.hub P (outIndex s i) (W.aim P s i t)).2 := by
  change outer s (W.center P i t) = _
  rw [h.center_edge s i t,W.outer_castEdge]

theorem root_shift (i t) :
    (W.root P .stable (i+1) (W.shiftBy P i t)).2 = (W.root P .unstable i t).2 := by
  rw [h.root_snd,h.root_snd,h.shift_aim]; rfl

theorem rim_eq (s i) {p} (hp : p ∈ W.patch) {z}
    (hl : (W.o P).label s (outIndex s i) z = W.aim P s i p.1)
    (hx : p.2 = (W.n (outIndex s i)).2 + z.2) :
    W.rim P s i p = z := by
  have he : W.turn P s (outIndex s i) z = W.target P s i p := by
    rw [turn,target,hl,hx,add_sub_cancel_left]
  have ht := h.target_tube s i hp
  rw [rim, ← he]
  rw [← he] at ht
  exact h.left _ _ ht

theorem root_bank (s i t) (hp : W.root P s i t ∈ W.patch) :
    W.bank P s i (W.root P s i t) = W.center P i t := by
  have hr : W.rim P s i (W.root P s i t) =
      W.hub P (outIndex s i) (W.aim P s i t) :=
    h.rim_eq s i hp (h.core.label_center ..) (h.root_snd ..)
  change W.castEdge _ (W.spanEdge ..) = _
  rw [spanEdge,Loop.inner, hr,Loop.next, hub, h.core.half_center (in_tail s i),
    h.target_move,h.center_edge s]

/-! ## Steps on half-lines -/

theorem stable_step (i z) :
    (W.next P .stable i z).1 =
      z.1 + (W.o P).F i (z,(W.next P .stable i z).2) := by
  have hb := (h.core.half_sol .stable i z).step (mem_tail ..) (in_tail .stable i)
  rw [h.core.half_self] at hb
  exact hb

theorem unstable_step (i z) :
    z.1 = (W.next P .unstable i z).1 +
      (W.o P).F i (W.next P .unstable i z,z.2) := by
  have hb := (h.core.half_sol .unstable (i+1) z).step (i := i)
    (in_tail .unstable i) (mem_tail ..)
  rw [h.core.half_self] at hb
  exact hb

theorem stable_side (i z) {w} (hw : w = W.next P .stable i z) :
    w.2 = (W.o P).G (i+1) (z,w,(W.next P .stable (i+1) w).2) := by
  subst w
  have ha : i+1 ∈ tail .stable i := in_tail .stable i
  have hb : i+1+1 ∈ tail .stable (i+1) := in_tail .stable (i+1)
  have hd := (h.core.half_sol .stable i z).side ha
    (by rw [add_sub_cancel_right]; exact mem_tail ..) (tail_mono ha hb)
  rwa [add_sub_cancel_right,h.core.half_self, ← h.core.half_comp ha hb] at hd

theorem unstable_side (i z) {w} (hw : w = W.next P .unstable (i+1) z) :
    w.2 = (W.o P).G (i+1) (W.next P .unstable i w,w,z.2) := by
  subst w
  have ha : i+1 ∈ tail .unstable (i+1+1) := in_tail .unstable (i+1)
  have hb : i ∈ tail .unstable (i+1) := in_tail .unstable i
  have hd := (h.core.half_sol .unstable (i+1+1) z).side ha
    (by rw [add_sub_cancel_right]; exact tail_mono ha hb) (mem_tail ..)
  rwa [add_sub_cancel_right,h.core.half_self, ← h.core.half_comp ha hb] at hd

end Running

/-- Banks stay inside clip radii; patch contains roots. -/
structure Within (W : Loop) (P : Spec) : Prop extends W.Running P where
  edge (s i p) : p ∈ W.patch → ‖W.spanEdge P s i p‖ ≤ P.b.big.r
  small_in (s i p) : p ∈ W.patch → ‖W.inner P s i p‖ ≤ P.b.small.r
  feed (s i p) : p ∈ W.patch → ‖W.feed P s i p‖ ≤ 3 * W.k.R / 4
  root (s i) {t} : |t| ≤ W.span → W.root P s i t ∈ W.patch

namespace Within
variable {W : Loop} {P : Spec} (h : W.Within P)
include h

theorem next_mem (s i) {p b} (hp : p ∈ W.patch) (hb : |b| ≤ W.span) :
    (b,W.feed P s i p) ∈ W.patch :=
  ⟨hb,(h.feed s i p hp).trans (by rarith [h.R_pos])⟩

theorem stable (i) {p b} (hp : p ∈ W.patch)
    (he : W.shiftBy P i p.1 = b) (hb : |b| ≤ W.span) :
    W.Match i (W.bank P .stable i p)
      (W.bank P .stable (i+1) (b,W.feed P .stable i p)) := by
  let q := (b,W.feed P .stable i p)
  have hq : q ∈ W.patch := h.next_mem .stable i hp hb
  have hr : W.rim P .stable (i+1) q = W.inner P .stable i p :=
    h.rim_eq _ _ hq ((h.inner_label .stable i p).trans
      ((h.shift_aim i p.1).symm.trans (congrArg _ he))) (W.feed_eq P .stable i p)
  have he' : W.spanEdge P .stable (i+1) q =
      (W.inner P .stable i p, (W.next P .stable (i+1) (W.inner P .stable i p)).2) := by
    rw [spanEdge,Loop.inner,hr]; rfl
  have hn := h.edge .stable (i+1) q hq
  change W.Match _ _ (W.castEdge _ (W.spanEdge _ _ _ q))
  rw [he'] at hn ⊢
  exact h.match_edge P.b (z := W.rim P .stable i p) (h.edge .stable i p hp) hn
    (h.small_in .stable i p hp) (h.stable_step ..) (h.stable_side i _ rfl)

theorem unstable (i) {a} {p : Pos} (ha : |a| ≤ W.span) (hp : p ∈ W.patch)
    (he : W.shiftBy P i a = p.1) :
    W.Match i (W.bank P .unstable i (a,W.feed P .unstable (i+1) p))
      (W.bank P .unstable (i+1) p) := by
  let q := (a,W.feed P .unstable (i+1) p)
  have hq : q ∈ W.patch := h.next_mem .unstable (i+1) hp ha
  have hr : W.rim P .unstable i q = W.inner P .unstable (i+1) p :=
    h.rim_eq _ _ hq ((h.inner_label .unstable (i+1) p).trans
      ((congrArg _ he.symm).trans (h.shift_goal i a))) (W.feed_eq P .unstable (i+1) p)
  have he' : W.spanEdge P .unstable i q =
      (W.next P .unstable i (W.inner P .unstable (i+1) p),
        (W.inner P .unstable (i+1) p).2) := by
    rw [spanEdge,Loop.inner,hr]; rfl
  have hn := h.edge .unstable i q hq
  change W.Match _ (W.castEdge _ (W.spanEdge _ _ _ q)) _
  rw [he'] at hn ⊢
  exact h.match_edge P.b hn (h.edge .unstable (i+1) p hp)
    (h.small_in .unstable (i+1) p hp) (h.unstable_step ..)
    (h.unstable_side i (W.rim P .unstable (i+1) p) rfl)

theorem root_eq (s i) {a} (ha : |a| ≤ W.span) :
    W.bank P s i (W.root P s i a) = W.center P i a :=
  h.root_bank s i a (h.root s i ha)

theorem center_pair (i) {a b} (ha : |a| ≤ W.span)
    (he : W.shiftBy P i a = b) (hb : |b| ≤ W.span) :
    W.Match i (W.center P i a) (W.center P (i+1) b) := by
  have hf : W.feed P .stable i (W.root P .stable i a) =
      (W.root P .stable (i+1) b).2 := by
    rw [← he,h.root_shift]
    exact congrArg (hand .stable) (h.root_eq .stable i ha)
  have hm := h.stable i (h.root .stable i ha) he hb
  rw [show (b,W.feed P .stable i (W.root P .stable i a)) =
    W.root P .stable (i+1) b from Prod.ext rfl hf, h.root_eq _ _ ha,
    h.root_eq _ _ hb] at hm
  exact hm

end Within

/-! ## Dependence on parameters -/

structure Varies {ι : Type} (W : Loop) (P : Spec) (l : Filter ι) (Z : ι → Loop) : Prop where
  run : W.Running P
  runs : ∀ᶠ a in l, (Z a).Running P
  j (a : ι) : (Z a).j = W.j
  strings : Strings.Tends W.B l (fun a => (Z a).toStrings) W.toStrings

namespace Varies

variable {ι : Type} {W : Loop} {P : Spec} {l : Filter ι} {Z : ι → Loop}
  (h : W.Varies P l Z)
include h

theorem tick (i a) : (Z a).t i = W.t i := by unfold Loop.t; rw [h.j]

theorem note (i) : Tendsto (fun a => (Z a).n i) l (𝓝 (W.n i)) := by
  simp only [Loop.n,h.tick]
  exact h.strings.note _

theorem e (i) {q} (hq : ‖q‖ ≤ W.B) :
    TendsCAt 6 l (fun a => (Z a).e i) (W.e i) q := by
  simp only [Loop.e,h.tick]
  exact h.strings.E (h.run.leg i) hq

theorem T (i z) :
    TendsCAt 6 l (fun a => (Z a).T ((Z a).t i)) (W.T (W.t i)) z := by
  simp only [h.tick]
  exact h.strings.T (h.run.post i) z

theorem g (i z) :
    TendsCAt 6 l (fun a => (Z a).g i) (W.g i) z := by
  simp only [Loop.g,h.tick]
  exact h.strings.G (h.run.post i) z

theorem incoming (i z) :
    Tendsto (fun a => (Z a).incoming i z) l (𝓝 (W.incoming i z)) :=
  (h.note i).add tendsto_const_nhds

theorem castEdge (i e) :
    TendsCAt 6 l (fun a => (Z a).castEdge i) (W.castEdge i) e := by
  have hi := tendsCAt_id (l := l) (n := 6) (x := e)
  have hp := (tendsCAt_const (h.note i)).add hi.fst
  exact ((hp.andThen (h.T i _)).prodMk hp.snd).prodMk
    ((tendsCAt_const (h.note (i+1))).snd.add hi.snd)

theorem castLeg (i e) :
    Tendsto (fun a => (Z a).castLeg P.b i e) l (𝓝 (W.castLeg P.b i e)) :=
  (h.castEdge i _).tendsto_apply tendsto_const_nhds

theorem F (i e) :
    Tendsto (fun a => ((Z a).o P).F i e) l (𝓝 ((W.o P).F i e)) :=
  (((h.e i (h.run.range i e)).tendsto_apply (h.castLeg i e)).sub
    (h.note (i+1)).fst_nhds).sub tendsto_const_nhds

private theorem mix {x : V 2} {f : ι → V 2} (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun a => (Z a).k.mix (f a)) l (𝓝 (W.k.mix x)) := by
  simp only [h.strings.k]
  exact (W.k.mix.continuous.tendsto _).comp hf

theorem slack (i z) :
    Tendsto (fun a => (Z a).slack i z) l (𝓝 (W.slack i z)) :=
  tendsto_const_nhds.sub (h.mix ((tends_dx (h.g i _) (m := 0)
    (by decide)).tendsto_apply (h.incoming i z)))

theorem adjust (i s) :
    Tendsto (fun a => (Z a).adjust P.b i s) l (𝓝 (W.adjust P.b i s)) := by
  have hw := (tends_dw (h.T i _) (m := 0) (by decide)).tendsto_apply
    (h.incoming i (P.b.small.cut s.2.1))
  have hη := (tends_land (h.e (i-1) (h.run.range (i-1) (s.1,s.2.1.2)))
    (m := 0) (by decide)).tendsto_apply (h.castLeg _ _)
  have hθ := (tends_launch (h.e i (h.run.range i s.2))
    (h.run.lu_pos (h.run.leg i) (h.run.range i s.2)).ne'
    (m := 0) (by decide)).tendsto_apply (h.castLeg _ _)
  have he : Tendsto (fun a => (Z a).ε⁻¹) l (𝓝 W.ε⁻¹) := by
    simp only [h.strings.ε]; exact tendsto_const_nhds
  exact h.mix (he.smul ((hw.smul hη.snd_nhds).sub hθ.snd_nhds))

theorem ops : Ops.Converges l (fun a => (Z a).o P) (W.o P) := by
  refine P.law.converges h.run.strong h.run.high (h.runs.mono fun a r => ⟨?_,r.high⟩)
    h.F (fun i s => (h.slack i _).sub (h.adjust i s))
  rw [← h.strings.ε a]
  exact r.strong

theorem lon (i t) : TendsCAt 2 l (fun a => (Z a).lon P i) (W.lon P i) t :=
  (h.ops.center 0 i t).fst

theorem aim (s i t) : TendsCAt 2 l (fun a => (Z a).aim P s i) (W.aim P s i) t := by
  simp only [Loop.aim,h.strings.s]
  exact h.lon _ _

theorem target (s i p) :
    TendsCAt 1 l (fun a => (Z a).target P s i) (W.target P s i) p := by
  have hi := tendsCAt_id (l := l) (n := 1) (x := p)
  exact (hi.fst.andThen ((h.aim s i _).of_le (by decide))).prodMk
    (hi.snd.sub (tendsCAt_const (h.note _)).snd)

theorem turn (s i z) :
    TendsCAt 1 l (fun a => (Z a).turn P s i) (W.turn P s i) z :=
  (h.ops.label s i z).prodMk tendsCAt_id.snd

theorem rim (s i) {p} (hp : p ∈ W.patch) :
    TendsCAt 1 l (fun a => (Z a).rim P s i) (W.rim P s i) p :=
  (h.target s i p).andThen (h.run.untwist_tends h.runs s _ (h.turn s _) (h.run.target_tube s i hp))

theorem inner (s i) {p} (hp : p ∈ W.patch) :
    TendsCAt 1 l (fun a => (Z a).inner P s i) (W.inner P s i) p :=
  (h.rim s i hp).andThen ((h.ops.half (in_tail s i) _).of_le (by decide))

theorem spanEdge (s i) {p} (hp : p ∈ W.patch) :
    TendsCAt 1 l (fun a => (Z a).spanEdge P s i) (W.spanEdge P s i) p := by
  have hr := h.rim s i hp
  have hg := h.inner s i hp
  cases s
  · exact hr.prodMk hg.snd
  · exact hg.prodMk hr.snd

theorem spindle :
    Spindle.Tends W.toStrings l (fun a => (Z a).spindle P) (W.spindle P) where
  f {t} _ := by
    simp only [Loop.spindle,h.strings.s]
    exact h.lon _ _
  bank s i _ hp := (h.spanEdge s i hp).andThen ((h.castEdge i _).of_le (by decide))

end Varies

/-!
## Bank estimates

To control an entire bank, compare its edges from two inputs p,p'.
In addition to Lipschitz control, we use the finer scale

  d := |Δlabel| + ε‖Δp‖.

At the **inner** vertex the full change is O(d). Indeed the label at
that vertex tightly controls longitude (up to a small fraction of
the transverse change), while the stationarity equation controls the
transverse change by longitude change plus an ε-small error.

Thus on the inner side we can read the longitude change with error
o(d). By leg estimates the same holds at the outer leg endpoint.
These two-point estimates give both the lift and derivative bounds.
-/

/-! ### Quantitative inner vertex bound -/

namespace Running
open SmoothBranching.Extensions
variable {W : Loop} {P : Spec} (h : W.Running P)
include h

private theorem station_dist (i : ℤ) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ z, BoundAt 4 A (W.adjust P.b i) z)
    {s t : Q × Edge} (hs : s.2.1.2 = (W.o P).G i s)
    (ht : t.2.1.2 = (W.o P).G i t) :
    ‖s.2.1 - t.2.1‖ ≤
      2 * (P.K * |s.2.1.1 - t.2.1.1| + A * ‖s - t‖) := by
  let g := (W.o P).G i
  let r : Q × Edge := (s.1,t.2.1,s.2.2)
  have he : ‖s-r‖ ≤ ‖s.2.1 - t.2.1‖ := by
    simp [r, Prod.norm_def, norm_nonneg]
  have hf : ‖r-t‖ ≤ ‖s-t‖ := by
    simp only [r,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
    gcongr
    exact le_max_of_le_left (norm_nonneg _)
  have hr : ‖g r - g t‖ ≤ A * ‖s-t‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hf hA)
    change ‖(_ - W.adjust P.b i r) - (_ - W.adjust P.b i t)‖ ≤ _
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    exact BoundAt.lip ha r t
  have hb : ‖g s - g r‖ ≤ P.K * |s.2.1.1 - t.2.1.1| + (1/8)*‖s.2.1-t.2.1‖ := by
    apply (h.strong.G_lip i s r).trans
    simp only [r,sub_self,abs_zero,max_eq_right (abs_nonneg (s.2.1.1-t.2.1.1))]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num))
  have hn := mul_nonneg hA (norm_nonneg (s-t))
  have hm : ‖s.2.1-t.2.1‖ ≤ P.K * |s.2.1.1-t.2.1.1| + (1/8)*‖s.2.1-t.2.1‖ + A * ‖s-t‖ := by
    apply max_le
    · exact le_trans (le_mul_of_one_le_left (abs_nonneg (s.2.1.1-t.2.1.1)) P.K_one)
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right hn))
    · rw [Prod.snd_sub,hs,ht]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (g r) _).trans (add_le_add hb hr)
  rarith [hm,norm_nonneg (s.2.1-t.2.1)]

theorem next_dist (s i) {A : ℝ} (hA : 0 ≤ A)
    (ha : ∀ z, BoundAt 4 A (W.adjust P.b (inIndex s i)) z)
    (x y : Q) :
    ‖W.next P s i x - W.next P s i y‖ ≤
      2 * (P.K * |(W.next P s i x).1 - (W.next P s i y).1| + A * (P.C * ‖x-y‖)) := by
  let j := inIndex s i
  let b := (W.o P).half s (outIndex s i)
  have gm : j-1 ∈ tail s (outIndex s i) ∧ |j-1 - outIndex s i| ≤ 2 := by
    cases s <;> simp [j,tail,abs_le]; omega
  have gp : j+1 ∈ tail s (outIndex s i) ∧ |j+1 - outIndex s i| ≤ 2 := by
    cases s <;> simp [j,tail,abs_le]; omega
  have hs z := (h.core.half_sol s (outIndex s i) z).side (in_tail s i) gm.1 gp.1
  let f z : Q × Edge := (b (j-1) z,b j z,(b (j+1) z).2)
  apply (h.station_dist j hA ha (s := f x) (t := f y) (hs x) (hs y)).trans
  have hd : ‖f x - f y‖ ≤ P.C * ‖x-y‖ :=
    max_le (h.core.half_lip gm.1 gm.2 x y)
      (max_le (h.core.half_lip (in_tail s i) (in_near s i) x y)
        ((norm_snd_le (b _ x - b _ y)).trans (h.core.half_lip gp.1 gp.2 x y)))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hA)) (by norm_num)

theorem next_zero (s i) : W.next P s i 0 = 0 :=
  h.core.half_eq ((h.sol_zero _).mono (subset_univ _)) (in_tail s i)

theorem next_size (s i z) : ‖W.next P s i z‖ ≤ P.C * ‖z‖ := by
  have hd : ‖W.next P s i z - W.next P s i 0‖ ≤ P.C * ‖z-0‖ :=
    h.core.half_lip (in_tail s i) (in_near s i) z 0
  rwa [h.next_zero,sub_zero,sub_zero] at hd

/-! ### Smoothness -/

private theorem const_varies : W.Varies P (pure ()) (fun _ => W) where
  run := h
  runs := .of_forall fun _ => h
  j _ := rfl
  strings := ⟨h.toClean,fun _ => rfl,fun _ => rfl,fun _ => rfl,tendsto_const_nhds,
    fun ht hq => (h.E ht hq).tendsCAt,fun ht p => (h.T ht p).tendsCAt⟩

theorem bank_cd (s i) {p} (hp : p ∈ W.patch) : ContDiffAt ℝ 1 (W.bank P s i) p :=
  (h.const_varies.spindle.bank s i hp).contDiffAt

theorem feed_cd (s i) {p} (hp : p ∈ W.patch) : ContDiffAt ℝ 1 (W.feed P s i) p := by
  cases s
  · exact (h.bank_cd .stable i hp).snd
  · exact (h.bank_cd .unstable i hp).fst.snd

end Running

/-! ### Scale of comparisons -/

/-- Bank inputs slightly beyond patch width. -/
structure Small (W : Hy Loop) (p : Hy Pos) : Prop where
  first : p.1 ≲ W.ε
  second : Ev (‖p.2‖ ≤ 2*W.k.R)

def mesh (W : Loop) (p q : Pos) := |p.1 - q.1| + W.ε * ‖p-q‖

namespace Live
variable {W : Hy Loop} {P : Spec} (h : Live W P)
include h

variable {p q : Hy Pos}

theorem point_size (hp : Small W p) : ‖p‖ ≲ 1 := by
  simpa only [Prod.norm_def] using
    (show max ‖p.1‖ ‖p.2‖ ≲ 1 from by
      vgrow [hp.first,hp.second,h.small,h.R_same])

theorem point_tiny (hp : Small W p) : p.1 ≺ 1 := hp.first.trans_strict h.small

theorem in_span {a : Hy ℝ} (ha : Ev (|a| ≤ W.span)) : a ≺ 1 := by
  ugrow [ha,h.span,h.small]

theorem patch (hp : Ev (p ∈ W.patch)) : Small W p where
  first := by ugrow [hp.mono (fun a => a.1),h.span]
  second := hp.mono fun a => by rarith [a.2,norm_nonneg p.2]

theorem mesh_size (hp : Small W p) (hq : Small W q) : W.mesh p q ≲ W.ε := by
  unfold mesh
  vgrow [hp.first,hq.first,h.point_size hp,h.point_size hq]

theorem mesh₁ (p q : Hy Pos) : p.1 - q.1 ≲ W.mesh p q := by
  unfold mesh; vgrow [h.pos]

theorem mesh₂ (p q : Hy Pos) : W.ε * ‖p-q‖ ≲ W.mesh p q := by
  unfold mesh; vgrow [h.pos]

theorem mesh_le (p q : Hy Pos) : W.mesh p q ≲ ‖p-q‖ := by
  unfold mesh
  simp only [← Prod.fst_sub]
  vgrow [h.small]

/-! ### Label estimates -/

theorem lap_out (s : End) (i : Hy ℤ) : Lap W (outIndex s (i % W.s.N)) :=
  h.tuned.mono fun t => by
    have := Int.emod_nonneg i t.N_pos.ne'
    have := Int.emod_lt_of_pos i t.N_pos
    cases s <;> simp only [outIndex,mem_Icc] <;> omega

theorem lap_in (s : End) (i : Hy ℤ) : Lap W (inIndex s (i % W.s.N)) := by
  cases s
  · exact h.lap_out .unstable i
  · exact h.lap_out .stable i

omit h in
theorem scalar_inc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (E → ℝ)} (hd : Ev (Differentiable ℝ f)) (x y : Hy E) :
    ∃ z : Hy E, Ev (‖z‖ ≤ ‖x‖ + ‖y‖) ∧
      Ev (f x - f y = fderiv ℝ f z (x-y)) := by
  obtain ⟨z,hz⟩ := ev_exists.mp (hd.mono fun d => domain_mvt
    (fun v _ => (d v).hasFDerivAt.hasFDerivWithinAt)
    (convex_hull x y) (hull_r ..) (hull_l ..))
  exact ⟨z,hz.mono (fun a => (convex_hull x y).segment_subset
    (hull_r ..) (hull_l ..) a.1),hz.right⟩

theorem lon_inc {i : Hy ℤ} (hi : Lap W i) {t u : Hy ℝ}
    (ht : t ≺ 1) (hu : u ≺ 1) :
    W.lon P i t - W.lon P i u - (t-u) ≺₀ t-u := by
  obtain ⟨z,hz,he⟩ := scalar_inc
    (h.running.mono fun r => (r.lon_cd i).differentiable (by decide)) t u
  have hz' : z ≺ 1 := by ugrow [hz,ht,hu]
  have hh : Ev (W.lon P i t - W.lon P i u - (t-u) =
      (t-u) * (deriv (W.lon P i) z - 1)) := he.mono fun e => by
        rw [e,← toSpanSingleton_deriv,mul_sub_one]; rfl
  ugrow [hh,(h.slope hi hz').tiny]

theorem label_inc (s : End) (i : Hy ℤ) {x y : Hy Q}
    (hx : ‖x‖ ≲ 1) (hy : ‖y‖ ≲ 1) :
    (W.o P).label s i x - (W.o P).label s i y - (x.1 - y.1) ≺₀ ‖x-y‖ := by
  obtain ⟨z,hz,he⟩ := scalar_inc
    (h.running.mono fun r => (r.reg.label_cd s i).differentiable (by decide)) x y
  obtain ⟨R,_,hr⟩ : ‖z.2‖ ≲ 1 := by vgrow [hz,hx,hy]
  simp only [abs_one,mul_one,abs_norm] at hr
  intro η hη
  obtain ⟨γ,hγ,hb⟩ := P.law.label P.K R hη
  have hs : Ev (P.K * W.ε ≤ γ) := by ugrow [h.small,hγ]
  filter_upwards [he,hr,hs,h.running] with _ e b hle r
  rw [e,abs_norm]
  exact ContinuousLinearMap.le_of_opNorm_le _
    (hb r.strong r.high hle s i z b) (x-y)

/-! ### Bank coordinates -/

variable (s : End) (i : Hy ℤ)

theorem rim_x (hp : Small W p) :
    Ev (‖(W.rim P s i p).2‖ ≤ 3 * W.k.R) := by
  filter_upwards [hp.second,h.running] with _ b r
  rw [r.rim_snd]
  apply (norm_sub_le ..).trans
  rarith [b,r.R_pos,r.note_transverse (outIndex s i)]

theorem rim_u (hp : Small W p) : (W.rim P s i p).1 ≲ W.ε := by
  let z : Hy Q := W.rim P s i p
  have hx : ‖z.2‖ ≲ 1 := by unfold z; vgrow [h.rim_x s i hp,h.R_same]
  have hb : Ev (|(W.aim P s i p.1) - z.1| ≤ P.K * W.ε * P.C * (‖z.2‖ + P.K)) :=
    h.running.mono fun r => by rw [← r.rim_label]; exact r.label_size _ _ z
  have ha : W.aim P s i p.1 ≲ W.ε := (h.lon_size (h.lap_out s i) _).trans hp.first
  change z.1 ≲ W.ε
  vgrow [hx,hb,ha]

theorem rim_bound (hp : Small W p) : Ev (‖W.rim P s i p‖ ≤ P.b.big.r) := by
  have hu : Ev (|(W.rim P s i p).1| ≤ P.b.big.r) := by
    ugrow [h.rim_u s i hp,h.small,P.b.big.pos]
  filter_upwards [hu,h.rim_x s i hp,h.running] with _ u x r
  exact max_le u (x.trans (by rarith [r.big,r.R_pos]))

theorem rim_size (hp : Small W p) : ‖W.rim P s i p‖ ≲ 1 := by
  vgrow [h.rim_bound s i hp]

theorem inner_size (hp : Small W p) : ‖W.inner P s i p‖ ≲ 1 := by
  have hb : Ev (‖W.inner P s i p‖ ≤ P.C * ‖W.rim P s i p‖) :=
    h.running.mono fun r => r.next_size ..
  vgrow [hb,h.rim_size s i hp]

theorem rim_inc (hp : Small W p) (hq : Small W q) :
    ‖W.rim P s i p - W.rim P s i q‖ ≲ ‖p-q‖ := by
  let z : Hy Q := W.rim P s i p - W.rim P s i q
  let x : Hy ℝ := W.aim P s i p.1 - W.aim P s i q.1
  have ha : x - (p-q).1 ≺₀ (p-q).1 :=
    h.lon_inc (h.lap_out s i) (h.point_tiny hp) (h.point_tiny hq)
  have hb : x - z.1 ≺₀ ‖z‖ := by
    apply (Bound.of_ev_eq ?_).trans_little
      (h.label_inc s (outIndex s i) (h.rim_size s i hp) (h.rim_size s i hq))
    exact h.running.mono fun r => by rw [r.rim_label,r.rim_label]; rfl
  have hc : Ev (z.2 = (p-q).2) := h.running.mono fun r => by
    rw [show z.2 = _ - _ from Prod.snd_sub ..,r.rim_snd,r.rim_snd,sub_sub_sub_cancel_right]
    rfl
  have he : Ev (‖z‖ = max ‖z.1‖ ‖z.2‖) := .of_forall rfl
  change ‖z‖ ≲ ‖p-q‖
  vgrow [ha,hb,hc,he]

theorem inner_inc (hp : Small W p) (hq : Small W q) :
    ‖W.inner P s i p - W.inner P s i q‖ ≲ W.mesh p q ∧
    (W.inner P s i p).1 - (W.inner P s i q).1 - (p.1-q.1) ≺₀ W.mesh p q := by
  let z : Hy Q := W.inner P s i p - W.inner P s i q
  let x : Hy ℝ := W.goal P s i p.1 - W.goal P s i q.1
  have ha : x - (p.1-q.1) ≺₀ W.mesh p q :=
    (h.lon_inc (h.lap_in s i) (h.point_tiny hp) (h.point_tiny hq)).trans_bound (h.mesh₁ p q)
  have hx : x ≲ W.mesh p q := by ugrow [ha,h.mesh₁ p q]
  have hb : x - z.1 ≺₀ ‖z‖ := by
    apply (Bound.of_ev_eq ?_).trans_little
      (h.label_inc s (inIndex s i) (h.inner_size s i hp) (h.inner_size s i hq))
    exact h.running.mono fun r => by rw [r.inner_label,r.inner_label]; rfl
  obtain ⟨C,hC,hj⟩ := uniform_jet 4 (fun _ => True) (fun _ => W.ε)
    (fun _ => W.adjust P.b (inIndex s i)) id (fun z _ =>
      ⟨h.pos.mono fun a => a.le,h.adjust_jet P.b _ z⟩)
  have hd : Ev (‖z‖ ≤ 2 * (P.K * |z.1| +
      C * W.ε * (P.C * ‖W.rim P s i p - W.rim P s i q‖))) := by
    filter_upwards [hj,h.running] with _ j r
    exact r.next_dist s i (mul_nonneg hC.le r.ε_pos.le) (fun v => j v trivial) _ _
  have hz : ‖z‖ ≲ W.mesh p q := by
    vgrow [hx,hb,hd,h.rim_inc s i hp hq,h.mesh₂ p q]
  refine ⟨hz,?_⟩
  change z.1 - (p.1-q.1) ≺₀ W.mesh p q
  simpa using ha.sub (hb.trans_bound hz)

/-! ### Sizes and clip control -/

theorem near_note (j : Hy ℤ) {x : Hy (V 2)} (hx : ‖x‖ ≺ 1) :
    Ev (‖(W.n j).2 + x‖ ≤ 3 * W.k.R / 4) := by
  have hp : Ev (0 < W.k.R) := h.tuned.mono fun t => t.R_pos
  have he : Ev (‖x‖ ≤ W.k.R / 4) := by ugrow [hp,h.R_same,hx]
  filter_upwards [he,h.running] with _ a r
  apply (norm_add_le ..).trans; rarith [a,r.note_transverse j]

theorem root_patch {t : Hy ℝ} (ht : Ev (|t| ≤ W.span)) :
    Ev (W.root P s i t ∈ W.patch) := by
  have hx : W.aim P s i t ≺ 1 :=
    (h.lon_size (h.lap_out s i) t).trans_strict (h.in_span ht)
  have hz := (h.hub_size (outIndex s i) _).1.trans_strict hx
  have hz' : ‖(W.hub P (outIndex s i) (W.aim P s i t)).2‖ ≺ 1 := by vgrow [hz]
  filter_upwards [ht,h.running,h.near_note (outIndex s i) hz'] with _ b r x
  exact ⟨b, by rw [r.root_snd]; rarith [x,r.R_pos]⟩

theorem zero_patch : Ev (W.root P s i 0 ∈ W.patch) :=
  h.root_patch s i (h.tuned.mono fun t => t.zero_small)

theorem base_bank : Ev (W.bank P s i (W.root P s i 0) = W.c i) := by
  filter_upwards [h.zero_patch s i,h.running] with _ a r using
    (r.root_bank s i 0 a).trans (r.center_chord i)

theorem base_inner : Ev (W.inner P s i (W.root P s i 0) = 0) := by
  filter_upwards [h.zero_patch s i,h.running] with _ a r
  have hr := r.rim_eq s i a (r.core.label_center ..) (r.root_snd ..)
  change W.rim P s i (W.root P s i 0) =
    W.hub P (outIndex s i) (W.lon P _ 0) at hr
  rw [Loop.inner,hr,r.lon_zero,r.hub_zero,r.next_zero]

theorem inner_tiny (hp : Small W p) : ‖W.inner P s i p‖ ≺ 1 := by
  have hq := h.patch (h.zero_patch s i)
  have hd := (h.inner_inc s i hp hq).1.trans (h.mesh_size hp hq)
  apply (Bound.of_ev_eq ?_).trans_strict (hd.trans_strict h.small)
  exact (h.base_inner s i).mono fun e => by rw [e, sub_zero]

theorem edge_bound (hp : Small W p) :
    Ev (‖W.spanEdge P s i p‖ ≤ P.b.big.r) := by
  have hi : Ev (‖W.inner P s i p‖ ≤ P.b.big.r) := by
    ugrow [h.inner_tiny s i hp,P.b.big.pos]
  filter_upwards [h.rim_bound s i hp,hi] with _ a b using Loop.edge_bound s a b

theorem feed_size (hp : Small W p) :
    Ev (‖W.feed P s i p‖ ≤ 3 * W.k.R / 4) := by
  simp only [feed_eq]
  apply h.near_note
  vgrow [h.inner_tiny s i hp]

omit h in
theorem ev_end {F : Hy (End → Prop)} (hf : ∀ s : End, Ev (F s)) :
    Ev (∀ s, F s) := by
  filter_upwards [hf .stable,hf .unstable] with _ a b s
  cases s <;> assumption

theorem safe : Ev (W.Within P) := by
  have he : Ev (∀ s i p, p ∈ W.patch → ‖W.spanEdge P s i p‖ ≤ P.b.big.r) :=
    ev_end fun s => ev_forall.mpr fun i => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hp => h.edge_bound s i (h.patch hp)
  have hs : Ev (∀ s i p, p ∈ W.patch → ‖W.inner P s i p‖ ≤ P.b.small.r) :=
    ev_end fun s => ev_forall.mpr fun i => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hp => by ugrow [h.inner_tiny s i (h.patch hp),P.b.small.pos]
  have hf : Ev (∀ s i p, p ∈ W.patch → ‖W.feed P s i p‖ ≤ 3 * W.k.R / 4) :=
    ev_end fun s => ev_forall.mpr fun i => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hp => h.feed_size s i (h.patch hp)
  have hr : Ev (∀ s i t, |t| ≤ W.span → W.root P s i t ∈ W.patch) :=
    ev_end fun s => ev_forall.mpr fun i => ev_forall.mpr fun _ =>
      ev_imp.mpr fun ht => h.root_patch s i ht
  filter_upwards [h.running,he,hs,hf,hr] with _ r a b c d using ⟨r,a,b,c,d⟩

theorem span_size (hp : Small W p) : ‖W.spanEdge P s i p‖ ≲ 1 := by
  vgrow [h.edge_bound s i hp]

theorem bank_size (hp : Small W p) : ‖W.bank P s i p‖ ≲ 1 :=
  (h.cast_jet i (h.span_size s i hp)).size_base

theorem fit (hp : Small W p) : W.e i (W.bank P s i p) ≲ 1 := by
  have he : Ev (W.e i (W.c i) = (W.n (i+1)).1) :=
    h.tuned.mono fun t => sub_eq_zero.mp (t.offset i)
  have hq := h.bank_size s i hp
  vgrow [he,h.note (i+1),h.leg_variation i (h.chord i) hq,h.chord i,hq]

/-! ### Variations -/

theorem span_inc (hp : Small W p) (hq : Small W q) :
    ‖W.spanEdge P s i p - W.spanEdge P s i q‖ ≲ ‖p-q‖ := by
  have hr := h.rim_inc s i hp hq
  have hi := (h.inner_inc s i hp hq).1.trans (h.mesh_le p q)
  cases s <;> simp only [spanEdge,edge,Prod.mk_sub_mk, ← Prod.snd_sub] <;> vgrow [hr,hi]

theorem bank_inc (hp : Small W p) (hq : Small W q) :
    ‖W.bank P s i p - W.bank P s i q‖ ≲ ‖p-q‖ :=
  (jet_inc (k := 3) (fun _ => h.cast_jet i)
    (h.span_size s i hp) (h.span_size s i hq)).trans (h.span_inc s i hp hq)

theorem feed_inc (hp : Small W p) (hq : Small W q) :
    ‖W.feed P s i p - W.feed P s i q‖ ≲ W.mesh p q := by
  simp only [feed_eq,add_sub_add_left_eq_sub, ← Prod.snd_sub]
  vgrow [(h.inner_inc s i hp hq).1]

private theorem stable_arrive (hp : Small W p) :
    Ev (W.e i (W.bank P .stable i p) =
      (W.n (i+1)).1 + (W.inner P .stable i p).1) := by
  filter_upwards [h.running,h.edge_bound .stable i hp] with _ r a
  have he := W.arrival P.b (i := i) (z := W.rim P .stable i p)
    (z' := W.inner P .stable i p) a (r.stable_step ..)
  have hh := congrArg Prod.fst he
  exact hh

private theorem stable_change (hp : Small W p) (hq : Small W q) :
    W.e i (W.bank P .stable i p) - W.e i (W.bank P .stable i q) - (p.1 - q.1) ≺₀ W.mesh p q := by
  apply (Bound.of_ev_eq ?_).trans_little (h.inner_inc .stable i hp hq).2
  filter_upwards [h.stable_arrive i hp,h.stable_arrive i hq] with _ a b
  rw [a,b,add_sub_add_left_eq_sub]

private theorem unstable_change (hp : Small W p) (hq : Small W q) :
    (W.bank P .unstable i p).1.1 - (W.bank P .unstable i q).1.1 - (p.1 - q.1) ≺₀ W.mesh p q := by
  let x : Hy Q := W.incoming i (W.inner P .unstable i p)
  let y : Hy Q := W.incoming i (W.inner P .unstable i q)
  have hx : ‖x‖ ≲ 1 := (h.incoming_jet i (h.inner_size .unstable i hp)).size_base
  have hy : ‖y‖ ≲ 1 := (h.incoming_jet i (h.inner_size .unstable i hq)).size_base
  obtain ⟨hz,hl⟩ := h.inner_inc .unstable i hp hq
  have hd : ‖x-y‖ ≲ W.mesh p q := by
    simpa only [x,y,incoming,add_sub_add_left_eq_sub] using hz
  have he : W.ε * (W.g i x - W.g i y) ≺₀ W.mesh p q := by
    ugrow [h.small,h.g_inc i hx hy,hd]
  change W.T (W.t i) x - W.T (W.t i) y - (p.1 - q.1) ≺₀ W.mesh p q
  apply (Bound.of_ev_eq ?_).trans_little (hl.add he)
  filter_upwards [h.T_eq i x,h.T_eq i y] with _ a b
  rw [a,b]
  have : x.1 - y.1 = (W.inner P .unstable i p).1 - (W.inner P .unstable i q).1 :=
    add_sub_add_left_eq_sub _ _ _
  rarith [this]

private theorem change_iff (hp : Small W p) (hq : Small W q) :
    W.e i (W.bank P s i p) - W.e i (W.bank P s i q) - (p.1 - q.1) ≺₀ W.mesh p q ↔
    (W.bank P s i p).1.1 - (W.bank P s i q).1.1 - (p.1 - q.1) ≺₀ W.mesh p q := by
  let x : Hy ℝ := W.e i (W.bank P s i p) - W.e i (W.bank P s i q)
  let y : Hy ℝ := (W.bank P s i p).1.1 - (W.bank P s i q).1.1
  let z : Hy ℝ := p.1 - q.1
  have he : x - W.a i * y ≺₀ W.mesh p q := by
    apply (h.leg_inc i (h.bank_size s i hq) (h.bank_size s i hp)).trans_little
    ugrow [h.mesh₂ p q,h.bank_inc s i hp hq,h.small]
  have hz : z ≲ W.mesh p q := h.mesh₁ p q
  have hg := h.gain_close i
  have ht : (W.a i - 1) * z ≺₀ W.mesh p q := by ugrow [hg.tiny,hz]
  have hd : x-z - W.a i * (y-z) ≺₀ W.mesh p q :=
    (Bound.of_ev_eq (.of_forall (by intro; rarith))).trans_little (he.add ht)
  change x-z ≺₀ W.mesh p q ↔ y-z ≺₀ W.mesh p q
  constructor <;> intro hi <;> ugrow [hi,hd,hg.same]

theorem w_inc (hp : Small W p) (hq : Small W q) :
    W.w P s i p - W.w P s i q - (p.1 - q.1) ≺₀ W.mesh p q := by
  cases s
  · exact (h.change_iff .stable i hp hq).mp (h.stable_change i hp hq)
  · exact (h.change_iff .unstable i hp hq).mpr (h.unstable_change i hp hq)

theorem lift (hp : Small W p) :
    Ev (|W.lift s (W.t i) (W.bank P s i p) - p.1| ≤ W.height / 10) := by
  have hq := h.patch (h.zero_patch s i)
  have hd : W.lift s (W.t i) (W.bank P s i p) - p.1 ≺₀ W.ε := by
    apply (Bound.of_ev_eq ?_).trans_little ((h.w_inc s i hp hq).trans_bound (h.mesh_size hp hq))
    filter_upwards [h.base_bank s i] with _ a
    unfold c at a
    rw [show (W.root P s i 0).1 = 0 from rfl, sub_zero, Strings.lift, ← a]
    rfl
  ugrow [hd,h.height_pos,h.height]

end Live

/-! ## Verification -/

theorem Within.bounds {W : Loop} {P : Spec} (h : W.Within P) {K κ : ℝ}
    (hK : 0 ≤ K) (hκ : 0 ≤ κ) (s : End) (i : ℤ) {p} (hp : p ∈ W.patch)
    (hb : ‖W.bank P s i p‖ ≤ W.B)
    (hf : W.Fits K (W.t i) (W.bank P s i p))
    (hl : |W.lift s (W.t i) (W.bank P s i p) - p.1| ≤ W.height / 10)
    (hinc : ∀ᶠ q in 𝓝 p,
      ‖W.bank P s i q - W.bank P s i p‖ ≤ K * ‖q-p‖ ∧
      |W.w P s i q - W.w P s i p - (q.1 - p.1)| ≤ min (1/10) κ * ‖q-p‖ ∧
      (q.1 = p.1 → ‖W.feed P s i q - W.feed P s i p‖ ≤ κ * ‖q-p‖)) :
    (W.spindle P).Bounds W.toStrings W.j K κ s i p := by
  have hd := ((h.bank_cd s i hp).differentiableAt (by decide)).hasFDerivAt
  have hw : DifferentiableAt ℝ (W.w P s i) p :=
    ((((Strings.cd_port h.toClean s (h.leg i) hb).differentiableAt
      (by decide)).comp p hd.differentiableAt).fst.fst)
  have h₁ : ‖fderiv ℝ (W.w P s i) p - ContinuousLinearMap.fst ℝ ℝ (V 2)‖ ≤
      min (1/10) κ := by
    apply (hw.hasFDerivAt.sub hasFDerivAt_fst).le_of_lip' (by positivity)
    filter_upwards [hinc] with q a
    change ‖(_ - q.1) - (_ - p.1)‖ ≤ _
    rw [sub_sub_sub_comm]; exact a.2.1
  obtain ⟨ha,hdw⟩ := le_min_iff.mp h₁
  refine ⟨h.bank_cd s i hp, h.outer_bank .., hf, h.feed s i p hp,
    hd.le_of_lip' hK (hinc.mono fun _ a => a.1), ?_, ?_, ?_, fun he => he ▸ hl⟩
  · have he := ContinuousLinearMap.le_of_opNorm_le _ ha (1,0)
    rw [show ‖((1,0) : Q)‖ = 1 by simp [Prod.norm_def], mul_one] at he
    change dw (W.w P s i) p ∈ _
    change |dw (W.w P s i) p - 1| ≤ _ at he
    obtain ⟨a,b⟩ := abs_le.mp he
    exact ⟨by rarith [a], by rarith [b]⟩
  · intro x
    have he := ContinuousLinearMap.le_of_opNorm_le _ hdw (0,x)
    change ‖(_ - (0:ℝ))‖ ≤ _ at he
    rwa [sub_zero,show ‖((0,x) : Q)‖ = ‖x‖ by simp [Prod.norm_def]] at he
  · have hd' := ((h.feed_cd s i hp).differentiableAt (by decide)).hasFDerivAt
    let J := ContinuousLinearMap.inr ℝ ℝ (V 2)
    have hg : HasFDerivAt (fun x => (p.1,x)) J p.2 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have hk := hd'.comp _ hg
    intro x
    refine ContinuousLinearMap.le_of_opNorm_le _ (hk.le_of_lip' hκ ?_) x
    filter_upwards [hg.continuousAt.eventually hinc] with y a
    rw [← show ‖(p.1,y)-p‖ = ‖y-p.2‖ by simp [Prod.norm_def]]
    exact a.2.2 rfl

namespace Live
variable {W : Hy Loop} {P : Spec} (h : Live W P)
include h

theorem patch_nhds {p : Hy Pos} (hp : Ev (p ∈ W.patch))
    {F : Hy (Pos → Prop)} (hf : ∀ q : Hy Pos, Small W q → Ev (F q)) :
    Ev (∀ᶠ q in 𝓝 p, F q) := by
  have hb : Ev (∀ q : Pos, |q.1| ≤ 2*W.span → ‖q.2‖ ≤ 2*W.k.R → F q) :=
    ev_forall.mpr fun q => ev_imp.mpr fun a => ev_imp.mpr fun b =>
      hf q ⟨by ugrow [a,h.span], b⟩
  filter_upwards [hb,hp,h.tuned] with _ f b t
  have h₁ := continuous_fst.abs.continuousAt.eventually (eventually_lt_nhds
    (show |p.1| < 2*W.span by rarith [b.1,t.span_pos]))
  have h₂ := continuous_snd.norm.continuousAt.eventually (eventually_lt_nhds
    (show ‖p.2‖ < 2*W.k.R by rarith [b.2,t.R_pos]))
  filter_upwards [h₁,h₂] with q a₁ a₂ using f q a₁.le a₂.le

variable {K : Hy ℝ} (hK : Ev (0 < K)) (hbig : 1 ≺ K) {κ : ℝ} (hκ : 0 < κ)
include hK hbig hκ

theorem lip (s : End) (i : Hy ℤ) {p : Hy Pos} (hp : Ev (p ∈ W.patch)) :
    Ev (∀ᶠ q in 𝓝 p,
      ‖W.bank P s i q - W.bank P s i p‖ ≤ K * ‖q-p‖ ∧
      |W.w P s i q - W.w P s i p - (q.1 - p.1)| ≤ min (1/10) κ * ‖q-p‖ ∧
      (q.1 = p.1 → ‖W.feed P s i q - W.feed P s i p‖ ≤ κ * ‖q-p‖)) := by
  apply h.patch_nhds hp
  intro q hq
  have hb := h.patch hp
  refine Ev.and ?_ (Ev.and ?_ (ev_imp.mpr fun he => ?_))
  · vgrow [h.bank_inc s i hq hb,hK,hbig]
  · have hh := (h.w_inc s i hq hb).trans_bound (h.mesh_le q p)
    simpa only [abs_norm] using hh (show 0 < min (1/10) κ by positivity)
  · have hf := h.feed_inc s i hq hb
    unfold mesh at hf
    vgrow [hf,he,h.small,hκ]

theorem bounds (s : End) (i : Hy ℤ) {p : Hy Pos} (hp : Ev (p ∈ W.patch)) :
    Ev ((W.spindle P).Bounds W.toStrings W.j K κ s i p) := by
  have hs := h.patch hp
  have hb := h.bank_size s i hs
  have hf : Ev (W.Fits K (W.t i) (W.bank P s i p)) :=
    Ev.and (by ugrow [hb,hK,hbig]) (by ugrow [h.fit s i hs,hK,hbig])
  filter_upwards [h.safe,hK,hp,h.within hb,hf,h.lift s i hs,h.lip hK hbig hκ s i hp]
    with _ r k a b f l d using r.bounds k.le hκ.le s i a b f l d

omit hK hbig hκ in
theorem center_jet (i : Hy ℤ) {t : Hy ℝ} (ht : t ≲ 1) :
    JetAt.FiniteJet 3 1 (W.center P i) t := by
  have ha := h.lon_jet (h.lap_out .stable i) ht
  have hr := ha.then_base (h.rod_jet i (by ugrow [ha.size_base]))
  exact hr.then_base ((h.cast_jet i hr.size_base).of_le (.of_forall (by intro; decide)))

omit hκ in
theorem tangent (i : Hy ℤ) {t : Hy ℝ} (ht : Ev (|t| ≤ W.span)) :
    Ev (ContDiffAt ℝ 2 (W.center P i) t ∧ ‖deriv (W.center P i) t‖ ≤ K) := by
  have hj := h.center_jet i (h.in_span ht).bound
  exact (hj.cd.mono fun d => d.of_le (by decide)).and
    (by vgrow [(jet_deriv (k := 2) hj).size_base,hK,hbig])

/-- Checking the estimates: allow an arbitrarily slow unlimited
constant, and any positive standard small parameter. -/
theorem test : Ev ((W.spindle P).Good W.toStrings W.j K κ) := by
  have hb : Ev (∀ s i p, p ∈ W.patch → (W.spindle P).Bounds W.toStrings W.j K κ s i p) :=
    ev_end fun s => ev_forall.mpr fun i => ev_forall.mpr fun _ =>
      ev_imp.mpr fun hp => h.bounds hK hbig hκ s i hp
  have hc : Ev (∀ i t, |t| ≤ W.span →
      ContDiffAt ℝ 2 (W.center P i) t ∧ ‖deriv (W.center P i) t‖ ≤ K) :=
    ev_forall.mpr fun i => ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
      h.tangent hK hbig i ht
  have hf : Ev (∀ t, |t| ≤ W.span →
      deriv (W.lon P W.s.N) t ∈ Icc (9/10) (11/10) ∧
      W.bulge P W.s.N t ∈ Icc (1/K) K ∧
      |W.bulge P W.s.N t - W.bulge P W.s.N 0| ≤ κ) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have hs := h.in_span ht
    obtain ⟨hp,hz⟩ := h.bulge_return hs
    refine ((h.slope h.last hs).mem (by norm_num) (by norm_num)).and (Ev.and (Ev.and ?_ ?_) ?_)
    · ugrow [hp,hz,hK,hbig]
    · ugrow [hz,hK,hbig]
    · ugrow [h.bulge_close h.last hs,hκ]
  filter_upwards [h.safe,hb,hc,hf,h.linear] with _ r b c f l
  exact {
    strict := r.lon_strict _
    onto := r.lon_onto _
    zero := r.lon_zero _
    linear := l
    cd_f := fun _ => ((r.lon_cd W.s.N).of_le (by decide : (2:WithTop ℕ∞) ≤ 3)).contDiffAt
    slope := fun ht => (f _ ht).1
    bulge := fun ht => (f _ ht).2.1
    close := fun ht => (f _ ht).2.2
    periodic := r.center_periodic
    periodic_bank := r.bank_periodic
    chord := r.center_chord
    cd_center := fun i _ ht => (c i _ ht).1
    tangent := fun i _ ht => (c i _ ht).2
    root_mem := r.root
    root_eq := r.root_eq
    bounds := fun s i _ hp => b s i _ hp
    center_pair := r.center_pair
    stable := r.stable
    unstable := r.unstable
  }

end Live

/-! ## Uniformity and assembly -/

private theorem cross {Y : Spindle} {X : Strings} {j : Node} {K K' κ κ' : ℝ}
    (a : Y.Good X j K κ') (b : Y.Good X j K' κ) : Y.Good X j K κ :=
  { a with
    close := b.close
    bounds := fun s i _ hp =>
      { a.bounds s i hp with
        shear := (b.bounds s i hp).shear
        contraction := (b.bounds s i hp).contraction } }

private theorem huge_nat {n : Hy ℕ} (h : Near atTop n) :
    1 ≺ (n : ℝ) + 1 := by
  rintro ⟨C,_,hc⟩
  obtain ⟨m,hm⟩ := exists_nat_gt C
  have hb : Ev (m ≤ n) := h (eventually_ge_atTop m)
  apply ev_const.mp
  filter_upwards [hb,hc] with _ b c
  rw [abs_one,mul_one] at c
  have : (m:ℝ) ≤ n := Nat.cast_le.mpr b
  rarith [this,hm,(abs_le.mp c).2]

theorem family_good {P : Spec} {A : Hy (Set Loop)}
    (h : ∀ W : Hy Loop, Ev (W ∈ A) → Live W P) :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ κ : Hy ℝ, Ev (0 < κ) ∧ κ ≺ 1 ∧
      Ev (∀ W ∈ A, (W.spindle P).Good W.toStrings W.j M κ) := by
  have step (κ : ℝ) (hκ : 0 < κ) : ∃ M : ℝ, 1 ≤ M ∧
      Ev (∀ W ∈ A, (W.spindle P).Good W.toStrings W.j M κ) := by
    by_contra! hn
    obtain ⟨n,hg,hb⟩ := overspill
      (fun n => ¬∀ W ∈ A, (W.spindle P).Good W.toStrings W.j (n+1) κ)
      (fun n => ev_not.mpr (hn _ (le_add_of_nonneg_left (Nat.cast_nonneg _))))
    exact (ev_not.mp hb) (ev_forall.mpr fun W => ev_imp.mpr fun hw =>
      (h W hw).test (.of_forall (by intro; positivity)) (huge_nat hg) hκ)
  obtain ⟨M,hM,h₁⟩ := step 1 zero_lt_one
  obtain ⟨n,hg,hb⟩ := overspill
    (fun n => ∀ W ∈ A, (W.spindle P).Good W.toStrings W.j M (n+1 : ℝ)⁻¹) (by
      intro n
      obtain ⟨_,_,h₂⟩ := step (n+1 : ℝ)⁻¹ (by positivity)
      filter_upwards [h₁,h₂] with _ a b W hw using cross (a W hw) (b W hw))
  exact ⟨M,hM,(n+1 : ℝ)⁻¹,.of_forall (by intro; positivity),by ugrow [huge_nat hg],hb⟩

theorem Feels.congr {W Z : Hy Loop} (h : Feels W) (he : Ev (W = Z)) : Feels Z where
  fare i hi := by
    apply (Bound.of_ev_eq ?_).trans_strict (h.fare i ?_)
    · exact he.mono fun e => by rw [e]
    · filter_upwards [he,hi] with _ e a using by rwa [e]
  corner i := by
    have hc := h.corner i
    obtain ⟨δ,c,hδ,hc',hneg,hgap⟩ := hc.gap
    refine ⟨?_,?_,δ,c,hδ,hc',?_,?_⟩
    · intro p hp
      apply (Bound.of_ev_eq ?_).trans (hc.jets p hp)
      exact he.mono fun e => by rw [e]
    · filter_upwards [he,hc.mix] with _ e a using by rwa [← e]
    · filter_upwards [he,hneg] with _ e a using by rwa [← e]
    · intro p hp
      obtain ⟨hb,hg⟩ := hgap p (by filter_upwards [he,hp] with _ e a using by rwa [e])
      exact ⟨hb,by filter_upwards [he,hg] with _ e a using by rwa [← e]⟩
  clean := by filter_upwards [he,h.clean] with _ e a using by rwa [← e]
  node := by filter_upwards [he,h.node] with _ e a using by rwa [← e]
  tune := by filter_upwards [he,h.tune] with _ e a using by rwa [← e]
  legs := by filter_upwards [he,h.legs] with _ e a using by rwa [← e]
  seed := h.seed.congr (he.mono fun e => by rw [e])
  small := (Bound.of_ev_eq (he.mono fun e => by rw [e])).trans_strict h.small
  large := h.large.trans_bound (Bound.of_ev_eq (he.mono fun e => by rw [e]))
  length := ⟨(Bound.of_ev_eq (he.mono fun e => by rw [e])).trans h.length.1,
    h.length.2.trans (Bound.of_ev_eq (he.mono fun e => by rw [e]))⟩

/-- The cyclic recurrence theorem. -/
public theorem recurAPI [Recur.API] : RecurAPI where
  build {X K B nodes} hX h := by
    let v : Hy (Node → Desk → Loop) := fun j d => ⟨X d,j,B⟩
    let A : Hy (Set Loop) := {W | ∃ j ∈ nodes, ∃ d ∈ K, v j d = W}
    have ha : Family A := by
      intro W hw
      obtain ⟨j,hj⟩ := ev_exists.mp hw
      obtain ⟨d,hd⟩ := ev_exists.mp hj.right
      exact Feels.congr ⟨h d hd.left j hj.left⟩ hd.right
    obtain ⟨P,hp⟩ := ha.launch
    obtain ⟨M,hM,κ,hκ,ht,hb⟩ := family_good hp
    have hr : Ev (∀ W ∈ A, W.Running P ∧ W.Verdict W.B W.j) :=
      ev_forall.mpr fun W => ev_imp.mpr fun hw => (hp W hw).running.and (ha W hw).verdict
    refine ⟨M,hM,κ,hκ,ht,?_⟩
    filter_upwards [hX,hb,hr] with _ hx g r j hj
    have hv : ∀ d ∈ K, v j d ∈ A := fun d hd => ⟨j,hj,d,hd,rfl⟩
    refine ⟨fun d => (v j d).spindle P, fun d hd =>
      ⟨g _ (hv d hd),?_,(r _ (hv d hd)).2⟩⟩
    have htends : (v j d).Varies P (𝓝[K] d) (v j) :=
      ⟨(r _ (hv d hd)).1, eventually_mem_nhdsWithin.mono (fun a h => (r _ (hv a h)).1),
        fun _ => rfl,hx d hd⟩
    exact htends.spindle

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Strong.Loop.recurAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Loop
