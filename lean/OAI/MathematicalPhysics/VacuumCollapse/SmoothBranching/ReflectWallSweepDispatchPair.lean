module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Dispatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepDiracReduction

/-!
# Uniqueness for PEC

See `unique_closed`. We apply the flux argument of Region to the Dirac
energy current of Symbol. Difference energy is calculated using the
coframe of the first solution. This works even at the wall: alignment
and the common parity ensure the energy flux vanishes exactly.

Here also are shared estimates on Dirac energy and its divergence.
We organize estimates pointwise on hyper-points (often even for the
standard results), to use the simple order calculus and have uniformity
just where needed.

Finally (`smooth`), this uniqueness argument also improves
regularity, by setting up a constant-input trial for WP.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

namespace ADS.Sweep
open scoped VacuumCollapse.Extensions.Matrix

open CEFE Set Filter Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

namespace Dispatch
open SmoothBranching.Extensions Ultra.Extensions
open Metric

/-! ## Estimates at a point -/

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedAddCommGroup Z]

/-- Cost bound in a normed space. -/
def Fee (a : Hy ℝ) (x : Hy X) : Prop := ‖x‖ ≲ a

variable {x y : Hy X} {a b : Hy ℝ}

namespace Fee

lemma bound (h : Fee a x) : ‖x‖ ≲ a := h

lemma self (x : Hy X) : Fee ‖x‖ x := Bound.rfl

lemma mono (hx : Fee a x) (ha : a ≲ b) : Fee b x := hx.bound.trans ha

lemma congr (hx : Fee a x) (he : Ev (x = y)) : Fee a y :=
  hx.bound.congr (he.mono (congrArg norm)) (.of_forall rfl)

lemma cong (hx : Fee a x) (he : ∀ [UIdx], x = y) : Fee a y :=
  hx.congr (.of_forall (@he))

lemma zero : Fee (X := X) a 0 := by simpa [Fee] using (Bound.zero (y := a))

lemma of_real {r : Hy ℝ} (h : r ≲ a) : Fee a r := h.abs

lemma real {r : Hy ℝ} (h : Fee a r) : r ≲ a := (abs_same _).2.trans h.bound

lemma via (h : b ≲ a) (h' : ∀ [UIdx], ‖x‖ ≤ b) : Fee a x :=
  (Bound.of_le (.of_forall (norm_nonneg x)) (.of_forall (@h'))).trans h

lemma add (hx : Fee a x) (hy : Fee a y) : Fee a (x + y) :=
  via (hx.bound.add hy.bound) (norm_add_le ..)

lemma sub (hx : Fee a x) (hy : Fee a y) : Fee a (x - y) :=
  via (hx.bound.add hy.bound) (norm_sub_le ..)

lemma neg (hx : Fee a x) : Fee a (-x) :=
  via hx.bound (norm_neg _).le

lemma pair {y : Hy Y} (hx : Fee a x) (hy : Fee a y) : Fee a (x,y) :=
  via (hx.bound.add hy.bound) (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _)))

lemma fst {z : Hy (X × Y)} (h : Fee a z) : Fee a z.1 :=
  via h.bound (le_max_left _ _)

lemma snd {z : Hy (X × Y)} (h : Fee a z) : Fee a z.2 :=
  via h.bound (le_max_right _ _)

lemma eval {ι : Type} [Fintype ι] {z : Hy (ι → X)}
    (h : Fee a z) (i : ι) : Fee a (z i) :=
  via h.bound (norm_le_pi_norm _ _)

lemma const (c : X) : Fee 1 c := Bound.const _

lemma of_near {c : X} (h : Near (𝓝 c) x) : Fee 1 x := by
  obtain ⟨C, _, h⟩ := h.bounded
  exact bound_one_iff.mpr ⟨C, h.mono fun h => (abs_norm _).le.trans h.le⟩

end Fee

variable [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]
  {L : Hy (X →L[ℝ] Y)}

lemma Fee.clm (h : Fee a L) (hx : Fee b x) : Fee (a * b) (L x) :=
  via (h.bound.mul hx.bound) (L.le_opNorm x)

lemma Fee.cl (h : Fee 1 L) (hx : Fee a x) : Fee a (L x) := by
  simpa only [one_mul] using h.clm hx

lemma Fee.map (hx : Fee a x) (M : X →L[ℝ] Y) : Fee a (M x) :=
  (const M).cl hx

lemma above {u : ℝ} (hn : Near (𝓝 u) a) (hu : u ≠ 0) : 1 ≲ a := by
  by_contra he
  exact hu (hn.unique (near_zero he))

lemma Fee.near [FiniteDimensional ℝ X] (hx : Fee 1 x) : ∃ c, Near (𝓝 c) x := by
  let := FiniteDimensional.proper_real X
  obtain ⟨C, he⟩ := bound_one_iff.mp hx
  exact exists_near_of_norm_le (he.mono fun h => (abs_norm _).ge.trans h)

lemma Fee.diff (f : X → Y) {u v : X}
    (h : Fee a (x-y))
    (hx : Near (𝓝 u) x) (hy : Near (𝓝 v) y)
    (hf : ContDiffAt ℝ 1 f u) (hg : ContDiffAt ℝ 1 f v) :
    Fee a (f x - f y) := by
  by_cases e : u = v
  · subst v
    obtain ⟨C, S, hs, hf⟩ := hf.exists_lipschitzOnWith
    refine Bound.trans ?_ h.bound
    apply Bound.of_at C
    filter_upwards [hx.mem hs, hy.mem hs] with i hx hy
    rw [abs_norm, abs_norm]
    exact hf.norm_sub_le hx hy
  · have hb := above (hx.sub hy).norm (norm_ne_zero_iff.mpr (sub_ne_zero.mpr e))
    exact (of_near ((hx.map_nhds hf.continuousAt).sub (hy.map_nhds hg.continuousAt))).mono
      (hb.trans h.bound)

omit [NormedSpace ℝ Y] in
lemma Fee.zero_iff {z : Hy Y} : Fee 0 z ↔ Ev (z = 0) := by
  simp only [Fee, bound_zero_iff, norm_eq_zero]

/-- Coercivity estimate. -/
lemma quadratic [FiniteDimensional ℝ X] (B : Hy (X → ℝ)) (x : Hy X)
    (hom : Ev (∀ v t, B (t • v) = (t : ℝ)^2 * B v))
    (pos : ∀ u : X, u ≠ 0 → ∀ v : Hy X, Near (𝓝 u) v → B v ≐ 1) :
    B x ≐ ‖x‖^2 := by
  by_cases hz : Ev (x = 0)
  · refine SameOrder.of_ev_eq ?_
    filter_upwards [hz, hom] with i hx hv
    simpa [hx] using hv 0 0
  have hn : Ev (x ≠ 0) := ev_not.mpr hz
  let y : Hy X := ‖x‖⁻¹ • x
  have hy : Ev (‖y‖ = 1) :=
    hn.mono fun hx => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by simpa)]
  have hb : Fee 1 y := Bound.of_ev_eq hy
  obtain ⟨u, hu⟩ := hb.near
  have hne : u ≠ 0 := norm_ne_zero_iff.mp ((hu.norm.eq_of_const hy).trans_ne one_ne_zero)
  calc
    B x ≐ ‖x‖^2 * B y := SameOrder.of_ev_eq (by
      filter_upwards [hom, hn] with i h hn
      rw [← h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn), one_smul])
    _ ≐ ‖x‖^2 * 1 := SameOrder.rfl.mul (pos u hne y hu)
    _ ≐ ‖x‖^2 := SameOrder.of_ev_eq (.of_forall (mul_one _))

section
variable {f : Hy (X → Y)} {k : ℕ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.fee (hf : JetAt .base k a f x) : Fee a (f x) :=
  Budget.bound_base.mp hf.val

lemma Fee.constant {y : Hy Y} (hy : Fee a y) : JetAt .base k a (fun _ => y) x :=
  .const (Budget.bound_base.mpr hy)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.fee_comp (hf : JetAt .base k 1 f x)
    {g : Y → Z} {u : Y} (hn : Near (𝓝 u) (f x)) (hg : ContDiffAt ℝ k g u) :
    JetAt .base k 1 (fun x => g (f x)) x :=
  hf.comp_left (.of_near hg hn) (.const _)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.fee_post [FiniteDimensional ℝ Y] (hf : JetAt .base k 1 f x)
    {g : Y → Z} (hg : ContDiff ℝ k g) :
    JetAt .base k 1 (fun x => g (f x)) x := by
  obtain ⟨_, hn⟩ := hf.fee.near
  exact hf.fee_comp hn hg.contDiffAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt.fee_parts {p : Hy (V 4)} {f : Hy (V 4 → Y)}
    (hf : JetAt .base (k+1) a f p) : JetAt .base k a (parts f) p :=
  .pi (fun i => hf.pd i)

end

/-! ## Dirac estimates -/

open Gate (currentDiv)

def wind (m : V 4 → Mat 4 4) (s : V 4 → State) (p : V 4) :=
  Symbol.flow (m p) (s p)

lemma flow_coercive {m : Hy (Mat 4 4)} (h : Robust m) (s : Hy State) :
    Symbol.flow m s 0 ≐ ‖s‖^2 := by
  obtain ⟨M, hM, hn⟩ := h
  apply quadratic (fun v => Symbol.flow m v 0)
  · refine .of_forall fun v t => ?_
    rw [Symbol.flow, map_smul, map_smul, smul_apply, map_smul,
      smul_smul, sq]
    rfl
  · intro u hu v hv
    have hg := ((hn.prodMk hv).map_nhds (Symbol.cd_flow hM.det u).continuousAt).apply 0
    exact ⟨(Fee.of_near hg).real, above hg (Symbol.flow_pos hM.toTimeFrame hu).ne'⟩

lemma flow_zero (m : Mat 4 4) : Symbol.flow m 0 = 0 := by
  funext i
  rw [Symbol.flow, map_zero, map_zero]
  rfl

lemma cd_wind {m : V 4 → Mat 4 4} {s : V 4 → State} {p : V 4}
    (ht : Thread (m p) 0)
    (hm : ContDiffAt ℝ 1 m p) (hs : ContDiffAt ℝ 1 s p) :
    ContDiffAt ℝ 1 (wind m s) p :=
  ((Symbol.cd_flow ht.det (s p)).of_le (show 1 ≤ ∞ by decide)).comp p
    (f := fun x => (m x, s x)) (hm.prodMk hs)

def drag (m : V 4 → Mat 4 4) (p : V 4) : State →L[ℝ] State :=
  ∑ i : Fin 4, pd i (fun q => Symbol.symbol (m q) (Pi.single i 1)) p

section
variable {m : Hy (V 4 → Mat 4 4)} {p : Hy (V 4)} {s : Hy (V 4 → State)}

lemma jet_wind (ht : Robust (m p))
    (hm : JetAt .base 1 1 m p) (hs : JetAt .base 1 1 s p) :
    JetAt .base 1 1 (wind m s) p := by
  obtain ⟨M, hM, hn⟩ := ht
  obtain ⟨u, hu⟩ := hs.fee.near
  exact (hm.prodMk hs).fee_comp (hn.prodMk hu)
    ((Symbol.cd_flow hM.det u).of_le (by decide))

lemma fee_drag (ht : Robust (m p)) (hm : JetAt .base 1 1 m p) :
    Fee 1 (drag m p) := by
  obtain ⟨M, hM, hn⟩ := ht
  refine (JetAt.sum (k := 0) (x := p) (A := 1)
    (f := fun i => pd i (fun q => Symbol.symbol (m q) (Pi.single i 1))) (fun i _ => ?_)).fee
  refine JetAt.pd i ?_
  exact hm.fee_comp hn (((Symbol.cd_symbol hM.det).clm_apply contDiffAt_const).of_le (by decide))

/-- Divergence of the PEC energy current: quadratic estimate. -/
lemma div_wind (ht : Robust (m p)) (hm : JetAt .base 1 1 m p)
    (hs : Ev (DifferentiableAt ℝ s p))
    (hv : Fee a (s p)) (hp : Fee a (principal (m p) (parts s p))) :
    currentDiv (wind m s) p ≲ a ^ 2 := by
  have h := hv.map Symbol.pair
  refine (((h.clm hp).real.const_mul 2).add
    (h.clm ((fee_drag ht hm).cl hv)).real).congr ?_ (.of_forall (sq _).symm)
  filter_upwards [ht.thread, hm.cd, hs] with i ht hm hs
  exact (Symbol.div_flow ht.det (hm.differentiableAt (by decide)) hs).symm

end

/-! ## Geometry consequences of solving -/

variable {K E : Set (V 4)} {d : Drum} {g : Lor (flat 4)} {p : V 4}
  {P : Problem} {w u : V 4 → State}

lemma plumb_closed (hs : ∀ p ∈ K, P.Sol d w p) :
    Plumb d (P.lor w) K := by
  intro p hp
  have h := hs p hp
  filter_upwards [nhdsWithin_le_nhds (h.cd_metric.eventually (by decide)),
    nhdsWithin_le_nhds (h.cd_cof.continuousAt (isOpen_thread.mem_nhds h.thread))]
    with q hq ht
  exact ⟨.of_thread ht, rfl, hq.continuousAt.continuousWithinAt⟩

lemma robust_closed {q : Hy (V 4)} (hs : P.Sol d w p) (hq : Near (𝓝 p) q) :
    Robust (P.cof w q) :=
  ⟨_, hs.thread, hq.map_nhds hs.cd_cof.continuousAt⟩

lemma tracks_closed (hs : ∀ p ∈ K, P.Sol d w p) :
    Tracks d (P.lor w) K (P.metric w) where
  bound p hp := by
    obtain ⟨_, h, hn⟩ := hp.near
    exact .of_near ((hs _ h).cd_metric.of_le (by decide)) hn
  symm p hp := by
    obtain ⟨_, h, hn⟩ := hp.near
    exact (robust_closed (hs _ h) hn).thread.mono fun ht =>
      (Upright.of_thread ht).sliced.isSymm
  limit _ hp := ⟨_, Near.const _, (hs _ hp).upright, fun _ => id⟩

lemma plumb_tracks (hk : K ⊆ d.tube)
    (hs : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q) :
    Plumb d (P.lor w) K ∧ Tracks d (P.lor w) K (P.metric w) :=
  ⟨Problem.plumb hs, tracks_closed fun _ h => (hs _ h).self_of_nhdsWithin (hk h)⟩

/-- When checking vanishing wall flux, one can work at
relative-interior points of K, even for checking at a point on
its outer boundary (except bottom and stopping set). -/
lemma tangent_closed [Lor.PathCalc] (hd : DrainedTo d g K E) (hg : Plumb d g K)
    (hp : p ∈ K \ E) (ht : p 0 ≠ 0) (hw : p ∈ d.wall)
    {J : V 4 → V 4} (hc : ContinuousAt J p)
    (h : ∀ q ∈ d.wall, K ∈ 𝓝[d.tube] q → d.conormal q ⬝ᵥ J q = 0) :
    d.conormal p ⬝ᵥ J p = 0 := by
  obtain ⟨f, hf⟩ := Way.exists_of ht
  have hs := hd.sub hp.1
  obtain ⟨hc', hg', hv⟩ := f.cone hg hp.1 hs
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds.dotProduct (hc.tendsto.comp (ray_lim p (f.sign • up))))
    tendsto_const_nhds ?_
  filter_upwards [down_step (f.down hd hp hf) hs hc' hg' hv] with t ht
  have he : sp (p - t • f.sign • up) = sp p := by simp [sp_sub, sp_smul, up]
  have hw' := h _ (show sp _ ∈ d.rim from he.symm ▸ hw) ht
  simpa only [Function.comp_apply, Drum.conormal, he] using hw'

/-! ## Pair energy -/

def pairWind (P : Problem) (w u : V 4 → State) :=
  wind (P.cof w) (fun p => w p - u p)

lemma pair_zero (h : w p = u p) : pairWind P w u p = 0 := by
  rw [pairWind, wind, h, sub_self, flow_zero]

lemma odd_wall (hp : p ∈ d.wall) (hw : P.Sol d w p) :
    Symbol.oddL (P.shadow p).normal (w p).spin = 0 :=
  congrArg State.spin (hw.bc hp)

lemma wall_aligned (hp : p ∈ d.wall) (hw : ∀ᶠ q in 𝓝[d.wall] p, P.Sol d w q) :
    Symbol.Aligned (P.cof w p) (d.conormal p) (P.shadow p).normal :=
  have hs := hw.self_of_nhdsWithin hp
  Problem.aligned hp (hw.mono fun _ h => h.valid) (congrArg State.tr (hs.bc hp)) hs.thread.det

lemma pair_tangent (hp : p ∈ d.wall)
    (hw : ∀ᶠ q in 𝓝[d.wall] p, P.Sol d w q ∧ P.Sol d u q) :
    d.conormal p ⬝ᵥ pairWind P w u p = 0 := by
  apply Symbol.wall_flow (wall_aligned hp (hw.mono fun _ h => h.1)) (d.conormal_zero p)
  obtain ⟨hw, hu⟩ := hw.self_of_nhdsWithin hp
  change Symbol.oddL _ ((w p).spin - (u p).spin) = 0
  rw [map_sub, odd_wall hp hw, odd_wall hp hu, sub_self]

/-- Residual on a field u with its zeroth-order value reset. -/
def reset (P : Problem) (u : V 4 → State) (x : V 4 × State) : State :=
  residOp (P.c, (P.a x.1, slowParts P.α P.a x.1),
    (x.2, slowParts P.α u x.1), P.force (x.1,x.2.I.Ω))

lemma cd_reset (hw : P.Sol d w p) (hu : P.Sol d u p) :
    ContDiffAt ℝ 1 (reset P u) (p,w p) := by
  have hf := (hw.valid.cd_force (w p).I.Ω).of_le (show 1 ≤ 2 by decide)
  have hF : ContDiffAt ℝ 1 (fun x => P.force (x.1,x.2.I.Ω)) (p,w p) :=
    ContDiffAt.comp _ hf
      (contDiffAt_fst.prodMk (cd_omega.contDiffAt.comp _ contDiffAt_snd))
  unfold reset
  refine ContDiffAt.comp _ (cd_residOp ?_) (contDiffAt_const.prodMk
    ((((hw.valid.cd_a.of_le (by decide)).comp _ contDiffAt_fst).prodMk
      ((cd_slowParts _ hw.valid.cd_a).comp _ contDiffAt_fst)).prodMk
        ((contDiffAt_snd.prodMk ((cd_slowParts _ hu.cd).comp _ contDiffAt_fst)).prodMk hF)))
  exact hw.thread.det

lemma reset_eq (hα : P.α = 1) (hw : P.Sol d w p) (hu : P.Sol d u p) :
    reset P u (p,u p) - reset P u (p,w p) =
      principal (P.cof w p) (parts (fun q => w q - u q) p) := by
  have he : reset P u (p,u p) = P.resid w p := hu.eqn.trans hw.eqn.symm
  have hs : parts (fun q => w q - u q) p = parts w p - parts u p :=
    funext fun i => pd_sub (hw.cd.differentiableAt (by decide))
      (hu.cd.differentiableAt (by decide))
  have hl : principal (P.cof w p) (parts w p - parts u p) =
      principal (P.cof w p) (parts w p) - principal (P.cof w p) (parts u p) := by
    simp only [Symbol.principal_eq, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
  rw [he, hs, hl]
  simp only [Problem.resid, Problem.cof, Problem.source, reset, residOp, hα,
    Reduction.slowParts_one, sub_sub_sub_cancel_right, add_sub_add_right_eq_sub]

lemma pair_div (hα : P.α = 1) (hc : IsCompact K)
    (hw : ∀ p ∈ K, P.Sol d w p ∧ P.Sol d u p)
    (p : Hy (V 4)) (hp : Ev (p ∈ K)) :
    currentDiv (pairWind P w u) p ≲ pairWind P w u p 0 := by
  obtain ⟨q, hq, hn⟩ := hc.exists_near hp
  obtain ⟨ha,hb⟩ := hw _ hq
  have hr := robust_closed ha hn
  have hm : JetAt .base 1 1 (P.cof w) p := .of_near (ha.cd_cof.of_le (by decide)) hn
  refine Bound.trans ?_ (flow_coercive hr (w p - u p)).2
  refine div_wind hr hm ?_ (.self _) ?_
  · refine hp.mono fun h => ?_
    obtain ⟨ha,hb⟩ := hw p h
    exact (ha.cd.sub hb.cd).differentiableAt (by decide)
  refine (Fee.diff (reset P u) ?_
    (hn.prodMk (hn.map_nhds hb.cd.continuousAt)) (hn.prodMk (hn.map_nhds ha.cd.continuousAt))
    (cd_reset hb hb) (cd_reset ha hb)).congr
      (hp.mono fun h => reset_eq hα (hw _ h).1 (hw _ h).2)
  exact ((Fee.zero (X := V 4)).pair (Fee.self (w p - u p)).neg).cong
    (Prod.ext (sub_self _).symm (neg_sub ..))

/-! ## Uniqueness -/

/-- Two solutions on a drained compact, agreeing at the feet and stop,
agree throughout. -/
theorem unique_closed [Lor.PathCalc] (hα : P.α = 1)
    (hd : DrainedTo d (P.lor w) K E)
    (hw : ∀ p ∈ K, P.Sol d w p ∧ P.Sol d u p)
    (hb : ∀ x : V 3, tx 0 x ∈ K → w (tx 0 x) = u (tx 0 x))
    (he : ∀ p ∈ E, w p = u p) :
    ∀ p ∈ K, w p = u p := by
  have hb' : ∀ p ∈ K, p 0 = 0 → w p = u p := by
    intro p hp ht
    have ee : tx 0 (sp p) = p := ht ▸ tx_sp p
    rw [← ee]
    exact hb _ (ee.symm ▸ hp)
  have hg := plumb_closed (fun _ hp => (hw _ hp).1)
  suffices h : ∀ p ∈ K, pairWind P w u p 0 = 0 by
    intro p hp
    by_contra hne
    exact (Symbol.flow_pos (hw p hp).1.thread.toTimeFrame
      (sub_ne_zero.mpr hne)).ne' (h p hp)
  refine density_pointwise hd hg ?_ (pair_div hα hd.compact hw)
    (fun _ hp => congrFun (pair_zero (he _ hp)) 0)
    (fun _ hp ht => congrFun (pair_zero (hb' _ hp ht)) 0)
  intro p hp
  obtain ⟨ha,hb⟩ := hw p hp
  have hc : ContDiffAt ℝ 1 (pairWind P w u) p :=
    cd_wind ha.thread (ha.cd_cof.of_le (by decide))
      ((ha.cd.sub hb.cd).of_le (by decide))
  refine ⟨hc, Symbol.flow_causal ha.thread _, fun hwall => ?_⟩
  by_cases he' : p ∈ E
  · rw [pair_zero (he p he'), dotProduct_zero]
  by_cases ht : p 0 = 0
  · rw [pair_zero (hb' p hp ht), dotProduct_zero]
  refine tangent_closed hd hg ⟨hp, he'⟩ ht hwall hc.continuousAt fun q hq hk => ?_
  refine pair_tangent hq ?_
  filter_upwards [nhdsWithin_mono _ d.wall_subset_tube hk] with _ h
  exact hw _ h

def Root (R : V 3 → Prop) (p : V 4) : Prop := p 0 = 0 → R (sp p)

lemma root_tx {R : V 3 → Prop} {x : V 3} (h : Root R (tx 0 x)) : R x :=
  sp_tx 0 x ▸ h (by simp)

lemma root_halo (R : Hy (V 3 → Prop))
    (h : ∀ x : Hy (V 3), d.Halo K (tx 0 x) → Ev (R x))
    {p : Hy (V 4)} (hp : d.Halo K p) :
    Ev (Root R p) := by
  by_cases he : Ev (p 0 = 0)
  · exact (h (sp p) (hp.congr (he.mono fun he => he ▸ (tx_sp p).symm))).mono
      fun h _ => h
  · exact (ev_not.mpr he).mono fun h ht => (h ht).elim

lemma unique_hy [Lor.PathCalc] {d : Drum} {g : Lor (flat 4)} {K E : Set (V 4)}
    {P : Hy Problem} {w u : Hy (V 4 → State)}
    (hα : Ev (P.α = 1))
    (hd : DrainedTo d g K E) (hg : Plumb d g K) (ht : Tracks d g K (P.metric w))
    (hw : ∀ p : Hy (V 4), d.Halo K p → Ev (P.Sol d w p ∧ P.Sol d u p))
    (hb : ∀ x : Hy (V 3), d.Halo K (tx 0 x) → Ev (w (tx 0 x) = u (tx 0 x)))
    (he : ∀ p : Hy (V 4), d.Halo E p → Ev (w p = u p)) :
    ∀ p : Hy (V 4), d.Halo K p → Ev (w p = u p) := by
  let R : Hy (V 3 → Prop) := fun x => w (tx 0 x) = u (tx 0 x)
  refine transfer hd hg ht
    (fun p => (P.Sol d w p ∧ P.Sol d u p) ∧ Root R p)
    (fun p => w p = u p) (fun p => w p = u p)
    (fun _ hp => (hw _ hp).and (root_halo R hb hp)) he ?_
  exact hα.mono fun hα _ _ hd _ hw => unique_closed hα hd (fun _ h => (hw _ h).1)
    (fun _ h => root_tx (hw _ h).2)

lemma unique [Lor.PathCalc] {d : Drum} {P : Problem} {w u : V 4 → State} {K E : Set (V 4)}
    (hα : P.α = 1)
    (hd : DrainedTo d (P.lor w) K E)
    (hw : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q ∧ P.Sol d u q)
    (hb : ∀ x : V 3, tx 0 x ∈ K → ∀ᶠ y in 𝓝[d.base] x, w (tx 0 y) = u (tx 0 y))
    (he : ∀ p ∈ E, ∀ᶠ q in 𝓝[d.tube] p, w q = u q) :
    ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, w q = u q := by
  obtain ⟨hg,ht⟩ := plumb_tracks hd.sub (fun p h => (hw p h).mono fun _ h => h.1)
  intro p hp
  refine eventually_iff_near.mpr fun q hq =>
    unique_hy (ev_const.mpr hα) hd hg ht
      (fun _ h => h.ev hw) ?_ (fun _ h => h.ev he) q (.of_within hp hq)
  intro x hx
  obtain ⟨y,hy,h⟩ := hx.slice
  exact h.mem (hb y hy)

/-! ## Smoothness via WP and uniqueness -/

lemma jet_zero_near {s : Set X} {u : X} {f : X → Y} {k : ℕ}
    (hs : UniqueDiffOn ℝ s) (hn : Near (𝓝[s] u) x)
    (hf : ContDiffAt ℝ k f u) (he : f =ᶠ[𝓝[s] u] (fun _ => 0)) :
    JetAt .base k a f x := by
  refine JetAt.of_bound (Budget.bound_base.mpr Bound.zero) (hn.mem (s := {y | ContDiffAt ℝ k f y ∧ jnorm k f y ≤ 0}) ?_)
  filter_upwards [nhdsWithin_le_nhds (hf.eventually (by simp)), self_mem_nhdsWithin,
    eventually_eventually_nhdsWithin.mpr he] with y hf hy he
  exact ⟨hf, ((jnorm_congr_rel hs hy hf contDiffAt_const he).trans (FlatAt.zero.jets _)).le⟩

lemma jet_resid {k : ℕ} (h : 0 < k)
    (hp : p ∈ d.tube)
    (hw : ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q ∧ ContDiffAt ℝ k w q)
    (hn : P.Nice d p ∧ SmoothNear P.a p)
    {q : Hy (V 4)} (hq : Near (𝓝[d.tube] p) q) :
    JetAt .base (k-1) a (P.resid w) q := by
  refine jet_zero_near d.uniqueDiffOn_tube hq ?_ (hw.mono fun _ h => h.1.eqn)
  obtain ⟨hs,hc⟩ := hw.self_of_nhdsWithin hp
  refine Problem.cd_resid ?_ ?_ ((hn.1.smooth_force _).cd.of_le (cast_le_infty _))
    hs.thread.det <;> rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_one_add_one h.ne']
  · exact hc
  · exact hn.2.cd.of_le (cast_le_infty _)

lemma jet_gap {k : ℕ} (hp : p ∈ d.wall) (hw : ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q)
    {q : Hy (V 4)} (hq : Near (𝓝 p) q) :
    JetAt .base k a (P.gap d w ∘ d.retract) q := by
  refine JetAt.zero.congr (hq.mem (eventually_eventually_nhds.mpr ?_))
  refine (Drum.tendsto_retract hp).eventually
    (show ∀ᶠ y in 𝓝[d.wall] p, P.gap d w y = 0 from ?_)
  filter_upwards [hw.filter_mono (nhdsWithin_mono _ d.wall_subset_tube),
    self_mem_nhdsWithin] with y hy hp
  exact hy.bc hp

lemma smooth_unique [Lor.PathCalc] [WP] {b : V 3 → State}
    (hα : P.α = 1) (hd : Drained d (P.lor w) K) (hclean : Clean d.tube w)
    (hw : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q)
    (hb : ∀ x : V 3, tx 0 x ∈ K → ∀ᶠ y in 𝓝[d.base] x, w (tx 0 y) = b y)
    (ht : Trial d K (price 0) a P b w) (hf : Fine d K P b) :
    ∀ p ∈ K, SmoothNear w p := by
  obtain ⟨u, hu⟩ := WP.solve ht
  obtain ⟨hg,hm⟩ := plumb_tracks hd.sub hw
  have he : ∀ p : Hy (V 4), d.Halo K p → Ev (w p = u p) := by
    refine unique_hy (ev_const.mpr hα) hd.toEmpty hg hm
      (fun _ h => (h.ev hw).and (hu.sol _ h)) ?_ ?_
    · intro x hx
      obtain ⟨y,hy,h⟩ := hx.slice
      filter_upwards [h.mem (hb y hy), hu.bottom x hx] with i h h'
      exact h.trans h'.symm
    · intro _ h
      obtain ⟨_,h,_⟩ := h.near
      exact h.elim
  intro p hp
  have h : d.Halo K p := .std hp (hd.sub hp)
  exact ev_const.mp (((hu.smooth hf p h).and (h.germ _ he)).mono
    fun hh => hclean.smoothOfEq (hd.sub hp) hh.1 hh.2)

lemma smooth [Lor.PathCalc] [WP] {d : Drum} {P : Problem} {w : V 4 → State} {K : Set (V 4)}
    {b : V 3 → State}
    (hα : P.α = 1) (hd : Drained d (P.lor w) K)
    (hclean : Clean d.tube w)
    (hw : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q ∧ ContDiffAt ℝ (price 0) w q)
    (hn : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Nice d q ∧ SmoothNear P.a q)
    (hb : ∀ x : V 3, tx 0 x ∈ K →
      SmoothNear b x ∧ (∀ᶠ y in 𝓝[d.base] x, w (tx 0 y) = b y))
    (hc : ∀ x : V 3, tx 0 x ∈ K → ∀ᶠ y in 𝓝[d.rim] x, P.Corner d b y) :
    ∀ p ∈ K, SmoothNear w p := by
  obtain ⟨a,ha⟩ := exists_near (𝓝[>] (0 : ℝ))
  have hs : ∀ p ∈ K, ∀ᶠ q in 𝓝[d.tube] p, P.Sol d w q :=
    fun p h => (hw p h).mono fun _ h => h.1
  have hf : Fine d K P b := by
    refine ⟨fun p h => (h.ev hn).mono fun h => h.2, fun x h => ?_⟩
    obtain ⟨y,hy,h⟩ := h.slice
    exact h.of_within.mem (hb _ hy).1.eventually
  have hn' := fun p hp => (hn p hp).self_of_nhdsWithin (hd.sub hp)
  have hw' := fun p hp => (hw p hp).self_of_nhdsWithin (hd.sub hp)
  refine smooth_unique (a := a) hα hd hclean hs (fun x h => (hb x h).2)
    ⟨hd.compact, hd.sub, ha.mem_of_within, near_zero_iff.mp ha.of_within,
      fun _ h => (h.ev hn).mono fun h => h.1, .const _, .const _,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hf
  · intro p h
    obtain ⟨_,hq,h⟩ := h.near
    exact .of_near ((hn' _ hq).2.cd.of_le (cast_le_infty _)) h
  · intro p h τ hτ
    obtain ⟨_,hq,h⟩ := h.near
    obtain ⟨_,ht⟩ := (Fee.of_real hτ).near
    exact .of_near (((hn' _ hq).1.smooth_force _).cd.of_le (cast_le_infty _)) (h.prodMk ht)
  · intro p h hp
    obtain ⟨_,hq,h⟩ := h.near
    exact .of_near
      (((hn' _ hq).1.smooth_wall (h.closed d.isClosed_wall hp)).cd.of_le (cast_le_infty _)) h
  · intro p h
    obtain ⟨_,hq,h⟩ := h.near
    exact .of_near (hw' _ hq).2 h
  · intro p h
    obtain ⟨_,hq,h⟩ := h.near
    exact robust_closed (hw' _ hq).1 h
  · intro p h
    obtain ⟨_,hq,h⟩ := h.within
    exact jet_resid (by decide) (hd.sub hq) (hw _ hq) (hn' _ hq) h
  · intro p h hp
    obtain ⟨_,hq,h⟩ := h.near
    exact jet_gap (h.closed d.isClosed_wall hp) (hs _ hq) h
  · intro x h
    obtain ⟨y,hy,h⟩ := h.slice
    exact jet_zero_near d.uniqueDiffOn_base h
      ((cd_slice (hw' _ hy).2).sub ((hb _ hy).1.cd.of_le (cast_le_infty _)))
      ((hb _ hy).2.mono fun _ h => sub_eq_zero.mpr h)
  · intro x h hx
    refine (hf.time _ h).and ((hf.bottom x h).and ?_)
    obtain ⟨_,hy,h⟩ := h.slice
    exact (h.of_within.within hx).mem (hc _ hy)

end Dispatch
end ADS.Sweep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
