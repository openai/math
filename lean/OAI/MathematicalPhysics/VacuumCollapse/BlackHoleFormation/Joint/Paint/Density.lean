module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.ReachProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Isolation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Paint density: the periodic-shell argument

See `Frame.density`. A point in the interior at time zero having arbitrarily
old causal predecessors in the annulus is approximable (on the same slice)
by points reached chronologically from the **exact periodic pin** an
integral number of periods earlier.

The proof uses past-trapped rays. If we cannot paint the point directly,
a blow-up argument forces exponential convergence of such rays to the pin
in the past. Then we can chase them by a chain of chronological steps; this
is where we pay a tiny perturbation on the present slice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.Density

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter SmoothBranching.Geometry SmoothBranching.Geometry.ReachAux SmoothBranching.Lor SmoothBranching.Bichar
open scoped Topology Matrix.Norms.Elementwise

/-!
## A tangential pin in a periodic shell

Baseline hypotheses and notation for density of paint from an exact pin slice.
All causal/chronological calculations before the final conclusion can be done in
the ambient open regular locus `Ω`. The shell barriers enforce that curves
with endpoints in the shell remain there.
-/

section

def band (a b : ℝ) := {x : V 3 | rad x ∈ Icc a b}

structure Frame (g : Met) (a b P : ℝ) (e : Phase) : Prop where
  setup : Setup g a b
  tangent : Pin.Tangency g P (band a b) e
  pos : 0 < P
  per : shift P g = g

def clk (P : ℝ) (n : ℕ) := -(n * P)

abbrev C (g : Met) := (ofSlice g).Causal (Ω g)
abbrev I (g : Met) := (ofSlice g).Chron (Ω g)

def Step (g : Met) (P : ℝ) (x y : V 3) :=
  I g (tx 0 x) (tx P y)

def Paints (g : Met) (P : ℝ) (e : Phase) : Set (V 3) :=
  {y | ∃ n : ℕ, I g (tx (clk P n) e.1) (tx 0 y)}

variable {g : Met} {a b P : ℝ} {e : Phase}

lemma clk_zero (P : ℝ) : clk P 0 = 0 := by simp [clk]

lemma clk_succ (P : ℝ) (n) : P + clk P (n+1) = clk P n := by
  simp [clk]; ring

private lemma move [PathTheory] {x y : V 4} {d : ℝ} (hd : shift d g = g) (h : I g x y) :
    I g (x + tx d 0) (y + tx d 0) := by
  apply h.map
  · exact fun _ hz => (regular_shift d).mp (by rw [hd]; exact hz)
  · intro z _
    exact (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr (contDiffAt_id.add contDiffAt_const)
  · intro z _ v hv
    change (Cone.ofSlice (g _)).time _
    rw [show g _ = _ from congrFun hd z, jac_mulVec, fderiv_add_const, fderiv_fun_id]
    exact hv

namespace Frame

variable (h : Frame g a b P e)
include h

lemma clk_anti : StrictAnti (clk P) := by
  intro i j hij
  exact neg_lt_neg (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) h.pos)

lemma per_clk (n : ℕ) : shift (clk P n) g = g := by
  simpa [clk] using Pin.shift_int_multiple h.per (-(n : ℤ))

variable [PathTheory]

lemma step {x y : V 3} (s : Step g P x y) (n : ℕ) :
    I g (tx (clk P (n+1)) x) (tx (clk P n) y) := by
  simpa only [← tx_add, add_zero, zero_add, clk_succ] using move (h.per_clk (n+1)) s

variable [Graph.BarrierAPI] [ReachAPI] [Pin.IsolationAPI]

lemma asym (i j : ℕ) {x : V 3} (hx : x ∈ band a b) :
    ¬ I g (tx (clk P i) x) (tx (clk P j) x) := by
  intro loop
  have hs (t) : tx t x ∈ shell a b := (Pin.cage_tx ..).mpr hx
  have L := h.setup.chron loop (hs _) (hs _)
  have he : tx (clk P j) x = tx (clk P i) x + ((i : ℤ)-j) • tx P 0 := by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← tx_smul, smul_zero, ← tx_add, add_zero]
    simp only [clk, Int.cast_sub, Int.cast_natCast]
    ring_nf
  rw [he] at L
  obtain ⟨m, conv, short⟩ := (h.tangent.pinned h.setup h.pos h.per).clear
  refine h.setup.no_chron_loop conv (fun n => ?_) _ L
  obtain ⟨s,p,c⟩ := short n
  exact ⟨s, p, ReachAPI.flight s h.pos p c⟩

end Frame

end

/-!
## First-order paint criterion

A null ray with a slightly displaced endpoint gives a chronological pair
when the leading-order displacement pairs strictly positively with its
final (past-raising) momentum. Apply this to steps near the pin after
perturbing the starting phase; then the criterion simplifies using the
neutral contact return on the pin.
-/

section
open SmoothBranching.Extensions

variable {α : Type*} {l : Filter α} {g : Met} {s t : ℝ} {e : Phase}

section Delta

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : α → ℝ} {x y z : α → E} {u v a : E}

structure Small (l : Filter α) (δ : α → ℝ) : Prop where
  lim : Tendsto δ l (𝓝 0)
  pos : ∀ᶠ i in l, 0 < δ i

def Delta (l : Filter α) (δ : α → ℝ) (x y : α → E) (v : E) : Prop :=
  Tendsto (fun i => (δ i)⁻¹ • (x i - y i)) l (𝓝 v)

lemma Delta.refl : Delta l δ x x 0 := by simp [Delta, tendsto_const_nhds]

lemma Delta.symm (h : Delta l δ x y u) : Delta l δ y x (-u) := by
  simpa only [Delta, ← smul_neg, neg_sub] using Tendsto.neg h

lemma Delta.trans (h : Delta l δ x y u) (k : Delta l δ y z v) :
    Delta l δ x z (u + v) := by
  simpa only [Delta, ← smul_add, sub_add_sub_cancel] using Tendsto.add h k

lemma Small.move (hd : Small l δ) (x : α → E) (v : E) :
    Delta l δ (fun i => x i + δ i • v) x v :=
  tendsto_const_nhds.congr' (hd.pos.mono fun i hi =>
    by dsimp; rw [add_sub_cancel_left, inv_smul_smul₀ hi.ne'])

lemma Delta.lim (h : Delta l δ x y u) (hd : Small l δ)
    (hy : Tendsto y l (𝓝 a)) : Tendsto x l (𝓝 a) := by
  have H := (hd.lim.smul h).add hy
  rw [zero_smul, zero_add] at H
  exact H.congr' (hd.pos.mono fun i hi => by rw [smul_inv_smul₀ hi.ne', sub_add_cancel])

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Delta.pair {z w : α → F} {v : F}
    (h : Delta l δ x y u) (k : Delta l δ z w v) :
    Delta l δ (fun i => (x i, z i)) (fun i => (y i, w i)) (u, v) :=
  Tendsto.prodMk_nhds h k

lemma Delta.fst {x y : α → E × F} {u}
    (h : Delta l δ x y u) :
    Delta l δ (fun i => (x i).1) (fun i => (y i).1) u.1 :=
  continuous_fst.continuousAt.tendsto.comp h

open Asymptotics in
lemma Delta.map {f : E → F} {f' : E →L[ℝ] F}
    (h : Delta l δ x y v) (hd : Small l δ) (hy : Tendsto y l (𝓝 a))
    (hf : HasStrictFDerivAt f f' a) :
    Delta l δ (fun i => f (x i)) (fun i => f (y i)) (f' v) := by
  have hx := h.lim hd hy
  have he := (isBigO_refl (fun i => (δ i)⁻¹) l).smul_isLittleO
    (hf.isLittleO.comp_tendsto (hx.prodMk_nhds hy))
  have hz := he.norm_right.tendsto_zero_of_tendsto (Tendsto.norm h)
  simpa only [Function.comp_apply, ← smul_add, map_smul, sub_add_cancel, zero_add, Delta] using
    hz.add (f'.continuous.continuousAt.tendsto.comp h)

lemma tx_lim (t : ℝ) {x : α → V 3} {a} (hx : Tendsto x l (𝓝 a)) :
    Tendsto (fun i => tx t (x i)) l (𝓝 (tx t a)) :=
  (txCLE 3).continuous.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hx)

lemma Delta.slice (t : ℝ) {x y : α → V 3} {u} (h : Delta l δ x y u) :
    Delta l δ (fun i => tx t (x i)) (fun i => tx t (y i)) (tx 0 u) := by
  simp only [Delta, ← tx_sub, sub_self, ← tx_smul, mul_zero]
  exact tx_lim 0 h

end Delta

private lemma time_draw {G : Mat 4 4} {p u : V 3} (h : Sliced G) (hp : p ≠ 0)
    (hu : 0 < p ⬝ᵥ u) :
    ∃ M : ℝ, (Cone.ofSlice G).time (tx 0 u + M • tang G p) := by
  have hn : bil G (tang G p) (tx 0 u) < 0 := by
    have w := wav_dot h hp (tx 0 u)
    rw [dot_tx_zero, sp_wav] at w
    exact ((mul_pos_iff.mp (w ▸ hu)).resolve_left fun h' => (aff_neg h hp).not_gt h'.1).2
  obtain ⟨M,hM⟩ := exists_gt (max (0 : ℝ)
    (bil G (tx 0 u) (tx 0 u) / -(2 * bil G (tang G p) (tx 0 u))))
  obtain ⟨h0,hM⟩ := max_lt_iff.mp hM
  refine ⟨M, (Cone.ofSlice_time ..).mpr ⟨?_, by simpa using h0⟩⟩
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, tang_null h hp]
  rw [bil_comm h.isSymm (tx 0 u) (tang G p)]
  rw [div_lt_iff₀ (by linarith : 0 < -(2 * bil G (tang G p) (tx 0 u)))] at hM
  linarith

private abbrev lastV (g : Met) (s : ℝ) (e : Phase) (t : ℝ) :=
  tang (g (event g s e t)) (ray g s e t).2

private lemma end_der (h : Bichar.Lives g s e t) :
    HasDerivAt (event g s e) (lastV g s e t) t :=
  (hasDerivAt_id t).tx h.deriv.fst

lemma segment_causal [PathCalc] {u} {U : Set (V 4)} (le : u ≤ t)
    (k : ∀ v ∈ Icc u t, Bichar.Lives g s e v)
    (mem : ∀ v ∈ Icc u t, event g s e v ∈ U) :
    (ofSlice g).Causal U (event g s e u) (event g s e t) := by
  refine Causal.of_deriv le (fun v hv => (end_der (k v hv)).differentiableAt)
    (fun _ hv => mem _ hv) (fun v hv => ?_)
  rw [(end_der (k v hv)).deriv]
  exact tang_causal (k v hv).finish.1.sliced (k v hv).finish.2

lemma ray_causal [PathCalc] (h : Bichar.Lives g s e t) (hst : s ≤ t) :
    C g (tx s e.1) (event g s e t) := by
  rw [← event_self g s e]
  have k (u) (hu : u ∈ Icc s t) := h.sub (Icc_subset_uIcc hu)
  exact segment_causal hst k fun u hu => (k u hu).finish.1

private abbrev endpoint (g : Met) (s : ℝ) (z : Phase × ℝ) :=
  event g s z.1 z.2

private lemma endpoint_jet (h : Bichar.Lives g s e t) :
    ∃ L : Phase × ℝ →L[ℝ] V 4,
      HasStrictFDerivAt (endpoint g s) L (e,t) ∧ L (0,1) = lastV g s e t := by
  have H : ContDiffAt ℝ 1 (endpoint g s) (e,t) :=
    contDiffAt_snd.tx (h.p_cd1.comp (e,t) (contDiffAt_const.prodMk contDiffAt_id)).fst
  have D := H.hasStrictFDerivAt one_ne_zero
  exact ⟨_, D, (D.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t e).prodMk (hasDerivAt_id t))).unique (end_der h)⟩

variable {δ : α → ℝ}

private lemma Delta.chron [PathTheory] {x y : α → V 4} {v z : V 4}
    (h : Delta l δ y x v) (hd : Small l δ)
    (hx : Tendsto x l (𝓝 z)) (hz : z ∈ Ω g) (hv : (ofSlice g).time z v) :
    ∀ᶠ i in l, I g (x i) (y i) := by
  obtain ⟨B,hB,D,hD,H⟩ :=
    reg.toGoodOn.chron_displacement' (open_Ω.mem_nhds hz) hv
  filter_upwards [hx hB, h.lim hd hx hB, hd.pos, h hD] with i hx hy hi hh
  exact H _ hx _ hy _ (inv_pos.mpr hi) hh

/-- Sequence of rays starting at phases tending to a fixed ray.
Displace their endpoints to destinations `y` on the same time slice.
A strictly positive first-order pairing yields chronologicality. -/
lemma displace [PathTheory] [PushAPI]
    (h : Bichar.Lives g s e t) (hst : s < t)
    {f : α → Phase} (hf : Tendsto f l (𝓝 e))
    (hd : Small l δ)
    {y : α → V 3} {u : V 3}
    (hy : Delta l δ y (fun i => (pRay g s (f i) t).1) u)
    (hu : 0 < (ray g s e t).2 ⬝ᵥ u) :
    ∀ᶠ i in l, I g (tx s (f i).1) (tx t (y i)) := by
  obtain ⟨M,hM⟩ := time_draw h.finish.1.sliced h.finish.2 hu
  let c i := t + δ i • (-M)
  have hc : Delta l δ (fun _ => t) c M := by
    simpa only [neg_neg] using (hd.move (fun _ => t) (-M)).symm
  have ht := hc.symm.lim hd tendsto_const_nhds
  obtain ⟨L,D,d⟩ := endpoint_jet h
  have A := ((Delta.refl (x := f)).pair hc).map hd (hf.prodMk_nhds ht) D
  have J := (hy.slice t).trans A
  rw [show L (0,M) = M • lastV g s e t by rw [← d, ← map_smul]; simp] at J
  have K := J.chron (g := g) hd (D.continuousAt.tendsto.comp (hf.prodMk_nhds ht)) h.finish.1 hM
  filter_upwards [K, ht.eventually (eventually_gt_nhds hst),
    (tendsto_const_nhds.prodMk_nhds (hf.prodMk_nhds ht)).eventually h.eventually]
    with i hi hi' hl
  exact Setup.push.right (ray_causal hl hi'.le) hi

lemma ray_closure [PathTheory] [PushAPI] (h : Bichar.Lives g s e t) (hst : s < t) :
    (pRay g s e t).1 ∈ closure {y | I g (tx s e.1) (tx t y)} := by
  have hd : Small (𝓝[>] (0 : ℝ)) id := ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id,
    self_mem_nhdsWithin⟩
  have hy := hd.move (fun _ => (pRay g s e t).1) (ray g s e t).2
  exact mem_closure_of_tendsto (hy.lim hd tendsto_const_nhds)
    (displace h hst tendsto_const_nhds hd hy (by rw [← rad_sq]; exact pow_pos h.rad_pos _))

namespace Frame

variable {a b P : ℝ} (h : Frame g a b P e)
include h

lemma derivative :
    HasStrictFDerivAt (fun z => pRay g 0 z P) (Pin.dProjective g e P) e :=
  ((h.tangent.goes P).p_cd1.comp e (f := fun z => (0,z,P))
    (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))).hasStrictFDerivAt one_ne_zero

private lemma raw_fixed : ray g 0 e P = e := by
  have U := h.tangent.neutral
  rw [mult, h.tangent.unit, one_div, inv_eq_one] at U
  exact (normed_eq U).symm.trans h.tangent.fixed

/-- First-order freedom at either endpoint (or both) for steps near
the pin. Importantly, the displaced starting/ending positions need not
be measured against the pin: we allow varying comparison rays, with no
rate on their convergence to the pin. -/
lemma freedom [PathTheory] [PushAPI] {f : α → Phase} (hf : Tendsto f l (𝓝 e))
    (hd : Small l δ) {x y : α → V 3} {v w}
    (hx : Delta l δ x (fun i => (f i).1) v)
    (hy : Delta l δ y (fun i => (pRay g 0 (f i) P).1) w)
    (hlt : e.2 ⬝ᵥ v < e.2 ⬝ᵥ w) :
    ∀ᶠ i in l, Step g P (x i) (y i) := by
  have he : Delta l δ (fun i => (x i,(f i).2)) f (v,0) :=
    hx.pair Delta.refl
  have D := he.map hd hf h.derivative
  refine displace (h.tangent.goes P) h.pos (he.lim hd hf) hd (hy.trans D.fst.symm) ?_
  rw [h.raw_fixed, ← sub_eq_add_neg, dotProduct_sub, sub_pos, ← taut, h.tangent.taut_d,
    h.tangent.neutral, one_mul]
  exact hlt

end Frame

end

/-!
## Ancient rays sampled period-by-period

They approach the pin in phase. No such sample (one period or more
behind the present) can step chronologically to the pin, since then
it could step to deeper samples also, creating a loop. Under failure of
paint of the present, the converse step is prohibited as well.
-/

section

structure Track (g : Met) (a b P : ℝ) (e : Phase) (f : ℕ → Phase) : Prop
    extends Frame g a b P e where
  past (i : ℕ) {t : ℝ} (ht : t ≤ 0) :
    Through g (shell a b) (clk P i) (f i) t
  flow (i j : ℕ) : pRay g (clk P i) (f i) (clk P j) = f j

variable {g : Met} {a b P : ℝ} {e : Phase}

lemma Frame.clk_le (h : Frame g a b P e) (i) : clk P i ≤ 0 :=
  (h.clk_anti.antitone (Nat.zero_le i)).trans_eq (clk_zero P)

lemma Frame.track [ReachAPI] (h : Frame g a b P e) {x : V 3}
    (ancient : ∀ D, ∃ y, (ofSlice g).Causal (shell a b) y (tx 0 x) ∧ y 0 ≤ D) :
    ∃ f, Track g a b P e f ∧ (f 0).1 = x := by
  obtain ⟨p, -, hp⟩ := ReachAPI.past h.setup (x := tx 0 x) fun D =>
    (ancient (-D)).imp fun y ⟨hy,hle⟩ => ⟨hy, by rw [tx_zero]; linarith⟩
  rw [tx_zero, sp_tx] at hp
  have ht (i) := hp _ (h.clk_le i)
  exact ⟨fun i => pRay g 0 (x,p) (clk P i),
    ⟨h, fun i _ hle => (ht i).p_iff.mpr (hp _ hle),
      fun i j => (ht i).lives.p_comp (ht j).lives⟩,
    by dsimp; rw [clk_zero, pRay_self]; rfl⟩

namespace Track

variable {f : ℕ → Phase} (h : Track g a b P e f)
include h

private lemma here (i) : (f i).1 ∈ band a b :=
  (Pin.cage_tx ..).mp (h.past i le_rfl).start

lemma return_eq (i) : pRay g 0 (f (i+1)) P = f i := by
  rw [← h.per_clk (i+1), pRay_shift, zero_add, clk_succ]
  exact h.flow _ _

private lemma stays (t : ℝ) :
    ∀ᶠ i in atTop, Through g (shell a b) 0 (f i) t := by
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const h.pos).eventually
    (eventually_ge_atTop t)] with i hi
  have V (z : V 4) : z ∈ shell a b ↔ z + tx (clk P i) 0 ∈ shell a b :=
    Pin.cage_add_tx (K := band a b) _ _
  rw [← h.per_clk i, through_shift _ V, zero_add]
  exact h.past i (sub_nonpos.mpr hi)

lemma lim : Tendsto f atTop (𝓝 e) := by
  rw [tendsto_iff_ultrafilter]
  intro L hL
  have unit (i) : rad (f i).2 = 1 := by
    rw [← h.flow i i]
    exact (h.past i (h.clk_le i)).lives.rad_pRay
  obtain ⟨y, ⟨-,hu⟩, hy⟩ := ((isCompact_rad_le b).prod (isCompact_rad_eq 1)).ultrafilter_le_nhds'
    (L.map f) (show ∀ᶠ i in (L : Filter ℕ), _ from
      .of_forall fun i => ⟨(h.here i).2, unit i⟩)
  change Tendsto f L (𝓝 y) at hy
  have ys (t) : Through g (shell a b) 0 y t := by
    have H := h.setup.through_limit (t := t) hu (tx_lim 0 hy.fst_nhds) hy.snd_nhds
    simp only [tx_zero, sp_tx, Prod.mk.eta] at H
    exact H (hL (h.stays t))
  exact h.tangent.uniq y ⟨hu,ys⟩ ▸ hy

variable [PathTheory]

private lemma chain {i j} (hji : j ≤ i) :
    C g (tx (clk P i) (f i).1) (tx (clk P j) (f j).1) := by
  have H := ray_causal (h.past i (h.clk_le j)).lives (h.clk_anti.antitone hji)
  change C g _ (tx _ (pRay g _ _ _).1) at H
  rwa [h.flow] at H

variable [PushAPI]

lemma approx {i} (hi : 0 < i) :
    (f 0).1 ∈ closure {y | I g (tx (clk P i) (f i).1) (tx 0 y)} := by
  have H := ray_closure (h.past i (h.clk_le 0)).lives (h.clk_anti hi)
  rwa [h.flow, clk_zero] at H

lemma no_step_from (hn : (f 0).1 ∉ Paints g P e) (i) :
    ¬ Step g P e.1 (f i).1 := by
  intro hs
  have H := Setup.push.left (h.step hs i) (h.chain (Nat.zero_le i))
  rw [clk_zero] at H
  exact hn ⟨_, H⟩

variable [Graph.BarrierAPI] [ReachAPI] [Pin.IsolationAPI]

lemma no_step_to (i) :
    ¬ Step g P (f (i+1)).1 e.1 := by
  intro hs
  have ev := (h.step hs i).eventually_right reg.toGoodOn open_Ω
  obtain ⟨j,hj,k⟩ := ((eventually_ge_atTop (i+1)).and
    ((tx_lim _ h.lim.fst_nhds).eventually ev)).exists
  exact h.asym j i (h.here j) (Setup.push.right (h.chain hj) k)

end Track

end

/-!
## Exponential approach under a no-paint hypothesis

A non-painted present excludes pin-to-track steps; the reverse steps
were excluded by loop-freeness alone. Thus first-order offsets between
pin and track must be annihilated by the tautological form.

If convergence is not exponential, we can normalize around broad peaks
of the offset norm so as to extract an entire nonzero bounded orbit of
the linearized return in this kernel. This contradicts side hyperbolicity.
-/

section

def Decay (s : ℕ → ℝ) := ∃ r ∈ Ioo (0 : ℝ) 1, ∃ C, ∀ n, s n ≤ C * r ^ n

/-- Peak selection. Among exceptions to an exponential bound with slow
rate, pick one above half the supremum (absolute height). A nearby point
exceeding twice that height would be exceptional too. -/
private lemma peak {s : ℕ → ℝ} (hs : BddAbove (range s)) (hn : ¬ Decay s) (k : ℕ) :
    ∃ n ≥ k, 0 < s n ∧ ∀ m, n ≤ m+k → s m ≤ 2 * s n := by
  have hpow : ∀ᶠ r : ℝ in 𝓝 1, 2⁻¹ < r ^ k :=
    (tendsto_id.pow k).eventually (eventually_gt_nhds (by norm_num))
  obtain ⟨r,hr,h0,h1⟩ := ((hpow.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one))).exists
  obtain ⟨B,hB⟩ := ((finite_Iio k).image (fun n => s n / r ^ n)).bddAbove
  let C := max B 0
  let X := {n | C * r ^ n < s n}
  have hc : 0 ≤ C := le_max_right ..
  have hx : X.Nonempty := by
    by_contra he
    exact hn ⟨r, ⟨h0,h1⟩, C, fun n => not_lt.mp fun h => he ⟨n,h⟩⟩
  have ub (n) (he : n ∈ X) : s n ≤ sSup (s '' X) :=
    le_csSup (hs.mono (image_subset_range ..)) (mem_image_of_mem s he)
  have hp : 0 < sSup (s '' X) := by
    obtain ⟨n,h⟩ := hx
    exact lt_of_le_of_lt (by positivity : 0 ≤ C * r ^ n) (lt_of_lt_of_le h (ub n h))
  obtain ⟨_, ⟨n,he,rfl⟩, sp⟩ := exists_lt_of_lt_csSup (hx.image s) (half_lt_self hp)
  change C * r ^ n < s n at he
  refine ⟨n, ?_, (half_pos hp).trans sp, fun m hmk => ?_⟩
  · exact not_lt.mp fun h => he.not_ge ((div_le_iff₀ (pow_pos h0 _)).mp
      ((hB ⟨n,h,rfl⟩).trans (le_max_left ..)))
  by_cases em : m ∈ X
  · exact (ub m em).trans (by linarith)
  refine (not_lt.mp em).trans ?_
  have hm : C * r ^ m * 2⁻¹ < s n :=
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hr.le (by positivity)
      _ = C * r ^ (m+k) := by rw [mul_assoc, pow_add]
      _ ≤ C * r ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le h1.le hmk) hc
      _ < _ := he
  linarith

variable {g : Met} {a b P : ℝ} {e : Phase}

namespace Track

variable {f : ℕ → Phase} (h : Track g a b P e f)
include h

private lemma side [PathTheory] [PushAPI] [Graph.BarrierAPI] [ReachAPI] [Pin.IsolationAPI]
    (hn : (f 0).1 ∉ Paints g P e)
    {l : Filter ℕ} [l.NeBot] {δ : ℕ → ℝ} (hd : Small l δ)
    {m : ℕ → ℕ} (hm : ∀ᶠ k in l, m k ≠ 0)
    {v : Phase} (hv : Delta l δ (fun k => f (m k)) (fun _ => e) v) :
    taut e v = 0 := by
  unfold taut
  apply le_antisymm
  · by_contra! ht
    have ev : ∀ᶠ k in l, Step g P e.1 (f (m k)).1 :=
      h.freedom tendsto_const_nhds hd Delta.refl
        (by simpa only [h.tangent.fixed] using hv.fst)
        (by rwa [dotProduct_zero])
    obtain ⟨k,hk⟩ := ev.exists
    exact h.no_step_from hn (m k) hk
  · by_contra! ht
    have ev : ∀ᶠ k in l, Step g P (f (m k)).1 e.1 :=
      h.freedom tendsto_const_nhds hd hv.fst (w := 0)
        (by simp only [h.tangent.fixed]; exact Delta.refl)
        (by rwa [dotProduct_zero])
    obtain ⟨k,hk,hne⟩ := (ev.and hm).exists
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [hi] at hk
    exact h.no_step_to i hk

omit h in
private lemma extract (l : Ultrafilter ℕ) {δ : ℕ → ℝ} (hd : Small l δ)
    {x : ℕ → Phase} (hb : ∀ᶠ k in (l : Filter ℕ), ‖x k - e‖ ≤ 2 * δ k) :
    ∃ v : Phase, ‖v‖ ≤ 2 ∧ Delta l δ x (fun _ => e) v := by
  simp_rw [← mem_closedBall_zero_iff]
  refine (isCompact_closedBall _ _).ultrafilter_le_nhds'
    (l.map (fun k => (δ k)⁻¹ • (x k - e))) ?_
  exact (hb.and hd.pos).mono fun k ⟨hk,hp⟩ => mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp, mul_comm]
    exact hk)

lemma decay [PathTheory] [PushAPI] [Graph.BarrierAPI] [ReachAPI] [Pin.IsolationAPI]
    (hn : (f 0).1 ∉ Paints g P e) : Decay (fun k => ‖f k - e‖) := by
  have lim : Tendsto (fun k => ‖f k - e‖) atTop (𝓝 0) := by
    simpa using (h.lim.sub_const e).norm
  by_contra bad
  choose n hi hp hb using peak lim.bddAbove_range bad
  let l : Ultrafilter ℕ := .of atTop
  have top : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let δ k := ‖f (n k) - e‖
  have hd : Small l δ :=
    ⟨(lim.comp (tendsto_atTop_mono hi tendsto_id)).mono_left top, .of_forall hp⟩
  let m (j : ℤ) k := ((n k : ℤ) - j).toNat
  have step (j) : ∀ᶠ k in (l : Filter ℕ), m j k = m (j+1) k + 1 ∧ n k ≤ m j k + k :=
    top ((eventually_gt_atTop j.toNat).mono fun k hk => by
      have := hi k
      unfold m; omega)
  choose v low hv using fun j => extract l hd (x := fun k => f (m j k)) (e := e)
    ((step j).mono fun k hk => hb k _ hk.2)
  have hz : v = 0 := by
    refine h.tangent.side v ?_ (fun j => h.side hn hd
      ((step j).mono fun _ h => by rw [h.1]; simp) (hv j)) ⟨_,low⟩
    intro j
    exact tendsto_nhds_unique_of_eventuallyEq (hv (j+1))
      ((hv j).map hd tendsto_const_nhds h.derivative)
      ((step j).mono fun _ hs => by dsimp; rw [hs.1, h.return_eq, h.tangent.fixed])
  have nz : ‖v 0‖ = 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq (Tendsto.norm (hv 0)) tendsto_const_nhds
      (.of_forall fun k => ?_)
    dsimp
    rw [show m 0 k = n k by simp [m], norm_smul, norm_inv, Real.norm_of_nonneg (hp k).le]
    exact inv_mul_cancel₀ (hp k).ne'
  simp [hz] at nz

end Track

def scale (q c : ℝ) (n : ℕ) := c * q ^ n

lemma scale_small {q c : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) :
    Small atTop (scale q c) where
  lim := by
    simpa using! (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).const_mul c
  pos := .of_forall fun _ => mul_pos hc (pow_pos hq.1 _)

lemma Decay.rate {f : ℕ → Phase} (h : Decay (fun k => ‖f k - e‖)) :
    ∃ q ∈ Ioo (0 : ℝ) 1, ∀ c > 0, Delta atTop (scale q c) f (fun _ => e) 0 := by
  obtain ⟨r,⟨hr,hr'⟩,C,hC⟩ := h
  obtain ⟨q,hq,hq'⟩ := exists_between hr'
  have hpos := hr.trans hq
  refine ⟨q, ⟨hpos,hq'⟩, fun c hc => ?_⟩
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hr hpos).le
    ((div_lt_one hpos).mpr hq)).const_mul (C / c)
  rw [mul_zero] at lim
  refine squeeze_zero_norm (fun k => ?_) lim
  rw [scale, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul,
    div_pow, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (hC k) (by positivity)

end

/-!
## Density by chasing from the deep past

Suppose the track's present isn't directly painted. Having exponential
decay of its past offsets, we perturb its positions at a slightly slower
exponential rate. Then:

* The perturbed positions chain chronologically by the positive excess
  test in `Frame.freedom`, uniformly for small amplitude and sufficiently
  far into the past.
* They can be entered from the exact pin in a single period, arbitrarily
  far back, since the phase offset is negligible.
* Thus they are painted. Their chronological future on the present slice
  is also painted, so (by openness and taking amplitudes to zero) this
  holds for the chronological future of the unperturbed track as well.
  This yields density by perturbing the present endpoint.
-/

section

variable {g : Met} {a b P : ℝ} {e : Phase}

private def moved (f : ℕ → Phase) (e : Phase) (q c : ℝ) (n : ℕ) :=
  (f n).1 + scale q c n • e.2

namespace Track

variable {f : ℕ → Phase} (h : Track g a b P e f)
include h

private lemma unit_pair : e.2 ⬝ᵥ e.2 = 1 := by
  rw [← rad_sq, h.tangent.unit, one_pow]

variable [PathTheory] [PushAPI] {q : ℝ}

private lemma steps (hq : q ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ i : ℕ × ℝ in atTop ×ˢ 𝓝[>] 0,
      Step g P (moved f e q i.2 (i.1+1)) (moved f e q i.2 i.1) := by
  let l : Filter (ℕ × ℝ) := atTop ×ˢ 𝓝[>] 0
  have hd : Small l (fun i => scale q i.2 i.1) := by
    have h2 : Tendsto Prod.snd l (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
    constructor
    · simpa only [mul_zero] using! h2.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).comp tendsto_fst)
    · exact (tendsto_snd.eventually self_mem_nhdsWithin).mono fun i hi =>
        mul_pos hi (pow_pos hq.1 _)
  have hf : Tendsto (fun i => f (i.1+1)) l (𝓝 e) :=
    h.lim.comp ((tendsto_add_atTop_nat 1).comp tendsto_fst)
  refine h.freedom hf hd (v := q • e.2) (w := e.2) ?_ ?_ ?_
  · simpa only [moved, scale, pow_succ, smul_smul, mul_assoc] using
      hd.move (fun i => (f (i.1+1)).1) (q • e.2)
  · simp only [h.return_eq]
    exact hd.move _ _
  · rw [dotProduct_smul, h.unit_pair, smul_eq_mul, mul_one]
    exact hq.2

private lemma enter (hq : q ∈ Ioo (0 : ℝ) 1) {c : ℝ} (hc : 0 < c)
    (rate : Delta atTop (scale q c) f (fun _ => e) 0) :
    ∀ᶠ n in atTop, Step g P e.1 (moved f e q c n) := by
  have hd := scale_small hq hc
  refine h.freedom tendsto_const_nhds hd Delta.refl (w := e.2 + 0) ?_ ?_
  · rw [h.tangent.fixed]
    exact (hd.move _ _).trans rate.fst
  · rw [dotProduct_zero, add_zero, h.unit_pair]
    exact one_pos

lemma density [Graph.BarrierAPI] [ReachAPI] [Pin.IsolationAPI] :
    (f 0).1 ∈ closure (Paints g P e) := by
  by_cases hp : (f 0).1 ∈ Paints g P e
  · exact subset_closure hp
  obtain ⟨q,hq,rate⟩ := (h.decay hp).rate
  obtain ⟨pa,ha,pb,hb,S⟩ := eventually_prod_iff.mp (h.steps hq)
  obtain ⟨N,aft⟩ := eventually_atTop.mp (ha.and (eventually_gt_atTop 0))
  refine closure_mono ?_ (h.approx (aft N le_rfl).2)
  intro y hy
  change I g (tx (clk P N) (f N).1) (tx 0 y) at hy
  have lim : Tendsto (fun c => moved f e q c N) (𝓝[>] 0) (𝓝 (f N).1) := by
    unfold moved scale
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have H : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
    simpa using (((H.mul_const (q^N)).smul_const e.2).const_add (f N).1)
  have ev := (tx_lim _ lim).eventually (hy.eventually_left reg.toGoodOn open_Ω)
  obtain ⟨c,start,hpb,hc⟩ := (ev.and (hb.and self_mem_nhdsWithin)).exists
  have thru n (hn : N ≤ n) :
      I g (tx (clk P n) (moved f e q c n)) (tx 0 y) := by
    induction n, hn using Nat.le_induction with
    | base => exact start
    | succ n hn ih => exact (h.step (S (aft n hn).1 hpb) n).trans ih
  obtain ⟨n,entry,hn⟩ := ((h.enter hq hc (rate c hc)).and (eventually_ge_atTop N)).exists
  exact ⟨_, (h.step entry n).trans (thru n hn)⟩

end Track

theorem Frame.density [PathTheory] [PushAPI] [Graph.BarrierAPI] [ReachAPI] [Pin.IsolationAPI]
    (h : Frame g a b P e) {x : V 3}
    (ancient : ∀ D, ∃ y, (ofSlice g).Causal (shell a b) y (tx 0 x) ∧ y 0 ≤ D)
    (hi : x ∈ interior (band a b)) {U} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, ∃ n > 0, (ofSlice g).Chron (tube a b (Iic 0)) (tx (clk P n) e.1) (tx 0 y) := by
  obtain ⟨f,hf,rfl⟩ := h.track ancient
  obtain ⟨y, ⟨hy,hb⟩, n, k⟩ := mem_closure_iff_nhds.mp hf.density _
    (inter_mem hU (mem_interior_iff_mem_nhds.mp hi))
  have ht : clk P n < 0 := k.temporal_lt reg.toGoodOn temp
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => ht.ne (by rw [h0, clk_zero]))
  obtain ⟨p,path,mem,left,right⟩ := h.setup.chron k
    ((Pin.cage_tx ..).mpr h.tangent.here) ((Pin.cage_tx ..).mpr hb)
  refine ⟨y,hy,n,hn,p,path,?_,left,right⟩
  intro t hti
  refine ⟨?_,mem hti⟩
  rcases hti.2.eq_or_lt with rfl | hlt
  · simp [right]
  have j := path.chron_of_lt (mem.mono_right h.setup.sub) hlt
    (Icc_subset_Icc hti.1 le_rfl)
  rw [right] at j
  exact (j.temporal_lt reg.toGoodOn temp).le

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Paint.Density
