module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist.Normalize
public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.TwistSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Fixed
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Path

/-!
# Fixed-point continuation and persistence of the ellipticity tests

Choose targets using the steering generator P and the open
rotation tests of `Normalize`. This supplies an affine
limit frame at zero-spin limit, depending on a relative
spin and dial.

For the actual winding family of maps, with smooth
convergence near this limit, we can continue the
fixed point, normalization data, and spin derivative
test uniformly as winding parameters vary near zero.
Thus it will suffice to obtain nonzero twist for
arbitrarily small winding parameters on the mesh.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist

open Pair Filter Density Wind
open scoped ContDiff FrameCache Topology Real

noncomputable section

lemma smoothThru {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {f : E → F} {g : F → G} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g (f x)) : ContDiffAt ℝ ∞ (fun y => g (f y)) x :=
  hg.comp x hf

/-- Aimed pair of limiting frame families with fixed point. -/
structure Seed where
  f : Shape
  g : Shape
  ref : End
  P : End
  x : Pair
  good : (dial f g 1 0).Good
  smooth : ContDiffAt ℝ ∞ (fun z : Pair => dial f g z.1 z.2) (1, 0)
  aimed : Aimed ref P (dial f g 1 0).2.1 (dial f g 1 0).2.2
  fixed : (dial f g 1 0).planar x = x
  active : Active P f g

namespace Seed

variable (s : Seed)

abbrev both (u e : ℝ) : Frm := dial s.f s.g u e

abbrev A := (s.both 1 0).2.1

abbrev B := (s.both 1 0).2.2

def base (u e : ℝ) (x : Pair) : Pair × End :=
  ((s.both u e).planar x, (s.both u e).2.2)

private lemma regularTrace {ref A B} (hr : Regular ref A B) : tr A ≠ 2 := by
  rw [← hr.basisA.turn_tr]
  exact hr.apart.r2

lemma trace_ne : tr s.A ≠ 2 := regularTrace s.aimed.toRegular

private lemma targetAimed {ref P} (hc : ref.det = 1) (hp : test ref P ≠ 0) :
    Aimed ref P (target ref (π/2)) (target ref (π/3)) := by
  have ha : π/2 ∈ Set.Ioo 0 π :=
    ⟨by positivity, half_lt_self Real.pi_pos⟩
  have hb : π/3 ∈ Set.Ioo 0 π :=
    ⟨by positivity, div_lt_self Real.pi_pos (by norm_num)⟩
  exact {
    basisA := basis_target hc ha
    basisB := basis_target hc hb
    apart := by
      rw [turn, turn, angle_target hc ha, angle_target hc hb]
      exact apart_targets
    plane := by rwa [frame_target hc ha]
    normal := by rwa [frame_target hc hb] }

private lemma dial_smooth {f g : Shape} (hf : f.Smooth) (hg : g.Smooth) :
    ContDiffAt ℝ ∞ (fun z : Pair => dial f g z.1 z.2) (1, 0) := by
  have h₁ : ContDiffAt ℝ ∞ (fun z : Pair => (z.1, 0, z.2) : Pair → ℝ × Pair) (1, 0) :=
    contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd)
  have h₂ : ContDiffAt ℝ ∞ (fun z : Pair => (z.1, z.2, 0) : Pair → ℝ × Pair) (1, 0) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)
  exact (ContDiffAt.frmAfter (smoothThru h₂ hg.self_of_nhds) (smoothThru h₁ hf.self_of_nhds) :)

lemma obtain_seed {S : Station} {σs} (h : TwistInput S σs) :
    ∃ s : Seed, Available S σs s.f ∧ Available S σs s.g := by
  obtain ⟨P, hp, ht, h⟩ := h
  obtain ⟨ref, hc, ht⟩ := basis_test P hp ht
  let a : Frm := (0, target ref (π/2), target ref (π/3))
  have ha : a.Good := ⟨det_target _ hc, det_target _ hc⟩
  have htr : |tr a.2.1| < 2 := by
    have e : tr a.2.1 / 2 = 0 := (tr_target (π / 2) hc).trans Real.cos_pi_div_two
    rw [div_eq_zero_iff, or_iff_left (two_ne_zero' ℝ)] at e
    rw [e, abs_zero]
    exact zero_lt_two
  have hdr : Aimed ref P a.2.1 a.2.2 := targetAimed hc ht
  have hn : ∀ᶠ b in 𝓝 a, Aimed ref P b.2.1 b.2.2 :=
    hdr.eventually continuous_snd.fst.continuousAt continuous_snd.snd.continuousAt
  obtain ⟨f, g, af, ag, hf, hg, aim, act⟩ := h a ha htr _ hn
  change Aimed _ _ _ _ at aim
  have good : (dial f g 1 0).Good := hg.self_of_nhds.after hf.self_of_nhds
  obtain ⟨x, hx⟩ := good.fixed (regularTrace aim.toRegular)
  exact ⟨⟨f, g, ref, P, x, good, dial_smooth af.smooth ag.smooth, aim, hx, act⟩, af, ag⟩

end Seed

/-! ## Continuation around an affine limit -/

abbrev Fam (P : Type*) := Idx → P × Pair → Pair × End

def tail {P : Type*} [TopologicalSpace P] (p : P) : Filter (ℕ × P) :=
  atTop ×ˢ 𝓝 p

section

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]

lemma tail_fst (p : P) : Tendsto Prod.fst (tail p) atTop := tendsto_fst

lemma tail_snd (p : P) : Tendsto Prod.snd (tail p) (𝓝 p) := tendsto_snd

lemma tail_move {p : P} {q : Q} {f : ℕ × P → Q} (h : Tendsto f (tail p) (𝓝 q)) :
    Tendsto (fun z => (z.1, f z)) (tail p) (tail q) :=
  (tail_fst p).prodMk h

lemma tail_local {p : P} {M : ℕ × P → Prop} (h : ∀ᶠ z in tail p, M z) :
    ∀ᶠ z in tail p, ∀ᶠ t in 𝓝 z.2, M (z.1, t) := by
  obtain ⟨u, hu, v, hv, he⟩ := mem_prod_iff.mp h
  filter_upwards [(tail_fst p).eventually hu, (tail_snd p).eventually
    (eventually_eventually_nhds.mpr hv)] with z hz hv'
  exact hv'.mono fun _ ht => he ⟨hz, ht⟩

lemma tail_curry {p : P} {M : ℕ × P → Prop} (h : ∀ᶠ z in tail p, M z) :
    ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 p, M (n, t) :=
  h.curry

end

section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def data (s : Seed) (h : Fam P) (c : Idx → P → Pair) (i : Idx) (p : P) : Data :=
  jet s.ref (fun y => h i (p, y)) (c i p)

structure Based (s : Seed) (p : P) (h : Fam P) : Prop where
  cv : CV (p, s.x) h
  eq : (fun y => h none (p, y)) =ᶠ[𝓝 s.x] s.base 1 0

structure Orbit (s : Seed) (p : P) (h : Fam P) (c : Idx → P → Pair) : Prop
    extends Based s p h where
  center : CV p c
  x : c none p = s.x
  fixed : ∀ᶠ z in tail p, (h z.1 (z.2, c z.1 z.2)).1 = c z.1 z.2
  unique : ∀ᶠ z in tail (p, s.x), (h z.1 z.2).1 = z.2.2 → z.2.2 = c z.1 z.2.1

variable {s : Seed} {p : P} {h : Fam P} {c : Idx → P → Pair}

lemma Based.orbit [FiniteDimensional ℝ P] (b : Based s p h) : ∃ c, Orbit s p h c := by
  obtain ⟨a, d, cont, -⟩ := continuation s.good s.trace_ne s.fixed b.cv.conv.fst
    (b.eq.mono fun _ e => congrArg Prod.fst e)
  exact ⟨fun i => i.elim d a,
    b, ⟨cont.conv⟩, cont.center, cont.fixed, cont.unique⟩

lemma Based.flat (b : Based s p h) (hc : c none p = s.x) :
    data s h c none p = flat s.ref s.x s.A s.B := by
  rw [data, hc]
  exact jet_flat s.ref b.eq

lemma Based.family [FiniteDimensional ℝ P] (b : Based s p h)
    (hc : CV p c) (hx : c none p = s.x) : Family p (data s h c) := by
  have e := b.flat hx
  unfold data at *
  exact jet_family hc (by rw [hx]; exact b.cv) (by rw [e]; exact s.aimed.toRegular)

lemma Orbit.tendsto (o : Orbit s p h c) :
    Tendsto (fun z => c z.1 z.2) (tail p) (𝓝 s.x) :=
  o.x ▸ (o.center.conv.tendsto)

lemma Orbit.eval (o : Orbit s p h c) :
    Tendsto (fun z => (z.1, z.2, c z.1 z.2)) (tail p) (tail (p, s.x)) :=
  tail_move ((tail_snd p).prodMk_nhds o.tendsto)

variable [FiniteDimensional ℝ P]

lemma Orbit.fam (o : Orbit s p h c) : Family p (data s h c) :=
  o.family o.center o.x

lemma Orbit.regular (o : Orbit s p h c) :
    ∀ᶠ z in tail p, (data s h c z.1 z.2).OK :=
  o.fam.ok.eventually o.fam.A.conv.tendsto o.fam.B.conv.tendsto

end

/-! ## Criterion for one return -/

def readout (F : Cross 3) (y : Pair) : Pair × End :=
  ((F ((y,0),0)).1.1, (FrmLin.restrict (F.block ((y,0),0))).2)

def Covered (S : Station) (σ : ℝ) (h : ℝ × Pair → Pair × End) (x : Pair) : Prop :=
  ∃ leg : ℝ → Cross 3, (S.setup σ 0).Scaled leg (𝓝 (1,(x,0),0)) ∧
    (fun z => readout (leg z.1) z.2) =ᶠ[𝓝 (1,x)] h

def ellipse (leg : ℝ → Cross 3) (j : ℝ → Data) : Ellipse where
  leg := leg
  X u := (j u).X
  E u := (j u).E
  θ u := angle (j u).A
  φ u := angle (j u).B
  a u := re (avg (j u).T)
  b u := (j u).twist

lemma derivative_readout {F : Cross 3} {x}
    (hd : DifferentiableAt ℝ F ((x,0),0)) :
    fderiv ℝ (fun y => (readout F y).1) x = (FrmLin.restrict (F.block ((x,0),0))).1 := by
  have ha := (Cross.hasFDerivAt_block hd).comp (f := fun y => (y,0)) x (hasFDerivAt_prodMk_left ..)
  exact (ha.fst.fderiv :)

private lemma actual_models {S : Station} {σ} {leg : ℝ → Cross 3} {u x ref} {h : Maps}
    (hr : (S.setup σ 0).Scaled leg (𝓝 (u,(x,0),0)))
    (hs : ContDiffAt ℝ ∞ h x) (he : readout (leg u) =ᶠ[𝓝 x] h)
    (hx : (h x).1 = x) (ho : (jet ref h x).OK) :
    Models (jet ref h x) (readout (leg u)) := by
  have hp := hr.passes
  have hg := (hp.diag rfl).2
  rw [← jet_congr ref he] at ho ⊢
  refine jet_models (hs.congr_of_eventuallyEq he) (by rw [he.eq_of_nhds, hx]) ?_ hg.2 ho
  change (fderiv ℝ (fun y => (readout (leg u) y).1) x).det = 1
  rw [derivative_readout (hp.smooth.self_of_nhds.differentiableAt (by decide))]
  exact hg.1

private lemma ellipse_valid {leg} {j : ℝ → Data}
    (hm : ∀ᶠ u in 𝓝 1, Models (j u) (readout (leg u)))
    (hf : Family 1 (fun _ => j))
    (hv : Family ((1,0) : ℝ × Pair) (fun _ z => j z.1))
    (hs : deriv (fun u => angle (j u).A) 1 ≠ 0)
    (ht : (j 1).twist ≠ 0) :
    (ellipse leg j).Valid := by
  have xi := (CV.id ((1,0) : ℝ × Pair)).snd
  have chart := hv.opX.app xi
  have m := hm.self_of_nhds
  have eq : (ellipse leg j).gen = fun u => (j u).K := rfl
  exact {
    chart := chart.conv.eventually.mono fun _ h => h.contDiffAt
    frame := (hv.opE.app xi).conv.eventually.mono fun _ h => h.contDiffAt
    detX := by
      change (fderiv ℝ (j 1).X 0).det = 1
      rw [m.chart_deriv, m.detC]
      exact (smoothThru (contDiffAt_const.prodMk contDiffAt_id) chart.conv.contDiffAt :)
    detE := by
      change ((j 1).E 0).det = 1
      rw [m.E_zero, m.detD]
    angle := hf.angleA.conv.eventually.mono fun _ h => h.contDiffAt
    phase := hf.angleB.conv.eventually.mono fun _ h => h.contDiffAt
    coef := by
      rw [eq]
      exact hf.cvK.conv.eventually.mono fun _ h => h.contDiffAt
    spin := hs
    twist := ht
    planar := hm.mono fun _ h => h.planar
    normal := hm.mono fun u h v => by
      have eX : (ellipse leg j).X u = (j u).X := rfl
      have eE : (ellipse leg j).E u = (j u).E := rfl
      have eN : (ellipse leg j).normal u = fun y => (readout (leg u) y).2 := rfl
      have eR : rot ((ellipse leg j).θ u) = (j u).R := rfl
      have eS : rot ((ellipse leg j).φ u) = (j u).S := rfl
      simp only [Ellipse.normalError, eX, eE, eN, eR, eS, eq,
        show Ellipse.rad = radius from rfl]
      exact h.normal v }

section

variable {S : Station} {σ : ℝ} {ref : End} {h : ℝ × Pair → Pair × End} {x : ℝ → Pair}

def sliceJet (ref : End) (h : ℝ × Pair → Pair × End) (x : ℝ → Pair) (u : ℝ) : Data :=
  jet ref (fun y => h (u, y)) (x u)

structure Slice (S : Station) (σ : ℝ) (ref : End) (h : ℝ × Pair → Pair × End)
    (x : ℝ → Pair) : Prop where
  germ : Covered S σ h (x 1)
  smooth : ∀ᶠ z in 𝓝 (1, x 1), ContDiffAt ℝ ∞ h z
  center : ∀ᶠ u in 𝓝 1, ContDiffAt ℝ ∞ x u
  fixed : ∀ᶠ u in 𝓝 1, (h (u, x u)).1 = x u
  ok : ∀ᶠ u in 𝓝 1, (sliceJet ref h x u).OK
  spin : deriv (fun u => angle (sliceJet ref h x u).A) 1 ≠ 0
  twist : (sliceJet ref h x 1).twist ≠ 0

lemma Slice.result {R} (a : Slice S σ ref h x) (hp : 0 < σ) (hr : ‖x 1‖ < R) :
    Twisted (S.setup σ R) := by
  obtain ⟨leg, hl, he⟩ := a.germ
  have hx : CV 1 (fun _ => x) := ⟨cConv_fixed a.center⟩
  have hh : CV (1, x 1) (fun _ => h) := ⟨cConv_fixed a.smooth⟩
  let j := sliceJet ref h x
  have hf : Family 1 (fun _ => j) := (jet_family hx hh a.ok.self_of_nhds :)

  have hv : Family ((1,0) : ℝ × Pair) (fun _ z => j z.1) := by
    have ip := CV.id ((1,0) : ℝ × Pair)
    have k := CV.id (((1,0) : ℝ × Pair), x 1)
    exact (jet_family (ip.fst.post hx) ((k.fst.fst.prod k.snd).post hh) a.ok.self_of_nhds :)
  have hz := a.center.self_of_nhds.continuousAt.tendsto
  have hpnt := tendsto_id.prodMk_nhds hz
  have hm : ∀ᶠ u in 𝓝 1, Models (j u) (readout (leg u)) := by
    filter_upwards [hpnt.eventually a.smooth, hpnt.eventually he.eventually_nhds,
      (tendsto_id.prodMk_nhds ((hz.prodMk_nhds tendsto_const_nhds).prodMk_nhds
        tendsto_const_nhds)).eventually hl.eventually, a.fixed, a.ok] with u hs he hg e ho
    exact actual_models hg (smoothThru (contDiffAt_const.prodMk contDiffAt_id) hs)
      ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he) e ho
  refine ⟨_, ellipse_valid hm hf hv a.spin a.twist, ?_⟩
  have eq : (ellipse leg j).X 1 0 = x 1 := hm.self_of_nhds.X_zero
  rw [eq]
  refine ⟨hl, ?_⟩
  change ‖σ • x 1‖ < R * σ
  rw [norm_smul, Real.norm_of_nonneg hp.le, mul_comm R]
  exact mul_lt_mul_of_pos_left hr hp

end

/-! ## Returns with winding parameters -/

abbrev RealFam := Fam (Pair × ℝ)

def piece (h : RealFam) (n : Idx) (η : Pair) (z : ℝ × Pair) := h n ((η, z.1), z.2)

/-- Actual family with winding parameters. -/
structure Wound (S : Station) (σs : ℕ → ℝ) (s : Seed) (h : RealFam) : Prop where
  cv : CV ((0, 1), s.x) h
  eq : piece h none 0 =ᶠ[𝓝 (1, s.x)] fun z => s.base z.1 0 z.2
  mesh : ∀ᶠ z in tail ((0 : Pair), s.x), IsMesh z.2.1 →
    Covered S (σs z.1) (piece h z.1 z.2.1) z.2.2

namespace Wound

variable {S : Station} {σs : ℕ → ℝ} {s : Seed} {h : RealFam}
  {c : Idx → Pair × ℝ → Pair}
  (w : Wound S σs s h) (o : Orbit s (0, 1) h c)

include w

lemma based : Based s (0, 1) h :=
  ⟨w.cv, ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually w.eq :)⟩

include o

lemma flat_path :
    ∀ᶠ u in 𝓝 (1 : ℝ), (data s h c none (0, u)).A = (s.both u 0).2.1 := by
  have hc := o.center.conv.contDiffAt.continuousAt.tendsto
  rw [o.x] at hc
  have hc' := hc.comp (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [(tendsto_id.prodMk_nhds hc').eventually w.eq.eventually_nhds] with u hu
  have e : (fun y => h none ((0, u), y)) =ᶠ[𝓝 (c none (0, u))] s.base u 0 :=
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hu :)
  rw [data, jet_flat _ e]
  rfl

lemma spin_limit :
    deriv (fun u => angle (data s h c none (0, u)).A) 1 ≠ 0 := by
  let a := fun u => angle (data s h c none (0, u)).A
  have ha : ContDiffAt ℝ ∞ a 1 :=
    (smoothThru (contDiffAt_const.prodMk contDiffAt_id) o.fam.angleA.conv.contDiffAt :)
  have e : (fun u => tr (s.both u 0).2.1) =ᶠ[𝓝 1] fun u => 2 * Real.cos (a u) := by
    have hc := o.fam.A.conv.contDiffAt.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds tendsto_id)
    filter_upwards [w.flat_path o, hc.eventually o.fam.ok.basisA.eventually] with u he hb
    rw [← he]
    exact (hb.turn_tr.symm.trans (tr_rot _))
  have hd := ((ha.differentiableAt (by decide)).hasDerivAt.cos.const_mul 2).deriv
  intro hh
  apply s.active.spin
  change deriv (fun u => tr (s.both u 0).2.1) 1 = 0
  change deriv a 1 = 0 at hh
  rw [e.deriv_eq, hd, hh, mul_zero, mul_zero]

lemma spin_persists :
    ∀ᶠ z in tail ((0 : Pair), (1 : ℝ)),
      deriv (fun u => angle (data s h c z.1 (z.2.1, u)).A) z.2.2 ≠ 0 :=
  o.fam.angleA.derivRight.conv.tendsto.eventually_ne (w.spin_limit o)

private lemma slice :
    ∀ᶠ z in tail (0 : Pair), IsMesh z.2 → (data s h c z.1 (z.2,1)).twist ≠ 0 →
      Slice S (σs z.1) s.ref (piece h z.1 z.2) (fun u => c z.1 (z.2, u)) := by
  have hp : Tendsto (fun z => (z.1, z.2, 1)) (tail (0 : Pair)) (tail (0, (1 : ℝ))) :=
    tail_move ((tail_snd _).prodMk_nhds tendsto_const_nhds)
  have hm := tail_move ((tail_snd _).prodMk_nhds (o.tendsto.comp hp))
  filter_upwards [
    hm.eventually w.mesh,
    (o.eval.comp hp).eventually (tail_local w.cv.conv.eventually_contDiffAt),
    hp.eventually (tail_local o.center.conv.eventually_contDiffAt),
    hp.eventually (tail_local o.fixed),
    hp.eventually (tail_local o.regular),
    hp.eventually (w.spin_persists o)]
    with z hm hs hc hf hr ha mesh tw
  rcases z with ⟨n, η⟩
  dsimp only [Function.comp_def] at *
  have send : Tendsto (fun u => (η, u)) (𝓝 (1 : ℝ)) (𝓝 (η,1)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨hm mesh, ?_, ?_, send.eventually hf, send.eventually hr, ha, tw⟩
  · have cont : Continuous (fun t : ℝ × Pair => ((η, t.1), t.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    filter_upwards [(cont.tendsto (1, c n (η,1))).eventually hs] with t ht
    exact (smoothThru ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd) ht :)
  · exact (send.eventually hc).mono fun u hu =>
      (smoothThru (contDiffAt_const.prodMk contDiffAt_id) hu :)

lemma result (hσ : SmallSpin σs)
    (ht : ∀ᶠ n : ℕ in atTop, ∃ᶠ η in 𝓝 (0 : Pair), IsMesh η ∧
      (data s h c n (η,1)).twist ≠ 0) :
    ∀ᶠ R in atTop, ∀ᶠ n in atTop, Twisted (S.setup (σs n) R) := by
  filter_upwards [eventually_gt_atTop ‖s.x‖] with R hr
  have hp : Tendsto (fun z => (z.1, z.2, 1)) (tail (0 : Pair)) (tail (0, (1 : ℝ))) :=
    tail_move ((tail_snd _).prodMk_nhds tendsto_const_nhds)
  have hb : ∀ᶠ z in tail (0 : Pair), ‖c z.1 (z.2, 1)‖ < R :=
    ((o.tendsto.comp hp).norm.eventually (gt_mem_nhds hr) :)
  filter_upwards [ht, tail_curry (w.slice o), tail_curry hb] with n hn hs hb
  obtain ⟨η, ⟨hm, ht⟩, hs, hb⟩ := (hn.and_eventually (hs.and hb)).exists
  exact (hs hm ht).result (hσ.pos n) hb

end Wound

end
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Twist
