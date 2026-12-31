module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Pane
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.Handoff
import Mathlib.Analysis.Normed.Operator.Prod
import OAI.Analysis.NormEstimates.Triangle

/-!
# Viscous plots: variation and longitude evolution

For the viscous cases the physical fields come with high-order *joint*
regularity. This easily passes to the masked flat state; descend it
through the vertical shear.

In slow frames we use the longitude PDE. Evolve its solution
from the start `g` of unwinding, on the central chart or the umbrella.
On the central chart, don't restart at the gauge reset (longitude isn't
a tangent gauge). This module will also be used to obtain Fast plots
(with zero longitude correction).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set
open scoped ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys
open VortexLayer

namespace Pane

local notation "P" => ℝ × R3
variable {d : Rigging} {a : Bool} {p : Pane d a} {f : Pool} {l : Meridian}
  {n : ℕ} {u t : ℝ} {x : R3}

private lemma joint_gradient {g : ℝ → R3 → ℝ} {A : ℝ}
    (h : JetBoundAt (n + 1) 1 1 (Function.uncurry g) (u, x) A) :
    JetBoundAt n 1 1 (fun p : P => grad (g p.1) p.2) (u, x) (3 * ((n + 1 : ℝ) * A)) := by
  have bound : ‖diffCLMRight ℝ (gradCoeff (𝕜 := ℝ) (d := 3))‖ ≤ 3 := by
    simpa using (grad_op (𝕜 := ℝ) (d := 3)).norm_diffCLMRight ℝ
  have j := h.fderiv one_pos
  simp only [max_self, Real.rpow_one, div_one] at j
  refine ((j.map _).weaken (mul_le_mul_of_nonneg_right bound j.nonneg)).congr ?_
  filter_upwards [h.smooth.eventually (WithTop.coe_injective.ne (ENat.natCast_ne_top _))]
    with ⟨v, y⟩ he
  exact grad_op.clm_right (he.differentiableAt (by simp))

private lemma snd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : R3 → E} {A : ℝ} (u : ℝ) (j : JetBoundAt n 1 1 g x A) :
    JetBoundAt n 1 1 (fun p : P => g p.2) (u, x) A :=
  JetBoundAt.precomp (ContinuousLinearMap.snd ℝ ℝ R3) (s := 1) j (by
    rw [mul_one]; exact ContinuousLinearMap.norm_snd_le ..)

private lemma fst (x) (hu : |u| ≤ 1) :
    JetBoundAt n 1 1 (fun p : P => p.1) (u, x) 2 := by
  refine (JetBoundAt.clm (ContinuousLinearMap.fst ℝ ℝ R3)).weaken ?_
  have : ‖ContinuousLinearMap.fst ℝ ℝ R3‖ ≤ 1 :=
    ContinuousLinearMap.norm_fst_le ..
  simp; linarith only [hu, this]

/-- Joint crudes before pullback. -/
structure Joint (d : Rigging) (n : ℕ) (l : Meridian) (f : Pool) (u t : ℝ) : Prop where
  m (x : R3) : JetBoundAt n 1 1 (fun p : P => f.m p.1 t p.2) (u, x) (d.p.tierBudget 266000)
  w (x : R3) : JetBoundAt n 1 1 (fun p : P => f.w p.1 t p.2) (u, x) (d.p.tierBudget 266000)
  lon (x : R3) : JetBoundAt (n + 1) 1 1 (fun p : P => l.ℓ p.1 t p.2) (u, x) (d.p.tierBudget 266000)

private lemma masked (h : p.Snug l u t) (hu : |u| ≤ 1) (w : Weight d.p n)
    (g : Joint d n l f u t) (x) :
    JetBoundAt n 1 1 (fun z : P => p.slip l z.1 t z.2) (u, x) (d.p.tierBudget 266200) ∧
    JetBoundAt n 1 1 (fun z : P => p.film f l z.1 t z.2) (u, x) (d.p.tierBudget 266200) := by
  rcases le_or_gt (p.flat.hot x) 0.04 with e | e
  · have z := continuous_snd.continuousAt (x := (u, x)) (h.cold e)
    constructor <;> refine (JetBoundAt.zero.weaken (by payfund [])).congr ?_ <;>
      filter_upwards [z] with y (hy : p.mask _ = _)
    · rw [slip, hy, Pi.zero_apply, zero_smul]
    · rw [film, hy, Pi.zero_apply, zero_smul]
  have hx := h.domain (lt_trans (by norm_num) e)
  have mask := snd u (h.high_mask w x trivial)
  have F := ((fst x hu).prodMk (snd u (h.high_F w h.time x hx))).weaken
    (show _ ≤ d.p.tierBudget 253000 by payfund [])
  obtain ⟨c, i⟩ := h.high_col w h.time
  have T := (snd u (c x hx)).map_of_le_one _ norm_transpCLM_le
  let B := fun z : P => (z.1, p.q.F t z.2)
  have m := (T.clm_apply ((g.m _).comp_unit (f := B) (x := (u, x)) F)).const_smul (p.q.m t)⁻¹
  have v := ((snd u (i x hx)).clm_apply ((g.w _).comp_unit (f := B) (x := (u, x)) F)).const_smul
    (p.q.k t / p.q.m t)
  have s := ((g.lon _).order (Nat.le_succ n)).comp_unit (f := B) (x := (u, x)) F
  have raw := joint_gradient (g := fun u => l.ℓ u t) (x := p.q.F t x) (g.lon _)
  have j := T.clm_apply (raw.comp_unit (f := B) (x := (u, x)) F)
  have lon := (s.const_smul (p.q.c t / p.q.k t)).prodMk (j.const_smul (p.q.c t / p.q.k t))
  refine ⟨(mask.smul s).weaken ?_, (mask.smul ((m.prodMk (v.prodMk lon)).map GS.packL)).weaken ?_⟩
  all_goals rw [max_eq_right (by payfund [])]
  · payfund [w.lift 253000 253100 (by decide)]
  · payfund [w.lift 253000 253100 (by decide), w.order, GS.norm_packL_le, h.factors h.time]

/-- Joint bounds for actual state; shear inversion uses snugness on a neighborhood. -/
lemma gshot {c : Course} (w : Weight d.p (c.k + 2))
    (hc : d.p.tierBudget 267000 ≤ c.A) (hr : c.r ≤ 1)
    (g : ∀ u, c.hits u → Joint d (c.k + 2) l f u t)
    (h : ∀ u, c.hits u → ∀ᶠ z in nhds u, p.Snug l z t) :
    Shot c (p.bind f l).gs t p.S := by
  refine .of_joint (A := d.p.tierBudget 266500) (fun u hu x _ => ?_) ?_
  · have j := masked (h u hu).self_of_nhds (le_trans hu hr) w (g u hu)
    refine (Vertical.joint (by omega) (by payfund [])
      ((h u hu).mono (fun _ hz => hz.vertical)) (fun x => (j x).1)
      (g := fun u => p.film f l u t) (fun x => (j x).2) x).weaken ?_
    rw [pow_mul]
    have h₀ : (1 + 2 * d.p.tierBudget 266200) ^ 6 ≤ d.p.tierBudget 266210 := by payfund []
    payfund [(pow_le_pow_left₀ (by payfund []) h₀ _).trans (w.lift 266210 266220 (by decide))]
  · have hb : (c.k : ℝ) + 2 ≤ d.p.tierBudget 0 := by
      have := w.order; push_cast at this; linarith only [this]
    payfund [hb, hc]

end Pane

/-!
## Complex estimates on the passive longitude
-/

open LP Chamber Pane

namespace Tour

variable {d : Rigging} {k : ℕ} {w : Tour d k} {p : Pane d false} {s : Segment} {r : ℝ}

private lemma sub (h : p.Tower s) : s.I ⊆ Icc release s.b :=
  Icc_subset_Icc_left h.ramp.start

variable [KernelTheory] [Chamber.ViscousTheory]

section
variable {K : Type} [RCLike K] [Stock d.p k K] {z : K} {i : ℕ}
variable (g : w.Coast z s.b i) (h : p.Tower s)
include g h

lemma Coast.source :
    Band false d.L s.I (tier k 250) (p.source (w.feed z).ν (w.drift z)) (d.p.tierBudget 262000) :=
  (h.source_level (w.weight.down _) h.sub _ ((g.air.mono (sub h)).down _)).weaken
    (by payfund [show ‖(w.feed z).ν‖ ≤ 2 * d.p.V⁻¹ ^ 2 from g.land.wet.upper])

lemma Coast.lon :
    let b := p.lon s.a (w.feed z).ν (w.drift z)
    Band true d.L s.I (tier k 250) b (d.p.tierBudget 264900) ∧
      Passive (fun _ => (w.feed z).ν) (w.drift z) (p.source (w.feed z).ν (w.drift z)) b s.I := by
  obtain ⟨a, e⟩ := blanketScalar 262000 h.ramp g.land.wet (g.calm.mono (sub h))
    ((g.air.mono (sub h)).trim (by payfund [])) (g.source h)
    (f := 0) (fun _ _ => rfl) (fun _ _ => JetBoundAt.zero.weaken (by payfund [])) (w.ovens K _ _)
  exact ⟨a.weaken (by payfund []), e⟩

end

variable [Chamber.HolTheory] [Fare d.p] [Stock d.p k ℝ] [Stock d.p k ℂ]

/-- The longitude correction has the full crude regularity, via analytic
continuation to the same cloud. -/
lemma Cruise.lon (g : w.Cruise r s.b) (h : p.Tower s) :
    Line d.L (lensCourse d k r) s.I true (p.change s.a w.pool).ℓ := by
  have n : Chamber.HolVisc (cloud d.p r) s.I (fun z _ => (w.feed z).ν) := g.visc
  have v := g.air.hol.mono (sub h)
  have f : Hol (cloud d.p r) s.I (fun z => p.source (w.feed z).ν (w.drift z)) :=
    fun t ht x => ((n.hol t ht).mul_const _).sub
      ((dotCLM ℂ _).differentiable.comp_differentiableOn ((v t ht x).sub_const _))
  refine Cinema.line ⟨fun _ hu => ((g.base hu).lon h).1, fun _ hz => ((g.disk hz).lon h).1, ?_, ?_⟩ w
  · refine passengerHol .advect cloud_open h.length_pos h.ramp.le n
      (v.field fun _ hz => ((g.disk hz).air.mono (sub h)).down 2)
      (f.field fun _ hz => ((g.disk hz).source h).down 2)
      (fun _ hz => ((g.disk hz).lon h).1.down 2)
      (fun _ hz => ((g.disk hz).lon h).2) ?_
    simp only [Pane.lon, passive_initial]
    exact fun _ => differentiableOn_const _
  · refine ⟨Complex.reCLM, opNorm_le_one_iff.mpr Complex.abs_re_le_norm, fun u hu => ?_⟩
    filter_upwards [g.near u hu, g.air_trace u hu] with y c t
    intro t₀ ht x
    have e := HolTheory.passive_complex h.length_pos h.ramp.le c.land.wet.visc
      ((c.air.mono (sub h)).down 2).reg ((c.source h).down 2).reg .zero ht
    have n : (w.feed (y : ℂ)).ν = (w.feed y).ν := (c.harbor.match_land s.b).ν
    have q : p.lon s.a (w.feed (y : ℂ)).ν (w.drift (y : ℂ)) t₀ =
        Chamber.complexifyScalar ((p.change s.a w.pool).ℓ y t₀) := by
      rw [show Chamber.complexifyScalar (fun _ => 0) =
        0 from funext fun x => Complex.ofReal_zero] at e
      refine Eq.trans ?_ e.symm
      refine passive_congr (fun _ _ => n) (fun _ ht => t _ (sub h ht)) ?_ ht
      intro z hz
      funext x
      rw [Function.comp_apply, Chamber.complexifyScalar, Function.comp_apply, source, source, n,
        t _ (sub h hz), Chamber.complexify, Function.comp_apply, ← map_sub, dot_ofRealVec]
      simp
    rw [q]; rfl

omit [Fare d.p] [Chamber.HolTheory] [Stock d.p k ℂ] in
lemma Cruise.attach (g : w.Cruise r s.b) (h : p.Tower s) {u σ} (hu : |u| ≤ r)
    (wind : Wind d s (fun _ => w.pool.ν u) σ (w.pool.v u)) :
    p.Attaches (p.change s.a w.pool) w.pool u s.I :=
  have c := g.base hu
  h.attaches wind (((c.air.mono (sub h)).down 2).reg)
    ((c.source h).trim (by payfund []))
    ((c.lon h).1.trim (by payfund [])) (c.lon h).2

end Tour

/-! ## Results on the viscous descent charts -/

open Exposure

namespace Tour

variable {d : Rigging} {k : ℕ} {w : Tour d k} {r ρ t u : ℝ}

/-- Final viscous course (head or complete). -/
abbrev finalCourse (d : Rigging) (k : ℕ) (ρ : ℝ) : Course :=
  ⟨true, tier k 130, d.p.tierBudget 269000, ρ⟩

lemma zoom (h : ρ < r) : (lensCourse d k r).Zoom (finalCourse d k ρ) :=
  ⟨rfl, by tierfee, by
    change d.p.tierBudget 265500 ≤ d.p.tierBudget 269000
    payfund [], fun _ hu => le_trans hu h.le, fun _ hu => lt_of_le_of_lt hu.1 h⟩

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
  [Fare d.p] [Stock d.p k ℝ] [Stock d.p k ℂ]

/-- Both regimes: transfer all estimates to the state. -/
lemma Cruise.works {a} {p : Pane d a} {l : Meridian} {I : Set ℝ} (g : w.Cruise r t)
    (h : p.Good) (hl : Line d.L (lensCourse d k r) I true l.ℓ)
    (ha : ∀ u, |u| < r → p.Attaches l w.pool u I)
    (hi : I ⊆ Icc release t) (hr : ρ < r) :
    (p.bind w.pool l).Works p.q w.pool (finalCourse d k ρ) d.L d.H I p.S := by
  have Z := zoom (d := d) (k := k) hr
  have lt {u} (hu : (finalCourse d k ρ).hits u) : |u| < r := lt_of_le_of_lt hu hr
  have till : d.p.tierBudget 267000 ≤ d.p.tierBudget 269000 := by payfund []
  refine h.works (g.book.flows Z) hi (by tierfee)
    (fun u hu => ha u (lt hu)) (hl.rounds Z) (fun t ht => ?_)
  refine gshot (w.weight.down _) till
    (hr.le.trans (g.range.trans (by norm_num))) ?_ ?_
  · intro u hu
    have s := Z.hits u hu
    have fee : d.p.tierBudget 265500 ≤ d.p.tierBudget 266000 := by payfund []
    have n : (finalCourse d k ρ).k + 2 ≤ (lensCourse d k r).k := by tierfee
    exact ⟨fun x => (((g.book.m.shot t (hi ht)).joint u rfl s x trivial).order n).weaken fee,
      fun x => (((g.book.w.shot t (hi ht)).joint u rfl s x trivial).order n).weaken fee,
      fun x => (((hl.shot t ht).joint u rfl s x trivial).order (by tierfee)).weaken fee⟩
  · intro u hu
    exact (continuous_abs.continuousAt.eventually (gt_mem_nhds (lt hu))).mono fun _ hz =>
      (ha _ hz).snug ht

lemma Head.earlyPlot {p : Pane d false} (h : w.Head)
    (hp : p.Tower (prelude d d.b))
    (warm : ∀ t ∈ Icc d.g d.b, ∀ x, 0 < p.flat.hot x → 0 < d.ufire t (p.F t x)) :
    EarlyPlot d k w.pool p.q p.S (p.plot d.g w.pool) := by
  have a u (hu : |u| < 0.86) :=
    h.cruise.attach hp hu.le (h.unwinds u hu).flow.wind
  refine ⟨h.cruise.works hp.base (h.cruise.lon hp) a (Icc_subset_Icc_left w.ok.rg) (by norm_num),
    fun u hu t ht x hx => ?_, fun _ _ => p.start ..⟩
  refine (((a u (lt_of_le_of_lt hu (by norm_num [head]))).snug ht).slow
    (A := d.p.tierBudget 118000 * d.p.E ^ 10) (by payfund []) ?_ x hx).trans (by payfund [])
  intro y hy
  have b := ((h.early u hu).gate t ht).active _ (warm t ht y (lt_of_lt_of_le (by norm_num) hy))
  exact Pool.base b

lemma Head.slow (h : w.Head) :
    EarlyPlot d k w.pool d.slowU d.litU ((Pane.outer d false).plot d.g w.pool) ∧
    EarlyPlot d k w.pool d.slowT d.litT ((Pane.central d false).plot d.g w.pool) := by
  have r : Runway d (prelude d d.b) :=
    h.cruise.runway.mono w.ok.gb (Icc_subset_Icc_left w.ok.rg)
  have a := tower_outer r le_rfl w.ok.b_s
  have b := tower_central r le_rfl
  have fire t (ht : t ∈ Icc d.g d.b) x (hx : 0 < d.n.U.hot x) :
      0 < d.ufire t (d.U.F t x) :=
    hx.trans_le (a.deck.fire_F (a.sub ht) (a.domain hx)).ge
  exact ⟨h.earlyPlot a fire, h.earlyPlot b fun t ht x hx =>
    fire t ht (d.bind x) ((w.ok.insertion.bind _ (b.domain hx)).symm ▸ zero_lt_one)⟩

omit [Chamber.HolTheory] [Stock d.p k ℂ] in
lemma Full.wind (h : w.Full) (hu : |u| < 0.77) :
    Wind d (prelude d d.f) (fun _ => w.pool.ν u) d.p.V⁻¹ (w.pool.v u) := by
  obtain ⟨_, e⟩ := h.replays u hu
  have c := (h.unwinds u (hu.trans (by norm_num))).flow.wind
  have g := h.endplay.base hu.le
  have deep := e.flow.wind
  have sub : (prelude d d.f).I ⊆ Icc release d.f := Icc_subset_Icc_left w.ok.rg
  refine ⟨(g.air.mono sub).one, fun _ ht => g.div _ (sub ht),
    fun _ _ => continuousWithinAt_const, c.diff, fun _ _ => c.diffν d.g ⟨le_rfl, w.ok.gb⟩,
    fun t ht => ?_, fun t ht => ?_⟩
  · exact (le_total t d.b).elim (fun i => c.vel _ ⟨ht.1, i⟩) (fun i => deep.vel _ ⟨i, ht.2⟩)
  · exact (le_total t d.b).elim (fun i => c.strain _ ⟨ht.1, i⟩) (fun i => deep.strain _ ⟨i, ht.2⟩)

/-- Late estimates use the *same* central longitude as the early estimates. -/
lemma Full.slow (h : w.Full) :
    let g := (Pane.central d false).plot d.g w.pool
    g.Works d.slowT w.pool (complete d.p k) d.L d.H (Icc d.b d.f) d.litT ∧
    g.Small (complete d.p k) (Icc d.b d.f) d.litT (d.p.tierBudget 176000) := by
  have sub : (prelude d d.f).I ⊆ Icc release d.f := Icc_subset_Icc_left w.ok.rg
  have hp := tower_central (h.endplay.runway.mono (w.ok.gb.trans w.ok.bf) sub) le_rfl
  have a u (hu : |u| < 0.77) := h.endplay.attach hp hu.le (h.wind hu)
  have i : Icc d.b d.f ⊆ (prelude d d.f).I := Icc_subset_Icc_left w.ok.gb
  refine ⟨(h.endplay.works hp.base (h.endplay.lon hp) a sub (by norm_num)).mono i,
    fun u hu t ht x hx => ?_⟩
  obtain ⟨_, e⟩ := h.replay u hu
  refine (((a u (lt_of_le_of_lt hu (by norm_num [complete]))).snug (i ht)).slow (f := w.pool)
    (A := d.p.tierBudget 175030) (by payfund []) ?_ x hx).trans (by payfund [])
  intro y _
  have b := e.global ht ((Pane.central d false).q.F t y)
  exact Pool.base b

end Tour
end VorticityPreparation.LayerGeneration.Phys

end

end OAI.MathematicalPhysics.NavierStokes
