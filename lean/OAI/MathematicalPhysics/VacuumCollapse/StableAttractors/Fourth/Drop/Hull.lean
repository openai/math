module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Lamp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ShellCov
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcMetaSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcOrdinaryUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Slab.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The wide hull

Estimates of coefficients (`wide`) in wide coordinates. Part is shared
between mild and deep sectors:

* General raw pull (Jacobian, Hessian).
* Diagonal principal tensor identity via metric pullback.
* `wide_lower`, `wide_off` estimate diagonal lower-order terms and the
  off-diagonal coupling, allowing evaluation after composition. The
  Hessian costs at most z⁻¹, paid by operator normalization. In
  off-diagonal principal coefficients we may have an extra z⁻¹, paid by
  discount.

For deep sectors:

* `Hull.deep_difference`: symbol estimate of actual minus regular
  coefficients with depth gain.
* Principal part (bulk of file): in two tests (ordinary through
  order 2; powers through all orders) apply `Third.Wedge.ShellCov`
  to aligned regular metric, using strong alignment of the raw,
  negligibly different metric. The comoving reference depth is set
  to z at sector time. In the resulting comoving inverse tensor, model
  comparison gives gain on longitudinal component. Transfer estimates
  exactly to the regular coefficients on the wide sector; then to
  actual using difference gain.
* `Hull.deep_coeffs`: coefficient estimates enabling the deep WKB
  solver.

Also: aligned metric estimates for gate launch (`Hull.rigged`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Dominance Entries EvRW Price

set_option synthInstance.maxSize 512
open scoped Accelerate
open Filter Topology Gauge
open Slab
open Ep (K p root)
variable [Epoch]

open Ep (cfg rates RI kHost)
open ER
open Wedge
open Opt.Mild (loss)

variable {x y q : ℋ (X 4)} {w : ℋ Win}

/-! ## The wide pull -/

namespace Slab.Raw

omit [Epoch]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {G : Gauge} {n : ℕ∞} {u : ℋ (X 4)} {s r : ℋ ℝ}
    {A : ℋ (X 4 → Raw ι)} {J : ℋ (X 4 → Mat 4)} {H : ℋ (X 4 → Fin 4 → Mat 4)}

lemma tilt_lower (a0 : G.Sym n A y u s) (j : G.Sym n J y u r)
    (h : G.Sym n H y u r) (hr : G.Dom (1:ℋ ℝ) r) :
    G.Sym n (fun z => (tilt (A z) (J z) (H z)).2) y u (s*r) := by
  refine Sym.prodMk (Sym.pi fun i => Sym.pi fun k => Sym.pi fun l => ?_)
    (a0.snd.snd.mono (by dominance only [hr]))
  refine Sym.add ?_ (Sym.sum _ fun m _ => (((a0.snd.fst.apply m).apply k).apply l).mul
    ((j.apply i).apply m))
  split_ifs
  · exact Sym.sum _ fun a _ => Sym.sum _ fun b _ => ((a0.fst.apply a).apply b).mul
      (((h.apply a).apply i).apply b)
  · exact Sym.zero

lemma tilt_sym (a0 : G.Sym n A y u s) (j : G.Sym n J y u r)
    (h : G.Sym n H y u r) (hr : G.Dom (1:ℋ ℝ) r) :
    G.Sym n (fun z => tilt (A z) (J z) (H z)) y u (s*r^2) := by
  refine Sym.prodMk ?_ ((tilt_lower a0 j h hr).mono (by dominance only [hr]))
  exact (a0.fst.pull j.tp).mono (by dominance)

end Slab.Raw

variable {k : Shape} (t : Voyage k)

namespace Voyage

/-- Raw coefficients. -/
def pipes [Cur] : Version → Pair k.Idx := fun v => .ofTwin (t.op v)

/-- The off-diagonal forcing without its K^(-.4) discount. -/
def loose [Cur] : Trip (Raw k.Idx) :=
  fun v x => .usingCoeff 0 (t.f v x)

lemma loose_eq [Cur] (v : Version) (x : X 4) :
    (t.pipes v x).2 = K.val ^ (-0.4:ℝ) • t.loose v x := by
  have e : K.val ^ (-0.4:ℝ) • (0:ℝ) = 0 := smul_zero _
  have m := Raw.package.map_smul (K.val ^ (-0.4:ℝ)) (0, t.f v x)
  simpa only [Prod.smul_mk, e] using! m

variable [Ground] [Anchored] [Ladder]

omit [Anchored] in
lemma loose_ok : Cargo 0.05 t.loose :=
  ((Cargo.zero _).pairUp t.cargo).clm Raw.package

lemma pipe_ok : Cargo 0.05 t.pipes :=
  (((Cargo.normal (1:ℝ)).mono (by norm_num : (0:ℝ) ≤ 0.05)).pairUp
    (Anchored.ax.coef k) |>.clm Raw.package).pairUp
      (((Cargo.zero _).pairUp
        (t.cargo.discount.mono (by norm_num))).clm Raw.package)

end Voyage

/-- Wide-chart coefficients. -/
def wide [Cur] (v : Version) (w : Win) : Pair k.Idx :=
  w.z • (t.pipes v).pull w.map

abbrev metal [Cur] (v : Version) : X 4 → Mat 4 :=
  tensor (keel.bed v)

/-- Normalizing weight of the wave equations, relative to inverse metric. -/
def weight [Cur] (v : Version) (x : X 4) : ℝ :=
  ((metal v x).inv 0 0)⁻¹

lemma Voyage.wp [Cur] (v : Version) (x : X 4) :
    ((t.op v).diag x).p = Wave.wpOf (metal v x) := by
  cases k <;> rfl

lemma Slab.Presents.metric {t : Voyage k} [Cur] {v : Version}
    {P : Pair k.Idx} {f : Map} {z : ℝ} {y : X 4}
    (h : Presents P (.ofTwin (t.op v)) f z y)
    (ht : Temporal (metal v (f.event y))) :
    P.a y = (z * weight v (f.event y)) •
      (pullMetric f.event (metal v) y).inv := by
  have a : (Pair.ofTwin (t.op v)).a (f.event y) =
      weight v (f.event y) • (metal v (f.event y)).inv := by
    change WKB.ell 1 ((t.op v).diag _).p = _
    rw [t.wp, WKB.ell_one _ ht.wpOf_good.1, ht.ell_wpOf]
    rfl
  rw [h.principal, a, Mat.smul_pull, smul_smul, pullMetric, Mat.inv_pull, h.chart.jac_inv]

lemma wide_presents [Ground] (g : Win.Good w) (v : Version) :
    Ev (∀ y, Presents (wide t v w) (.ofTwin (t.op v)) w.map w.z y) := by
  evt [g.fullMap] with m
  intro y
  simpa only [mul_one] using!
    (Presents.pull (P := .ofTwin (t.op v)) (m y)).scale w.z

lemma wide_smooth [Cur] (v : Version) (w : Win) (y : X 4) (f : w.map.At y)
    (h : CAt ⊤ (t.pipes v) (w.event y)) : CAt ⊤ (wide t v w) y :=
  contDiffAt_const.smul (Pair.pull_smooth f (h.comp _ f.event))

namespace Win

def J [Cur] (w : Win) := jac w.coord ∘ w.event
def Hess [Cur] (w : Win) (y : X 4) (i : Fin 4) :=
  pd i (jac w.coord) (w.event y)

lemma Good.hess [Ground] [Ladder] (g : Good w) (hy : ordinary.Dom y 1) :
    Reserve 4 loss w.Hess y w.z⁻¹ :=
  ⟨Sym.pi (fun i => (g.whess hy i).low), Sym.pi (fun i => (g.whess hy i).high)⟩

end Win

section
open Win

private lemma discount [Ground] [Ladder] (g : Good w) :
    ordinary.Dom (w.z⁻¹ * K.val ^ (-0.4:ℝ)) (K.val ^ (-0.3:ℝ)) := by
  unfold z
  dominance only [g.floor, large]

section

variable {G : Gauge} {n : ℕ∞} {u : ℋ (X 4)} {r : ℋ (X 4 → X 4)} {v : Version}
    (hj : G.Sym n (w.J ∘ r) y u w.z⁻¹)
    (hh : G.Sym n (w.Hess ∘ r) y u w.z⁻¹)
    [Ground] (g : Good w)
include hj hh g

lemma wide_lower
    (ha : G.Sym n (fun z => (t.pipes v (w.event (r z))).1) y u 1) :
    G.Sym n (fun z => (wide t v w (r z)).1.2) y u 1 := by
  have a := Raw.tilt_lower ha hj hh (by dominance only [g.zsmall, g.zpos])
  exact ((Sym.const Dom.refl).smul a).mono (by dominance)

lemma wide_off [Ladder]
    (ha : G.Sym n (t.loose v ∘ w.event ∘ r) y u 1) :
    G.Sym n (fun z => (wide t v w (r z)).2) y u (K.val ^ (-0.3:ℝ)) := by
  have a : G.Sym n (fun z => (t.pipes v (w.event (r z))).2) y u (K.val ^ (-0.4:ℝ)) := by
    simp only [Voyage.loose_eq]
    exact ((Sym.const Dom.refl).smul ha).mono (by dominance)
  exact ((Sym.const Dom.refl).smul (Raw.tilt_sym a hj hh
    (by dominance only [g.zsmall, g.zpos]))).mono (by dominance only [discount g])

end

lemma wide_bound [Ground] [Ladder] (g : Good w) {v : Version}
    (hy : ordinary.Dom y 1) (h : ordinary.Dom (t.pipes v (w.event y)) 1) :
    ordinary.Dom (wide t v w y).1.2 1 :=
  -- Use constant symbols for the value-only estimate.
  (wide_lower t (y := y) (n := 0) (u := 1) (r := fun _ => y)
    (Sym.const (g.wjac hy).low.val)
    (Sym.const (g.hess hy).low.val) g (Sym.const h).fst).val

end

/-! ## Aligned metrics -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {a s : ℋ ℝ} {f f' : ℋ (X 4 → E)} {g : ℋ (X 4 → F)}

omit [Epoch]

lemma Reserve.prod (hf : Reserve n a f x s) (hg : Reserve n a g x s) :
    Reserve n a (fun z => (f z, g z)) x s :=
  ⟨hf.low.prodMk hg.low, hf.high.prodMk hg.high⟩

variable {ι : Type}

lemma Reserve.post [Axes E ι] [Fintype ι] (hf : Reserve n a f x 1) {b : E → F} {v : E}
    (hc : Cv (f x) v) (hb : CAt ⊤ b v) :
    Reserve n a (b ∘ f) x 1 :=
  let h := (CvJet.fixed hb hc).sym
  ⟨(h.lower le_top).comp (hf.low.drift.fits (fun _ => by dominance)),
    h.of_ordinary.comp (hf.high.drift.fits (fun _ => by dominance))⟩

lemma Reverb.post [Axes E ι] [Fintype ι] (h : Reverb K f x f' x) {b : E → F} {v : E}
    (hc : Cv (f x) v) (hb : CAt ⊤ b v) :
    Reverb K (b ∘ f) x (b ∘ f') x := by
  refine (Reverb.motion (fun y e => ?_) h.val).comp h
  exact Reverb.mild_drift
    (CvJet.fixed hb (Scale.cv_transfer hc e)).sym.of_ordinary.drift
    (by dominance) (fun _ => by dominance)

end

namespace Hull

private abbrev m := 2 * (cfg.N + 2) + 30

private lemma room [Ladder] : m + 2 ≤ kHost := by
  unfold m
  unfold kHost
  have : 100 * (cfg.N + 10) ≤ root := by
    unfold Ep.cfg
    simp only
    price
  omega

private lemma jac_regular [Ladder] {f : ℋ (X 4 → X 4)} (h : Pulse f q) :
    Reserve m (RI^2) (jac f) q 1 :=
  Reserve.jacobian h.low h.high ri_lo Dom.refl room

private lemma jac_compare [Ladder] {f g : ℋ (X 4 → X 4)}
    (hf : Pulse f q) (hg : Pulse g q) (e : Reverb K f q g q) :
    Reverb K (jac f) q (jac g) q := by
  have a := (jac_regular hf).mild (by unfold RI; dominance) (by dominance)
  refine Reverb.glue a (jac_regular hg).high.uc fun w b => Scale.Bd.of_dom ?_
  have negligible : K.g.Sym ⊤ (jac f - jac g) q (fun _ => 1) (K.val ^ b) :=
    Sym.pi fun i => Sym.pi fun j => ((e.pd j).mute (by dominance) (fun _ => by dominance)).apply i
  simpa using negligible.bound w le_top

private def ply (r : Mat 4 × Ten ℝ) : Mat 4 := Mat.pull (unpack r.2) r.1

omit [Epoch] in
private lemma ply_reg (v : Mat 4 × Ten ℝ) : CAt ⊤ ply v := by
  have h : CAt ⊤ (fun r => (unpack r.2 : Mat 4)) v := by
    unfold unpack CAt; fun_prop
  exact h.pull contDiffAt_fst

private lemma before [Ground] (h : Neck q) : Near (φ q) :=
  h.close (by
    evrw [left.mono fun a => a q]
    exact Scale.Negl.refl)

variable [Ladder] [Ground] [Anchored]

/-- Regular metric in nice aligned coordinates: reserve; agreement with
raw version up to negligible. -/
private lemma aligned_bounds (h : Neck q) :
    Reserve m (RI^2) aligned q 1 ∧ Reverb K aligned q rawAligned q := by
  have f := pulse_φ q
  have r := Anchored.ax.reserve _ (before h)
  have lim : m ≤ kHost := by have := room; omega
  have r' := r.move lim (by dominance only [ri_lo] : K.g.Dom RI (RI^2))
  have g : Reserve m (RI^2) (keel.reg ∘ φ) q 1 :=
    ⟨r'.low.comp ((f.low.lower (by exact_mod_cast lim)).fits (fun _ => by dominance)),
      r'.high.comp (f.fits Dom.refl)⟩
  have p := (jac_regular f).prod g
  have e := reverb_raw q
  have t : Reverb K keel.reg (φ q) keel.raw (Ep.chart q) := by
    refine (Reverb.motion (x := φ q) (f := keel.reg) (x' := Ep.chart q) ?_ e.val).trans
      (Anchored.ax.raw _ ((before h).move e.val))
    exact fun y ey => (Anchored.ax.raw y ((before h).move ey.symm)).mild
  have c := (jac_compare f (pulse_raw _) e).prod (t.comp e)
  obtain ⟨v, cv⟩ := p.low.val.exists_cv
  let := Axes.ofBasis (Module.finBasis ℝ (Mat 4 × Ten ℝ))
  exact ⟨p.post cv (ply_reg v), c.post cv (ply_reg v)⟩

omit [Ground] [Ladder] in
private lemma gcv (h : Near x) :
    ∃ m, Temporal m ∧ Cv (tensor keel.reg x) m := by
  obtain ⟨C, c⟩ := Anchored.ax.size _ h
  obtain ⟨m, ⟨tm, -⟩, e⟩ := exists_cv_mem (x := tensor keel.reg x)
    (isCompact_temporal 3 C) (by
      evt [c, Anchored.ax.temporal] with c t
      exact ⟨t .reg _, by simpa using (le_abs_self _).trans c⟩)
  exact ⟨_, tm, e⟩

omit [Anchored] in
private lemma chart_cv :
    ∃ A, Cv (jac φ q) A ∧ A.det ≠ 0 ∧ A.tp.mv dtCov = dtCov := by
  obtain ⟨A, a⟩ := (jac_regular (pulse_φ q)).low.val.exists_cv
  obtain ⟨B, b⟩ := (jac_regular (pulse_ψ (φ q))).low.val.exists_cv
  have s := (pulse_φ q).high.uc 1 le_top
  have c : CAt ⊤ (fun z : Mat 4 × Mat 4 => z.1.mm z.2) (B, A) :=
    CAt.mm contDiffAt_fst contDiffAt_snd
  have ba : B.mm A = Mat.one _ := by
    apply tendsto_nhds_unique_of_eventuallyEq (Cv.post (b.prodMk_nhds a) c.continuousAt) cv_const
    evt [s, (pulse_ψ (φ q)).high.uc 1 le_top, left] with s i l
    rw [← jac_comp i.diff1 s.diff1, show ψ ∘ φ = id from funext l, jac_id]
  refine ⟨_, a, Mat.det_ne_of_left_inv ba, ?_⟩
  have c : CAt ⊤ (fun z => z (0 : Fin 4)) A := contDiffAt_apply ..
  rw [show A.tp.mv dtCov = A 0 by entries (defs := [dtCov])]
  apply tendsto_nhds_unique_of_eventuallyEq (Cv.post a c.continuousAt) cv_const
  evt [s]
  funext i
  change pd i φ q 0 = (Pi.single 0 1 : X 4) i
  rw [← pd_apply i s.diff1 0]
  change pd i (fun y : X 4 => y 0) q = _
  rw [pd_apply i (f := fun y => y) differentiableAt_id 0, pd_id, axis_pi]
  simp only [Pi.single_apply, eq_comm]

private lemma acv (h : Neck q) :
    ∃ m, Temporal m ∧ Cv (aligned q) m ∧ Cv (rawAligned q) m := by
  obtain ⟨A, a, d, t⟩ := chart_cv (q := q)
  obtain ⟨g, ht, cv⟩ := gcv (before h)
  have c : CAt ⊤ (fun z : Mat 4 × Mat 4 => z.1.pull z.2) (g, A) :=
    CAt.pull contDiffAt_fst contDiffAt_snd
  have v : Cv (aligned q) (g.pull A) :=
    Cv.post (cv.prodMk_nhds a) c.continuousAt
  exact ⟨_, by simpa only [t] using Oriented.pull ht d, v,
    Scale.cv_transfer v (aligned_bounds h).2.val.symm⟩

private lemma raw_reserve (h : Neck q) : Reserve m (RI^2) rawAligned q 1 :=
  (aligned_bounds h).1.reverb (aligned_bounds h).2
    (by dominance only [ri_lo]) (by dominance)

private structure Plumb (f : ℋ (X 4 → Mat 4)) (q : ℋ (X 4)) : Prop where
  temporal : Ev (TemporalAt (cfg.N+2) f q)
  size : ordinary.Dom (temporalSize (f q)) 1

omit [Ground] [Ladder] [Anchored] in
private lemma plumb {f : ℋ (X 4 → Mat 4)} {g : Mat 4}
    (r : Reserve m (RI^2) f q 1) (c : Cv (f q) g) (ht : Temporal g)
    (s : Ev (∀ x, (f x).Symm)) : Plumb f q := by
  refine ⟨?_, (c.post ht.temporalSize_cont).dom⟩
  evt [c.ev ht.eventually, r.high.uc (cfg.N+2) le_top, s] with t e s
  exact TemporalAt.of_symm (by simpa using e) (t (s _)) (Eventually.of_forall s)

private lemma aplumb (h : Neck q) : Plumb aligned q := by
  obtain ⟨m, t, c, -⟩ := acv h
  exact plumb (aligned_bounds h).1 c t (Ev.all
    (fun _ => Mat.Symm.pull (unpack_swap _) _))

private lemma rplumb (h : Neck q) : Plumb rawAligned q := by
  obtain ⟨m, t, -, c⟩ := acv h
  exact plumb (raw_reserve h) c t (Ev.all
    (fun _ => Mat.Symm.pull (unpack_swap _) _))

open Cyl (focus)

omit [Ground] [Ladder] [Anchored] in
private lemma along (h : Neck q) (g : Ev (y ∈ segment ℝ (X.cons (q 0) focus) q)) :
    Neck y := by
  obtain ⟨C, c⟩ := h
  refine ⟨C, ?_⟩
  evt [g, c]
  apply le_trans _ c
  rw [segment_eq_image'] at g
  obtain ⟨u, ⟨lo, hi⟩, e⟩ := g
  have a : rel y = u • rel q := by
    rw [← e]
    entries (defs := [rel])
  rw [a, norm_smul, Real.norm_eq_abs, abs_of_nonneg lo]
  exact mul_le_of_le_one_left (norm_nonneg _) hi

private lemma taped (h : Neck q) :
    ordinary.Dom (tape (cfg.N+2) rawAligned q) 1 := by
  refine Dom.pi (fun | ⟨w, hw⟩ => ?_)
  have l : (w.length : ℕ∞) ≤ m := by
    exact_mod_cast show w.length ≤ m by unfold m; omega
  simpa [tape] using (raw_reserve h).low.bound w l (by simp)

/-- Aligned data needed at launch. -/
lemma rigged : Rigged where
  through := along
  temporal h := (aplumb h).temporal.mono TemporalAt.temporal
  size h := (aplumb h).size
  close h := (aligned_bounds h).2.val
  along {q} h := by
    obtain ⟨M, -, e⟩ := Dom.uniform_ordinary_one
      (p := fun y => y ∈ segment ℝ (X.cons (q 0) focus) q)
      (x := fun y => (temporalSize (rawAligned y), tape (cfg.N+2) rawAligned y))
      (fun y hy => (rplumb (along h hy)).size.prodMk (taped (along h hy)))
    refine ⟨M, Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => ?_⟩
    evt [(rplumb (along h hy)).temporal, hy, e] with g hy e
    have i := e y hy
    rw [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at i
    exact ⟨g, (le_abs_self _).trans i.1, i.2⟩

end Hull

namespace Hull

open Cyl (focus)
open Win

/-! ## Deep sectors: from alignment to principal coefficient bounds -/

private lemma gain_small [Ladder] : ¬ K.g.Dom (1 : ℋ ℝ) fast⁻¹ := by
  simp only [fast, Tip.B, H_eq]
  dominance

private lemma gain_le [Ladder] : ordinary.Dom fast⁻¹ 1 := by
  dominance only [gain_small]

/-! ### Testing the aligned metric on a comoving shell -/

/-- Two runs, ordinary low derivatives and symbols. -/
inductive Test
  | low
  | high

namespace Test

private def P : Test → Gauge | low => ordinary | high => K.g
private def n : Test → ℕ∞ | low => 2 | high => ⊤
private def r [Cur] : Test → ℝ | low => 1 | high => loss
private def final [Cur] : Test → (Fin 4 → ℝ) | low => fun _ => 1 | high => cap

variable (b : Test)

private lemma rate [Ladder] : (P b).Dom (1 : ℋ ℝ) (r b) := by
  cases b
  · exact Dom.refl
  · exact one_loss

private lemma stable [Ladder] : ¬K.Negl (r b) := by
  cases b
  · change ¬ K.Negl (1:ℋ ℝ)
    dominance
  · change ¬ K.Negl loss
    dominance only [one_loss]

private lemma lift [Ladder] (i : Fin 4) : b.P.Dom b.r (b.final i) := by
  cases b
  · exact Dom.refl
  · exact cap_loss i

private def shell (w : ℋ Win) (y : ℋ (X 4)) : Shell 0 where
  G := b.P
  k := b.n
  c := cfg
  b := rates
  τc := w.ref w.z
  p := 0
  x := w.shell w.z y
  pc := 0
  R := b.r
  cap := fun _ => b.r

end Test

private def hDepth [Cur] (w : Win) (y : X 4) :=
  depth rates (w.ref w.z) (w.shell w.z y 0)

private lemma hPos (w : ℋ Win) (y : ℋ (X 4)) : Ev (0 < hDepth w y) :=
  Ev.all (depth_pos ..)

private lemma hStep [Ground] [Cur] (w : Win) (p : 0 < w.z) (y : X 4) :
    hDepth w y = w.z * step y := by
  change depth rates (w.ref w.z) (w.s + y 1) = _
  rw [depth_shift, w.depth_ref p]

section Shell

variable [Ground] (g : Deep w y)
include g

private lemma comparable :
    ordinary.Dom (hDepth w y) 1 ∧ ¬ K.Negl (hDepth w y) := by
  have e : Ev (hDepth w y = w.z * step y) := g.good.zpos.mono (fun p => hStep w p y)
  have s : ¬ K.Negl w.z := by
    unfold z
    dominance only [g.good.floor, large]
  obtain ⟨a, b⟩ := step_dom g.bounds
  constructor
  · dominance only [e, a, g.good.zsmall]
  · dominance only [e, b, s]

variable [Ladder]

/-- In a deep sector, even this small polynomial gain in shell depth
covers a full fast price. -/
private lemma gain :
    ordinary.Dom (hDepth w y ^ shellGain rates) fast⁻¹ := by
  have l : Ep.α/2 ≤ αs rates 0 := by
    have n : |αs rates 0 - Ep.α| < Ep.α^3 := Ground.good.near _
    price
  have d := g.deep
  unfold Opt.Mild.threshold at d
  have zd : Ev (hDepth w y ≤ Ep.H.val ^ (-Epoch.big 47_100_000/2)) := by
    evrw [g.good.zpos.mono fun p => hStep w p y]
    unfold z
    simp only [H_eq] at d ⊢
    dominance only [d, g.good.pos, rims.widthMag, width_pos, (step_dom g.bounds).1]
  unfold fast shellGain Tip.B
  have a : (-Epoch.big 47_100_000/2)*(0.4*αs rates 0) ≤ -Epoch.big 47_000_000 := by
    apply le_trans (mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_left l (by norm_num)) (by price))
    price
  refine Dom.of_le ?_
  evt [zd, hPos w y] with z p
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg p.le _)]
  have pos : 0 ≤ 0.4*αs rates 0 := by price only [l]
  apply (Real.rpow_le_rpow p.le z pos).trans
  apply le_trans _ (le_abs_self _)
  rw [← Real.rpow_mul Ep.H.pos.le, ← Real.rpow_neg Ep.H.pos.le]
  exact Real.rpow_le_rpow_of_exponent_le Ep.H.one_lt.le a

variable (b : Test)
local notation "T" => (Test.shell b w y)

omit [Ladder] in
private lemma neck : Neck (T).y :=
  (g.good.neck g.bounds).close (by
    have e : Ev (w.align y = (T).y) := by
      evt [g.good.zpos] with p
      change _ = com focus rates (w.ref w.z) (w.shell w.z y)
      rw [w.shell_eq p, com_uncom]
    evrw [e]
    exact Scale.Negl.refl)

private lemma ok : (T).Ok where
  rates := Ground.good
  depth := Dom.of_ordinary (comparable g).1
  position := Dom.of_ordinary (g.good.shell_z_pos g.bounds)
  reg := b.rate
  bound _ := Dom.refl

variable [Anchored]

omit g in
private lemma spend (h : Neck q) (l : List (Fin 4)) (hl : l.length ≤ cfg.N+2) :
    b.P.Sym b.n (pds l rawAligned) q (fun _ => b.r) 1 := by
  have r := (raw_reserve h).pdList (by dominance only [ri_lo]) loss_cost' l
    (by unfold m; omega : 2 + 2*l.length ≤ m)
  cases b
  · exact r.low
  · exact r.high

private lemma main : (T).Main (fun _ => rawAligned) where
  regular := {
    uc := fun r hr =>
      fun k _ => ((raw_reserve (along (neck g b) hr)).high.uc k le_top).mono
        (fun a => a.comp (f := Prod.snd) ((T).p, r) contDiffAt_snd)
    bound := fun r hr l hl => Shell.sym_lift
      (spend b (along (neck g b) hr) _ (by simpa using! hl))
  }
  tame r hr :=
    let p := rplumb (along (neck g b) hr)
    ⟨p.temporal.mono (fun t =>
      (continuousAt_snd (p := ((T).p, r))).eventually t.eventually_temporal), p.size⟩
  aligns := Shell.aligns_of_eventually (Anchored.ax.align.mono fun a =>
    Eventually.of_forall (fun _ => a _))

private lemma passes :
    (T).Input 0 (fun _ => aligned) (fun _ => rawAligned) := by
  have p := aplumb (neck g b)
  refine ⟨main g b, ?_, p.temporal.mono (fun t =>
    (continuousAt_snd (p := ((T).p, (T).y))).eventually t.eventually_temporal),
    p.size⟩
  apply Shell.fine_of_sym (s := (T).d ^ 2) (ok g b) b.r b.rate Dom.refl
  · apply Shell.sym_lift
    refine (aligned_bounds (neck g b)).2.mute ?_ (fun _ => b.stable)
    change ¬K.Negl (hDepth w y ^ 2)
    dominance only [(comparable g).2]
  · simp only [pow_zero, mul_one]; exact Dom.refl

/-- Zero slots in the first (time) and second (longitudinal) model rows. -/
private def Silent (i j : Fin 4) : Prop := (i = 0 ∨ i = 1) ∧ j ≠ swap i

omit [Epoch] [Ladder] [Ground] [Anchored] g in
private lemma model_zero {i j} (h : Silent i j) (a : Mat 4) :
    (covModel a).inv i j = 0 := by
  by_cases e : (covModel a).det = 0
  · unfold Mat.det at e
    unfold Mat.inv
    rw [Matrix.inv_def, e]
    simp
  have row (k) :
      a (swap i) i * (covModel a).inv i k = if k = swap i then 1 else 0 := by
    convert congrFun (congrFun (Mat.mm_inv e) (swap i)) k using 1
    · rcases h.1 with rfl | rfl <;> entries (defs := [covModel, swap])
    · simp [Mat.one, eq_comm]
  have nz := row (swap i)
  rw [ite_eq_left rfl] at nz
  exact (mul_eq_zero.mp ((row j).trans (ite_eq_right h.2))).resolve_left
    (left_ne_zero_of_mul_eq_one nz)

private def M [Cur] (w : Win) (y : X 4) : Mat 4 :=
  scaledInv rates (w.ref w.z) aligned (w.shell w.z y)

private def N [Cur] (w : Win) (y : X 4) : Mat 4 :=
  scaledCov rates (w.ref w.z) aligned (w.shell w.z y)

private lemma MN : Ev ((M w y).mm (N w y) = Mat.one 4) := by
  have p := aplumb (neck g Test.low)
  evt [p.temporal] with h
  unfold M N
  rw [scaledInv_eq]
  refine Mat.inv_mm_self ?_
  rw [scaledCov_det]
  exact h.temporal.isMetric.det

omit [Anchored] [Ladder] in
private lemma edge {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {s : ℋ ℝ}
    (h : b.P.Sym b.n f (w.shell w.z y) (fun _ => b.r) s) :
    b.P.Sym b.n (f ∘ w.shell w.z) y (fun _ => b.r) s :=
  h.comp ((g.good.shell_z_fits b.P b.r y).lower le_top)

private lemma pass : (T).Pass 0 (fun _ => aligned) :=
  (passes g b).pass (ok g b)

private lemma quiet {i j} (h : Silent i j) :
    b.P.Sym b.n (fun y => M w y i j) y (fun _ => b.r) fast⁻¹ := by
  have d := (passes g b).inv_error (ok g b)
  have f := (d.at_param.apply i).apply j
  simp only [Pi.sub_apply, leadingCov, model_zero h, sub_zero] at f
  exact (edge g b f).mono (Dom.of_ordinary (gain g))

private lemma all_m :
    b.P.Sym b.n (M w) y (fun _ => b.r) 1 :=
  edge g b ((pass g b).inv (ok g b)).at_param

private lemma all_n :
    b.P.Sym b.n (N w) y (fun _ => b.r) 1 :=
  edge g b ((pass g b).scm (ok g b)).at_param

/-- The longitudinal inverse row must have a nontrivial entry;
only the mixed slot is available. -/
private lemma mixed : ordinary.Dom (1 : ℋ ℝ) (M w y 1 0) := by
  by_contra h
  have a (i : Fin 4) : Cv (M w y 1 i * N w y i 1) 0 := by
    rw [cv_zero_iff]
    have d : ordinary.Dom (N w y i 1) 1 := (((all_n g .low).apply i).apply 1).val
    by_cases e : i = 0
    · subst i
      dominance only [d, h]
    · have small : ordinary.Dom (M w y 1 i) fast⁻¹ :=
        (quiet g .low (i := 1) (j := i) ⟨.inr rfl, e⟩).val
      dominance only [d, small, gain_small]
  have c : Cv ((M w y).mm (N w y) 1 1) 0 := by
    simpa using! tendsto_finsetSum Finset.univ (fun i _ => a i)
  have c' : Cv ((M w y).mm (N w y) 1 1) 1 :=
    cv_const.congr_ev ((MN g).mono fun h => by rw [h]; rfl)
  exact zero_ne_one (tendsto_nhds_unique c c')

end Shell

/-! ### Reading the principal part in wide coordinates

Reversing the affine pull from the comoving shell. Its row factors
(`pitch`) differ at most by a step-dependent correction (`breadth`)
from the shell frame scales. -/

omit [Epoch] in
private lemma pull_comp {f g : X 4 → X 4} {y : X 4}
    (hf : DifferentiableAt ℝ f (g y)) (hg : DifferentiableAt ℝ g y)
    (m : X 4 → Mat 4) :
    pullMetric (f ∘ g) m y = pullMetric g (pullMetric f m) y := by
  rw [pullMetric, jac_comp hf hg, Mat.pull_mm]
  rfl

omit [Epoch] in
private lemma pull_inv {A B J : Mat 4}
    (h : A = B.pull J) (d : A.det ≠ 0) : A.inv.pull J.tp = B.inv := by
  have j : J.det ≠ 0 := by
    intro e
    rw [h, Mat.det_pull, e] at d
    simp at d
  rw [h, Mat.inv_pull, ← Mat.pull_mm, ← Mat.tp_mm, Mat.mm_inv j, Mat.tp_one, Mat.pull_one]

private def face [Cur] (w : Win) (y : X 4) := pullMetric w.event (metal .reg) y

private def faceCom [Cur] (w : Win) (y : X 4) :=
  pullMetric (com focus rates (w.ref w.z)) aligned (w.shell w.z y)

variable [Ground]

private lemma relation (g : Good w) :
    Ev (∀ y, face w y = (faceCom w y).pull (jac (w.shell w.z) y)) := by
  evt [Ground.books.smooth_chart, g.zpos] with s p
  have e : w.align = com focus rates (w.ref w.z) ∘ w.shell w.z := by
    funext y
    rw [Function.comp_apply, w.shell_eq p, com_uncom]
  intro y
  unfold face event
  rw [pull_comp ((s _ (Set.mem_univ _)).diff le_top) ((w.align_smooth _).diff le_top),
    e, pull_comp ((com_reg _ _ _ _).diff le_top) ((w.shell_smooth _ _).diff le_top)]
  rfl

omit [Ground] in
private lemma perm [Cur] (w : Win) (y : X 4) (A : Mat 4) (i j : Fin 4) :
    A.pull (jac (w.shell w.z) y).tp i j =
      w.pitch w.z i * w.pitch w.z j * A (swap i) (swap j) := by
  simp only [Mat.pull, Mat.mm, Mat.tp, Nat.reduceAdd, shell_jac, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul]
  ring

omit [Ground] in
private lemma pitch_sVec [Cur] (w : Win) (p : 0 < w.z) (i : Fin 4) :
    w.pitch w.z i = sVec rates w.z i := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    induction i using Fin.cases with
    | zero => exact inv_mul_cancel₀ p.ne'
    | succ i =>
      change w.z⁻¹ ^ _ * Real.sqrt _ = _ ^ _
      rw [Real.inv_rpow p.le, Real.sqrt_eq_rpow, Real.rpow_sub p]
      ring

private def breadth (i : Fin 4) (y : X 4) := sVec rates (step y) i

private lemma s_pitch [Cur] (w : Win) (p : 0 < w.z) (i : Fin 4) (y : X 4) :
    sVec rates (hDepth w y) i = w.pitch w.z i * breadth i y := by
  rw [hStep w p, pitch_sVec w p]
  induction i using Fin.cases with
  | zero => exact (one_mul _).symm
  | succ i =>
    induction i using Fin.cases with
    | zero => exact (one_mul _).symm
    | succ i => exact Real.mul_rpow p.le (Real.exp_pos _).le

omit [Ground] in
private lemma s_pos {d : ℝ} (p : 0 < d) (i : Fin 4) : 0 < sVec rates d i := by
  induction i using Fin.cases with
  | zero => exact one_pos
  | succ i =>
    induction i using Fin.cases with
    | zero => exact one_pos
    | succ i => exact Real.rpow_pos_of_pos p _

private def ratio (i j : Fin 4) (y : X 4) :=
  breadth i y * breadth j y / step y

omit [Ground] in
private lemma ratio_prop (i j : Fin 4) (y : X 4) :
    CAt ⊤ (ratio i j) y ∧ 0 < ratio i j y := by
  have p : 0 < step y := Real.exp_pos _
  have c : CAt ⊤ step y := by unfold step CAt; fun_prop
  have a (l : Fin 4) : CAt ⊤ (breadth l) y := by
    induction l using Fin.cases with
    | zero => exact contDiffAt_const
    | succ l =>
      induction l using Fin.cases with
      | zero => exact contDiffAt_const
      | succ l => exact c.rpow_const_of_ne p.ne'
  exact ⟨((a i).mul (a j)).div c p.ne', div_pos (mul_pos (s_pos p i) (s_pos p j)) p⟩

variable [Anchored]

/-- Diagonal principal part in the wide sector: read off from the shell. -/
private lemma component (g : Good w) (i j : Fin 4) :
    Ev (∀ y, (wide t .reg w).a y (swap i) (swap j) =
      (weight .reg (w.event y) * ratio i j y) * M w y i j) := by
  evt [Anchored.ax.temporal, wide_presents t g .reg, relation g, g.zpos] with h m e p
  intro y
  have ht : Temporal (metal .reg (w.event y)) := h .reg _
  rw [(m y).metric ht]
  change (w.z * weight .reg (w.event y)) * (face w y).inv (swap i) (swap j) =
    _ * (hDepth w y * (faceCom w y).inv i j /
      (sVec rates (hDepth w y) i * sVec rates (hDepth w y) j))
  have d : (face w y).det ≠ 0 := by
    rw [face, pullMetric, Mat.det_pull]
    exact mul_ne_zero ht.isMetric.det (pow_ne_zero _ (m y).chart.det)
  have s : 0 < step y := Real.exp_pos _
  have d' : 0 < hDepth w y := depth_pos ..
  rw [← pull_inv (e y) d, perm, ratio]
  field_simp [(s_pos d' i).ne', (s_pos d' j).ne']
  rw [s_pitch w p, s_pitch w p, hStep w p]
  ring

variable [Ladder]

private lemma weight_ok (g : Good w) (hy : ordinary.Dom y 1) :
    Reserve 2 loss (weight .reg ∘ w.event) y 1 ∧
      ordinary.Dom (1:ℋ ℝ) (weight .reg (w.event y)) := by
  have h := (g.event hy).near
  have r := (Anchored.ax.reserve _ h).move ((by decide : 2 ≤ 100).trans kHost_big)
    (by dominance only [ri_lo, loss_cost] : K.g.Dom RI loss)
  have re := r.event g hy ((by decide : 2 ≤ 100).trans kHost_big)
  have u : Reserve 2 loss (metal .reg ∘ w.event) y 1 :=
    ⟨Sym.pi fun _ => Sym.pi fun _ => re.low.apply _,
     Sym.pi fun _ => Sym.pi fun _ => re.high.apply _⟩
  obtain ⟨m, t', cv⟩ := gcv h
  have b : CAt ⊤ (fun m => (m.inv 0 0)⁻¹) m :=
    ((Mat.smoothAt_inv t'.isMetric.det).entry 0 0).inv t'.inv_zero_neg.ne
  let := Axes.ofBasis (Module.finBasis ℝ (Mat 4))
  exact ⟨(u.post cv b :),
    ((cv.post b.continuousAt).lower_dom (inv_ne_zero t'.inv_zero_neg.ne) :)⟩

/-! ### Actual versus regular -/

variable (g : Deep w y)
include g

/-- After normalization the chart change only costs one more depth power.
Bill here loosely. -/
theorem deep_difference :
    K.g.Sym ⊤ (wide t .act w - wide t .reg w) y cap (w.d ^ ((root:ℝ) - 160)) := by
  have e := g.good
  have j := (e.wjac g.bounds).high.cost cap_loss
  have h := (e.hess g.bounds).high.cost cap_loss
  have a := t.pipe_ok.deep _ _ g
  have p : K.g.Dom (1:ℋ ℝ) w.z⁻¹ := by dominance only [e.zsmall, e.zpos]
  have b := (Sym.const (a := w.z) Dom.refl).smul
    ((Raw.tilt_sym a.fst j h p).prodMk (Raw.tilt_sym a.snd j h p))
  apply (b.mono (by
    unfold z
    dominance only [e.thin, e.pos, small_tail, large])).congr
  evt []
  filter_upwards with x
  rw [Pi.sub_apply]
  simp only [Function.comp_apply, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, Raw.tilt_sub]
  rw [show (wide t .act w x) = w.z • _ from rfl,
    show (wide t .reg w x) = w.z • _ from rfl, ← smul_sub]
  rfl

/-- The difference even at order two in the ordinary test gains an
inverse fast factor. -/
private lemma gap (b : Test) :
    b.P.Sym b.n (wide t .act w - wide t .reg w) y b.final fast⁻¹ := by
  have p : K.g.Dom (w.d ^ ((root:ℝ) - 160)) (fast⁻¹ ^ 5) := by
    have p : Ev (0 < fast) := Ev.all (Real.rpow_pos_of_pos Ep.H.pos _)
    dominance only [g.speed, g.good.thin, g.good.pos, small_tail, p]
  have high := (deep_difference t g).mono p
  cases b
  case high => exact high.mono (by dominance only [gain_le])
  have h := high.cost cap_fast
  refine ⟨h.uc.lower le_top, fun l hl _ => ?_⟩
  change (l.length : ℕ∞) ≤ 2 at hl
  have l2 : l.length ≤ 2 := by exact_mod_cast hl
  have bd := h.bound l le_top (by simp)
  simp only [Test.final, List.map_const', List.prod_replicate, one_pow, mul_one] at bd ⊢
  change ordinary.Dom _ fast⁻¹
  dominance only [bd, l2, gain_small]

/-- Run an inverse component estimate through to the actual operators. -/
private lemma transfer (b : Test) (i j : Fin 4) {s : ℋ ℝ}
    (f : b.P.Sym b.n (fun z => M w z i j) y (fun _ => b.r) s)
    (hs : b.P.Dom fast⁻¹ s) :
    b.P.Sym b.n (fun z => (wide t .act w).a z (swap i) (swap j)) y b.final s := by
  have reg : b.P.Sym b.n (fun z => (wide t .reg w).a z (swap i) (swap j)) y (fun _ => b.r) s := by
    have W : b.P.Sym b.n (weight .reg ∘ w.event) y (fun _ => b.r) 1 := by
      cases b
      · exact (weight_ok g.good g.bounds).1.low
      · exact (weight_ok g.good g.bounds).1.high
    obtain ⟨v, c⟩ := g.bounds.exists_cv
    have Y : b.P.Sym b.n (ratio i j) y (fun _ => b.r) 1 :=
      (((CvJet.fixed (ratio_prop i j v).1 c).sym.lower le_top).of_ordinary.cost (fun _ => b.rate))
    apply (((W.mul Y).mul f).mono (by dominance)).congr
    exact (component t g.good i j).mono fun h => Eventually.of_forall h
  have e := (((gap t g b).fst.fst.apply (swap i)).apply (swap j)).mono hs
  simpa only [Pair.a, Raw.a, Pi.sub_apply, Prod.fst_sub, sub_add_cancel] using!
    e.add (reg.cost b.lift)

private lemma rebate (b : Test) {i j} (h : Silent i j) :
    b.P.Sym b.n (fun z => (wide t .act w).a z (swap i) (swap j)) y b.final fast⁻¹ :=
  transfer t g b i j (quiet g b h) Dom.refl

private lemma all_a (b : Test) :
    b.P.Sym b.n (wide t .act w).a y b.final 1 := by
  refine Sym.pi fun i => Sym.pi fun j => ?_
  obtain ⟨i, rfl⟩ := swap.surjective i
  obtain ⟨j, rfl⟩ := swap.surjective j
  exact transfer t g b i j (((all_m g b).apply i).apply j) (Dom.of_ordinary gain_le)

private lemma sturdy :
    ordinary.Dom (1 : ℋ ℝ) ((wide t .act w).a y 0 1) := by
  obtain ⟨v, c⟩ := g.bounds.exists_cv
  obtain ⟨s, p⟩ := ratio_prop 1 0 v
  have e : Ev ((wide t .reg w).a y 0 1 =
      (weight .reg (w.event y) * ratio 1 0 y) * M w y 1 0) :=
    (component t g.good 1 0).mono fun h => h y
  have reg : ordinary.Dom (1 : ℋ ℝ) ((wide t .reg w).a y 0 1) := by
    dominance only [e, mixed g, (c.post s.continuousAt).lower_dom p.ne',
      (weight_ok g.good g.bounds).2]
  have d : ordinary.Dom ((wide t .act w).a y 0 1 - (wide t .reg w).a y 0 1) fast⁻¹ :=
    (((gap t g .low).fst.fst.apply 0).apply 1).val
  dominance only [reg, d, gain_small]

/-! ### Assembling deep coefficients -/

omit [Ladder] in
private lemma symm_a :
    Ev (Mat.Symm ((wide t .act w).a y)) := by
  evt [Anchored.ax.temporal, wide_presents t g.good .act] with h p
  rw [(p y).metric (h .act _)]
  exact (((h .act _).isMetric.symm.pull _).inv).smul _

private lemma deep_smooth :
    Ev (CAt ⊤ (wide t .act w) y) := by
  evt [g.good.fullMap, t.pipe_ok.smooth _ g.mem] with a b
  exact wide_smooth t _ w y (a y) b

private lemma all_high :
    K.g.Sym ⊤ (wide t .act w) y cap 1 := by
  have j := (g.good.wjac g.bounds).high.cost cap_loss
  have h := (g.good.hess g.bounds).high.cost cap_loss
  exact Sym.prodMk
    (Sym.prodMk (all_a t g .high)
      (wide_lower t (r := id) j h g.good (t.pipe_ok.deep_act g).fst))
    ((wide_off t (r := id) j h g.good (t.loose_ok.deep_act g)).mono (by dominance))

private lemma all_low :
    ordinary.Dom (wide t .act w y).1 1 := by
  refine (all_a t g .low).val.prodMk ?_
  have reg := wide_bound t g.good g.bounds (t.pipe_ok.reg _ g.near).size
  simpa only [Pi.sub_apply, Prod.fst_sub, Prod.snd_sub, sub_add_cancel] using!
    (((gap t g .low).fst.snd.val.trans gain_le).add reg)

end Hull

omit [Epoch] in
lemma Slab.Spatial.of_tang {f : ℋ (X 4 → ℝ)} {s : ℋ ℝ}
    (h : ordinary.Sym 2 f y (fun _ => 1) s Opt.tang) : Spatial f y s := by
  have h' : ordinary.Sym 2 f (X.cons (y 0) (X.tail y)) (fun _ => 1) s Opt.tang := by
    simp_rw [X.cons_tail]
    exact h
  refine ⟨fun n hn => (h'.uc n hn).mono (fun a => Wave.cAt_slice a), fun l hl _ => ?_⟩
  have d := h'.bound (l.map Fin.succ) (by simpa using hl)
    (show 0 ∉ l.map Fin.succ by simp [Fin.succ_ne_zero])
  have e : Ev (pds l (fun x => f (X.cons (y 0) x)) (X.tail y)
      = pds (l.map Fin.succ) f (X.cons (y 0) (X.tail y))) :=
    (h'.uc _ hl).mono (fun a => Wave.pds_slice l a)
  evrw [e]
  simpa [Function.comp_def] using d

namespace Hull

open Win

variable [Ground] [Anchored] [Ladder] (g : Deep w y)
include g

/-- Wide-chart bounds enable the deep-sector WKB solver
when scales are chosen to fit the loss and fast rates. -/
theorem deep_coeffs (s : Scales) (hk : s.K = K)
    (hr : K.g.Dom loss s.R) (hs : Ev (s.S = fast)) :
    Coeffs s (wide t .act w) y ∧
    K.g.Sym ⊤ (wide t .act w - wide t .reg w) y (s.cap 1) (w.d ^ ((root:ℝ) - 160)) := by
  have c (i : Fin 4) : K.g.Dom (cap i) (s.cap 1 i) := by
    cases i using Fin.cases
    · change K.g.Dom fast s.S
      dominance only [hs]
    · change K.g.Dom loss (s.R ^ 1)
      simpa using hr
  refine ⟨?_, (deep_difference t g).cost c⟩
  have hm : K.Mag 0 s.β := by rw [← hk]; exact s.β_mag
  have e : ordinary.Sym 2 (wide t .act w).a y (fun _ => 1) 1 := all_a t g .low
  have h : s.K.g.Sym ⊤ (wide t .act w) y (s.cap 1) 1 := by
    rw [hk]; exact (all_high t g).cost c
  have f := deep_smooth t g
  refine {
    symm := symm_a t g
    sm := f.mono (fun h => h.fst.fst)
    mixed := sturdy t g
    spa := fun i j => Spatial.of_tang (((e.apply i).apply j).mask le_top)
    tt := ?_
    ty := ?_
    stress := ?_
    high := h.fst.fst
    fast := ?_
    all_sm := f
    all_high := h
    bound := all_low t g }
  · have m : ordinary.Dom fast⁻¹ (s.β ^ 2) := by dominance only [gain_small, hm]
    have z : Silent 0 0 := ⟨.inl rfl, by decide⟩
    exact Spatial.of_tang (((rebate t g .low z).mono m).mask le_top)
  · intro i
    have m : ordinary.Dom fast⁻¹ s.β := by dominance only [gain_small, hm]
    have z : Silent 0 i.succ.succ := ⟨.inl rfl, by revert i; decide⟩
    have b := (rebate t g .low z).mono m
    rw [swap_screen] at b
    exact Spatial.of_tang (b.mask le_top)
  · have d : ordinary.Dom (pd 0 (wide t .act w).a y) 1 := by
      simpa using! e.bound [0] (by norm_num)
    simpa using (((e.apply 0).apply 0).val.mul d.norm)
  · rw [hk]
    have m : K.g.Dom fast⁻¹ (s.R / s.S) := by dominance only [hr, hs, one_loss]
    have z : Silent 1 1 := ⟨.inr rfl, by decide⟩
    exact ((rebate t g .high z).cost c).mono m

end Hull

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
