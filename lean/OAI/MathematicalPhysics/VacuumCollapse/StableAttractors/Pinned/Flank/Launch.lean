module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Flank.Pilot

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldImpl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.LinearAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySpacetime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetBound.JetPds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJetBound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Localization
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Short
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.HCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.StateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.AccSlot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondRobustBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Lane-wise launch [V M4]

Near a candidate line of node activity we propagate primal data from an
active witness shortly after the node. Ancestry uses low regularity,
and also lets us propagate high regularity locally along the lane. We
then taper this test to end at zero, producing a force whose activity the
dual must hear.

Exported interface: `Pure`, `launch`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Flank

set_option autoImplicit false

noncomputable section

open Focus Aug Set Filter Topology Ray Pinned.Track Cyl
open Short

variable {c : Source.Config} {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} {D : Shade j K p} [c.Ready]

namespace Launcher
open StableAttractors.Extensions

open Metric HScale
open Scale hiding val
open scoped _root_.ContDiff
open scoped Accelerate FastAdditive

variable (g : World v K p)

variable {s t : ℋ ℝ} {a b : ℝ} {u : ℋ Field} {y : ℋ (State c)}
variable (lap : Lap j s t a b) (hu : TestWave j p s t u)
variable {x : X 4}

/-! ## Painting along the lane

Propagate high regularity of spatial data. Locally on each slice, match a
high state exactly ("paint"). Carry forward, re-cutting: paint, cut and move.
The step has **no loss** to accumulate!
-/

/-- High regularity locally on one slice of the test wave. -/
def Paint (j : Job c) (K : Scale) (u : ℋ Field) (s : ℋ ℝ) (z : X 3) : Prop :=
  ∃ y : ℋ (State c), Test K (workHi c) y ∧
    ∀ x : ℋ (X 3), Cv x z → Ev (x ∈ j.base.slice s) →
      Ev (y.decode.pair x = val u (X.cons s x))

variable {q : X 3}

include g lap in
/-- Trim data at a painted point. Evolve the result: keeps high regularity. -/
lemma trim (hp : Paint j K u s q)
    (safe : ∀ᶠ z in 𝓝 q, ClearTo j (X.cons a z) b) :
    ∃ (w : ℋ Field) (ψ : X 3 → ℝ), (∀ᶠ x in 𝓝 q, ψ x = 1) ∧
      Ev (∀ x ∈ j.base.slice s, val w (X.cons s x) = (ψ x : ℂ) • val u (X.cons s x)) ∧
      TestWave j p s t w ∧ ∃ y, Test K (workHi c) y ∧ Matches j w t y := by
  obtain ⟨y, hy, he⟩ := hp
  -- Choose cutoff
  obtain ⟨_, hs, eqn⟩ := Spillover.uniform
    (fun x => x ∈ j.base.slice s → y.decode.pair x = val u (X.cons s x))
    (fun x hc => Ev.imp_iff.mpr (he x hc))
  obtain ⟨ψ, bump, one, _⟩ := exists_wtest_one isCompact_singleton
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr (inter_mem hs safe)))
  have good := bump.supp.trans interior_subset
  -- Cut
  obtain ⟨z, hz, ez⟩ := hy.cut (by unfold workHi; omega)
    (f := ψ) (fun x _ => (show CAt ⊤ ψ x from bump.smooth.contDiffAt).lower le_top)
  obtain ⟨w, hw, m⟩ := solve g s t hz (ez.mono And.left)
  have init : Ev (∀ x ∈ j.base.slice s, val w (X.cons s x) =
      (ψ x : ℂ) • val u (X.cons s x)) := by
    evt [m, ez, eqn]
    intro x hx
    refine (m.2 hx).trans ((ez.2 x (norm_slice g.valid.small hx)).trans ?_)
    by_cases ne : ψ x = 0
    · simp [ne]
    · rw [eqn x (good (subset_tsupport _ ne)).1 hx]
  -- Move
  refine ⟨w, ψ, one _ rfl, init, hw, _, move g lap hw hz m (fun r _ cr hr => ?_)⟩
  refine (good (cr.mem_closed (isClosed_tsupport ψ) ?_)).2
  evt [init, hr]
  exact subset_tsupport _ fun e => hr.2 (by rw [init r hr.1, e, Complex.ofReal_zero, zero_smul])

lemma wave_diff {w : ℋ Field} (hu : TestWave j p s t u) (hw : TestWave j p s t w) :
    TestWave j p s t (u-w) ∧ Ev (∀ x, val (u-w) x = val u x - val w x) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · evt [hu.reg, hw.reg] with h k
    exact fun _ _ => (h _ trivial).sub (k _ trivial)
  · evt [hu.low, hw.low, hu.eqn, hw.eqn] with h k e f
    intro x hx
    exact ((p.alignedEqn x).lhs_sub (h x trivial) (k x trivial)).trans
      (sub_eq_zero.mpr ((e hx).trans (f hx).symm))
  · evt [hu.low, hw.low] with h k
    intro x
    exact Prod.ext rfl (pd_sub _ ((h x trivial).differentiableAt (by decide))
      ((k x trivial).differentiableAt (by decide)))

include g lap hu in
/-- If the only incoming ancestry at the requested slice point is
through the painted point, propagate paint across a short step. -/
lemma advance (hp : Paint j K u s q)
    (safe : ∀ᶠ z in 𝓝 q, ClearTo j (X.cons a z) b)
    (z : X 3)
    (edge : ∀ (x : ℋ (X 3)) x₀, Cv x x₀ → Ev (x ∈ j.base.slice s) →
      Ev (val u (X.cons s x) ≠ 0) →
      (spacetime j.G).Le (X.cons a x₀) (X.cons b z) → x₀ = q) :
    Paint j K u t z := by
  obtain ⟨w, ψ, same, init, hw, y, test, out⟩ := trim g lap hp safe
  obtain ⟨diff, ediff⟩ := wave_diff hw hu
  refine ⟨_, test, fun x cv hx => ?_⟩
  by_contra hne
  -- Trace back any disagreement
  have ne : Ev (val (w-u) (X.cons t x) ≠ 0) := by
    evt [ediff, out, hx, Ev.not_iff.mpr hne] with ediff out hx hne
    rw [ediff, Ne, sub_eq_zero]
    exact fun e => hne ((out.2 hx).symm.trans e)
  obtain ⟨r, r₀, cr, hr, le⟩ := source g lap diff (lap.ct.xcons cv)
    ((hx.and lap.lt).mono fun h => ⟨h.1, h.2.le, le_rfl⟩) ne
  -- Thus some initial data of u were cut. But that would have to be at q!
  have er : r₀ = q := by
    refine edge r _ cr (hr.mono And.left) ?_ le
    evt [hr, ediff, init]
    exact fun e => hr.2 (by rw [ediff, init r hr.1, e, smul_zero, sub_self])
  subst r₀
  refine Ev.not_iff.mp ?_ hr
  evt [ediff, init, cr.ev same] with ediff init e
  intro hr
  exact hr.2 (by rw [ediff, init r hr.1, e, Complex.ofReal_one, one_smul, sub_self])

variable {i : j.Id} (L : Lane j i a b) (F : Stem D (Geo.arc j i a) b s y u)
open Geo (arc)

/- All points after launch in an initial slab are painted. -/

include g F L in
lemma initially :
    ∃ T > a, ∀ d ∈ Ioo a T, ∀ t : ℋ ℝ, Cv t d → ∀ q : X 3, Paint j K u t q := by
  have mem := L.route _ (left_mem_Icc.mpr L.start.le)
  obtain ⟨T, hT, cl⟩ := brief g (interior_subset mem.1).2
  have cl₀ := cl.self_of_nhds
  refine ⟨min T b, lt_min hT L.start, fun d hd t ct q => ?_⟩
  obtain ⟨dT, db⟩ := lt_min_iff.mp hd.2
  have tb := ct.ev (ge_mem_nhds db)
  obtain ⟨test, m⟩ := F.early g ct hd.1 tb (fun w le wd => cl₀ w le (wd.trans dT.le))
  refine ⟨_, test, fun x _ hx => ?_⟩
  evt [hx, m]
  exact (m.2 hx).symm

include g F L in
/-- Every interior point of the lane has paint on any nearby-time slice. -/
lemma painted {d : ℝ} (hd : d ∈ Ioo a b) (ct : Cv t d) :
    Paint j K u t (arc j i d).tail := by
  by_contra no
  -- Infimum bad time is interior
  let B := {d ∈ Ioo a b | ∃ t : ℋ ℝ, Cv t d ∧ ¬ Paint j K u t (arc j i d).tail}
  have bad : d ∈ B := ⟨hd, t, ct, no⟩
  have glb := isGLB_csInf ⟨d, bad⟩ ⟨a, fun _ hr => hr.1.1.le⟩
  have lo : a < sInf B := by
    obtain ⟨T, hT, paint⟩ := initially g L F
    refine hT.trans_le (glb.2 ?_)
    rintro r ⟨hr, t, ct, no⟩
    exact le_of_not_gt fun lt => no (paint _ ⟨hr.1, lt⟩ t ct _)
  have hi := (glb.1 bad).trans_lt hd.2
  -- Just before it, a good r with a clear step over a bad m
  obtain ⟨T, hT, clear⟩ := brief g (interior_subset (L.route _ ⟨lo.le, hi.le⟩).1).2
  have c := L.causal.cont.continuousAt (Icc_mem_nhds lo hi)
  obtain ⟨r, ⟨ar, rlt⟩, clear⟩ := ((show ∀ᶠ r in 𝓝[<] (sInf B), r ∈ Ioo a (sInf B)
    from Ioo_mem_nhdsLT lo).and
      (c.continuousWithinAt.tendsto.eventually clear.eventually_nhds)).exists
  have rb := rlt.trans hi
  have paint : Paint j K u r (arc j i r).tail :=
    by_contra fun hn => rlt.not_ge (glb.1 ⟨⟨ar, rb⟩, r, cv_const, hn⟩)
  obtain ⟨m, hm, mT⟩ := exists_lt_of_csInf_lt ⟨d, bad⟩ hT
  have rm := rlt.trans_le (glb.1 hm)
  obtain ⟨⟨am, mb⟩, τ, cτ, no⟩ := hm
  -- So we can advance paint to m, impossible
  have sr := F.cs.ev (ge_mem_nhds ar)
  have tb := cτ.ev (ge_mem_nhds mb)
  refine no (advance g (F.toLap.mono cv_const cτ rm sr tb) (F.toTestWave.mono sr tb)
    paint ?_ _ ?_)
  · rw [← X.cons_tail (arc j i r)] at clear
    exact ((tendsto_const_nhds.xcons tendsto_id).eventually clear).mono
      fun _ h y le ym => h y le (ym.trans mT.le)
  intro x x₀ cx hx ne le
  rw [show X.cons m (arc j i m).tail = arc j i m from X.cons_tail (arc j i m)] at le
  have before := F.origin g (tendsto_const_nhds.xcons cx)
    ((hx.and sr).mono fun h => ⟨h.1, h.2, rb.le⟩) ne
  have after := L.causal.le mb.le (Icc_subset_Icc am.le le_rfl)
  exact congrArg X.tail (L.edge _ before (le.trans after))

/-! ## Spatial to bulk

Near lane points (strictly after launch) get high regularity of the
homogeneous wave with polynomial bounds. Uniformize on a standard
ball, then it's a direct application of `linear_spacetime`.
-/

section Bulk
open MeasureTheory
open Wave (SliceBound JetBound)

lemma largeNear {R : ℋ (ℝ → X 4 → Prop)} {x : X 4} (m : Ev (Monotone R))
    (h : ∀ y : ℋ (X 4), Cv y x → ∃ M : ℋ ℝ, K.Modt M ∧ Ev (R M y)) :
    ∃ r > 0, ∃ M : ℋ ℝ, K.Modt M ∧ Ev (1 ≤ M ∧ ∀ y ∈ Metric.ball x r, R M y) := by
  -- Use saturation around (x,+∞ exponent) to get uniformity
  have e (z : ℋ (X 4 × ℝ)) (hz : Follows z (𝓝 x ×ˢ atTop)) : Ev (R (K.val ^ z.2) z.1) := by
    obtain ⟨M, ⟨a, bound⟩, p⟩ := h _ hz.fst
    obtain ⟨b, hb⟩ := exists_gt a
    evt [m, bound _ hb, p, hz.snd.eventually (eventually_ge_atTop b)] with m le p bz
    exact m ((le_abs_self _).trans (le.trans (Real.rpow_le_rpow_of_exponent_le K.one_lt.le bz)))
      _ p
  obtain ⟨_, mem, ev⟩ := Spillover.uniform (fun z : X 4 × ℝ => R (K.val ^ z.2) z.1) e
  obtain ⟨_, hu, _, hv, sub⟩ := mem_prod_iff.mp mem
  obtain ⟨r, hr, near⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨b, b0, hb⟩ := ((eventually_ge_atTop 0).and hv).exists
  exact ⟨r, hr, _, (K.pow_mag b).1.modt, ev.mono fun h =>
    ⟨Real.one_le_rpow K.one_lt.le b0, fun y hy => h (y, b) (sub ⟨near hy, hb⟩)⟩⟩

lemma sob_const (d n : ℕ) (L : ℝ) :
    ∃ C, 1 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] (k : ℕ) (_ : k ≤ n) (S : Set (X d)) (_ : ∀ x ∈ S, ‖x‖ ≤ L)
      (M : ℝ) (_ : 0 ≤ M) (f : X d → E),
      (∀ x ∈ S, JetBound n f x M) → MemH k f S ∧ hNorm k f S ≤ C*M := by
  let B := closedBall (0 : X d) L
  let cost := Real.sqrt (hWords d n).card * Real.sqrt (volume.real B)
  refine ⟨max 1 cost, le_max_left .., ?_⟩
  intro E _ _ _ k hk S hS M hM f jet
  have sub : interior S ⊆ B := fun x hx => by simpa [B] using hS x (interior_subset hx)
  have fin : volume B < ⊤ := (isCompact_closedBall ..).measure_lt_top
  obtain ⟨mem, h⟩ := hNorm_jet (n := n) (f := f) (s := S)
    (fun x hx => (jet x (interior_subset hx)).smooth)
    ((measure_mono sub).trans_lt fin).ne
    (fun w hw x hx => ((jet x (interior_subset hx)).pds w (m := 0)
      (by simpa using hw)).norm_le) hM
  refine ⟨mem.of_le hk, ((hNorm_of_le _ _ hk).trans h).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (le_max_of_le_right ?_) hM
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (measureReal_mono sub fin.ne))
    (Real.sqrt_nonneg _)

lemma pairJet {d n : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X d → E × F} {x M}
    (h : JetBound n f x M) :
    JetBound n (fun y => (f y).1) x M ∧ JetBound n (fun y => (f y).2) x M := by
  refine ⟨(h.clm (.fst ℝ E F)).mono (mul_le_of_le_one_left h.nonneg ?_),
    (h.clm (.snd ℝ E F)).mono (mul_le_of_le_one_left h.nonneg ?_)⟩
  · exact ContinuousLinearMap.norm_fst_le ..
  · exact ContinuousLinearMap.norm_snd_le ..

structure Starter (n : ℕ) (u : Field) (A : Wave.LinearEq ER.IdS) (x : X 4) (M : ℝ) : Prop where
  reg : CAt 2 u x
  pde : forward A u x = 0
  coeff : JetBound n A x M
  data : JetBound n (fun z => val u (X.cons (x 0) z)) x.tail M

/-- Bulk polynomial bounds from polynomial jets of coefficients and spatial data. -/
lemma raise {S : Set (X 4)} (r : ℝ) (hs : HGeom S r)
    (n k : ℕ) (hn : 6 ≤ n) (hk : k+3 ≤ n) {A : ℋ (Wave.LinearEq ER.IdS)} {M : ℋ ℝ}
    (hm : K.Modt M) (h : Ev (1 ≤ M ∧ ∀ x ∈ S, Starter n u A x M)) :
    ∃ B : ℋ ℝ, K.Modt B ∧ Ev (∀ x ∈ interior S, JetBound k u x B) := by
  obtain ⟨C, -, N, bound⟩ := Wave.linear_spacetime (E := ℂ) ER.IdS n hn
  obtain ⟨J, j1, sob⟩ := sob_const 4 n r
  obtain ⟨P, -, spatial⟩ := sob_const 3 n r
  let cost := hExtCost (ER.IdS → ℂ) 4 n r
  refine ⟨(↑(4 : ℕ) : ℝ)^k * (cost * (C * (r * (J*M))^N * (P*M))), ?_, ?_⟩
  · have const (x : ℝ) : K.Modt (fun [Cur] => x) := .of_cv cv_const
    exact (const _).mul ((const cost).mul (((const C).mul (((const r).mul
      ((const J).mul hm)).pow N)).mul ((const P).mul hm)))
  evt [h]
  obtain ⟨hM, h⟩ := h
  have mp : 0 ≤ M := zero_le_one.trans hM
  have geom := hs.small
  -- Slice bounds
  have sl : SliceBound n S u (P*M) := by
    intro t D
    have small (x) (hx : x ∈ D) : ‖x‖ ≤ r := by
      simpa using (X.norm_tail_le (X.cons t x)).trans (geom _ (interior_subset hx))
    have data (x) (hx : x ∈ D) : JetBound n (fun z => val u (X.cons t z)) x M := by
      simpa using (h _ (interior_subset hx)).data
    rw [← and_assoc]
    exact ⟨spatial _ _ le_rfl _ small _ mp _ (fun x hx => (pairJet (data x hx)).1),
      spatial _ _ (Nat.sub_le ..) _ small _ mp _ (fun x hx => (pairJet (data x hx)).2)⟩
  -- Bulk
  obtain ⟨hp, hp'⟩ := sob _ (n-1) (Nat.sub_le ..) S geom M mp _
    (fun x hx => (pairJet (h x hx).coeff).1)
  obtain ⟨hl, hl'⟩ := sob _ (n-2) (Nat.sub_le ..) S geom M mp _
    (fun x hx => (pairJet (h x hx).coeff).2)
  have le : M ≤ J*M := le_mul_of_one_le_left mp j1
  have starter (x) (hx : x ∈ interior S) := h _ (interior_subset hx)
  obtain ⟨mem, norm⟩ := bound hs A (fun x hx => (starter x hx).reg)
    (f := 0) (fun x hx => by simpa [forward, sub_eq_zero] using (starter x hx).pde)
    (hM.trans le) (fun x hx => (((pairJet (starter x hx).coeff).1.lower (by omega)).mono le))
    hp hp' hl hl' sl memH_zero
  rw [hNorm_zero, add_zero] at norm
  have hon : HOn n u S :=
    ⟨mem, fun x hx => (h x hx).reg.continuousAt.continuousWithinAt⟩
  intro x hx
  refine JetBound.of_pds (by decide) (hon.cOn (by omega) x hx) (fun w hw => ?_)
  exact (hon.pds_le hs (by omega) hx).trans (mul_le_mul_of_nonneg_left norm
    (hExtCost_nonneg ..))

variable {n : ℕ}

/- Polynomial jet of the coefficients off nodes. -/

include g in
lemma coeff (n : ℕ) (hx : x ∈ interior j.arena \ j.nodes) {w : ℋ (X 4)} (cv : Cv w x) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (JetBound n p.alignedEqn w M) := by
  obtain ⟨reg, poly⟩ := g.toPresented.poly_aligned_inner cv hx.1 hx.2
  let M : ℋ ℝ := ∑ i ∈ hWords 4 n, ‖pds i p.alignedEqn w‖
  refine ⟨(↑(4 : ℕ) : ℝ)^n*M, .mul (.of_cv cv_const) (.sum _ fun i _ => (poly i).norm), ?_⟩
  evt [reg n le_top] with reg
  exact JetBound.of_pds (by decide) reg (fun i hi =>
    Finset.single_le_sum (f := fun i => ‖pds i p.alignedEqn w‖)
      (fun _ _ => norm_nonneg _) (mem_hWords.mpr hi))

/-- A hot neighborhood: within slab and through high derivatives. -/
def Heat (j : Job c) (K : Scale) (s : ℋ ℝ) (b : ℝ) (u : ℋ Field) (x : X 4) : Prop :=
  ∃ U, IsOpen U ∧ x ∈ U ∧ Ev (U ⊆ j.base.slab (Icc s b)) ∧
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (∀ w ∈ U, JetBound (c.r + 700) u w M)

include F g in
lemma heat (hx : x ∈ interior j.arena \ j.nodes) (xt : x 0 ∈ Ioo a b)
    (pal : ∀ t : ℋ ℝ, Cv t (x 0) → Paint j K u t x.tail) :
    Heat j K s b u x := by
  let n := c.r+1000
  have inside (w : ℋ (X 4)) (cv : Cv w x) : Ev (w ∈ j.base.slab (Icc s b)) := by
    have ct := cv.post (continuous_apply 0).continuousAt
    evt [cv.ev (isOpen_interior.eventually_mem hx.1),
      F.cs.eventually_lt ct xt.1, ct.ev (gt_mem_nhds xt.2)] with mem l r
    exact ⟨(interior_subset mem).1, l.le, r.le⟩
  -- Uniform high jets of coefficients and spatial data near x
  let R : ℋ (ℝ → X 4 → Prop) :=
    fun M w => w ∈ j.base.slab (Icc s b) ∧ Starter n u p.alignedEqn w M
  have starter (w : ℋ (X 4)) (cv : Cv w x) : ∃ M : ℋ ℝ, K.Modt M ∧ Ev (R M w) := by
    obtain ⟨m, hm, co⟩ := coeff g n hx cv
    have ct := cv.post (continuous_apply 0).continuousAt
    obtain ⟨z, hz, ez⟩ := pal _ ct
    have eq : Ev (∀ᶠ q in 𝓝 w.tail, val u (X.cons (w 0) q) = z.decode.pair q) := by
      refine Spillover.germ (fun q cq => ?_) cv.xtail
      have c : Cv (X.cons (w 0) q) x := by simpa only [X.cons_tail] using ct.xcons cq
      exact (ez _ cq ((inside _ c).mono And.left)).mono Eq.symm
    obtain ⟨P, hP, d⟩ := data hz
    refine ⟨m + P, hm.add hP, ?_⟩
    evt [F.toTestWave.low, F.eqn, inside _ cv, co, d, eq] with reg eqn mem co d eq
    have jet := d w.tail
    exact ⟨mem, reg _ trivial, eqn mem, co.mono (le_add_of_nonneg_right jet.nonneg),
      (jet.mono (le_add_of_nonneg_left co.nonneg)).congr eq⟩
  have mono : Ev (Monotone R) :=
    Ev.all (fun le _ ⟨mem, h⟩ => ⟨mem, h.reg, h.pde, h.coeff.mono le, h.data.mono le⟩)
  obtain ⟨r, hr, M, hm, h⟩ := largeNear mono starter
  -- Apply bulk upgrade
  obtain ⟨l, hl⟩ := (lipDomain_ball x hr).hGeom Metric.isBounded_ball
  refine ⟨_, isOpen_ball, mem_ball_self hr, h.mono (fun h _ hw => (h.2 _ hw).1), ?_⟩
  simpa only [isOpen_ball.interior_eq] using
    raise l hl n (c.r+700) (by unfold n; omega) (by unfold n; omega) hm
      (h.mono fun h => ⟨h.1, fun _ hw => (h.2 _ hw).2⟩)

include F L g in
lemma lane_heat {d : ℝ} (hd : d ∈ Ioo a b) :
    Heat j K s b u (arc j i d) :=
  heat g F (L.route _ (Ioo_subset_Icc_self hd)) hd (fun _ => painted g L F hd)

lemma hot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (X 4 → E)}
    (h : ∀ w : ℋ (X 4), Cv w x → ∃ M : ℋ ℝ, K.Modt M ∧ Ev (JetBound n f w M))
    (w : ℋ (X 4)) (cw : Cv w x) :
    K.PolyAt n f w := by
  intro z hz k hk
  obtain ⟨M, m, j⟩ := h z (cv_transfer cw hz)
  have le : k ≤ n := by exact_mod_cast hk
  exact ⟨j.mono (fun h => (h.lower le).smooth),
    m.mono_norm (j.mono fun h => h.bound k le)⟩

include F L g in
lemma plume {d : ℝ} (hd : d ∈ Ico a b) :
    ∀ᶠ x in 𝓝 (arc j i d), x ∈ interior j.arena \ j.nodes ∧ x 0 < b ∧
      (a < x 0 → Heat j K s b u x) := by
  have here := L.route _ (Ico_subset_Icc_self hd)
  have below (d' : ℝ) (h : d < d') : ∀ᶠ x in 𝓝 (arc j i d), x 0 < d' :=
    (continuous_apply 0).continuousAt.eventually (gt_mem_nhds h)
  have near := ((isOpen_interior.sdiff (Geo.closed g)).eventually_mem here).and
    (below b hd.2)
  rcases hd.1.eq_or_lt with h|l
  · obtain ⟨T, lt, pp⟩ := initially g L F
    filter_upwards [near, below T (h ▸ lt)] with x hx xt
    refine ⟨hx.1, hx.2, fun ax => ?_⟩
    exact heat g F hx.1 ⟨ax, hx.2⟩ (fun t ct => pp _ ⟨ax, xt⟩ t ct _)
  · obtain ⟨U, op, mem, hot⟩ := lane_heat g L F ⟨l, hd.2⟩
    filter_upwards [near, op.mem_nhds mem] with x hx hxU
    exact ⟨hx.1, hx.2, fun _ => ⟨U, op, hxU, hot⟩⟩

end Bulk

/-! ## Taper

We now trim in spacetime, not just space; this creates a forcing.
The taper (`wick`) is one near launch point and the non-exterior part
of the lane. It's supported so close to lane that, among other things,
throughout its support we have hot neighborhoods for all times after
launch. Thus we can get high regularity for the forcing (`smoke`).
-/

lemma pds_poly {m n : ℕ∞} {w : ℋ (X 4)}
    (hu : K.PolyAt n u w) (l : List (Fin 4)) (hl : m+l.length ≤ n) :
    K.PolyAt m (pds l u) w := by
  induction l generalizing m with
  | nil => exact hu.lower (by simpa using hl)
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, ← add_assoc, add_right_comm] at hl
    exact ((ih hl).fderiv le_rfl).clm_apply (g := fun _ => axis (X 4) i)
      (.const (.of_cv cv_const))

lemma forward_poly {m : ℕ∞} {w : ℋ (X 4)} {A : ℋ (Wave.LinearEq ER.IdS)}
    (ha : K.PolyAt m A w) (hu : K.PolyAt (m+2) u w) :
    K.PolyAt m (forward A u) w := by
  unfold forward
  simp only [Wave.Coeff.acc_slots]
  refine (pds_poly hu [0, 0] (by simp)).sub (.sum _ fun s _ => ?_)
  exact ha.bilinear (pds_poly hu s.part (by gcongr; exact_mod_cast s.length_part))
    (.of_cv cv_const)

lemma val_congr {u v : Field} {x : X 4} (he : u =ᶠ[𝓝 x] v) :
    val u x = val v x :=
  Prod.ext he.self_of_nhds (pd_congr 0 he)

/-- Smooth taper specification. -/
structure Wick (j : Job c) (K : Scale) (u : ℋ Field) (s : ℋ ℝ) (a b : ℝ)
    (P : X 4) (S : Set (X 4)) (χ : X 4 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  start : χ =ᶠ[𝓝 P] 1
  inside (x : X 4) (hx : x ∈ tsupport χ) : x ∈ interior j.arena \ j.nodes ∧ x 0 < b ∧ x ∈ S
  heat (x : X 4) (hx : x ∈ tsupport χ) (xt : a < x 0) : Heat j K s b u x
  edge (x : X 4) (hx : x ∈ tsupport χ) (xt : a < x 0) (line : x ∈ j.lines)
    (gap : j.root.airGap x ≤ 0) : χ =ᶠ[𝓝 x] 1

include g F L in
lemma wick (S : Set (X 4)) (top : ∀ d ∈ Ico a b, S ∈ 𝓝 (arc j i d)) :
    ∃ χ, Wick j K u s a b (arc j i a) S χ := by
  let A := {x | (x ∈ interior j.arena \ j.nodes ∧ x 0 < b ∧
    (a < x 0 → Heat j K s b u x)) ∧
    x ∈ S ∧ (x ∈ j.lines → x = arc j i (x 0))}
  let B := insert (arc j i a) ((arc j i '' Icc a b) \ {x | 0 < j.root.airGap x})
  have sub (d : ℝ) (hd : d ∈ Ico a b) : arc j i d ∈ interior A :=
    mem_interior_iff_mem_nhds.mpr ((plume g L F hd).and
      ((show ∀ᶠ x in 𝓝 (arc j i d), x ∈ S from top d hd).and
        (L.alone d (Ico_subset_Icc_self hd))))
  have bc : IsCompact B :=
    ((isCompact_Icc.image_of_continuousOn (L.causal).cont).diff
      (Geo.good g).airGap_outer_open).insert _
  have ba : B ⊆ interior A := by
    rintro x (rfl | ⟨⟨d, hd, rfl⟩, gap⟩)
    · exact sub a ⟨le_rfl, L.start⟩
    · exact sub d ⟨hd.1, hd.2.lt_of_ne (by rintro rfl; exact gap L.exterior)⟩
  obtain ⟨χ, test, one, _⟩ := exists_wtest_one bc ba
  have ok := test.supp.trans interior_subset
  refine ⟨χ, test.smooth, test.compact, one _ (mem_insert ..),
    fun x hx => ⟨(ok hx).1.1, (ok hx).1.2.1, (ok hx).2.1⟩,
    fun x hx => (ok hx).1.2.2, fun x hx xt line gap => one _ (.inr ?_)⟩
  have xt : x 0 ∈ Icc a b := ⟨xt.le, (ok hx).1.2.1.le⟩
  exact ⟨⟨x 0, xt, ((ok hx).2.2 line).symm⟩, not_lt_of_ge gap⟩

/-- The tapered wave. -/
def lit (χ : X 4 → ℝ) (u : Field) : Field := fun x => χ x • u x

lemma lit_on {χ : X 4 → ℝ} (u : Field) {x : X 4} (h : χ =ᶠ[𝓝 x] 1) :
    lit χ u =ᶠ[𝓝 x] u :=
  h.mono fun w hw => by simp [lit, hw]

lemma lit_off {χ : X 4 → ℝ} (u : Field) {x : X 4} (h : x ∉ tsupport χ) :
    lit χ u =ᶠ[𝓝 x] 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp h).mono fun w hw => by simp [lit, hw]

open Classical in
/-- Forced error from taper, during launch interval. -/
def smoke (χ : X 4 → ℝ) (u : Field) (p : Play c) (s b : ℝ) : Field :=
  {x : X 4 | x 0 ∈ Ioo s b}.indicator (forward p.alignedEqn (lit χ u))

variable {S : Set (X 4)} {χ : X 4 → ℝ} (W : Wick j K u s a b (arc j i a) S χ)

include W F g in
/-- Smoke is supported (even in limit) strictly after launch
and where the taper isn't identically one. -/
lemma point (w : ℋ (X 4)) (hw : Ev (smoke χ u p s b w ≠ 0)) :
    ∃ x ∈ tsupport χ, Cv w x ∧ a < x 0 ∧ ¬ χ =ᶠ[𝓝 x] 1 := by
  have act : Ev (w 0 ∈ Ioo s b ∧ w ∈ tsupport χ ∧
      forward p.alignedEqn (lit χ u) w ≠ 0) := by
    evt [hw]
    rw [smoke, indicator_apply] at hw
    split at hw
    · rename_i ht
      exact ⟨ht, by_contra fun h => hw ((p.alignedEqn w).lhs_eq_zero (lit_off u h)), hw⟩
    · exact (hw rfl).elim
  obtain ⟨x, hx, cv⟩ := exists_cv_mem W.compact (act.mono fun h => h.2.1)
  have no : ¬ χ =ᶠ[𝓝 x] 1 := by
    intro one
    refine Ev.not_iff.mp ?_ act
    evt [cv.ev one.eventuallyEq_nhds, F.eqn] with on' eqn
    intro ha
    have mem : w ∈ j.base.D := (interior_subset (W.inside _ ha.2.1).1.1).1
    exact ha.2.2 (((p.alignedEqn w).lhs_congr (lit_on u on')).trans
      (eqn ⟨mem, Ioo_subset_Icc_self ha.1⟩))
  -- Causal ancestry thus forces strict time increase
  have le : (spacetime j.G).Le (arc j i a) x := by
    by_contra h
    have van : Ev (∀ᶠ z in 𝓝 w, z 0 ∈ Ioo s b → u z = 0) := by
      refine Spillover.germ (fun z cz => Ev.imp_iff.mpr fun zt => ?_) cv
      by_contra ne
      refine h (F.origin g cz ?_ ((Ev.not_iff.mpr ne).mono fun h e => h (congrArg Prod.fst e)))
      evt [cz.ev (isOpen_interior.eventually_mem (W.inside x hx).1.1), zt] with hz zt
      exact ⟨(interior_subset hz).1, Ioo_subset_Icc_self zt⟩
    refine Ev.not_iff.mp ?_ act
    evt [van]
    intro ha
    refine ha.2.2 ((p.alignedEqn w).lhs_eq_zero ?_)
    filter_upwards [van, (continuous_apply _).continuousAt.eventually
      (isOpen_Ioo.eventually_mem ha.1)] with z hz zt
    simp [lit, hz zt]
  obtain ⟨C, hC, speed⟩ := g.speed
  have sep : arc j i a ≠ x := fun e => no (e ▸ W.start)
  have pos := (dist_pos.mpr sep).trans_le (speed _ _ le)
  exact ⟨x, hx, cv, sub_pos.mp (pos_of_mul_pos_right pos hC.le), no⟩

include F W g in
lemma mod_smoke : Tail.CMod K (c.r+600) (smoke χ u p s b) := by
  refine cMod_poly fun w => ?_
  -- On each monad, either identically zero ...
  by_cases alive : ∃ q : ℋ (X 4), K.Negl (q-w) ∧ Ev (smoke χ u p s b q ≠ 0)
  swap
  · refine PolyAt.zero.congr fun q hq => ?_
    by_contra hh
    exact alive ⟨q, hq, (Ev.not_iff.mpr hh).mono fun h e => h e.symm⟩
  -- ... or the operator applied to the tapered field, strictly within hot region
  obtain ⟨q, hq, ne⟩ := alive
  obtain ⟨x, hx, cq, xt, _⟩ := point g F W q ne
  have cw := cv_transfer cq hq.symm
  have uc : K.PolyAt (c.r+700 : ℕ) u w := by
    obtain ⟨U, op, mem, -, M, m, heat⟩ := W.heat x hx xt
    refine hot (fun z cz => ⟨M, m, ?_⟩) w cw
    evt [heat, cz.ev (op.eventually_mem mem)] with heat hz
    exact heat z hz
  have hc := PolyAt.of_cv (K := K) (n := ⊤) W.smooth.contDiffAt cw
  have coef := hot (n := c.r+600) (fun _ => coeff g _ (W.inside x hx).1) w cw
  have both : K.PolyAt ((c.r+600 : ℕ) + 2 : ℕ∞) (lit χ u) w :=
    (hc.lower le_top).smul (uc.lower (by norm_cast; omega))
  refine (forward_poly coef both).congr fun z hz => ?_
  have ct := (cv_transfer cw hz).post (continuous_apply 0).continuousAt
  evt [F.cs.eventually_lt ct xt, ct.ev (gt_mem_nhds (W.inside x hx).2.1)] with l r
  exact (indicator_of_mem (s := {z : X 4 | z 0 ∈ Ioo s b}) ⟨l, r⟩ _).symm

omit [c.Ready] in
include F W in
lemma lit_reg : Ev (COn c.W (lit χ u) univ) :=
  F.reg.mono fun h x hx => ((show CAt ⊤ χ x from W.smooth.contDiffAt).lower le_top).smul (h x hx)

include F W g in
lemma lit_eqn : Ev (EqOn (forward p.alignedEqn (lit χ u)) (smoke χ u p s b)
    (j.base.slab (Icc s b))) := by
  obtain ⟨_, _, hf⟩ := mod_smoke g F W
  evt [lit_reg F W, g.reg_aligned, hf, F.lt] with reg co hf lt
  -- Endpoints by continuity
  intro x hx
  have ca := (reg x trivial).lower c.two_W
  have cont : ContinuousAt (forward p.alignedEqn (lit χ u)) x :=
    (ca.pds (l := 0) [0, 0] (by simp)).continuousAt.sub
      (((co _ hx.1).lower (show 0 ≤ _ by simp)).acc ca).continuousAt
  have cl : x ∈ closure ((Function.eval 0) ⁻¹' Ioo s b) :=
    (isOpenMap_eval 0).preimage_closure_subset_closure_preimage
      (show x 0 ∈ closure (Ioo s b) by rw [closure_Ioo lt.ne]; exact hx.2)
  exact tendsto_nhds_unique_of_frequently_eq cont hf.continuous.continuousAt
    ((mem_closure_iff_frequently.mp cl).mono fun y hy => (indicator_of_mem hy _).symm)

include F W in
lemma lit_start : Matches j (lit χ u) s y := by
  suffices eq : Ev (∀ q ∈ j.base.slice s, val (lit χ u) (X.cons s q) = val u (X.cons s q)) by
    evt [F.start, eq] with m eq
    exact ⟨m.1, fun _ hx => (eq _ hx).trans (m.2 hx)⟩
  refine Ev.forall_iff.mpr fun q => Ev.imp_iff.mpr fun hq => ?_
  by_cases active : Ev (val u (X.cons s q) ≠ 0)
  · have cv : Cv (X.cons s q) (arc j i a) := by
      simpa only [X.cons_tail] using F.cs.xcons (F.focus (hq.and active))
    evt [cv.ev W.start.eventuallyEq_nhds] with e
    exact val_congr (lit_on u e)
  · evt [F.toTestWave.low, Ev.not_iff.mpr active] with hu hn
    let w := X.cons s q
    have zero : val u w = 0 := not_not.mp hn
    have du : DifferentiableAt ℝ u w := (hu _ trivial).differentiableAt (by decide)
    have zu : u w = 0 := congrArg Prod.fst zero
    have zd : pd 0 u w = 0 := congrArg Prod.snd zero
    change val (lit χ u) w = val u w
    rw [val]
    unfold lit
    rw [pd_smul 0 (W.smooth.contDiffAt.differentiableAt (by decide)) du, zu, zd, zero]
    simp

include F W g in
/-- Forcing with smoke brings the tested state to zero. -/
lemma burnt : Ev (p.prop true s b (give p (smoke χ u p s b)) y = 0) := by
  obtain ⟨_, _, hf⟩ := mod_smoke g F W
  evt [g.holds work_working, F.lt, F.len, hf, lit_reg F W, lit_eqn g F W, lit_start F W,
    (F.ok.lower work_le).has] with holds lt len hf reg eqn start has
  have no (t : ℝ) : j.D.axis t ∉ closure (j.base.slab (Icc s b) ∩ Function.support (lit χ u)) := by
    have sub : j.base.slab (Icc s b) ∩ Function.support (lit χ u) ⊆ tsupport χ :=
      fun x hx => subset_closure (show χ x ≠ 0 from fun e => hx.2 (by simp [lit, e]))
    intro ht
    have bad := (W.inside _ (closure_minimal sub (isClosed_tsupport _) ht)).1.1
    exact (interior_subset bad).2 (X.tail_cons ..)
  have got := holds _ _ lt len _ _ ⟨_, hf.lower (by unfold work; omega)⟩
    (fun _ _ => reg _ trivial) eqn (fun t _ => no t) y has start
  refine (got.agree_iff g.valid (by unfold work; omega) (.zero g.valid)).mp ⟨rfl, ?_⟩
  intro x hx
  change val (lit χ u) (X.cons b x) = 0
  rw [val_congr (lit_off u (fun h => lt_irrefl b (W.inside _ h).2.1))]
  exact Prod.ext rfl (pds_zero [0])

include F W g in
/-- Hence smoke detected: listener value is minus final reading. -/
lemma detected : ¬ K.Negl (D.listen s b (smoke χ u p s b)) := by
  obtain ⟨_, _, hf⟩ := g.into_lab (mod_smoke g F W)
  intro ne
  refine F.heard (ne.neg.congr ?_)
  evt [burnt g F W, g.host, g.stage, F.window, (F.ok.lower work_le).has, hf]
    with zero host stage len has hf
  have ok : p.AdmitsC (work c) (give p (smoke χ u p s b)) :=
    force_admits p (hf.lower (by unfold work; omega))
  have wi : p.Window true s b := ⟨by rw [stage]; exact len.2, by simp⟩
  rw [host.prop_split work_working wi len.1 ok has] at zero
  apply neg_eq_of_add_eq_zero_right
  unfold Shade.listen Play.freeProp
  rw [← map_add, zero, map_zero]

end Launcher
open Launcher

/-- A neighborhood usable for the primal passage test, with ancestry. -/
public structure Pure (K : Scale) (p : ℋ (Play c)) (u : ℋ Field) (U : Set (X 4))
    (reach : X 4 → Prop) : Prop where
  eqn : Ev (COn 2 u U ∧ EqOn (forward p.alignedEqn u) 0 U)
  bound : ∀ y : ℋ (X 4), Ev (y ∈ U) → K.Modt (u y)
  origin {x : X 4} {y : ℋ (X 4)} :
    Cv y x → Ev (y ∈ U ∧ u y ≠ 0) → reach x

variable (h : D.Valid v) {a b : ℝ} {i : j.Id} (L : Lane j i a b)
include h L

/-- Launch the primal test wave at the start of an active lane.
It's usable for primal passage around any point strictly along
the lane. And for any (thin) lane neighborhood, we can force
there with the tapered wave, away from endpoints and avoiding
the non-exterior lines (support tested by standard limits);
the listener detects this forcing. -/
public lemma launch (ha : D.Active (Geo.arc j i a)) :
    ∃ (t : ℋ ℝ) (u : ℋ Field), Cv t a ∧
      (∀ s ∈ Ioo a b, ∃ U, IsOpen U ∧ Geo.arc j i s ∈ U ∧
        Pure K p u U ((spacetime j.G).Le (Geo.arc j i a))) ∧
      ∀ S : Set (X 4), (∀ s ∈ Ico a b, S ∈ 𝓝 (Geo.arc j i s)) →
      ∃ (χ : X 4 → ℝ) (f : ℋ Field), COn ⊤ χ univ ∧
        Tail.CMod K (c.r+600) f ∧
        (∀ y : ℋ (X 4), Ev (f y ≠ 0) →
          ∃ x ∈ j.arena, Cv y x ∧ x 0 ∈ Ioo a b ∧ x ∈ S ∧
            (j.root.airGap x ≤ 0 → x ∈ clean j) ∧
            ∃ O ∈ 𝓝 x, Ev (EqOn f (forward p.alignedEqn (fun z => χ z • u z)) O)) ∧
        ¬ K.Negl (D.listen t b f) := by
  have g := h.toWorld
  obtain ⟨s, y, u, F⟩ := sprout h ha L.start L.short
  refine ⟨s, u, F.cs, fun d hd => ?_, fun S top => ?_⟩
  · obtain ⟨U, op, mem, sub, M, m, heat⟩ := lane_heat g L F hd
    refine ⟨U, op, mem, ?_, fun w hw => ?_, fun cv hn => ?_⟩
    · evt [F.toTestWave.low, F.eqn, sub] with reg eqn sub
      exact ⟨fun _ _ => reg _ trivial, eqn.mono sub⟩
    · exact m.mono_norm ((heat.and hw).mono fun hw => (hw.1 _ hw.2).norm_le)
    · exact F.origin g cv ((sub.and hn).mono fun h => h.1 h.2.1)
        (hn.mono fun h e => h.2 (congrArg Prod.fst e))
  · obtain ⟨χ, W⟩ := wick g L F S top
    refine ⟨χ, smoke χ u p s b, fun _ _ => W.smooth.contDiffAt, mod_smoke g F W,
      fun w hw => ?_, detected g F W⟩
    obtain ⟨x, hx, cv, xt, no⟩ := point g F W w hw
    obtain ⟨⟨mem, _⟩, xb, inS⟩ := W.inside x hx
    obtain ⟨U, op, xU, sub, _⟩ := W.heat x hx xt
    refine ⟨x, interior_subset mem, cv, ⟨xt, xb⟩, inS, fun gap =>
      ⟨mem, fun line => no (W.edge _ hx xt line gap)⟩, U, op.mem_nhds xU, ?_⟩
    evt [lit_eqn g F W, sub] with eqn sub
    exact eqn.symm.mono sub

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Flank
