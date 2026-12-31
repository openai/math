module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Knot.Knot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.RankPeriods
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Caustic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Transport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Spin
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Optical rank test

Here we prove the central claim of the joint rank test (Md),
`Rig.Rank.win`.
We need to win all matches (see Play). Three parts:

* Logic and phase injections. Grade tests and algebraic
  reduction (`Match.stage`).
* Arm probes (`Match.armed`).
* Red-calculation and final theorem.
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
  SmoothBranching.Rig.Probe.FastFinite
sb_fix_matrix

/-!
# Logic and phase injections in the rank test

For Md4–5, using Hb output grading and knot algebra.

* Effect on metric rows of a probe at a gate; testing with plane
  waves. See `Match.logic_row`, `Match.logic_test`. At an emitter,
  when the local metric-value dot vanishes, we also have stationary
  gate frame and scale, hence can read off the effect from the metric
  jet.
* Effect of hypothetical private phase probes (`Injection`). We can
  read off the effect in relevant grades of rows from the injected
  jet. This uses the exact finite changes in sample data that realize
  the dots on phase errors. At links we use constant or zero
  injections for the stable socket, so no need to zero out any rows
  that are nonlinear in the varied jet.
* `Armed` hypothesizes the required phase injections and control
  of spin. We peel away the phase, spin, bridge and logic
  coefficients of the cost, in the indicated gradings of Hb rows
  with spin inserted between phase orders one and two, and bridge
  before logic.
-/

section
namespace Rig
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Code _root_.Filter _root_.Set
open SmoothBranching.Hb hiding Phase Cell Aperture
open SmoothBranching.Bichar hiding inputs shift

namespace Probe
open SmoothBranching.Rig.Probe

variable {M X Y Z : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {m : M} {D : Dot m} {k : ℕ}

lemma Dot.Has.jet {F : M → Y} {v : Y} (h : D.Has F v)
    (hc : ContDiffAt ℝ (k+2 : ℕ) F m) (x : X) :
    D.Jet k (fun a _ => F a) (fun _ => v) x := by
  have hj : Joint (k+2) (fun a _ => F a) m x := hc.comp (m, x) contDiffAt_fst
  cases k with
  | zero => exact Dot.Jet.of_zero hj contDiffAt_const h
  | succ k =>
    refine Dot.Jet.of_succ hj contDiffAt_const h ?_
    simp only [fderiv_fun_const]
    exact Dot.Jet.fixed contDiffAt_const

/-- A smooth reading depending only on a finite linear observation.
If the observation has zero dot, so does the reading. -/
lemma Dot.Has.factors {F : M → Y} (L : M →ₗ[ℝ] X) (h : D.Has L 0)
    (hc : ContDiffAt ℝ 2 F m) (he : ∀ a b, L a = L b → F a = F b) :
    D.Has F 0 := by
  obtain ⟨g, hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨u, hu⟩ := g.exists_extend
  let T := u.toContinuousLinearMap
  let r x := T (x - L m) + m
  have hr : ContDiffAt ℝ 2 (F ∘ r) (L m) :=
    .comp _ (by simpa only [r, sub_self, map_zero, zero_add])
      (((T.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt)
  have t := h.post hr
  rw [map_zero] at t
  refine t.congr (.of_forall fun a => he _ _ ?_)
  change L a = L (u (L a - L m) + m)
  rw [map_add, ← map_sub, ← sub_eq_iff_eq_add, ← map_sub]
  have hz := DFunLike.congr_fun hu (L.rangeRestrict (a - m))
  rw [show u (L (a - m)) = _ from hz]
  exact congrArg Subtype.val (DFunLike.congr_fun hg (L.rangeRestrict (a - m))).symm

namespace Dot.Jet
open SmoothBranching.Rig.Probe.Dot SmoothBranching.Rig.Probe.Dot.Jet

variable {x : X} {F : M → X → Y}

lemma post_zero {g : Y → Z} (h : D.Jet k F (fun _ => 0) x)
    (hg : ContDiffAt ℝ (k+2 : ℕ) g (F m x)) :
    D.Jet k (fun a t => g (F a t)) (fun _ => 0) x := by
  simpa only [map_zero] using h.post hg

lemma through {G : M → Y → Z} {g : Y → Z} {y}
    (h : D.Jet k G g y) (hf : D.Jet k F (fun _ => 0) x) (he : F m x = y) :
    D.Jet k (fun a t => G a (F a t)) (fun t => g (F m t)) x := by
  simpa only [map_zero, add_zero] using h.comp_of_eq hf he

/-- A smooth operation linear in its second input, stationary
through the first input. -/
lemma linear {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {G : M → X → Z} {g : X → Z}
    (h : D.Jet k F (fun _ => 0) x) (hg : D.Jet k G g x)
    (b : Y → Z → W)
    (hc : ContDiffAt ℝ (k+2 : ℕ) (Function.uncurry b) (F m x, G m x))
    (hl : ∀ y z v (r : ℝ), b y (z + r • v) = b y z + r • b y v) :
    D.Jet k (fun a t => b (F a t) (G a t)) (fun t => b (F m t) (g t)) x := by
  have hp := h.prodMk hg
  apply (hp.post hc).congr_right
  filter_upwards [hp.left.baseline.continuousAt.eventually
    (hc.eventually (by generalize k+2 = n; simp))] with t ht
  let y := F m t
  let z := G m t
  have hd : HasDerivAt (fun r : ℝ => (y, z + r • g t)) (0, g t) 0 := by
    simpa only [one_smul] using (hasDerivAt_const _ y).prodMk
      (((hasDerivAt_id' (0 : ℝ)).smul_const (g t)).const_add z)
  have hh : HasDerivAt (fun r : ℝ => b y (z + r • g t)) (b y (g t)) 0 := by
    simp only [hl]
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (b y (g t))).const_add (b y z)
  exact hh.unique (((ht.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq 0 hd
    (by simp [y, z]))

open SmoothBranching.Taylor in
lemma coeff_shift {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : M → (ι → ℝ) → Y} {f v}
    (h : D.Jet k F f 0) {s : Multiset ι} (hs : s.card ≤ k)
    (hz : coeff (F m) s = 0)
    (hv : v =ᶠ[𝓝 0] (fun t => F m t + f t)) :
    D.Has (fun a => coeff (F a) s) (coeff v s) := by
  rw [coeff_congr hv, coeff_add (h.left.trim (by omega)).baseline (h.of_le hs).right, hz,
    zero_add]
  exact h.has_coeff hs

end Dot.Jet

end Probe

open Branching.Rig.Probe SmoothBranching.Rig.Probe Probe.OnCell

/-! ## Through moving chart -/
namespace Rank

private abbrev Shape := ℝ × V 4 × Mat 4 4

private def tensor (u : Shape) (H : Mat 4 4) : Mat 4 4 :=
  u.1 • pull (Real.exp (-2 * u.2.1 0) • H) u.2.2

private lemma cd_tensor {n : ℕ∞ω} :
    ContDiff ℝ n (Function.uncurry tensor) :=
  contDiff_fst.fst.smul <|
    ((contDiff_const.mul ((contDiff_apply ℝ _ (0 : Fin 4)).comp
      contDiff_fst.snd.fst)).exp.smul contDiff_snd).pull contDiff_fst.snd.snd

private lemma tensor_lin (u H K r) :
    tensor u (H + r • K) = tensor u H + (r : ℝ) • tensor u K := by
  simp only [tensor, pull, smul_add, smul_comm _ r, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]

section

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {m : M} {D : Dot m} {k : ℕ}

private def shape (s : Sample) (d : Design) (a : Gate) (x : V 4) : Shape :=
  (((Real.exp (-2 * s.gate a 0)) * s.scale a ^ 2)⁻¹,
    s.chart d a x, jacmat (s.chart d a) x)

variable {s : M → Sample} {a : Gate} {d : Design}

private lemma metric_jet {h : Met} {y : V 4}
    (hg : D.Jet k (fun u => (s u).g) h y)
    (hs : D.Jet k (fun u => shape (s u) d a) (fun _ => 0) 0)
    (hz : (s m).chart d a 0 = y) :
    D.Jet k (fun u => (s u).metric d a) (({ s m with g := h } : Sample).metric d a) 0 :=
  hs.linear (hg.through hs.snd.fst hz) tensor cd_tensor.contDiffAt tensor_lin

private lemma metric_add (s : Sample) (a d h x) :
    ({ s with g := s.g + h } : Sample).metric d a x =
      s.metric d a x + ({ s with g := h } : Sample).metric d a x :=
  let t := shape s d a x
  let y := s.chart d a x
  show tensor t (s.g y + h y) = tensor t (s.g y) + tensor t (h y) by
    simpa only [one_smul] using tensor_lin t (s.g y) (h y) 1

private lemma metric_shift {h y i j q}
    (hg : D.Jet k (fun u => (s u).g) h y)
    (hs : D.Jet k (fun u => shape (s u) d a) (fun _ => 0) 0)
    (hz : (s m).chart d a 0 = y)
    (h0 : (s m).eval d 0 (.metric a i j q) = 0)
    (hq : q.card ≤ k) :
    D.Has (fun u => (s u).eval d 0 (.metric a i j q))
      (({ s m with g := (s m).g + h } : Sample).eval d 0 (.metric a i j q)) := by
  simp only [Sample.eval] at h0 ⊢
  let L := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  refine ((metric_jet hg hs hz).clm L).coeff_shift hq h0 (.of_forall fun t => ?_)
  exact congrArg (fun A : Mat 4 4 => A i j) (metric_add (s m) a d h t)

private lemma shape_still (d)
    (hf : D.Jet (k+1) (fun u (_ : V 4) => (s u).frame a) (fun _ => 0) 0)
    (hb : D.Jet k (fun u (_ : V 4) => (s u).scale a) (fun _ => 0) 0)
    (hn : (s m).scale a ≠ 0)
    (ha : a.kind ≠ .write) {z y} (hz : ∀ u, (s u).z = z) (hy : ∀ u, (s u).gate a = y) :
    D.Jet k (fun u => shape (s u) d a) (fun _ => 0) 0 := by
  have hnon : ContDiff ℝ (k+3 : ℕ) (nonlinear d z a) := Taylor.contDiff_poly
  have hc : D.Jet (k+1) (fun u => (s u).chart d a) (fun _ => 0) 0 := by
    unfold Sample.chart; simp only [ite_eq_right ha, hz, hy]
    exact (hf.prodMk (Dot.Jet.fixed contDiffAt_id)).post_zero
      (((contDiff_const.add (contDiff_fst.matrix_mulVec contDiff_snd)).add
        (hnon.comp contDiff_snd)).contDiffAt)
  have hj : D.Jet k (fun u => jacmat ((s u).chart d a)) (fun _ => 0) 0 := by
    have hd := hc.fderiv
    simp only [fderiv_fun_const] at hd
    exact (hd.post_zero (matCL 4 4).symm.contDiff.contDiffAt).congr_left
      (.of_forall fun _ => by simp only [← matCL_jacmat,
        ContinuousLinearEquiv.symm_apply_apply])
  have hweight : ContDiffAt ℝ (k+2 : ℕ) (fun b => (Real.exp (-2 * y 0) * b ^ 2)⁻¹)
      ((s m).scale a) :=
    (contDiffAt_const.mul (contDiffAt_id.pow 2)).inv
      (mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero _ hn))
  unfold shape; simp only [hy]
  exact (hb.post_zero hweight).prodMk ((hc.of_le (Nat.le_succ k)).prodMk hj)

end

private def obsEv {p n : ℕ} (y : V 4) : Probe.Cell p n →ₗ[ℝ] Mat 4 4 where
  toFun u := chamber .i u y
  map_add' u v := by simp [chamber, Cyl.back, Cyl.met, Cyc.val_add, pull, add_mul, mul_add]
  map_smul' r u := by simp [chamber, Cyl.back, Cyl.met, Cyc.val_smul, pull]

attribute [local irreducible] Cyl.back MarkKit.sample Sample.eval MarkKit.scan

namespace Match

variable (w : Match) [MarkAPI] [ReadingAPI]

lemma logic_row {a : Gate} (ha : a ∈ w.j.c.emitters)
    {k} (hk : k ≤ w.j.depth) {D : Dot w.g} {h}
    (hg : D.Jet k w.G h ((w.s w.g).gate a))
    (h0 : h ((w.s w.g).gate a) = 0)
    {i j q} (hr : Row.metric a i j q ∈ w.j.rows) (hq : q.card ≤ k) :
    w.row D ⟨_, hr⟩ =
      ({ w.s w.g with g := (w.s w.g).g + h } : Sample).eval w.j.d 0 (.metric a i j q) := by
  have hg' : D.Jet k (fun u => (w.s u).g) h ((w.s w.g).gate a) := by simpa only [w.s_g]
  suffices D.Jet k (fun u => shape (w.s u) w.j.d a) (fun _ => 0) 0 from
    (w.hasRow D ⟨_, hr⟩).unique <|
      metric_shift hg' this (ReadingAPI.chart_zero ..) (w.rows _ hr) hq
  have hl : D.Has (obsEv (logicEvent w.q.knob a)) 0 := by
    rw [← w.s_gate ha w.g, ← h0]; exact hg.value
  obtain ⟨hag, hae⟩ := (Circuit.mem_emitters _).mp ha
  refine shape_still _ ?_ ?_ (w.regular.tetrad a hag).scale.ne' hae w.s_z (w.s_gate ha)
  · have hc := (w.sample.frame a hag).contDiffAt
    refine (hl.factors _ (hc.of_le ?_) ?_).jet (hc.of_le (Nat.cast_le.mpr (by omega))) 0
    · exact_mod_cast (show 2 ≤ 5 + w.j.depth by omega)
    intro u v he
    rw [w.s_frame ha, w.s_frame ha]
    exact congrArg (fun x => Spin.repair x _) he
  · have hc := (w.sample.scale a hag).contDiffAt
    refine (hl.factors _ (hc.of_le ?_) ?_).jet (hc.of_le (Nat.cast_le.mpr (by omega))) 0
    · exact_mod_cast (show 2 ≤ 5 + w.j.depth by omega)
    intro u v he
    rw [w.s_scale ha, w.s_scale ha]
    exact congrArg (fun x => Spin.size x _) he

end Match

/-! ## Realizing plane injections -/

namespace Match

variable (w : Match)

abbrev sample0 := w.s w.g

def MetricOnly (k : ℕ) : Prop :=
  w.Sees (fun r => isMetric r ∧ r.grade w.j.d ≤ k)

variable [ReadingAPI] [MarkAPI]

lemma logic_test (ht : w.j.tier = .top)
    (hr : w.KeepsRed) (hs : w.spinL = 0) (hb : w.bridgeL = 0)
    {k} (hk0 : 1 ≤ k) (hk : k ≤ w.j.depth)
    (hm : w.MetricOnly k) :
    Knot.PlaneTest w.j w.rowL w.sample0 k := by
  intro a ha E
  obtain ⟨Z, hap, hother, hred, hside⟩ := w.clear.logic ht a ha
  rw [← w.s_gate ha w.g] at hap
  have hf := w.regular.tetrad a ((Circuit.mem_emitters _).mp ha).1
  rw [w.s_g] at hf
  have hf' : pull (w.G w.g ((w.s w.g).gate a)) E = eta 4 := by
    unfold E sample0
    rw [pull_smul, hf.pull, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hf.scale.ne')]
  obtain ⟨v₀, h₀, he⟩ := w.rules.plane (c := .i) hap (j := k) (by have := w.levels; omega) hf'
  refine ⟨v₀, h₀, ?_⟩
  filter_upwards [he] with v hv hv1 H hsym h0 he htr
  obtain ⟨D, hZ, hbal, hj⟩ := hv hv1 H hsym h0 he htr
  have h : w.rowL (w.row D) = 0 := by
    simpa only [w.held_side D hZ hside, map_zero, hb, hs, LinearMap.zero_apply, hr hZ hred,
      zero_add, add_zero] using w.balance D hbal
  unfold Knot.metricTest
  refine (Only.eq hm ?_).trans h
  rintro ⟨r, hr'⟩ hm'
  cases r with
  | metric b i j q =>
    simp only [Knot.metricPart]
    split
    · next h =>
      subst b
      exact (w.logic_row ha hk hj (by simp [zero_pow (by omega : k ≠ 0)]) hr' hm'.2).symm
    · next h => exact (w.metric_off hZ hr' (fun h' => hother b h' h)).symm
  | _ => exact False.elim hm'.1

end Match

end Rank

/-! ## Shift calculus

For a function on which dot acts, record baseline plus dot. This
is useful where dots simulate literal injections in sample data,
through a triangle of expressions affine in varied inputs. -/

namespace Probe

variable {M X Y : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {m : M}

def Dot.Shift (D : Dot m) (k : ℕ) (F : M → X → ℝ) (f : X → ℝ) (x : X) : Prop :=
  D.Jet k F (fun t => f t - F m t) x

variable {D : Dot m} {k : ℕ} {F G : M → X → ℝ} {f g : X → ℝ} {x : X}

lemma Dot.Jet.shifted (h : D.Jet k F g x) (he : ∀ t, f t - F m t = g t) :
    D.Shift k F f x :=
  h.congr_right (.of_forall he)

lemma Dot.Jet.unshifted (h : D.Jet k F (fun _ => 0) x) :
    D.Shift k F (F m) x :=
  h.shifted fun _ => sub_self _

namespace Dot.Shift
open SmoothBranching.Rig.Probe.Dot

lemma fixed (h : ContDiffAt ℝ (k+2 : ℕ) f x) :
    D.Shift k (fun _ => f) f x :=
  (Jet.fixed h).unshifted

lemma jet (h : D.Shift k F f x) : D.Jet k F (fun t => f t - F m t) x := h

lemma add (h : D.Shift k F f x) (h' : D.Shift k G g x) :
    D.Shift k (fun a t => F a t + G a t) (fun t => f t + g t) x :=
  (h.jet.add h'.jet).shifted fun _ => (sub_add_sub_comm ..).symm

lemma sum {ι : Type} {s : Finset ι} {F : ι → M → X → ℝ} {f : ι → X → ℝ}
    (h : ∀ i, D.Shift k (F i) (f i) x) :
    D.Shift k (fun a t => ∑ i ∈ s, F i a t) (fun t => ∑ i ∈ s, f i t) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact fixed contDiffAt_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma sub (h : D.Shift k F f x) (h' : D.Shift k G g x) :
    D.Shift k (fun a t => F a t - G a t) (fun t => f t - g t) x :=
  (h.jet.sub h'.jet).shifted fun _ => sub_sub_sub_comm ..

lemma mul (h : D.Jet k F (fun _ => 0) x) (h' : D.Shift k G g x) :
    D.Shift k (fun a t => F a t * G a t) (fun t => F m t * g t) x :=
  (h.smul h'.jet).shifted fun _ => by simp only [zero_mul, add_zero, smul_eq_mul, mul_sub]

lemma pre {y : Y} (h : D.Shift k F f x) {H : Y → X}
    (hc : ContDiffAt ℝ (k+2 : ℕ) H y) (he : H y = x) :
    D.Shift k (fun a t => F a (H t)) (fun t => f (H t)) y := by
  subst x
  exact h.jet.pre hc

lemma centered (h : D.Shift k F f x) :
    D.Shift k (fun a t => F a t - F a x) (fun t => f t - f x) x :=
  h.sub (h.pre contDiffAt_const rfl)

lemma through {y : Y} (h : D.Shift k F f x) {H : M → Y → X}
    (hc : D.Jet k H (fun _ => 0) y) (he : H m y = x) :
    D.Shift k (fun a t => F a (H a t)) (fun t => f (H m t)) y :=
  h.jet.through hc he

lemma value (h : D.Shift k F f x) (hz : F m x = 0) :
    D.Has (fun a => F a x) (f x) := by
  simpa only [hz, sub_zero] using h.jet.value

open SmoothBranching.Taylor in
lemma has_coeff {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : M → (ι → ℝ) → ℝ} {f}
    (h : D.Shift k F f 0) {s : Multiset ι} (hs : s.card ≤ k)
    (hz : coeff (F m) s = 0) :
    D.Has (fun a => coeff (F a) s) (coeff f s) :=
  h.jet.coeff_shift hs hz (.of_forall fun _ => (add_sub_cancel ..).symm)

end Dot.Shift
end Probe

namespace Rank.Match

attribute [local irreducible] Cyl.back MarkKit.scan Sample.eval

variable (w : Match)

abbrev event (x : Socket) := w.sample0.event x.cord

def inject (x : Socket) (f : V 4 → ℝ) : Sample :=
  { w.sample0 with U := w.sample0.U + Pi.single x f }

/-- A private socket probe realizing the indicated injection. We
require the stable link phases injected by *constants*: only order
zero tests need that socket. -/
structure Injection (k : ℕ) (D : Dot w.g) (Z : Set (V 4))
    (x : Socket) (f : V 4 → ℝ) : Prop where
  le : k ≤ w.j.depth
  support : D.In (away Z)
  guard : Guard w.j w.g.val w.q w.shield w.tube x Z
  balanced : w.Balanced D
  stable : ∀ e, x = .link e .stable → ∀ t s, f t = f s
  phase : D.Jet k (fun u => (w.s u).U x) f (w.event x)

namespace Injection

variable [MarkAPI] {w} {k : ℕ} {D : Dot w.g} {Z} {x : Socket} {f}
  (h : w.Injection k D Z x f)
include h

private lemma wave {y} (hy : y ∈ w.j.c.sockets) :
    D.Shift k (fun u => (w.s u).U y) ((w.inject x f).U y) (w.event y) := by
  obtain rfl|hne := eq_or_ne y x
  · exact h.phase.shifted fun t => by simp [inject]
  have hj : Joint (k+2) (fun u => (w.s u).U y) w.g (w.event y) :=
    (w.sample.U y hy).contDiffAt.of_le (Nat.cast_le.mpr (by have := h.le; omega))
  exact ((Dot.Jet.fixed hj.baseline).off h.support hj
    ((w.arm_private h.guard).mono fun _ hp => hp.U y hy hne)).shifted
      fun t => by simp [inject, hne]

variable [ReadingAPI]

private lemma chart {a} (ha : a ∈ w.j.c.gates) :
    D.Jet k (fun u => (w.s u).chart w.j.d a) (fun _ => 0) 0 := by
  have t := ReadingAPI.tends w.sample w.job
    (fun a ha => (w.regular.tetrad a ha).scale.ne')
  have hj : Joint (k+2) (fun u => (w.s u).chart w.j.d a) w.g 0 :=
    (t.chart a ha).contDiffAt.of_le (Nat.cast_le.mpr (by have := h.le; omega))
  apply (Dot.Jet.fixed hj.baseline).off h.support hj
  filter_upwards [w.arm_private h.guard] with u hp
  have hg : (w.s u).gate a = (w.s w.g).gate a := hp.gate a ha
  have hf : (w.s u).frame a = (w.s w.g).frame a := hp.frame a ha
  exact .of_forall fun _ => by simp only [Sample.chart, hg, hf, w.s_z]

private lemma shutter {a} (ha : a ∈ w.j.c.arms) :
    D.Shift k (fun u => (w.s u).phase w.j.d a)
      ((w.inject x f).phase w.j.d a) 0 :=
  (h.wave (w.j.c.arm_mem_sockets.mpr ha)).through (h.chart (w.j.c.mem_arms.mp ha).1)
    (ReadingAPI.chart_zero ..)

omit h [ReadingAPI] [MarkAPI] in
private lemma limit : (k+2 : ℕ) ≤ (∞ : ℕ∞ω) := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

private lemma phaseError {a} (ha : a ∈ w.j.c.arms) :
    D.Shift k (fun u t => (w.s u).phaseError w.j.d a (tx 0 t))
      (fun t => (w.inject x f).phaseError w.j.d a (tx 0 t)) 0 :=
  ((h.shutter ha).sub (Dot.Shift.fixed
    ((ReadingAPI.cd_targetPhase w.j.d w.z a).of_le limit))).pre
    (contDiffAt_const.tx contDiffAt_id) (by simp)

omit [ReadingAPI] in
private lemma cut {e} (he : e ∈ w.j.c.links) (s) :
    D.Shift k (fun u => (w.s u).cutPhase e s)
      ((w.inject x f).cutPhase e s) 0 :=
  (h.wave (w.j.c.link_mem_sockets.mpr he)).pre (H := linkCut w.z e)
    (contDiffAt_const.add (contDiffAt_const.tx contDiffAt_id))
    (show _ = linkEvent w.z e by simp [linkCut])

omit [ReadingAPI] [MarkAPI] in
private lemma stable_center (e t) :
    (w.inject x f).cutPhase e .stable t - (w.inject x f).cutPhase e .stable 0 =
      w.sample0.cutPhase e .stable t - w.sample0.cutPhase e .stable 0 := by
  obtain rfl|hne := eq_or_ne (.link e .stable) x
  · simp only [inject, Sample.cutPhase, Function.comp_apply, Pi.add_apply, Pi.single_eq_same]
    rw [h.stable e rfl _ (linkCut w.sample0.z e 0), add_sub_add_right_eq_sub]
  · simp [inject, Sample.cutPhase, hne]

private lemma linkError {e} (he : e ∈ w.j.c.links) {f' : V 3 → ℝ} (hf : ContDiff ℝ ∞ f') :
    D.Shift k (fun u => (w.s u).linkError w.j.d e f')
      ((w.inject x f).linkError w.j.d e f') 0 := by
  have hc : D.Jet k
      (fun u t => (w.s u).cutPhase e .stable t - (w.s u).cutPhase e .stable 0)
      (fun _ => 0) 0 :=
    (h.cut he .stable).centered.jet.congr_right (.of_forall fun t =>
      (sub_eq_zero.mpr (h.stable_center e t)).symm)
  have hl := (ReadingAPI.cd_linkLat w.j.d w.z e).of_le (limit (k := k))
  have hd : D.Jet k (fun u t => f' ((w.s u).linkCoords w.j.d e t)) (fun _ => 0) 0 :=
    (hc.prodMk (Dot.Jet.fixed hl.contDiffAt)).post_zero
      (((hf.of_le limit).comp (contDiff_fst.tx contDiff_snd)).contDiffAt)
  exact ((h.cut he .unstable).sub (h.cut he .stable)).sub
    (hd.shifted fun t => sub_eq_zero.mpr (congrArg f' (by
      rw [Sample.linkCoords, Sample.linkCoords, h.stable_center]
      rfl)))

private lemma writeError (ht : w.j.tier = .top) {a} (ha : a ∈ w.j.c.writes) :
    D.Shift k (fun u => (w.s u).writeError w.j.d a)
      ((w.inject x f).writeError w.j.d a) 0 := by
  have hj : Joint (k+2) (fun u => (w.s u).v a) w.g (w.sample0.gate a) :=
    (w.sample.v ht a ha).contDiffAt.of_le (Nat.cast_le.mpr (by have := h.le; omega))
  have hd := (Dot.Jet.fixed hj.baseline).off h.support hj
    ((w.arm_private h.guard).mono fun _ hp => hp.v ht a ha)
  have hag := (w.j.c.mem_writes.mp ha).1
  have hv := hd.through (h.chart hag) (ReadingAPI.chart_zero ..)
  have hv2 := hv.post_zero (contDiffAt_id.pow 2)
  have hq := (ReadingAPI.cd_quotient w.j.d w.z a).of_le (limit (k := k))
  have hm i : Arm.into ⟨a, i⟩ ∈ w.j.c.arms :=
    w.j.c.into_mem_arms.mpr (w.j.c.mem_terms.mpr hag)
  exact ((Dot.Shift.sum fun i => Dot.Shift.mul (Dot.Jet.fixed
    (contDiffAt_const (c := sign i))) (h.shutter (hm i))).sub
    (Dot.Shift.mul hv (h.shutter (hm 0)))).sub
    (Dot.Shift.mul hv2 (Dot.Shift.fixed hq.contDiffAt))

lemma agrees (r : w.j.rows) (hr : Row.grade w.j.d r ≤ w.j.d.J + 1 + 2*k) :
    w.row D r = (w.inject x f).eval w.j.d 0 r := by
  obtain ⟨r, hrr⟩ := r
  have ha := mem_rows.mp hrr
  have hz := w.rows r hrr
  by_cases hn : nonPhase r
  · have hsh : r.shielded {x}ᶜ := by cases r <;> trivial
    have hd : w.row D ⟨_, hrr⟩ = 0 :=
      (w.hasRow D ⟨_, hrr⟩).zero_off h.support
        ((w.arm_private h.guard).mono fun _ hp => hp.eval r hrr hsh)
    refine hd.trans (Eq.trans hz.symm ?_)
    cases r <;> try exact False.elim hn
    all_goals rw [Sample.eval, Sample.eval]; rfl
  apply (w.hasRow D ⟨_, hrr⟩).unique
  change D.Has (fun u => (w.s u).eval w.j.d 0 r) ((w.inject x f).eval w.j.d 0 r)
  cases r <;> simp only [Row.grade] at hr <;> rw [Sample.eval] at hz <;>
    simp only [Sample.eval]
  case root => exact (h.cut ha .stable).value hz
  case link => exact (h.linkError ha.1 (ReadingAPI.cd_targetLink ..)).has_coeff (by omega) hz
  case phase => exact (h.phaseError ha.1).has_coeff (by omega) hz
  case write => exact (h.writeError ha.1 ha.2.1).has_coeff (by omega) hz
  all_goals exact False.elim (hn trivial)

lemma cost
    (hm : w.Sees fun r => Row.grade w.j.d r ≤ w.j.d.J + 1 + 2*k) :
    w.rowL (fun r => (w.inject x f).eval w.j.d 0 r) + w.spinL (w.spin D) = 0 := by
  have hp := w.held_side D h.support h.guard.2.2.2.2
  have hb : w.bridge D = 0 := funext fun i =>
    w.detune_off h.support i (h.guard.2.1 i i.property)
  have hr : w.red D = 0 :=
    (w.hasRed D).zero_off h.support ((w.arm_private h.guard).mono fun _ hp => hp.red)
  rw [← Only.eq hm (h.agrees)]
  simpa only [hp, hb, hr, map_zero, zero_add, add_zero] using w.balance D h.balanced

end Injection

def tangent (x : Socket) : V 4 :=
  tang (w.sample0.g (w.event x)) (sp (grad (w.sample0.U x) (w.event x)))

def wave (x : Socket) (k : ℕ) (r z : V 4) : ℝ :=
  (r ⬝ᵥ (z - w.event x)) ^ k

/-- Arm shots realize phase powers and individually detect link spins. -/
structure Armed : Prop where
  phase (k : ℕ) (hk : k ≤ w.j.depth) (x) (hx : x ∈ w.j.c.sockets)
      (allowed : ∀ e, x = .link e .stable → k = 0)
      (r) (hr : r ⬝ᵥ w.tangent x = 0) :
    ∃ D Z, w.Injection k D Z x (w.wave x k r) ∧
      (2 ≤ k → w.j.tier = .top → w.spin D = 0)
  spin (ht : w.j.tier = .top) (i : w.j.c.links) :
    ∃ D Z x, w.Injection 1 D Z x 0 ∧
      w.spin D i ≠ 0 ∧ (∀ j, j ≠ i → w.spin D j = 0)

def Limit (k : ℕ) : Prop :=
  w.Sees (fun r => Row.grade w.j.d r ≤ w.j.d.J + 1 + 2*k)

namespace Armed

variable [ReadingAPI] [MarkAPI] {w}

lemma spin_zero (h : w.Armed) (hm : w.Limit 1) :
    w.spinL = 0 := by
  by_cases ht : w.j.tier = .top
  · refine Only.detect fun i => ?_
    obtain ⟨D, Z, x, hj, hne, hz⟩ := h.spin ht i
    refine ⟨_, ?_, hne, hz⟩
    have hi : w.inject x 0 = w.sample0 := by simp [inject]
    have he := hj.cost hm
    rw [hi, show (fun r : w.j.rows => w.sample0.eval w.j.d 0 r) = 0 from
      funext fun r => w.rows r r.property, map_zero, zero_add] at he
    exact he
  · exact w.spin_base ht

lemma phase_test (h : w.Armed) {k : ℕ} (hk : k ≤ w.j.depth) (hm : w.Limit k)
    (x) (hx : x ∈ w.j.c.sockets) (ha : ∀ e, x = .link e .stable → k = 0)
    (r) (hr : r ⬝ᵥ w.tangent x = 0) :
    w.rowL (fun i => (w.inject x (w.wave x k r)).eval w.j.d 0 i) = 0 := by
  obtain ⟨D, Z, hj, hs⟩ := h.phase k hk x hx ha r hr
  have hz : w.spinL (w.spin D) = 0 := by
    by_cases ht : w.j.tier = .top
    · by_cases hk : 2 ≤ k
      · rw [hs hk ht, map_zero]
      rw [h.spin_zero (Only.mono hm (fun _ h => by dsimp at h ⊢; omega))]; rfl
    rw [w.spin_base ht]; rfl
  simpa only [hz, add_zero] using hj.cost hm

end Armed

/-! ## Staging -/

lemma dichotomy (i : w.j.rows) :
    (nonPhase i ∧ Row.grade w.j.d i ≤ w.j.d.J) ∨
    ∃ k ≤ w.j.depth, Row.grade w.j.d i = w.j.d.J + 1 + 2*k := by
  obtain ⟨i, hi⟩ := i
  have h := mem_rows.mp hi
  cases i with
  | rate => exact .inl ⟨trivial, Nat.zero_le _⟩
  | metric => exact .inl ⟨trivial, h.2.2.2.1⟩
  | root => exact .inr ⟨0, Nat.zero_le _, rfl⟩
  | link => exact .inr ⟨_, h.2, rfl⟩
  | phase x m =>
    refine .inr ⟨_, h.2.trans ?_, rfl⟩
    unfold phaseDepth
    split
    · exact w.job.depth
    · exact le_rfl
  | write x m =>
    refine .inr ⟨m.card, ?_, rfl⟩
    rw [Job.depth, h.1]
    exact h.2.2.2

lemma metric_range (i : w.j.rows) (hi : isMetric i) :
    Row.grade w.j.d i ∈ Icc 1 w.j.depth ∧ w.j.tier = .top := by
  obtain ⟨i, h⟩ := i
  have h := mem_rows.mp h
  cases i with
  | metric =>
    rw [Job.depth, h.1]
    exact ⟨⟨h.2.2.1, h.2.2.2.1⟩, rfl⟩
  | _ => exact False.elim hi

variable [MarkAPI]

lemma knob_test (p : Knob → Prop) (hp : ∀ i, p i → i.localChart) :
    Knot.KnobTest w.j w.rowL w.sample0 p :=
  fun dz h => w.aux_row dz (fun i hi => ⟨(h i hi).1, hp i (h i hi).2⟩)

variable [Knot.API] [ReadingAPI]

lemma lower_phase (h : w.Armed) {k} (hk : k ≤ w.j.depth) (hm : w.Limit k) :
    w.Sees (fun r => Row.grade w.j.d r < w.j.d.J + 1 + 2*k) :=
  Knot.API.phase w.job w.regular w.rows hk hm
    (fun x hx ha r hr => h.phase_test hk hm x hx ha r hr)
    (w.knob_test _ (by rintro i ⟨_, _, rfl⟩; trivial))

lemma phases (h : w.Armed) : w.Sees nonPhase ∧ w.spinL = 0 := by
  have hm (k) (hk : k ≤ w.j.depth) : w.Limit k := by
    induction hk using Nat.decreasingInduction with
    | self =>
      refine Only.all fun i => ?_
      rcases w.dichotomy i with h|⟨k, hk, h⟩ <;> omega
    | of_succ k hk ih =>
      refine Only.mono (w.lower_phase h hk ih) fun i hi => ?_
      rcases w.dichotomy i with h|⟨k, hk, h⟩ <;> omega
  refine ⟨Only.mono (w.lower_phase h (Nat.zero_le _) (hm 0 (Nat.zero_le _))) ?_,
    h.spin_zero (hm 1 w.job.depth)⟩
  intro i hi
  rcases w.dichotomy i with h|⟨k, hk, h⟩
  · exact h.1
  · omega

lemma lower_logic (hr : w.KeepsRed) (hs : w.spinL = 0) (hb : w.bridgeL = 0)
    {k} (hk : k+1 ≤ w.j.depth) (hm : w.MetricOnly (k+1)) : w.MetricOnly k := by
  by_cases ht : w.j.tier = .top
  · have hg : w.Sees (fun r => Row.grade w.j.d r < k+1) :=
      Knot.API.metric w.job w.regular w.rows ht (by omega)
        (by simpa only [Job.depth, ht, Hb.depth] using hk)
        (Only.mono hm (fun _ h => h.2))
        (fun _ => w.logic_test ht hr hs hb (by omega) hk hm)
        (w.knob_test _ (by rintro i ⟨_, _, _, rfl⟩; trivial))
    exact Only.mono (Only.inter hm hg) (fun _ h => ⟨h.1.1, Nat.lt_succ_iff.mp h.2⟩)
  · exact Only.mono hm fun i hi => False.elim (ht (w.metric_range i hi.1).2)

theorem stage [CellAPI] [BridgeAPI] (h : w.Armed) (hr : w.KeepsRed) :
    w.bridgeL = 0 ∧ w.spinL = 0 ∧ w.rowL = 0 := by
  obtain ⟨hp, hs⟩ := w.phases h
  obtain ⟨hy, hb⟩ := w.bridges hr hs hp
  have hm (k) (hk : k ≤ w.j.depth) : w.MetricOnly k := by
    induction hk using Nat.decreasingInduction with
    | self => exact Only.mono hy fun i hi => ⟨hi, (w.metric_range i hi).1.2⟩
    | of_succ k hk ih => exact w.lower_logic hr hs hb hk ih
  exact ⟨hb, hs, Only.zero (hm 0 (Nat.zero_le _)) fun i hi => (w.metric_range i hi.1).1.1.not_gt
    (Nat.lt_succ_of_le hi.2)⟩

end Rank.Match
end Rig
end

/-!
# Arm tests

Insertion along a socket and effect on phase and spin (Md).

* Each socket is understood geometrically via the mark kit.
  We follow its ray from the seam near the bridge to the
  endpoint (gate/link). Match the endpoint momentum to the
  phase gradient.
* `Port.signal_phase`: a Hamiltonian signal in flight is read,
  up to sign, in the endpoint phase. This uses the fixed-launch
  identity: if we keep the same launch, noting that the bridge
  cell is unchanged, the kit will read at the (varied) endpoint
  the very same address and phase value.
* `Shot.phase`: a power probe gives a pure-power phase jet, for
  the covector pulled back from position at the probe time.
* Guard and aperture hypotheses let us play with privacy. By
  choosing the time we get the wanted phase powers. See
  `phase_shot` and `spin_shot`.
* Spin theory of the insertions: `Strike.turns`, `Hit.turns`.
* Spin on sockets. We give the exact effect on a link spin,
  when we have turns for both sockets and rotation only on the
  stable side.
* `Match.armed`: realize phase and spin probes.
-/

section
namespace Rig
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Cyl SmoothBranching.Code _root_.Filter _root_.Set
open SmoothBranching.Hb hiding Phase Cell Aperture
open SmoothBranching.Bichar hiding inputs shift

namespace Rank.Match

open Branching.Rig.Probe SmoothBranching.Rig.Probe

attribute [local irreducible] Cyl.back MarkKit.scan

/-- A socket of a match. -/
structure Port (w : Match) where
  x : Socket
  mem : x ∈ w.j.c.sockets

namespace Port

variable {w : Match} (p : Port w)

abbrev z := w.event p.x
abbrev node := p.x.bridge w.j.c

abbrev cell := w.cell p.node
abbrev phase (u : w.M) := (w.s u).U p.x
abbrev reader := w.k.reader p.x
abbrev pick (u : w.M) := w.k.pick w.j (w.G u) p.x
abbrev screen (u : w.M) := w.k.screen w.j (w.G u) p.x

abbrev Active (u : w.M) := w.k.Active w.j (w.G u) w.z 0 p.x

abbrev chartPoint (y : V 4) := (p.pick w.g y).u p.x.side

def seam : ℝ := p.reader.i * w.j.P

def dir (y : V 4) : Phase := (p.cell w.g).dir (p.chartPoint y)

/-- Loaded end point. -/
def tip (y : V 4) : Phase :=
  (sp y, sp (grad (p.phase w.g) y))

/-- Launch with frequency as determined by phase. -/
def launch (y : V 4) : Phase :=
  ray (w.G w.g) (y 0) (p.tip y) p.seam

def arrive (u : w.M) (y : V 4) : Phase :=
  ray (w.G u) p.seam (p.launch y) (y 0)

/-- Endpoint when using the very same launch for a changed metric. -/
def endpoint (u : w.M) (y : V 4) : V 4 :=
  tx (y 0) (p.arrive u y).1

lemma node_mem : p.node ∈ w.j.c.nodes :=
  w.job.valid.socket_bridge p.mem

lemma normed_dir (y) : normed (p.dir y) = p.dir y := normed_normed _

namespace Active

variable {p} {y : V 4} (h : p.Active w.g y)
include h

lemma time : (p.pick w.g y).x.1 = y 0 :=
  congrFun h.pass.event 0

lemma lives : Lives (w.G w.g) p.seam (p.dir y) (y 0) := by
  rw [← h.time]
  exact h.pass.visible.valid.good.lives

lemma p_tip : pRay (w.G w.g) p.seam (p.dir y) (y 0) = normed (p.tip y) := by
  rw [← h.time]
  exact h.direction

lemma normed_launch : normed (p.launch y) = p.dir y := by
  change pRay .. = _
  rw [← pRay_normed, ← h.p_tip, h.lives.p_back, p.normed_dir]

lemma back : Lives (w.G w.g) (y 0) (p.tip y) p.seam := by
  rw [← lives_normed, ← h.p_tip]
  exact h.lives.p_rev

lemma out : Lives (w.G w.g) p.seam (p.launch y) (y 0) := h.back.rev

lemma arrive : p.arrive w.g y = p.tip y := h.back.back

lemma endpoint : p.endpoint w.g y = y := by rw [Port.endpoint, h.arrive]; exact tx_sp y

lemma pick {u} (hc : p.cell u = p.cell w.g) (hu : p.Active u (p.endpoint u y)) :
    p.pick u (p.endpoint u y) = p.pick w.g y := by
  refine (hu.pass.invert (a := p.pick w.g y) rfl h.pass.near.le ?_).symm
  change (p.pick w.g y).event (p.cell u) _ _ _ = _
  rw [hc, Address.event, Address.direction, h.time]
  change tx (y 0) (pRay (w.G u) p.seam (p.dir y) _).1 = _
  rw [← h.normed_launch, pRay_normed]
  rfl

end Active

lemma phase_formula (u y) :
    p.phase u y = withClock w.j.P w.z p.node p.x.side
      ((p.pick u y).value (p.cell u) w.j.P p.x.side (opening w.z 0 p.node)) := by
  unfold phase s MarkKit.sample MarkKit.scan
  rfl

lemma Active.phase {p : Port w} {y : V 4} (h : p.Active w.g y) {u}
    (hc : p.cell u = p.cell w.g) (hu : p.Active u (p.endpoint u y)) :
    p.phase u (p.endpoint u y) = p.phase w.g y := by
  rw [p.phase_formula, h.pick hc hu, hc, p.phase_formula]

variable [MarkAPI]

lemma active_joint : ∀ᶠ r in 𝓝 (w.g, p.z), p.Active r.1 r.2 := w.run.active _ p.mem

lemma active : ∀ᶠ y in 𝓝 p.z, p.Active w.g y :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually p.active_joint

lemma center : p.Active w.g p.z := p.active.self_of_nhds

/-! ## Reaching the probes -/

lemma event_time : p.z 0 = w.q.time p.x.cord :=
  congrFun (MarkAPI.event w.mount.kit.accepts.valid.basic w.mount.kit.represents
    (w.j.c.mem_sockets.mp p.mem)) 0

lemma direction : w.q.ray p.x.cord = normed (p.tip p.z) := by
  rw [← w.mount.kit.represents.ray _ p.mem]
  refine Eq.trans ?_ p.center.direction
  unfold Readout.direction Readout.socketCell MarkKit.scan
  have he : eventAt (w.G w.g) w.z (w.k.source w.j (w.G w.g)) p.x.cord = p.z := by
    unfold z event sample0 s MarkKit.sample MarkKit.scan
    cases p.x.cord <;> rfl
  simp only [he]
  rfl

abbrev span := uIcc p.seam (p.z 0)

lemma point (t) (ht : t ∈ p.span) :
    w.q.point (w.G w.g) p.x.cord t = tx t (ray (w.G w.g) p.seam (p.launch p.z) t).1 := by
  rw [Program.point, ← p.event_time, p.direction, ← pRay_fst, pRay_normed]
  rw [pRay_fst, ← p.center.back.comp (p.center.back.sub (by rwa [uIcc_comm]))]
  rfl

lemma span_eq : p.span = armPath w.j w.q p.x w.k.depth := by
  unfold span seam reader armPath
  rw [w.works.seam _ p.mem, p.event_time]
  cases p.x.side <;> simp [MarkKit.seam, signed]

lemma span_sub : p.span ⊆ w.q.half p.x := by
  rw [p.span_eq]
  exact (w.deep _ p.mem).1

abbrev Guard := Rank.Guard w.j w.g.val w.q w.shield w.tube p.x

lemma play :
    Play .i p.seam (p.launch p.z) (p.z 0) (fun D Z => w.Balanced D ∧ p.Guard Z) := by
  have h := (w.deep _ p.mem).2
  rw [← p.span_eq] at h
  exact h.play w.rules p.center.out p.point

variable {k : ℕ}

omit [MarkAPI] in
private lemma cd_time : ContDiffAt ℝ (k : ℕ) (fun y : V 4 => y 0) p.z :=
  (contDiff_apply ℝ ℝ 0).contDiffAt

lemma joint_phase (hk : k ≤ w.j.depth) : Joint (k+3) p.phase w.g p.z :=
  (w.sample.U _ p.mem).contDiffAt.of_le (Nat.cast_le.mpr (by omega))

lemma cd_tip (hk : k ≤ w.j.depth) : ContDiffAt ℝ (k+2 : ℕ) p.tip p.z :=
  contDiffAt_id.sp.prodMk
    ((p.joint_phase hk).baseline.grad (by rw [Nat.cast_add (k+2) 1, Nat.cast_one])).sp

omit [MarkAPI] in
private lemma plots (hk : k ≤ w.j.depth) : Plots k w.G w.g :=
  (w.plots .i).of_le (by omega)

lemma cd_launch (hk : k ≤ w.j.depth) : ContDiffAt ℝ (k+2 : ℕ) p.launch p.z :=
  ((plots hk).joint p.center.back).baseline.comp (f := fun y : V 4 => (y 0, p.tip y, p.seam)) p.z
    (p.cd_time.prodMk ((p.cd_tip hk).prodMk contDiffAt_const))

lemma joint_arrive (hk : k ≤ w.j.depth) : Joint (k+2) p.arrive w.g p.z :=
  (plots hk).compose p.center.out (p.cd_launch hk) p.cd_time

lemma active_endpoint :
    ∀ᶠ r in 𝓝 (w.g, p.z), p.Active r.1 (p.endpoint r.1 r.2) := by
  have hj := p.joint_arrive (Nat.zero_le _)
  have hc : Joint 2 p.endpoint w.g p.z := (Joint.fixed p.cd_time).tx hj.fst
  have ht : Tendsto (fun r => p.endpoint r.1 r.2) (𝓝 (w.g, p.z)) (𝓝 p.z) :=
    (show 𝓝 (p.endpoint w.g p.z) = 𝓝 p.z from congrArg _ p.center.endpoint) ▸ hc.continuousAt
  exact (continuous_fst.continuousAt.prodMk_nhds ht).eventually p.active_joint

omit [MarkAPI] in
lemma cell_off {x Z} (hg : Rank.Guard w.j w.g.val w.q w.shield w.tube x Z)
    {u} (hu : u - w.g ∈ away Z) :
    p.cell u = p.cell w.g :=
  w.cell_off p.node_mem (hg.2.1 _ p.node_mem) hu

/-! ## The arm dot formula -/

variable {D : Dot w.g} {Z : Set (V 4)}

lemma signal_phase (hk : k ≤ w.j.depth)
    (hs : D.In (away Z)) (hg : p.Guard Z) {H}
    (ha : D.Signal k p.arrive H p.z) :
    D.Jet k p.phase (fun y => -H y) p.z := by
  obtain ⟨V, hv, he⟩ := ha
  have hend : D.Jet k p.endpoint (fun y => tx 0 (V y).1) p.z :=
    ((Dot.Jet.fixed p.cd_time).prodMk hv.fst).clm (txCLE 3).toContinuousLinearMap
  obtain ⟨f, hf⟩ := D.exists_jet
    (show Joint (k+2) p.phase w.g p.z from
      (p.joint_phase hk).of_le (Nat.cast_le.mpr (by omega)))
  have hfg : D.Jet k p.phase f (p.endpoint w.g p.z) := by rwa [p.center.endpoint]
  have hc : D.Jet k (fun u y => p.phase u (p.endpoint u y))
      (fun y => f y + taut (p.arrive w.g y) (V y)) p.z := by
    refine (hfg.comp hend).congr_right (p.active.mono fun y hy => ?_)
    dsimp only
    rw [hy.endpoint, ← grad_dot, dot_tx, mul_zero, zero_add, hy.arrive]
    rfl
  have hz : D.Jet k (fun u y => p.phase u (p.endpoint u y)) (fun y => 0) p.z := by
    refine (Dot.Jet.fixed hf.left.baseline).off hs hc.left ?_
    have hev : ∀ᶠ u in 𝓝 w.g, ∀ᶠ y in 𝓝 p.z, p.Active u (p.endpoint u y) := by
      exact curry_nhds p.active_endpoint
    filter_upwards [off_mem, hev.filter_mono off_le] with u hu he
    exact (p.active.and he).mono fun _ h => h.1.phase (p.cell_off hg hu) h.2
  exact hf.trans (by simpa using (hc.unique hz).sub he)

/-- Trace from endpoint to position at time t. -/
def trace (t : ℝ) (y : V 4) : V 3 :=
  (ray (w.G w.g) (y 0) (p.tip y) t).1

variable {t : ℝ}

lemma trace_lives (ht : t ∈ p.span) : Lives (w.G w.g) (p.z 0) (p.tip p.z) t :=
  p.center.back.sub (by rwa [uIcc_comm])

lemma trace_eq (ht : t ∈ p.span) :
    (fun y => (ray (w.G w.g) p.seam (p.launch y) t).1) =ᶠ[𝓝 p.z] p.trace t := by
  have hc := (p.cd_time.prodMk ((p.cd_tip (Nat.zero_le _)).prodMk
    (contDiffAt_const (c := t)))).continuousAt
  filter_upwards [p.active, hc.eventually (p.trace_lives ht).eventually] with y hy hl
  exact congrArg Prod.fst (hy.back.comp hl)

lemma cd_trace (hk : k ≤ w.j.depth) (ht : t ∈ p.span) :
    ContDiffAt ℝ (k+2 : ℕ) (p.trace t) p.z :=
  (((plots hk).joint (p.trace_lives ht)).baseline.comp
    (f := fun y : V 4 => (y 0, p.tip y, t)) p.z
    (p.cd_time.prodMk ((p.cd_tip hk).prodMk contDiffAt_const))).fst

/-- A shot, using a power beat with coefficient −1. -/
structure Shot (D : Dot w.g) (Z : Set (V 4)) (t : ℝ) (k : ℕ) (v : V 3) (σ : ℝ) : Prop where
  le : k ≤ w.j.depth
  span : t ∈ p.span
  guard : p.Guard Z
  hit : Hit D Z .i p.seam (p.launch p.z) (p.z 0) t k (-1) v σ

lemma Shot.phase {p : Port w} {v : V 3} {σ} (h : p.Shot D Z t k v σ) :
    D.Jet k p.phase (fun y => (v ⬝ᵥ fderiv ℝ (p.trace t) p.z (y - p.z)) ^ k) p.z := by
  obtain ⟨_, _, hs, _⟩ := h.hit
  have ha := insertion (plots h.le) hs.support (p.cd_launch h.le) p.cd_time hs.across hs.beat
  have he := p.trace_eq h.span
  have he' : (ray (w.G w.g) p.seam (p.launch p.z) t).1 = p.trace t p.z := he.self_of_nhds
  have hj : D.Jet k p.phase (fun y => (v ⬝ᵥ (p.trace t y - p.trace t p.z)) ^ k) p.z := by
    refine (p.signal_phase h.le hs.support h.guard ha).congr_right ?_
    filter_upwards [he] with y hy
    simp only [powerBeat, hy, he', neg_one_mul, neg_neg]
  have hc := (p.cd_trace h.le h.span).of_le (Nat.cast_le.mpr (show k ≤ k + 2 by omega))
  have hp : Taylor.IsHom k (fun y => (v ⬝ᵥ y) ^ k) := by simpa using (Taylor.isHom_dot v).pow k
  apply hj.trans
  simpa only [fderiv_sub_const] using EqJet.hom_comp hp (hc.sub contDiffAt_const) (sub_self _)

/-! ## Regular testing times

The spatial columns of the endpoint trace are a Lagrangian Jacobi
field (gradient initial data). Thus its position projection is
regular somewhere in any interval.
-/

open ContinuousLinearMap

def horizontal : V 3 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap.comp (inr ..)

def slope : V 4 →L[ℝ] Phase :=
  let tail := (snd ..).comp (txCLE 3).symm.toContinuousLinearMap
  tail.prod (tail.comp (fderiv ℝ (grad (p.phase w.g)) p.z))

def T : V 4 :=
  tang (w.G w.g p.z) (p.tip p.z).2

lemma cd : ContDiffAt ℝ 2 (p.phase w.g) p.z :=
  (p.joint_phase (Nat.zero_le _)).baseline.of_le (by norm_num)

lemma d_tip : HasFDerivAt p.tip p.slope p.z := by
  have hd := ((p.cd.grad (k := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  exact (((txCLE 3).symm.hasFDerivAt).snd.prodMk
    (((txCLE 3).symm.hasFDerivAt.comp _ hd).snd))

lemma regular : Regular (w.G w.g) p.z := by
  simpa only [tip, tx_sp] using p.center.back.start.1

private lemma pencil : Pencil (p.tip p.z) (p.slope.comp horizontal) where
  isotropic x y := by
    have h := grad_symm p.cd (tx 0 x) (tx 0 y)
    rw [dot_tx, dot_tx, mul_zero, mul_zero, zero_add, zero_add] at h
    exact sub_eq_zero.mpr h
  transverse x c h := (congrArg Prod.fst h).trans (smul_zero c)

lemma slope_T : p.slope p.T = field (w.G w.g) (p.z 0, p.tip p.z) := by
  have he : (p.slope p.T).2 = force (w.G w.g) p.z (p.tip p.z).2 :=
    (DFunLike.congr_fun p.d_tip.snd.fderiv.symm _).trans
      (optical_force p.regular p.cd (p.active.mono fun _ h => h.optical))
  unfold field tip
  simp only [tx_sp]
  exact Prod.ext rfl he

private lemma d_trace (ht : t ∈ p.span) (x : V 4) :
    fderiv ℝ (p.trace t) p.z x =
      footD (w.G w.g) (p.z 0) (p.tip p.z) t (p.slope (x - x 0 • p.T)) := by
  have l := p.trace_lives ht
  have hd := ((((plots (Nat.zero_le _)).joint l).baseline).differentiableAt
    (by norm_num)).hasFDerivAt
  have he := (hd.comp (f := fun y : V 4 => (y 0, p.tip y, t)) p.z
    (((txCLE 3).symm.hasFDerivAt.fst).prodMk (p.d_tip.prodMk (hasFDerivAt_const t _)))).fst
  refine (DFunLike.congr_fun he.fderiv _).trans ?_
  change (fderiv ℝ (Bichar.inputs (ray _)) _ (x 0, p.slope x, 0)).1 = _
  rw [l.fderiv_ray, zero_smul, add_zero, map_sub p.slope, map_smul p.slope, p.slope_T]
  rfl

private lemma factor (ht : t ∈ p.span)
    (hl : Unfocused (w.G w.g) (p.z 0) (p.tip p.z) (p.slope.comp horizontal) t)
    (r : V 4) (hr : r ⬝ᵥ p.T = 0) :
    ∃ v : V 3, ∀ x, v ⬝ᵥ fderiv ℝ (p.trace t) p.z x = r ⬝ᵥ x := by
  let J := footJac (w.G w.g) (p.z 0) (p.tip p.z) (p.slope.comp horizontal) t
  obtain ⟨g, hg⟩ := J.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hl.inj)
  let L := (dotProductB r).comp (horizontal.comp g.toContinuousLinearMap)
  refine ⟨grad L 0, fun x => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, x - x 0 • p.T = horizontal y := by
    have ht' : (x - x 0 • p.T) 0 = 0 := by change x 0 - x 0 * 1 = _; simp
    exact ⟨_, (tx_sp _).symm.trans (congrArg (tx · _) ht')⟩
  rw [grad_dot, L.fderiv, p.d_trace ht, hy]
  have he : g (J y) = y := DFunLike.congr_fun hg y
  change r ⬝ᵥ horizontal (g (J y)) = _
  rw [he, ← hy, dotProduct_sub, dotProduct_smul, hr, smul_zero, sub_zero]

lemma phase_shot (hk : k ≤ w.j.depth) (ha : ∀ e, p.x = .link e .stable → k = 0)
    (r : V 4) (hr : r ⬝ᵥ w.tangent p.x = 0) :
    ∃ D Z t v, p.Shot D Z t k v 0 ∧ w.Injection k D Z p.x (w.wave p.x k r) := by
  obtain ⟨lo, hi, hlt, hsub, h⟩ := p.play
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr hlt
  obtain ⟨t, hl, ht⟩ := ((p.pencil.isolated (p.trace_lives (hsub hs))).and
    ((isOpen_Ioo.eventually_mem hs).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨v, hv⟩ := p.factor (hsub ht) hl r hr
  obtain ⟨D, Z, ⟨hb, hg⟩, hh⟩ := h t ht k (by have := w.levels; omega) (-1) v 0 fun _ => rfl
  have sh : p.Shot D Z t k v 0 := ⟨hk, hsub ht, hg, hh⟩
  refine ⟨_, _, _, _, sh, hk, hh.support, hg, hb, fun e he _ _ => ?_, ?_⟩
  · simp [ha e he, wave]
  · unfold wave
    simpa only [hv] using sh.phase

lemma spin_shot : ∃ D Z t, p.Shot D Z t 1 0 1 ∧ w.Injection 1 D Z p.x 0 := by
  obtain ⟨_, _, hlt, hsub, h⟩ := p.play
  obtain ⟨t, ht⟩ := nonempty_Ioo.mpr hlt
  obtain ⟨D, Z, ⟨hb, hg⟩, hh⟩ := h t ht 1 (by have := w.levels; omega) (-1) 0 1 (by omega)
  have sh : p.Shot D Z t 1 0 1 := ⟨w.job.depth, hsub ht, hg, hh⟩
  refine ⟨_, _, _, sh, w.job.depth, hh.support, hg, hb, fun _ _ _ _ => rfl, ?_⟩
  exact sh.phase.congr_right (.of_forall fun _ => by simp)

end Port
end Rank.Match

namespace Probe
open SmoothBranching.Rig.Probe

/-! ## Spin along a flight

When the beat derivative vanishes, so does the change in final
phase-space point. Then an angle injection on the probe arc results
in a rotation at the output of the whole flight.

We use a simple first-order modeling device: a path (say a pure
rotation) models an observable if it has the right initial value
and slope (dotted effect).
-/

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {m : M} {D : Dot m} {S : Submodule ℝ M}

section

variable {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F : M → X} {c : ℝ → X}

namespace Dot
open SmoothBranching.Rig.Probe.Dot

def Model (D : Dot m) (F : M → X) (c : ℝ → X) : Prop :=
  c 0 = F m ∧ ∃ v, D.Has F v ∧ HasDerivAt c v 0

lemma Model.post {g : X → Y} (h : D.Model F c)
    (hg : ContDiffAt ℝ 2 g (F m)) :
    D.Model (fun u => g (F u)) (fun t => g (c t)) := by
  obtain ⟨he, v, h, h'⟩ := h
  exact ⟨congrArg g he, _, h.post hg,
    (hg.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq _ h' he.symm⟩

lemma Model.prodMk {G : M → Y} {d} (h : D.Model F c) (g : D.Model G d) :
    D.Model (fun u => (F u, G u)) (fun t => (c t, d t)) := by
  obtain ⟨he, v, h, h'⟩ := h
  obtain ⟨ge, w, g, g'⟩ := g
  exact ⟨Prod.ext he ge, _, h.prodMk g, h'.prodMk g'⟩

lemma Has.park (h : D.Has F 0) :
    D.Model F (fun _ => F m) := ⟨rfl, _, h, hasDerivAt_const ..⟩

lemma Model.has {v} (h : D.Model F c) (hv : HasDerivAt c v 0) :
    D.Has F v :=
  let ⟨_, _, h, h'⟩ := h
  h'.unique hv ▸ h

lemma Model.congr_line {G} (h : D.Model F c) (hs : D.In S)
    (hc : ContDiffAt ℝ 2 G m)
    (he : ∀ w ∈ S, ∀ᶠ t : ℝ in 𝓝 0, G (m + t • w) = F (m + t • w)) :
    D.Model G c :=
  let ⟨h0, v, h, h'⟩ := h
  ⟨h0.trans (by simpa using (he _ S.zero_mem).self_of_nhds.symm), v, h.congr_line hs hc he, h'⟩

/-- Freeze or unfreeze an input with zero variation. -/
lemma Has.freeze (h : D.Has F 0) {G : M → X → Y} (hg : Joint 2 G m (F m)) {c} :
    D.Model (fun u => G u (F m)) c ↔ D.Model (fun u => G u (F u)) c := by
  have h₁ := D.has (hg.pull contDiffAt_id contDiffAt_const rfl rfl)
  have h₂ := h.chain hg h₁
  rw [map_zero, add_zero] at h₂
  exact ⟨fun ⟨he, _, h', hd⟩ => ⟨he, _, h₂, h'.unique h₁ ▸ hd⟩,
    fun ⟨he, _, h', hd⟩ => ⟨he, _, h₁, h'.unique h₂ ▸ hd⟩⟩

end Dot
end

open SmoothBranching.Spin

variable {G : M → Met} {s a t b q σ : ℝ} {e : Phase}

/-- A flight undergoing only spin change, both ends in the
unchanged regions. -/
structure Turns (G : M → Met) (D : Dot m) (S : Submodule ℝ M)
    (s : ℝ) (e : Phase) (q σ : ℝ) : Prop where
  first : tx s e.1 ∈ fixed G m S
  last : tx q (ray (G m) s e q).1 ∈ fixed G m S
  flight : D.Has (fun u => ray (G u) s e q) 0
  model (A : Pair) (hA : Pos (G m (tx s e.1)) e.2 A) :
    D.Model (fun u => moved (G u) s e q A)
      (fun t => rot (moved (G m) s e q A) (cis (σ * t)))

lemma at_fixed {z} (hz : z ∈ fixed G m S) {w} (hw : w ∈ S) (u : ℝ) :
    G (m + u • w) z = G m z :=
  (fixed_germ u _ (fixed_sub hw hz)).self_of_nhds

lemma fixed_zero {z} (hz : z ∈ fixed G m S)
    (hs : D.In S) (hc : ContDiffAt ℝ 2 (fun u => G u z) m) :
    D.Has (fun u => G u z) 0 :=
  (Dot.Has.const _).congr_line hs hc fun _ hw => .of_forall (at_fixed hz hw)

/-- Smooth dependence on metric, input ray and frame. -/
lemma Plots.moved [CompleteSpace M] (h : Plots 0 G m) (l : Lives (G m) s e q) (A) :
    Joint 2 (fun u v => moved (G u) s v.1 q v.2) m (e, A) :=
  (cd_moved_param (n := 2) l (by decide) (by simp) (h.along l (by decide)) A).comp
    (f := fun u => ((u.1, s, u.2.1, q), u.2.2)) (m, e, A)
    ((contDiffAt_fst.prodMk (contDiffAt_const.prodMk
      (contDiffAt_snd.fst.prodMk contDiffAt_const))).prodMk contDiffAt_snd.snd)

attribute [local irreducible] Spin.moved

lemma Plots.cd_moved [CompleteSpace M] (h : Plots 0 G m) (l : Lives (G m) s e q) (A) :
    ContDiffAt ℝ 2 (fun u => Spin.moved (G u) s e q A) m :=
  (h.moved l A).pull (v := fun _ => (e, A)) (u := id) contDiffAt_id contDiffAt_const rfl rfl

lemma turns_fixed [CompleteSpace M] (hs : D.In S) (hp : Plots 0 G m)
    (hf : Through (G m) (fixed G m S) s e q) : Turns G D S s e q 0 := by
  refine ⟨hf.start, hf.finish, ?_, fun A _ => ?_⟩
  · exact (Dot.Has.const _).congr_line hs
      ((hp.joint hf.lives).pull contDiffAt_id contDiffAt_const rfl rfl)
      fun _ hw => .of_forall (fixed_ray hf hw)
  simp only [zero_mul, cis_zero, rot_one]
  exact (Dot.Has.const _).park.congr_line hs (hp.cd_moved hf.lives A)
    fun _ hw => .of_forall fun u => congrFun
      (moved_congr (hf.mono (fixed_sub hw)) (fixed_germ u)) A

lemma Across.first (h : Across G m S s e q a t b) :
    tx s e.1 ∈ fixed G m S := by
  simpa using h.pre.mem _ left_mem_uIcc

lemma Across.last (h : Across G m S s e q a t b) :
    tx q (ray (G m) s e q).1 ∈ fixed G m S := by
  rw [← h.far.comp h.full]
  exact h.post.mem _ right_mem_uIcc

variable {P : Phase → ℝ}

lemma Strike.short (h : Strike G m D S s e q a t b 1 P) :
    Strike G m D S s e b a t b 1 P := by
  refine { h with across := { h.across with post := ?_ } }
  exact h.across.post.sub left_mem_uIcc

/-! ### Taking the turn of an arc

Suppose a flight has an arc in a screen patch, with unchanged
prefix and suffix. Its effect on a screen frame has the following
form. The incoming frame can be written as patch frame rotated by
z; write θ for the angle on the arc itself. Then we take the patch
frame at the arc exit y, move through the **unchanged** suffix,
and rotate by cis(θ) z.
-/

def basis (g : Met) (i : Fin 3) (s : ℝ) (e : Phase) : Pair :=
  std i (g (tx s e.1)) e.2

def output (g : Met) (i : Fin 3) (z : ℂ) (b q : ℝ) (y : Phase) (θ : ℝ) : Pair :=
  rot (moved g b y q (basis g i b y)) (cis θ * z)

variable {g : Met} {i : Fin 3}

lemma basis_pos (h : Regular g (tx s e.1)) (hi : e.2 i ≠ 0) :
    Pos (g (tx s e.1)) e.2 (basis g i s e) :=
  std_pos h.sliced hi

lemma Plots.basis (h : Plots 0 G m) (hr : Regular (G m) (tx s e.1)) (hi : e.2 i ≠ 0) :
    Joint 2 (fun u => basis (G u) i s) m e := by
  have hf : Joint 2 (fun u y => G u (tx s y.1)) m e :=
    (h.get hr (by decide)).cd.comp (f := fun y => (y.1, tx s y.2.1)) (m, e)
      (contDiffAt_fst.prodMk (contDiffAt_const.tx contDiffAt_snd.fst))
  exact (contDiffAt_std hr.sliced hi).comp
    (f := fun y => (G y.1 (tx s y.2.1), y.2.2)) (m, e) (hf.prodMk contDiffAt_snd.snd)

variable [CompleteSpace M]

lemma Plots.output (hp : Plots 0 G m) (l : Lives (G m) b e q) (hi : e.2 i ≠ 0) (z θ) :
    ContDiffAt ℝ 2 (Function.uncurry (Probe.output (G m) i z b q)) (e, θ) := by
  have hb := (hp.basis l.start.1 hi).baseline
  have hm : ContDiffAt ℝ 2 (fun y => Spin.moved (G m) b y q (Probe.basis (G m) i b y)) e :=
    (hp.moved l _).baseline.comp (f := fun y => (y, Probe.basis (G m) i b y)) e
      (contDiffAt_id.prodMk hb)
  exact contDiff_rot.contDiffAt.fun_comp _ ((hm.comp (e, θ) contDiffAt_fst).prodMk
    ((contDiff_cis.contDiffAt.comp _ contDiffAt_snd).mul contDiffAt_const))

lemma output_add (g i z b q y θ δ) :
    output g i z b q y (δ + θ) = rot (output g i z b q y θ) (cis δ) := by
  rw [output, output, rot_rot, cis_add, mul_assoc, mul_comm (cis δ)]

private lemma Plots.patch (hp : Plots 0 G m) (h : InPatch i (G m) a e b) :
    ∀ᶠ u in 𝓝 m, InPatch i (G u) a e b := by
  have hi : ∀ᶠ u in 𝓝 m, ∀ t ∈ uIcc a b, (ray (G u) a e t).2 i ≠ 0 := by
    apply isCompact_uIcc.eventually_forall_of_forall_eventually
    intro t ht
    have hc := (hp.joint (h.lives.sub ht)).continuousAt.comp
      (f := fun y => (y.1, a, e, y.2)) (x := (m, t))
      (continuousAt_fst.prodMk
        (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_snd)))
    exact ((continuous_apply i).continuousAt.comp hc.snd).eventually_ne (h.ne t ht)
  exact (hi.and ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
    (hp.ev h.lives))).mono fun _ x => ⟨x.2, x.1⟩

variable [CurvatureAPI]

lemma Across.moved (h : Across G m S s e q a t b) (hp : Plots 0 G m)
    (hi : ∀ u ∈ uIcc a b, (ray (G m) s e u).2 i ≠ 0)
    (A) (hA : Pos (G m (tx s e.1)) e.2 A) :
    ∃ z, ∀ w ∈ S, ∀ᶠ u : ℝ in 𝓝 0,
      let g := G (m + u • w)
      Spin.moved g s e q A =
        output (G m) i z b q (ray g s e b) (turnAngle i g a (ray (G m) s e a) b) := by
  let x := ray (G m) s e a
  have l := h.pre.lives
  have hl : InPatch i (G m) a x b := by
    refine ⟨h.arc, fun v hv => ?_⟩
    rw [l.comp (l.trans (h.arc.sub hv))]
    exact hi v hv
  obtain ⟨z, hz⟩ : ∃ z, Spin.moved (G m) s e a A = rot (basis (G m) i a x) z :=
    ⟨_, ((basis_pos hl.lives.start.1 hl.start).rot_ratio (moved_pos l hA)).symm⟩
  refine ⟨z, fun w hw => ?_⟩

  -- On this variation line the suffix still passes through
  -- the unchanged region, although its initial point can move.
  have ct := (hp.joint h.far).continuousAt.tendsto.comp
    ((tendsto_line m w).prodMk_nhds tendsto_const_nhds)
  have post : ∀ᶠ u : ℝ in 𝓝 0,
      Through (G m) (fixedSet G m w) b (ray (G (m + u • w)) s e b) q :=
    (tendsto_const_nhds.prodMk_nhds (ct.prodMk_nhds tendsto_const_nhds)).eventually
      ((h.post.mono (fixed_sub hw)).eventually isOpen_interior)

  filter_upwards [(tendsto_line m w).eventually (hp.patch hl), post] with u hu post
  intro g
  have pre := h.pre.mono (fixed_sub hw)
  obtain ⟨pr, eq⟩ := pre.congr (fixed_germ u)
  change ray g s e a = x at eq
  have hf : Lives g s e b :=
    pr.lives.trans (eq.symm ▸ hu.lives)
  have hs := hf.trans (post.congr (fixed_germ u)).1.lives
  rw [← moved_comp hf hs, moved_congr post (fixed_germ u)]
  have he : ray g a x b = ray g s e b :=
    eq ▸ pr.lives.comp hf
  rw [← moved_comp pr.lives hf, moved_congr pre (fixed_germ u), hz,
    moved_rot, eq, basis, ← (fixed_germ u _ pre.finish).eq_of_nhds,
    hu.moved_std, he, (fixed_germ u _ post.start).eq_of_nhds, rot_rot, moved_rot]
  rfl

lemma Strike.turns (h : Strike G m D S s e q a t b 1 P)
    (hP : fderiv ℝ P (ray (G m) s e t) = 0)
    (hi : ∀ u ∈ uIcc a b, (ray (G m) s e u).2 i ≠ 0)
    (ha : D.Has (fun u => turnAngle i (G u) a (ray (G m) s e a) b) σ) :
    Turns G D S s e q σ := by
  refine ⟨h.across.first, h.across.last, h.still hP, fun A hA => ?_⟩
  have hp := h.plots.of_le (Nat.zero_le _)
  obtain ⟨z, he⟩ := h.across.moved hp hi A hA
  let θ u := turnAngle i (G u) a (ray (G m) s e a) b
  have hm : D.Model θ (fun t => σ * t + θ m) :=
    ⟨by simp, _, ha, by simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul σ).add_const (θ m))⟩
  have h0 : moved (G m) s e q A = output (G m) i z b q (ray (G m) s e b) (θ m) := by
    simpa only [zero_smul, add_zero] using (he _ S.zero_mem).self_of_nhds
  simp only [h0, ← output_add]
  exact (((h.short.still hP).park.prodMk hm).post
      (hp.output h.across.post.lives (hi _ right_mem_uIcc) z (θ m))).congr_line
    h.support (hp.cd_moved h.across.full A) he

end Probe

namespace Rank

open Branching.Rig.Probe SmoothBranching.Rig.Probe SmoothBranching.Spin

attribute [local irreducible] Cyl.back MarkKit.scan

lemma Hit.turns [CurvatureAPI] {p n : ℕ} {m : Probe.Cell p n} {D : Dot m} {Z c s e q t k C r σ}
    (h : Hit D Z c s e q t k C r σ)
    (quiet : 2 ≤ k ∨ k = 1 ∧ (C = 0 ∨ r = 0)) :
    Probe.Turns (OnCell.chamber c) D (away Z) s e q σ := by
  obtain ⟨a, b, h, i, hi, ha⟩ := h
  have hk : 1 ≤ k := by omega
  refine (h.of_le hk).turns ?_ hi (ha hk)
  rcases quiet with h|⟨rfl, h|rfl⟩
  · exact powerBeat_quiet (.inr h)
  · exact powerBeat_quiet (.inl h)
  · unfold powerBeat; simp

/-! ## Effect on link spin -/

namespace Match

namespace Port

variable {w : Match} (p : Port w)
    {D : Dot w.g} {Z : Set (V 4)} {x : Socket} {σ : ℝ}

/-- The spin frame read from the other end of this socket. -/
def frame (u : w.M) := p.screen u p.z

def pad : Pair := (p.cell w.g).seamFrame (w.G w.g) p.seam (p.chartPoint p.z)

abbrev start := tx p.seam (p.launch p.z).1

abbrev Turn (D : Dot w.g) (Z : Set (V 4)) (σ : ℝ) :=
  Probe.Turns w.G D (away Z) p.seam (p.launch p.z) (p.z 0) σ

variable [MarkAPI]

lemma dir_fst : (p.dir p.z).1 = (p.launch p.z).1 := by
  rw [← p.center.normed_launch, normed_fst]

lemma move {u} (hc : p.cell u = p.cell w.g) (hs : w.G u p.start = w.G w.g p.start)
    (ha : p.Active u (p.endpoint u p.z)) :
    p.screen u (p.endpoint u p.z) = moved (w.G u) p.seam (p.launch p.z) (p.z 0) p.pad := by
  have hf : (p.cell w.g).seamFrame (w.G u) p.seam (p.chartPoint p.z) = p.pad := by
    unfold pad Hb.Cell.seamFrame
    have hs' : w.G u (tx p.seam (p.dir p.z).1) = w.G w.g (tx p.seam (p.dir p.z).1) := by
      rw [p.dir_fst]; exact hs
    unfold dir at hs'
    rw [hs']
  change (p.pick u _).screen (p.cell u) _ _ _ = _
  rw [p.center.pick hc ha, hc, Address.screen, p.center.time]
  change moved _ p.seam (p.dir p.z) _
    ((p.cell w.g).seamFrame _ p.seam (p.chartPoint p.z)) = _
  rw [hf, ← p.center.normed_launch, moved_normed]

lemma frame_eq :
    p.frame w.g = moved (w.G w.g) p.seam (p.launch p.z) (p.z 0) p.pad := by
  simpa only [frame, p.center.endpoint] using
    p.move rfl rfl p.active_endpoint.self_of_nhds

lemma pad_pos [CellAPI] : Pos (w.G w.g p.start) (p.launch p.z).2 p.pad := by
  have h : (p.cell w.g).Valid w.j.P (w.G w.g) := by
    have h := w.mount.kit.accepts.valid.cell _ p.node_mem
    unfold MarkKit.scan at h
    exact h
  have h' : Pos (w.G w.g (tx p.seam (p.dir p.z).1)) (p.dir p.z).2 p.pad :=
    h.facts.seamFrame_pos p.center.lives.start.1
  rw [← p.center.normed_launch] at h'
  exact (congrArg Prod.snd (rescale_normed _)) ▸
    h'.rescale (rad_pos_iff.mpr p.center.out.start.2)

namespace Turn

variable {p} (h : p.Turn D Z σ)
include h

lemma metric (hs : D.In (away Z)) : D.Has (fun u => w.G u p.z) 0 := by
  have hz : p.endpoint w.g p.z ∈ Probe.fixed w.G w.g (away Z) := h.last
  rw [p.center.endpoint] at hz
  refine fixed_zero hz hs ?_
  exact (((w.plots .i).get p.regular (k := 2)
    (by exact_mod_cast (show 2 ≤ w.j.depth + 5 + 3 by omega))).cd).comp w.g
      (contDiffAt_id.prodMk contDiffAt_const)

/-- With cell unchanged the spin reading at the moving
endpoint follows the rotation model. But since endpoint dot
is zero, this is also the fixed-endpoint model. -/
lemma frame [CellAPI] (hs : D.In (away Z)) (hg : Rank.Guard w.j w.g.val w.q w.shield w.tube x Z) :
    D.Model p.frame (fun t => rot (p.frame w.g) (cis (σ * t))) := by
  have hend : D.Has (fun u => p.endpoint u p.z) 0 := by
    rw [← map_zero (txCLE 3).toContinuousLinearMap]
    exact ((Dot.Has.const (p.z 0)).prodMk h.flight.fst).clm (txCLE 3).toContinuousLinearMap
  have hc : Joint 2 p.screen w.g (p.endpoint w.g p.z) := by
    rw [p.center.endpoint]
    exact (w.run.screen _ p.mem).contDiffAt.of_le (Nat.cast_le.mpr (by omega))
  have hf := hend.freeze hc (c := fun t => rot (p.frame w.g) (cis (σ * t)))
  rw [p.center.endpoint] at hf
  apply hf.mpr
  rw [p.frame_eq]
  have he : ∀ᶠ u in 𝓝 w.g, p.Active u (p.endpoint u p.z) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually p.active_endpoint
  refine (h.model _ p.pad_pos).congr_line hs (hc.pull contDiffAt_id hend.cd rfl rfl) ?_
  intro v hv
  filter_upwards [(tendsto_line _ v).eventually he, (off_line hv).eventually off_mem]
    with u he hm
  exact p.move (p.cell_off hg hm) (at_fixed h.first hv u) he

lemma fixed [CellAPI] (hs : D.In (away Z)) (hg : Rank.Guard w.j w.g.val w.q w.shield w.tube x Z)
    (hz : σ = 0) : D.Has p.frame 0 :=
  (h.frame hs hg).has (by simp [hz, hasDerivAt_const])

end Turn

lemma turn_zero (hs : D.In (away Z)) (hg : Rank.Guard w.j w.g.val w.q w.shield w.tube x Z)
    (hne : p.x ≠ x) : p.Turn D Z 0 := by
  refine turns_fixed hs ((w.plots .i).of_le (Nat.zero_le _)) ⟨p.center.out, fun t ht => ?_⟩
  rw [← p.point t ht]
  exact OnCell.held (hg.1 _ p.mem hne t (p.span_sub ht))

lemma all_zero (h : p.Turn D Z 0) (hs : D.In (away Z)) (hg : p.Guard Z)
    (q : w.Port) : q.Turn D Z 0 := by
  obtain h'|h' := eq_or_ne q.x p.x
  · cases p; cases q; cases h'; exact h
  exact q.turn_zero hs hg h'

end Port

variable {w : Match} {D : Dot w.g} {Z : Set (V 4)} {x : Socket}

def socket (i : w.j.c.links) (s : End) : w.Port :=
  ⟨.link i s, w.j.c.link_mem_sockets.mpr i.property⟩

def angle (i : w.j.c.links) (u : w.M) := w.d.angle w.j u.val w.x w.a i

lemma angle_eq (i : w.j.c.links) (u : w.M) :
    angle i u = ratio (w.G u (socket i .stable).z)
      ((socket i .stable).frame u) ((socket i .unstable).frame u) * star (w.d.axes i) := by
  have hz s : (socket i s).z = linkEvent w.z i := rfl
  have hf s :
      (w.k.scan w.j (w.G u) w.z 0).screen w.j (w.G u) (.link i s) =
        (socket i s).frame u := by
    rw [Readout.screen, MarkKit.scan, Port.frame, hz]
    rfl
  rw [angle, Dials.angle, MarkKit.linkSpin, Readout.linkSpin,
    ← hf, ← hf, hz]

variable [MarkAPI] [CellAPI]

/-- Response of a link when its stable socket has an angle
increment σ and its unstable one none. -/
lemma link (hs : D.In (away Z)) (hg : Guard w.j w.g.val w.q w.shield w.tube x Z)
    (i : w.j.c.links) {σ} (h : (socket i .stable).Turn D Z σ)
    (hu : (socket i .unstable).Turn D Z 0) :
    w.spin D i = (-σ) * (angle i w.g).re := by
  have m : D.Model (angle i) (fun t => cis (-(σ * t)) * angle i w.g) := by
    have md := (h.metric hs).park.prodMk
      ((h.frame hs hg).prodMk (hu.fixed hs hg rfl).park)
    simp only [angle_eq, show angle i = _ from funext (angle_eq i), cis_neg,
      ← mul_assoc, ratio, ← coord_rot]
    exact md.post (contDiff_ratio.mul contDiff_const).contDiffAt
  have hd := ((hasDerivAt_cis _).scomp 0 (((hasDerivAt_id' (0 : ℝ)).const_mul σ).neg)).mul_const
    (angle i w.g)
  have hz := (w.hasSpin D i).unique ((m.has hd).clm Complex.imCLM)
  simpa [cis_zero, Complex.mul_im] using hz

theorem armed [CurvatureAPI] (w : Match) : w.Armed where
  phase k hk x hx ha r hr := by
    let p : w.Port := ⟨x, hx⟩
    obtain ⟨D, Z, _, _, h, hj⟩ := p.phase_shot hk ha r hr
    refine ⟨D, Z, hj, fun h₂ _ => ?_⟩
    have ha := p.all_zero (h.hit.turns (.inl h₂)) h.hit.support h.guard
    exact funext fun i => (link h.hit.support h.guard i (ha _) (ha _)).trans (by simp)
  spin ht i := by
    obtain ⟨D, Z, _, h, hj⟩ := (socket i .stable).spin_shot
    have hl (l : w.j.c.links) (σ : ℝ) (hs : (socket l .stable).Turn D Z σ) :=
      link h.hit.support h.guard l hs
        ((socket l .unstable).turn_zero h.hit.support h.guard (by simp [socket]))
    refine ⟨D, Z, _, hj, ?_, fun j hne => ?_⟩
    · rw [hl i 1 (h.hit.turns (.inr ⟨rfl, .inr rfl⟩))]
      exact mul_ne_zero (by simp) (w.mount.angle ht i i.property).ne'
    · have hji : (j : Link) ≠ i := fun h => hne (Subtype.ext h)
      rw [hl j 0 ((socket j .stable).turn_zero h.hit.support h.guard (by simpa [socket]))]
      simp

end Match
end Rank
end Rig
end

/-!
# Completing the optical rank test

Last stage, the red periodic ray. For these probes,
spin is also observed along this ray.

* `Beacon`: a smooth red family as furnished by Frame theory.
  Response to radial dots, turns and shears.
* Match stage, including privacy of red rates.
* Proof of the rank contract.
-/

open SmoothBranching

open _root_.Filter _root_.Set SmoothBranching.Bichar

namespace Frame.Red
open SmoothBranching.Frame SmoothBranching.Frame.Red

open SmoothBranching.Spin Branching.Rig.Probe SmoothBranching.Rig.Probe

variable [ReadingAPI] {a : ℕ} {P : ℝ} {g : Met} {e : Phase} {r : Rates}

lemma red_lap (h : Red a P g e r) :
    ray g 0 e P = rescale (Real.exp (-P * r.κ)) e := by
  simpa using h.facts.echo 0

lemma head_ne (h : Red a P g e r) : e.2 0 ≠ 0 := by
  simpa using (h.facts.outward 0).ne'

lemma red_roll [CurvatureAPI] (h : Red a P g e r) :
    moved g 0 e P (Rig.Probe.basis g 0 0 e) =
      rot (Rig.Probe.basis g 0 0 e) (cis (P * r.ω)) := by
  have h1 : moved g 0 e P (Rig.Probe.basis g 0 0 e) =
      rot (Rig.Probe.basis g 0 P (ray g 0 e P)) (cis (Frame.turn g e P)) := by
    rw [turn_eq_angle h.lives (fun t _ => h.facts.outward t)]
    exact InPatch.moved_std ⟨h.lives, fun t _ => (h.facts.outward t).ne'⟩
  have h2 : g (tx P e.1) = g (tx 0 e.1) := by
    simpa [← tx_add] using h.periodic (tx 0 e.1)
  rw [h1, h.spin, h.red_lap]
  simp only [Rig.Probe.basis, rescale, h2, std_rescale (Real.exp_pos _)]

end Frame.Red

namespace Rig.Probe
open SmoothBranching.Rig SmoothBranching.Rig.Probe

open SmoothBranching.Spin
open SmoothBranching.Frame hiding basis
open Branching.Frame hiding basis

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {G : M → Met} {m : M} {D : Dot m} {S : Submodule ℝ M}

/-- A family of red sources. -/
structure Beacon (a : ℕ) (G : M → Met) (m : M) (P : ℝ)
    (e : M → Phase) (r : M → Rates) : Prop where
  plots : Plots 1 G m
  present : ∀ᶠ z in 𝓝 m, Red a P (G z) (e z) (r z)
  source : ContDiffAt ℝ 2 e m
  rates : ContDiffAt ℝ 2 r m
  columns : ContDiffAt ℝ 2 (fun z => slow P (G z) (e z) (r z)) m

attribute [local irreducible] Frame.read Frame.locate Frame.slow Spin.moved

lemma Dot.Has.scale {f : M → ℝ} {df} (h : D.Has f df) (c : ℝ) :
    D.Has (fun z => c * f z) (c * df) :=
  h.clm (ContinuousLinearMap.mul ℝ ℝ c)

lemma Dot.Has.of_deriv {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {f : M → ℝ} {df} (h : D.Has f df)
    {g : ℝ → X} {v} (hg : ContDiffAt ℝ 2 g (f m)) (hv : HasDerivAt g v (f m)) :
    D.Has (fun z => g (f z)) (df • v) := by
  have h' := h.post hg
  rw [hv.hasFDerivAt.fderiv] at h'
  exact h'

namespace Beacon

variable [Frame.ReadingAPI] [CompleteSpace M]
    {a : ℕ} {P : ℝ} {e : M → Phase} {r : M → Rates}

lemma of_locate {b : Phase} {r : Rates} (hr : Red a P (G m) b r)
    (hp : Plots 1 G m)
    (hP : ∀ z, Function.Periodic (G z) (tx P 0)) :
    Beacon a G m P (fun z => locate P (G z) b) (fun z => Frame.read a P (G z) (locate P (G z) b)) := by
  have hs : Periods 4 (⊥ : Filter Unit) (fun _ _ => P) (fun _ => G) (fun _ => P) G m :=
    ⟨.of_forall hP, .of_forall fun _ => hP _, contDiffAt_const.tendsCAt⟩
  have h := (follow_locate (by decide) hs hr (fun t _ =>
    let hh := hp.get (k := 4) (hr.facts.lives t).finish.1 (by decide)
    plotAt_const hh.cd (by decide) hh.sliced_near)).facts (by decide)
  exact ⟨hp, h.present_near, (h.tends_e (k := 2) (by decide)).contDiffAt,
    (h.tends_read (k := 2) (by decide)).contDiffAt, (h.tends_slow (k := 2) (by decide)).contDiffAt⟩

variable (h : Beacon a G m P e r)
    {c : ℝ} {d : Rates}

include h

omit [Frame.ReadingAPI] [CompleteSpace M] in
lemma base : Red a P (G m) (e m) (r m) := h.present.self_of_nhds

section

variable (hc : D.Has (fun z => ray (G z) 0 (e m) P) (c • radial (ray (G m) 0 (e m) P)))

include hc

/-- Purely radial variation: the recurrent point does not move. -/
lemma fixed : D.Has e 0 := by
  have he := D.has h.source
  have hp := he.chain ((h.plots.of_le (Nat.zero_le _)).direction h.base.lives)
    (hc.post (cd_normed h.base.lives.finish.2))
  rw [map_smul, fderiv_normed_radial h.base.lives.finish.2, smul_zero, zero_add] at hp
  exact h.base.facts.hyperbolic (hp.unique (he.congr (h.present.mono fun _ hz => hz.fixed))) ▸ he

lemma radial_cost (hd : D.Has r d) : -P * d.κ = c := by
  have he := h.fixed hc
  have h1 := (he.still rfl ((h.plots.of_le (Nat.zero_le _)).path h.base.lives) hc).snd
  have h2 := ((hd.fst.scale (-P)).of_deriv Real.contDiff_exp.contDiffAt
    (Real.hasDerivAt_exp _)).smul he.snd
  have eq := h1.unique (h2.congr (h.present.mono fun _ hz => congrArg Prod.snd hz.red_lap))
  change c • (ray (G m) 0 (e m) P).2 =
    Real.exp (-P * (r m).κ) • (0 : V 3) +
    ((-P * d.κ) * Real.exp (-P * (r m).κ)) • (e m).2 at eq
  rw [smul_zero, zero_add, mul_smul] at eq
  apply smul_left_injective ℝ h.base.lives.finish.2
  dsimp only
  rw [eq, h.base.red_lap]
  rfl

end

lemma stationary (hc : D.Has (fun z => ray (G z) 0 (e m) P) 0) : D.Has e 0 :=
  h.fixed (c := 0) (by rw [zero_smul]; exact hc)

/-- Multiplier and spin response for a turn. -/
lemma turn_cost [CurvatureAPI] (hd : D.Has r d)
    (hs : D.In S) {σ} (ht : Turns G D S 0 (e m) P σ) :
    d.κ = 0 ∧ P * d.ω = σ := by
  constructor
  · exact (mul_eq_zero.mp (h.radial_cost (c := 0)
      (by rw [zero_smul]; exact ht.flight) hd)).resolve_left
      (neg_ne_zero.mpr h.base.pos.ne')
  have he := h.stationary ht.flight
  have hp := h.plots.of_le (Nat.zero_le _)
  have hr := h.base.lives.start.1
  -- Unchanged frame data.
  let A z := basis (G z) 0 0 (e z)
  let F (z : M) (x : Phase) := G z (tx 0 x.1)
  have hf : Joint 2 F m (e m) :=
    (hp.get hr (by decide)).cd.fun_comp
      (f := fun x => (x.1, tx 0 x.2.1)) (m, e m)
        (contDiffAt_fst.prodMk (contDiffAt_const.tx contDiffAt_snd.fst))
  have hF := he.still rfl hf (fixed_zero ht.first hs hf.param)
  have hA : D.Has A 0 := by
    have h' := (hF.prodMk he.snd).post (contDiffAt_std hr.sliced h.base.head_ne)
    rw [show ((0 : Mat 4 4), (0 : Phase).2) = 0 from rfl, map_zero] at h'
    exact h'
  -- Follow moved frame and read out spin.
  have ha := basis_pos hr h.base.head_ne
  have h0 : D.Has (fun z => (e z, A z)) 0 := he.prodMk hA
  have hm := (h0.freeze (hp.moved h.base.lives _)).mp (ht.model _ ha)
  let R z := ratio (F z (e z)) (A z) (moved (G z) 0 (e z) P (A z))
  have hM : D.Model R (fun t => cis (P * (r m).ω + σ * t)) := by
    have eq (t) : cis (P * (r m).ω + σ * t) = ratio (F m (e m)) (A m)
        (rot (moved (G m) 0 (e m) P (A m)) (cis (σ * t))) := by
      unfold A
      rw [h.base.red_roll, rot_rot, cis_add]
      exact (ha.toScreen.ratio_rot _).symm
    simp only [eq]
    exact (hF.park.prodMk (hA.park.prodMk hm)).post contDiff_ratio.contDiffAt
  have hd' : D.Has R (σ • (cis (P * (r m).ω) * Complex.I)) := by
    refine hM.has ?_
    simpa only [mul_zero, add_zero, mul_one] using! (hasDerivAt_cis _).scomp 0
      (((hasDerivAt_id' (0 : ℝ)).const_mul σ).const_add (P * (r m).ω))
  apply smul_left_injective ℝ (show cis (P * (r m).ω) * Complex.I ≠ 0 by simp [cis])
  refine ((hd.snd.snd.scale P).of_deriv contDiff_cis.contDiffAt (hasDerivAt_cis _)).unique
    (hd'.congr ?_)
  filter_upwards [h.present] with z hz
  unfold R A
  rw [hz.red_roll]
  exact ((basis_pos hz.lives.start.1 hz.head_ne).toScreen.ratio_rot _).symm

/-- Slow exponents respond to shears. -/
lemma shear_cost (hd : D.Has r d) {u} (hs : D.Shear G 0 (e m) P u)
    (Q : Phase →L[ℝ] V 2)
    (hx : ∀ i, Q (slow P (G m) (e m) (r m) i) = Pi.single i 1)
    (hq : ∀ v i, Q (phaseD (pRay (G m)) 0 (e m) P v) i =
      Real.exp (P * (r m).b i) * Q v i)
    (i : Fin 2) :
    P * d.b i = dtaut u (slow P (G m) (e m) (r m) i) * Q u i := by
  have he := h.stationary hs.value
  obtain ⟨A, hA, hA'⟩ := hs.exists_monodromy h.plots h.base.lives
  have hm := he.still rfl (h.plots.monodromy h.base.lives) hA
  have db := (hd.snd.fst.clm (.proj i)).scale P
  refine db.unique (hm.eigen (contDiffAt_pi.mp h.columns i) db.cd
    (h.present.mono fun _ hz => hz.facts.slow_ok.eigen i)
    ((ContinuousLinearMap.proj i).comp Q) ?_ (fun v => hq v i) _ _ (hA' _))
  simp [hx]

lemma private_fixed [CurvatureAPI] (hd : D.Has r d)
    (hs : D.In S) (hf : Through (G m) (Probe.fixed G m S) 0 (e m) P) : d = 0 := by
  obtain ⟨hk, hw⟩ := h.turn_cost hd hs (turns_fixed hs (h.plots.of_le (Nat.zero_le _)) hf)
  obtain ⟨Q, hx, hq, -⟩ := h.base.facts.slow_dual
  have hne := h.base.pos.ne'
  refine Prod.ext hk (Prod.ext (funext fun i => ?_) ((mul_eq_zero.mp hw).resolve_left hne))
  have hb := h.shear_cost hd (fixed_shear h.plots hs hf) Q hx hq i
  rw [map_zero Q, Pi.zero_apply, mul_zero] at hb
  exact (mul_eq_zero.mp hb).resolve_left hne

end Beacon
end Rig.Probe

namespace Rig.Rank
open SmoothBranching.Rig

/-! ## Playing on the red ray -/

open Branching.Rig.Probe SmoothBranching.Rig.Probe Branching.Frame SmoothBranching.Frame
open Probe.OnCell SmoothBranching.Cyl

/-- Caustic detection with two columns. -/
lemma Play.columns [CurvatureAPI]
    {p n : ℕ} {m : Cell p n} {s q : ℝ} {c : Ch} {e : Phase}
    {goal : Dot m → Set (V 4) → Prop}
    (h : Play c s e q goal) (hn : 10 ≤ n) (l : Lives (chamber c m) s e q)
    (x : Fin 2 → Phase) (Q : Phase →L[ℝ] V 2)
    (ht : ∀ i, taut e (x i) = 0)
    (hd : ∀ i j, dtaut (x i) (x j) = 0)
    (hx : ∀ i, Q (x i) = Pi.single i 1) (hrad : Q (radial e) = 0)
    (i : Fin 2) :
    ∃ D Z u, goal D Z ∧ D.In (away Z) ∧
      D.Shear (chamber c) s e q u ∧ Turns (chamber c) D (away Z) s e q 0 ∧
      (∀ j, dtaut u (x j) = if i = j then 1 else 0) ∧ Q u i ≠ 0 := by
  let X : V 2 →L[ℝ] Phase := ∑ j, (ContinuousLinearMap.proj j).smulRight (x j)
  have eq (v) : X v = ∑ j, v j • x j := by simp [X]
  have qx (v) : Q (X v) = v := by
    ext
    simp [-Fin.sum_univ_two, eq, hx, Pi.single_apply]
  simp only [taut_eq, dtaut_eq] at ht hd
  have ht' (v) : taut e (X v) = 0 := by simp [eq, taut_eq, ht]
  have hd' (v w) : dtaut (X v) (X w) = 0 := by simp [eq, dtaut_eq, hd]
  have hn' : (ContinuousLinearMap.proj i : V 2 →L[ℝ] ℝ) ≠ 0 :=
    fun e => one_ne_zero (DFunLike.congr_fun e 1)
  obtain ⟨D, Z, _, _, u, hg, hh, hs, hp, hne⟩ :=
    h.detect hn l X Q (by simp [V]) ht' hd' qx hrad _ hn'
  refine ⟨D, Z, u, hg, hh.support, hs, hh.turns (.inl le_rfl), fun j => ?_, hne⟩
  simpa [-Fin.sum_univ_two, eq, Pi.single_apply] using hp (Pi.single j 1)

private lemma triangular (L : Rates →ₗ[ℝ] ℝ)
    (hb : ∀ i, ∃ d, L d = 0 ∧ d.κ = 0 ∧ d.ω = 0 ∧ d.b i ≠ 0 ∧ ∀ j, j ≠ i → d.b j = 0)
    (hs : ∃ d, L d = 0 ∧ d.κ = 0 ∧ d.ω ≠ 0)
    (hk : ∃ d, L d = 0 ∧ d.κ ≠ 0) :
    L = 0 := by
  have hb' (d : Rates) (hd : d.κ = 0) (hw : d.ω = 0) : L d = 0 := by
    let M : V 2 →ₗ[ℝ] ℝ := L.comp (.prod 0 (.prod .id 0))
    have eq (x : Rates) (h : x.κ = 0) (h' : x.ω = 0) : L x = M x.b :=
      congrArg L (Prod.ext h (Prod.ext rfl h'))
    have hm : M = 0 := Only.detect fun i =>
      let ⟨x, hx, h1, h2, h3⟩ := hb i
      ⟨x.b, (eq x h1 h2).symm.trans hx, h3⟩
    rw [eq d hd hw, hm]
    rfl
  have hs' (d : Rates) (hd : d.κ = 0) : L d = 0 := by
    obtain ⟨x, hx, h1, h2⟩ := hs
    have h := hb' (d - (d.ω / x.ω) • x)
      (show d.κ - _ * x.κ = 0 by rw [hd, h1, mul_zero, sub_self])
      (sub_eq_zero.mpr (div_mul_cancel₀ _ h2).symm)
    simpa [hx] using h
  refine LinearMap.ext fun d => ?_
  obtain ⟨x, hx, h⟩ := hk
  simpa [hx] using hs' (d - (d.κ / x.κ) • x)
    (sub_eq_zero.mpr (div_mul_cancel₀ _ h).symm)

/-- A beacon in play detects the rates. -/
lemma Play.beacon [CurvatureAPI] [Frame.ReadingAPI]
    {p n : ℕ} {m : Cell p n} {P : ℝ} {c : Ch} {a : ℕ}
    {e : Cell p n → Phase} {r : Cell p n → Rates}
    {goal : Dot m → Set (V 4) → Prop}
    (h : Play c 0 (e m) P goal) (hn : 10 ≤ n)
    (hb : Beacon a (chamber c) m P e r)
    (L : Rates →ₗ[ℝ] ℝ)
    (hl : ∀ {D Z}, goal D Z → D.In (away Z) → L (D.on r) = 0) :
    L = 0 := by
  have hf := hb.base.facts
  have hne := hb.base.pos.ne'
  have hmul {x : ℝ} : P * x = 0 ↔ x = 0 := by simp [hne]
  apply triangular
  · intro i
    obtain ⟨Q, hx, hq, hr⟩ := hf.slow_dual
    obtain ⟨D, Z, u, hg, hs, hs', ht, hu, hu'⟩ :=
      h.columns hn hb.base.lives _ Q hf.slow_taut hf.slow_isotropic hx hr i
    have hd := D.has hb.rates
    obtain ⟨hk, hw⟩ := hb.turn_cost hd hs ht
    refine ⟨_, hl hg hs, hk, hmul.mp hw, ?_, fun j hj => ?_⟩
    · rw [Ne, ← hmul, hb.shear_cost hd hs' Q hx hq, hu, ite_eq_left rfl, one_mul]
      exact hu'
    · rw [← hmul, hb.shear_cost hd hs' Q hx hq, hu, ite_eq_right (Ne.symm hj), zero_mul]
  · obtain ⟨_, D, _, hg, hh⟩ :=
      h.some (k := 1) (by omega) 0 (fun _ => 0) 1 (by simp)
    obtain ⟨hk, hw⟩ := hb.turn_cost (D.has hb.rates) hh.support
      (hh.turns (.inr ⟨rfl, .inl rfl⟩))
    exact ⟨_, hl hg hh.support, hk, right_ne_zero_of_mul (hw.symm ▸ one_ne_zero)⟩
  · obtain ⟨_, D, _, hg, _, _, hs, _⟩ :=
      h.some (k := 1) (by omega) (-1)
        (fun t => (ray (chamber c m) 0 (e m) t).2) 0 (fun _ => rfl)
    have hk := hb.radial_cost (c := 1)
      (by rw [one_smul]; exact hs.radial_response powerBeat_linear) (D.has hb.rates)
    exact ⟨_, hl hg hs.support, right_ne_zero_of_mul (hk.symm ▸ one_ne_zero)⟩

/-! ## Rank theorem -/

namespace Match

open SmoothBranching.Hb hiding Cell Phase

attribute [local irreducible] Cyl.back MarkKit.source MarkKit.red

variable (w : Match) [MarkAPI]

abbrev locator (u : w.M) := w.k.source w.j (w.G u)

abbrev rates (u : w.M) := w.k.red w.j (w.G u)

lemma here : w.locator w.g = w.q.source := by
  unfold locator MarkKit.source k
  rw [w.seed]
  exact (MarkAPI.paths w.marks).red.toFixed.locate_self

variable [Frame.ReadingAPI]

lemma beacon : Beacon w.j.a w.G w.g w.j.P w.locator w.rates := by
  unfold locator rates MarkKit.red MarkKit.source k
  rw [w.seed]
  exact Beacon.of_locate (MarkAPI.paths w.marks).red ((w.plots .i).of_le (by omega))
    (fun z => by rw [w.period]; exact periodic .i z)

lemma keeps_red [CurvatureAPI] : w.KeepsRed := by
  intro Z D hs h
  rw [w.beacon.private_fixed (w.hasRed D) hs ⟨w.beacon.base.lives, ?_⟩, map_zero]
  rw [w.here, uIcc_of_le w.P.le]
  exact fun t ht => held (h t ht)

lemma red_cost [CurvatureAPI]
    (hb : w.bridgeL = 0) (hy : w.rowL = 0) (hs : w.spinL = 0) :
    w.redL = 0 := by
  by_cases ht : w.j.tier = .top
  · have h := w.clear.red ht
    rw [← w.here] at h
    -- Only rewrite Icc on the band, not in the protection condition.
    conv at h => arg 6; rw [← uIcc_of_le w.P.le]
    refine (h.play w.rules w.beacon.base.lives (fun _ _ => rfl)).beacon
      (by have := w.levels; omega) w.beacon _ ?_
    rintro D Z ⟨hd, hp⟩ hZ
    have e := w.balance D hd
    rw [hb, hy, hs, w.held_side D hZ hp] at e
    simpa using! e
  · exact w.red_base ht

end Match

open SmoothBranching.Hb

theorem win [CurvatureAPI] [MarkAPI] [CellAPI] [Hb.ReadingAPI]
    [Frame.ReadingAPI] [BridgeAPI] [Knot.API] (w : Match) :
    w.cost = 0 := by
  obtain ⟨hb, hs, hy⟩ := w.stage w.armed w.keeps_red
  exact w.finish hb hy (w.red_cost hb hy hs) hs

end Rig.Rank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
