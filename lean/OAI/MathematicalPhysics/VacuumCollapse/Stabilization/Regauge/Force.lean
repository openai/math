module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Mechanism
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Coordinate change and residual

The explicit pushforward and its low-order continuity properties;
the principal-part calculation; `residual`, `force`, and support properties.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)
local notation "D" => Ground (V 4)

/-!
## Near-identity coordinate changes

`move v` is the coordinate change with displacement `v`. We work
with the actual global inverse map `back v`, including on plots:
periodicity lets us arrange global invertibility near the whole
slice through parameter 0.
-/

section Coordinates

open SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped SmoothBranching.FastInstances.Normed
open SmoothBranching.Stab.MR Stabilization.Branching.Stab.MR SmoothBranching.Micro Stabilization.Branching.Micro

@[expose] public section

def move (v : D) (z : V 4) : V 4 := z + v.uncurry z

def back (v : D) : V 4 → V 4 := Function.invFun (move v)

/-- Jacobian of the coordinate change, computed on first jets. -/
def jacobian (j : WJ.Jet1 (V 4)) : Mat 4 4 :=
  1 + Matrix.of (fun i a => j.2 a i)

theorem jacobian_cd {n} : ContDiff ℝ n jacobian := by
  unfold jacobian
  refine contDiff_const.add ?_
  change ContDiff ℝ n (fun j : WJ.Jet1 (V 4) => fun i a => j.2 a i)
  fun_prop

theorem jacobian_zero : jacobian 0 = 1 := add_zero _

variable {v : D} {z : V 4}

theorem jacmat_move (hv : DifferentiableAt ℝ v.uncurry z) :
    jacmat (move v) z = jacobian (v.j1.uncurry z) := by
  ext i a
  have hd : fderiv ℝ (move v) z = _ :=
    fderiv_fun_add differentiableAt_id hv
  simp [jacmat, pd, hd, jacobian,
    Matrix.one_apply, uncurry_j1, WJ.j1, grad, Pi.single_apply]

theorem move_zero : move 0 = id := by
  funext z
  exact add_zero _

theorem back_move (hv : Function.Bijective (move v)) (z) : back v (move v z) = z :=
  Function.leftInverse_invFun hv.1 z

theorem move_back (hv : Function.Bijective (move v)) (z) : move v (back v z) = z :=
  Function.rightInverse_invFun hv.2 z

theorem back_zero : back 0 = id := by
  funext z
  simpa only [move_zero, id_eq] using
    back_move (v := 0) (by rw [move_zero]; exact Function.bijective_id) z

variable {P : ℝ}

theorem Echo.move_add (he : Echo P v) {w} (hw : Shift P w) (z) :
    move v (z + w) = move v z + w := by
  rw [move, he hw z, add_right_comm]
  rfl

theorem Echo.back_add (he : Echo P v) (hv : Function.Bijective (move v))
    {w} (hw : Shift P w) (z) :
    back v (z + w) = back v z + w :=
  hv.injective (by rw [move_back hv, he.move_add hw, move_back hv])

private lemma move_bijective (hc : ContDiff ℝ 1 v.uncurry)
    (hd : Iso 1 univ v (1 / 2)) : Function.Bijective (move v) := by
  have hj := ((Iso_jnorm_iff .univ (fun _ _ _ => hc.contDiffAt)).mp hd).2
  have hl : LipschitzWith (1 / 2) v.uncurry := by
    refine lipschitzWith_of_nnnorm_fderiv_le (hc.differentiable one_ne_zero) fun z => ?_
    exact_mod_cast (fderiv_le_jnorm le_rfl).trans (hj z trivial)
  let e := ContinuousLinearEquiv.refl ℝ (V 4)
  have ha : ApproximatesLinearOn (move v) (e : V 4 →L[ℝ] V 4) univ (1 / 2) := by
    have hs : move v - ⇑(e : V 4 →L[ℝ] V 4) = v.uncurry := by
      funext z
      exact add_sub_cancel_left z _
    rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith, hs]
    exact hl.lipschitzOnWith
  exact (ha.toHomeomorph _ (Or.inr (by norm_num [e]))).bijective

variable {n : ℕ} {ι : Type} {l : Filter ι} [l.NeBot]

theorem Converges.bijective {f : ι → D}
    (h : Converges P n l f 0) (hP : 0 < P) (hn : 1 ≤ n) :
    ∀ᶠ i in l, Function.Bijective (move (f i)) := by
  filter_upwards [(h.of_le hn).ev_cd hP,
    (h.of_le hn).ev_iso hP (show (0 : ℝ) < 1 / 2 by norm_num)] with i hc hd
  exact move_bijective (by simpa using hc) (by simpa using hd)

theorem EchoPlot.tends_back
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {f : ι → X → D} {g : X → D} (h : EchoPlot P n l f g) (hg : g 0 = 0)
    (hP : 0 < P) (hn : 1 ≤ n) (z : V 4) :
    TendsCAt n l (fun i x => back (f i x.1) x.2)
      (fun x => back (g x.1) x.2) (0, z) := by
  have hm : TendsCAt n l (fun i x => move (f i x.1) x.2)
      (fun x => move (g x.1) x.2) (0, z) :=
    tendsCAt_snd.add (h.tends z)
  have hz : (0, move (g 0) z) = ((0 : X), z) := by rw [hg, move_zero, id_eq]
  suffices TendsCAt n l (fun i x => (x.1, back (f i x.1) x.2))
      (fun x => (x.1, back (g x.1) x.2)) (0, move (g 0) z) by
    rw [hz] at this
    exact this.snd
  refine (tendsCAt_fst.prodMk hm).inverse (by exact_mod_cast hn) ?_ ?_ ?_
  · have hd := hm.contDiffAt.differentiableAt (by exact_mod_cast (Nat.ne_zero_of_lt hn))
    rw [(hasFDerivAt_fst.prodMk hd.hasFDerivAt).fderiv]
    refine invertible_triangular ?_
    rw [← fderiv_slice2 hd]
    simp [hg, move_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  · have ht := h.trace
    rw [hg] at ht
    filter_upwards [(tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)).eventually
      (ht.bijective hP hn)] with x hx
    exact Prod.ext rfl (back_move hx _)
  · have ht := h.trace_lim
    rw [hg] at ht
    filter_upwards [continuousAt_fst.eventually (ht.bijective hP hn)] with x hx
    exact Prod.ext rfl (back_move hx _)

end

end Coordinates

/-!
## Pushforward of the physical metric

The displacement, its first derivatives, and the metric field to
be pushed all share the same periods. We change back to the source
coordinates and do an algebraic calculation (`recode`).
Importantly the explicit time dependence cancels: we are dealing
with quantities in compact sets for which the operation is smooth.

Here we also study convergence of pushforwards in C^n and on
plots; the wave-propagation norms play no role.
-/

section Push

local notation "J₁" => WJ.Jet1 (V 4)

@[expose] public section

def frame (a : Ten ℝ) (j : J₁) : Mat 4 4 :=
  Real.exp (-2 * j.1 0) • pull (Reduced.decode a) (jacobian j)⁻¹

def recode (a : Ten ℝ) (j : J₁) : Ten ℝ :=
  Reduced.encode (frame a j)

structure Framed (a : Ten ℝ) (j : J₁) : Prop where
  good : Reduced.Good a
  det : (jacobian j).det ≠ 0
  sliced : Sliced (frame a j)

theorem frame_zero (a) : frame a 0 = Reduced.decode a := by
  simp [frame, jacobian_zero, pull_one]

theorem recode_zero {a} (h : Reduced.Good a) : recode a 0 = a := by
  rw [recode, frame_zero, Reduced.encode_decode h]

theorem Framed.zero {a} (h : Reduced.Good a) : Framed a 0 :=
  ⟨h, by simp [jacobian_zero], by rwa [frame_zero, Reduced.sliced_decode]⟩

namespace Framed

variable {x : Ten ℝ × J₁} (h : Framed x.1 x.2) {n : WithTop ℕ∞}
include h

private theorem frame_cd : ContDiffAt ℝ n (fun y => frame y.1 y.2) x := by
  unfold frame
  exact (contDiffAt_const.mul (by fun_prop)).exp.smul ((Reduced.decode_cd
    contDiffAt_fst).pull ((jacobian_cd.comp_contDiffAt x contDiffAt_snd).matrix_inv h.det))

theorem recode_cd : ContDiffAt ℝ n (fun y => recode y.1 y.2) x :=
  Reduced.encode_cd h.frame_cd h.sliced

theorem nhds : ∀ᶠ y in 𝓝 x, Framed y.1 y.2 := by
  filter_upwards [
    continuousAt_fst.eventually (Reduced.isOpen_good.eventually_mem h.good),
    ((jacobian_cd (n := 2)).continuous.comp continuous_snd).matrix_det.continuousAt.eventually_ne
      h.det,
    (h.frame_cd (n := 2)).continuousAt.tendsto.eventually_sliced h.sliced
      (.of_forall fun _ => ((Reduced.decode_sym _).pull _).smul _)
    ] with y hy hd hs
  exact ⟨hy, hd, hs⟩

end Framed

def shove (q : U) (v : D) : U :=
  SmoothBranching.Ground.curry ((fun z => recode (q.uncurry z) (v.j1.uncurry z)) ∘ back v)

structure Compatible (q : U) (v : D) : Prop where
  framed (z) : Framed (q.uncurry z) (v.j1.uncurry z)
  dif : Differentiable ℝ v.uncurry
  bij : Function.Bijective (move v)

section

variable {q : U} {v : D}

theorem shove_eq (y) : (shove q v).uncurry y =
    recode (q.uncurry (back v y)) (v.j1.uncurry (back v y)) :=
  congrFun (uncurry_curry _) y

theorem j1_zero : (0 : D).j1 = 0 := by
  funext t x
  simp [Ground.j1]
  funext i
  simp [grad, pd, show (0 : D).uncurry = 0 from rfl]

theorem shove_zero (h : ∀ z, Reduced.Good (q.uncurry z)) : shove q 0 = q := by
  have he (y) : (shove q 0).uncurry y = q.uncurry y := by
    rw [shove_eq, back_zero, id_eq, j1_zero]
    exact recode_zero (h y)
  funext t x
  simpa using he (tx t x)

namespace Compatible

variable (h : Compatible q v)
include h

theorem shove_move (z) :
    (shove q v).uncurry (move v z) = recode (q.uncurry z) (v.j1.uncurry z) := by
  rw [shove_eq, back_move h.bij]

theorem det_ne (z) : (jacmat (move v) z).det ≠ 0 :=
  jacmat_move (h.dif z) ▸ (h.framed z).det

theorem pullback : Coord.pullback (move v) (physical (shove q v)) = physical q := by
  funext z
  rw [Coord.pullback, physical, physical, met, h.shove_move,
    recode, Reduced.decode_encode_sliced (h.framed z).sliced,
    frame, smul_pull, smul_pull, jacmat_move (h.dif z),
    pull_inv_pull _ (h.framed z).det, smul_smul, ← Real.exp_add, met]
  congr 2
  change 2 * (z 0 + v.uncurry z 0) + -2 * v.uncurry z 0 = 2 * z 0
  ring

theorem good (y) : Reduced.Good ((shove q v).uncurry y) := by
  rw [shove_eq]
  exact Reduced.good_encode (h.framed _).sliced

end Compatible

theorem Echo.shove {P} (hq : Echo P q) (hv : Echo P v)
    (h : Function.Bijective (move v)) : Echo P (shove q v) := by
  intro w hw y
  rw [shove_eq, shove_eq, hv.back_add h hw, hq hw _, hv.j1 hw _]

end

variable {P : ℝ} {ι : Type} {l : Filter ι} [l.NeBot] {n : ℕ}

theorem Converges.compatible {q : ι → U} {u : U} {v : ι → D}
    (hq : Converges P n l q u) (hv : Converges P n l v 0)
    (hn : 1 ≤ n) (hP : 0 < P) (hg : ∀ z, Reduced.Good (u.uncurry z)) :
    ∀ᶠ i in l, Compatible (q i) (v i) := by
  have hj := hv.j1 (m := 0) hn
  rw [j1_zero] at hj
  have he := ((hq.of_le (Nat.zero_le _)).prod hj).ev_range hP
    (domain := {x | Framed x.1 x.2}) (fun z => Framed.nhds (Framed.zero (hg z)))
  filter_upwards [he, hv.ev_cd hP, hv.bijective hP hn] with i he hc hb
  exact ⟨he, hc.differentiable (by exact_mod_cast (Nat.ne_zero_of_lt hn)), hb⟩

theorem EchoPlot.shove
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {q : ι → X → U} {v : ι → X → D} {u : X → U} {w : X → D}
    (hq : EchoPlot P n l q u) (hv : EchoPlot P n l v w)
    (hw : w 0 = 0) (hP : 0 < P) (hg : ∀ z, Reduced.Good ((u 0).uncurry z))
    {m : ℕ} (hm : m + 1 ≤ n) :
    EchoPlot P m l (fun i p => shove (q i p) (v i p)) (fun p => shove (u p) (w p)) := by
  have hn : 1 ≤ n := by omega
  have mn : (m : WithTop ℕ∞) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  constructor
  · intro z
    simp only [shove_eq]
    refine ((tendsCAt_fst.prodMk (hv.tends_back hw hP hn z)).of_le mn).andThen
      ((((hq.tends _).of_le mn).prodMk ((hv.j1 hm).tends _)).post (Framed.recode_cd ?_))
    simp only [hw, j1_zero]
    exact Framed.zero (hg _)
  · have ht := hv.trace
    rw [hw] at ht
    filter_upwards [hq.ev, hv.ev, ht.bijective hP hn] with i a b c using a.shove b c
  · have ht := hv.trace_lim
    rw [hw] at ht
    filter_upwards [hq.ev_lim, hv.ev_lim, ht.bijective hP hn] with p a b c using a.shove b c

theorem Converges.shove {q : ι → U} {u : U} {v : ι → D}
    (hq : Converges P n l q u) (hv : Converges P n l v 0)
    (hP : 0 < P) (hg : ∀ z, Reduced.Good (u.uncurry z))
    {m : ℕ} (hm : m + 1 ≤ n) :
    Converges P m l (fun i => shove (q i) (v i)) u := by
  simpa only [shove_zero hg] using
    ((hq.plot (X := ℝ)).shove hv.plot rfl hP hg hm).center

end

end Push

/-!
## Returning from the torus to the exterior
-/

section Geometry

variable {P : ℝ}

public theorem Vanishes.move_eq {v : D} (hv : Vanishes v) (z)
    (hz : sp z ∈ ballE 0.130) : move v z = z :=
  add_eq_left.mpr (hv _ _ hz)

private lemma exterior_test {z : V 4} (h : sp z ∈ cube) :
    z ∈ exterior ↔ sp z ∉ ballE 0.130 := by
  rw [mem_ballE, torRadF_eq h, not_lt]
  rfl

private lemma margin :
    ∃ δ > 0, ∀ z y : V 4, z ∈ exterior → dist (sp y) (sp z) < δ →
      (y ∈ exterior ↔ sp y ∉ ballE 0.130) := by
  obtain ⟨δ, hd, h⟩ := (isCompact_ke 0.18).exists_thickening_subset_open
    (isOpen_interior (s := cube)) (fun _ hx =>
      interior_cube_of_radF (le_trans (by norm_num) hx.1))
  refine ⟨δ, hd, fun z y hz hy => exterior_test (interior_subset (h ?_))⟩
  exact Metric.mem_thickening_iff.mpr
    ⟨sp z, ⟨le_trans (by norm_num) (show 0.130 ≤ _ from hz), (radF_lt _).le⟩, hy⟩

public lemma Converges.bijExterior {ι : Type} {l : Filter ι} [l.NeBot]
    {v : ι → D} (h : Converges P 1 l v 0) (hP : 0 < P)
    (hv : ∀ᶠ i in l, Vanishes (v i)) :
    ∀ᶠ i in l, BijOn (move (v i)) exterior exterior := by
  obtain ⟨δ, hd, hδ⟩ := margin
  filter_upwards [h.bijective hP le_rfl, hv,
    h.ev_range hP (fun _ => Metric.ball_mem_nhds (0 : V 4) hd)] with i hb hv ha
  have hi (z) : sp (move (v i) z) ∈ ballE 0.130 ↔ sp z ∈ ballE 0.130 := by
    constructor
    · intro hm
      rwa [← hb.injective (hv.move_eq _ hm)]
    · intro hm
      rwa [hv.move_eq z hm]
  have hn (z) : dist (sp (move (v i) z)) (sp z) < δ := by
    rw [move, sp_add, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_le_of_lt (norm_sp_le _) (by simpa using ha z)
  have he {z} (hz : z ∈ exterior) : sp z ∉ ballE 0.130 :=
    (hδ z z hz (by simpa)).mp hz
  refine ⟨fun z hz => (hδ _ _ hz (hn z)).mpr (mt (hi z).mp (he hz)),
    hb.injective.injOn, ?_⟩
  intro y hy
  obtain ⟨z, rfl⟩ := hb.surjective y
  exact ⟨z, (hδ _ _ hy (by rw [dist_comm]; exact hn z)).mpr
    (mt (hi z).mpr (he hy)), rfl⟩

public lemma eq_of_inner_exterior {E : Type} {f g : Ground E}
    (pf : f.Per univ) (pg : g.Per univ)
    (inside : ∀ t, ∀ x ∈ ballE 0.130, f t x = g t x)
    (outside : EqOn f.uncurry g.uncurry exterior) : f = g := by
  funext t x
  by_cases hx : x ∈ ballE 0.130
  · exact inside t x hx
  obtain ⟨k, -, he⟩ := torRadF_cube x
  rw [← pf t trivial x k, ← pg t trivial x k]
  rw [mem_ballE, he, not_lt] at hx
  have hz : tx t (x + Micro.grid k) ∈ exterior := by simpa [exterior]
  simpa using outside hz

variable {q q' : U}

public lemma physical_isMetric {n} {z} (hc : ContDiffAt ℝ n q.uncurry z)
    (hg : Reduced.Good (q.uncurry z)) :
    Coord.IsMetricAt n (physical q) z where
  contDiffAt := ((contDiffAt_const.mul (by fun_prop)).exp).smul (Reduced.decode_cd hc)
  eventually_isSymm := .of_forall fun _ => (Reduced.decode_sym _).smul _
  det_ne := by
    rw [physical, Matrix.det_smul]
    exact mul_ne_zero (by positivity) ((Reduced.sliced_decode _).mpr hg).det_ne

public lemma Matching.vacuum [CurvatureAPI] {f} (h : Matching 3 P q q' f)
    (hq : Vacuum q) (hg : ∀ y, Coord.IsMetricAt 2 (physical q') y) :
    Vacuum q' := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := h.exterior.surjOn hy
  have hc : ContDiffAt ℝ 3 f z := by simpa using h.cd.contDiffAt (x := z)
  have he := CurvatureAPI.ricci_pullback (hg _) hc (h.det z)
  rw [h.pullback, hq z hz, Coord.pullback] at he
  rw [← pull_pull_inv (Coord.ricci (physical q') (f z)) (h.det z), ← he, zero_pull]

end Geometry

/-!
## Principal part in the coordinate-change equation

Algebra calculation. When pulling the constraint one-form back to
the source coordinates, the settings in its formula are to be
pulled back too, and in particular the background transforms as a
connection. This is where the Hessian of the coordinate change
enters the equation. After normalization it appears as minus the
box of the coordinate change.
-/

section Algebra

open _root_.Matrix SmoothBranching.WJ Stabilization.Branching.WJ SmoothBranching.PDE.Ein
open Stabilization.Branching.EAlg.Reduced (Param psym)

local notation "X" => V 4
local notation "M" => Mat 4 4

variable (A : M) (H : Hess X) (hs : ∀ a b, H a b = H b a)

include hs in
private lemma background_pull (s : Settings) (i a b) :
    background (pullS A H s) i a b =
    background (pullS A 0 s) i a b + (A⁻¹ *ᵥ H a b) i := by
  simp [background, pullS, symmMat_apply, Matrix.sum_apply, hs b a, mul_add,
    Finset.sum_add_distrib, mulVec, dotProduct]
  ring

include hs in
private lemma contract_pull (s : Settings) (g : M) :
    contractGamma g (background (pullS A H s)) =
    contractGamma g (background (pullS A 0 s)) + A⁻¹ *ᵥ boxJet g⁻¹ H := by
  funext i
  simp [contractGamma, background_pull A H hs, mul_add,
    Finset.sum_add_distrib, boxJet, mulVec_sum, mulVec_smul, Finset.sum_apply]

include hs in
private lemma gauge_pull (s : Settings) (g : M) (dg) :
    PDE.Ein.gauge (pullS A H s) g dg = PDE.Ein.gauge (pullS A 0 s) g dg -
      g *ᵥ A⁻¹ *ᵥ boxJet g⁻¹ H := by
  have h₁ : (pullS A H s).1 = (pullS A 0 s).1 := rfl
  have h₂ : damping (pullS A H s) g = damping (pullS A 0 s) g := rfl
  unfold PDE.Ein.gauge gaugeBase
  rw [contract_pull A H hs, h₁, h₂]
  simp only [mulVec_add]
  abel

include hs in
private lemma normalized (s : Settings) (g : M) (dg) (r : ℝ)
    (hg : g.det ≠ 0) (hA : A.det ≠ 0) :
    A *ᵥ (r • g⁻¹) *ᵥ PDE.Ein.gauge (pullS A H s) g dg =
    -boxJet (r • g⁻¹) H + A *ᵥ (r • g⁻¹) *ᵥ PDE.Ein.gauge (pullS A 0 s) g dg := by
  rw [gauge_pull A H hs, mulVec_sub, mulVec_sub, add_comm, ← sub_eq_add_neg]
  congr 1
  rw [smul_mulVec, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),
    one_mulVec, mulVec_smul, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  simp [boxJet, Finset.smul_sum, mul_smul]

@[expose] public section

/-- Replace just the Settings slot (only that and the scale-gradient
slot are used for C). -/
def adjust (p : Param) : Param :=
  ((pullS A H p.1.1, p.1.2), p.2)

include hs in
theorem adjust_C (p : Param) (j : Jet1 (Ten ℝ))
    (hg : Reduced.Good j.1) (hA : A.det ≠ 0) :
    A *ᵥ psym j.1 *ᵥ Reduced.C (adjust A H p, j) =
    -boxJet (psym j.1) H + A *ᵥ psym j.1 *ᵥ Reduced.C (adjust A 0 p, j) :=
  normalized A H hs p.1.1 (Reduced.m0 (p, j)) (Reduced.m1 (p, j)) _ hg.det_ne hA

theorem adjust_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {A : E → M} {p : E → Param} {n}
    (hA : ContDiffAt ℝ n A x) (hp : ContDiffAt ℝ n p x)
    (hd : (A x).det ≠ 0) :
    ContDiffAt ℝ n (fun y => adjust (A y) 0 (p y)) x :=
  ((pullS_cd hA contDiffAt_const hp.fst.fst hd).prodMk hp.fst.snd).prodMk hp.snd

end

end Algebra

/-!
## The coordinate-change equation

We need to set to zero the constraint one-form computed on the
pushed metric. We pull that equation back to source coordinates
and normalize by the (normalized) inverse metric and Jacobian.
`residual` is this normalized error. It will split as
`principal + force` (see Linearization).
-/

section Force

open Stabilization.Branching.EAlg.Reduced (Param psym)

@[expose] public section

/-- The normalized gauge error at a source point. -/
def residual (e : Setup) (q : U) (v : D) (z : V 4) : V 4 :=
  let A := jacobian (v.j1.uncurry z)
  A *ᵥ psym (q.uncurry z) *ᵥ Aᵀ *ᵥ
    ((e.expand 0).C (shove q v)).uncurry (move v z)

abbrev Local := WJ.Jet1 (Ten ℝ) × WJ.Jet1 (V 4)

def Allowed (x : Local) : Prop := Framed x.1.1 x.2

def density (x : Local × Param) : V 4 :=
  let A := jacobian x.1.2
  let j := x.1.1
  A *ᵥ psym j.1 *ᵥ Reduced.C (adjust A 0 x.2, j)

def payload (q : U) (v : D) : Ground Local :=
  fun t x => (q.j1 t x, v.j1 t x)

def settings (e : Setup) (q : U) (v : D) : Ground Param :=
  (e.expand 0).env (shove q v)

def shifted (f : Ground Param) (v : D) : Ground Param :=
  fun t x => f.uncurry (tx t x + v t x)

/-- Lower order terms. This expression shows how we can bound them:
* first derivatives of q and v locally
* plus the shift of the settings

Only the settings must be estimated at **higher** regularity (to
control the shift). They involve q and v through the senders in the
controller, which are linear combinations, on each slab, of fixed
high-regularity fields times scalar coefficients (sensor readings).
-/
def force (e : Setup) (q : U) (v : D) : D :=
  fun t x => density (payload q v t x, shifted (settings e q v) v t x)

theorem density_cd {x : Local × Param} (h : Allowed x.1) {n} :
    ContDiffAt ℝ n density x := by
  have hA := jacobian_cd.comp_contDiffAt (n := n) x contDiffAt_fst.snd
  exact hA.matrix_mulVec ((Reduced.psym_cd contDiffAt_fst.fst.fst h.good).matrix_mulVec
    (Reduced.C_cd ((adjust_cd hA contDiffAt_snd h.det).prodMk contDiffAt_fst.fst) h.good))

theorem Allowed.nhds {x} (h : Allowed x) : {y | Allowed y} ∈ 𝓝 x :=
  (continuousAt_fst.fst.prodMk continuousAt_snd).preimage_mem_nhds (Framed.nhds h)

theorem force_uncurry (e q v z) :
    (force e q v).uncurry z = density ((payload q v).uncurry z,
      (settings e q v).uncurry (move v z)) := by
  unfold Ground.uncurry force shifted move
  simp
  rfl

theorem Compatible.gauge {e q v} (h : Compatible q v)
    (he : ∀ z, residual e q v z = 0) : (e.expand 0).C (shove q v) = 0 := by
  have inj {A : Mat 4 4} (hd : A.det ≠ 0) {x} (hx : A *ᵥ x = 0) : x = 0 :=
    Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
      (hx.trans (Matrix.mulVec_zero _).symm)
  have hi (y) : ((e.expand 0).C (shove q v)).uncurry y = 0 := by
    obtain ⟨z,rfl⟩ := h.bij.surjective y
    have hA := (h.framed z).det
    exact inj (by rwa [Matrix.det_transpose]) (inj (h.framed z).good.goodA.1.det_ne
      (inj hA (he z)))
  funext t x
  simpa using hi (tx t x)

/-- In particular `force` vanishes on any open set where v is zero
and the pushed metric satisfies the gauge. -/
theorem force_zero_at {e : Setup} {q : U} {v : D} {z} (hv : v.j1.uncurry z = 0)
    (he : q.j1.uncurry z = (shove q v).j1.uncurry z)
    (hg : ((e.expand 0).C (shove q v)).uncurry z = 0) :
    (force e q v).uncurry z = 0 := by
  have ha (p) : adjust 1 0 p = p := by rw [adjust, Reduced.pullS_one]
  have hm : move v z = z := add_eq_left.mpr (congrArg Prod.fst hv)
  have hp : (payload q v).uncurry z = ((shove q v).j1.uncurry z, 0) := Prod.ext he hv
  change Reduced.C ((settings e q v).uncurry z, (shove q v).j1.uncurry z) = 0 at hg
  rw [force_uncurry, hm, hp]
  simp only [density, jacobian_zero, ha, hg, Matrix.mulVec_zero]

theorem force_zero {e : Setup} {q : U}
    (h : ∀ z, Reduced.Good (q.uncurry z)) (hg : (e.expand 0).C q = 0) :
    force e q 0 = 0 := by
  have hz (z) : (force e q 0).uncurry z = 0 := force_zero_at
    (by rw [j1_zero]; rfl) (by rw [shove_zero h]) (by rw [shove_zero h, hg]; rfl)
  funext t x
  simpa using hz (tx t x)

theorem Echo.force {P e q v} (hq : Echo P q) (hv : Echo P v)
    (hs : Echo P (settings e q v)) : Echo P (force e q v) := by
  intro w hw z
  have hp : (payload q v).uncurry (z+w) = (payload q v).uncurry z :=
    Prod.ext (hq.j1 hw z) (hv.j1 hw z)
  rw [force_uncurry, force_uncurry, hp, hv.move_add hw, hs hw _]

end

end Force

/-!
## Agreement on the inner region

If the displacement vanishes there then the pushforward agrees
there; and the controller sends no signal to this region. These
facts give the needed support properties and also let us return
to a solution of the reduced system (matching even the residual of
the station in the non-vacuum extension).
-/

section Interior

@[expose] public section

structure Wired (P : ℝ) (e : Setup) : Prop where
  shape : Shape 1 (e.expand 0)
  periodic : (e.expand 0).Periodic P
  inner : ∀ z ∈ e.senders, 0.130 ≤ radF (sp z)

variable {P : ℝ} {e : Setup}

theorem Station.wired {m γ r u} (h : Station m γ P r e u) (hm : 1 ≤ m) :
    Wired P e := by
  have hr := h.hall.studio.setup
  refine ⟨(hr.shape 0).of_le (by exact_mod_cast hm),
    hr.periodic.expand h.hall.studio.valid, fun z hz => ?_⟩
  exact le_trans (by norm_num) (hr.supp (Or.inr hz)).1.le

namespace Wired

variable (h : Wired P e)
include h

theorem env_per (q) : ((e.expand 0).env q).Per univ :=
  fun t _ => (Shape.env (k := 0) (by simpa using h.shape) orthodox q).per t

theorem settings_echo {q v} (hp : Echo P (shove q v)) :
    Echo P (settings e q v) :=
  .mk (h.env_per _) (h.periodic.env _ hp.periodic)

theorem F_per {q : U} (hq : q.Per univ) (hc : q.Class 2 univ) :
    ((e.expand 0).F q).Per univ := by
  intro t ht x k
  unfold Scene.F Doctrine.eval Doctrine.state
  exact congrArg _ (Prod.ext (h.env_per q t ht x k) (hq.j2 hc .univ t ht x k))

theorem env_inner (q q') (t x) (hx : x ∈ ballE 0.130) :
    (e.expand 0).env q t x = (e.expand 0).env q' t x := by
  obtain ⟨k, hc, he⟩ := torRadF_cube x
  rw [mem_ballE, he] at hx
  rw [← h.env_per q t trivial x k, ← h.env_per q' t trivial x k]
  have hc' : sp (tx t (x + Micro.grid k)) ∈ cube := by simpa
  have hn : tx t (x + Micro.grid k) ∉ (e.expand 0).senders := by
    rw [e.expand_senders]
    exact fun hz => hx.not_ge (by simpa using h.inner _ hz)
  simpa using! (((orthodox.env_outside q hc' hn).trans
    (orthodox.env_outside q' hc' hn).symm).eq_of_nhds)

end Wired

def InnerEq {E : Type} (f g : Ground E) : Prop :=
  ∀ t, ∀ x ∈ ballE 0.130, f t x = g t x

section

variable {E : Type} {f g : Ground E}

private theorem InnerEq.ev (h : InnerEq f g) (t x) (hx : x ∈ ballE 0.130) :
    f.uncurry =ᶠ[𝓝 (tx t x)] g.uncurry := by
  have hz : torRadF (sp (tx t x)) < 0.130 := by simpa [mem_ballE] using hx
  filter_upwards [(continuous_torRadF.comp continuous_sp).continuousAt.eventually
    (gt_mem_nhds hz)] with y hy
  exact h _ _ (by rwa [mem_ballE])

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem InnerEq.j1 (h : InnerEq f g) : InnerEq f.j1 g.j1 := by
  intro t x hx
  have he := WJ.j1_congr (h.ev t x hx)
  rwa [← uncurry_j1, ← uncurry_j1, uncurry_tx, uncurry_tx] at he

theorem InnerEq.j2 (h : InnerEq f g) : InnerEq f.j2 g.j2 := by
  intro t x hx
  have he := WJ.j2_congr (h.ev t x hx)
  rwa [← uncurry_j2, ← uncurry_j2, uncurry_tx, uncurry_tx] at he

end

variable {q u : U} {v : D}

theorem InnerEq.C (h : InnerEq q u) (hw : Wired P e) :
    InnerEq ((e.expand 0).C q) ((e.expand 0).C u) :=
  fun t x hx => congrArg orthodox.C
    (Prod.ext (hw.env_inner _ _ _ _ hx) (h.j1 t x hx))

theorem InnerEq.F (h : InnerEq q u) (hw : Wired P e) :
    InnerEq ((e.expand 0).F q) ((e.expand 0).F u) :=
  fun t x hx => congrArg orthodox.form.resid
    (Prod.ext (hw.env_inner _ _ _ _ hx) (h.j2 t x hx))

private theorem v_zero (hv : Vanishes v) {z} (hz : sp z ∈ ballE 0.130) :
    v.j1.uncurry z = 0 := by
  have he := (show InnerEq v 0 from hv).j1
  rw [j1_zero] at he
  exact he _ _ hz

theorem Compatible.inner (h : Compatible q v) (hv : Vanishes v) :
    InnerEq (shove q v) q := by
  intro t x hx
  have hz : sp (tx t x) ∈ ballE 0.130 := by simpa
  have he := h.shove_move (tx t x)
  rwa [hv.move_eq _ hz, v_zero hv hz, recode_zero (h.framed _).good,
    uncurry_tx, uncurry_tx] at he

theorem InnerEq.shove (he : InnerEq q u) (h : Compatible q v) (hv : Vanishes v) :
    InnerEq (shove q v) u :=
  fun _ _ hx => (h.inner hv _ _ hx).trans (he _ _ hx)

theorem Compatible.force_mem (h : Compatible q v) (hv : v ∈ space P)
    (hw : Wired P e) (hq : Echo P q) (he : InnerEq q u)
    (hg : (e.expand 0).C u = 0) :
    force e q v ∈ space P := by
  refine ⟨hq.force hv.1 (hw.settings_echo (hq.shove hv.1 h.bij)), ?_⟩
  have hc := (he.shove h hv.2).C hw
  rw [hg] at hc
  intro t x hx
  have hz : sp (tx t x) ∈ ballE 0.130 := by simpa
  rw [← uncurry_tx (force e q v) t x]
  exact force_zero_at (v_zero hv.2 hz)
    ((h.inner hv.2).j1 _ _ hz).symm (hc _ _ hz)

namespace Perturb

open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Stab.MR Stabilization.Branching.Stab.MR

variable [RegAPI] [IsoAPI] [ClipAPI] {m γ k j : ℕ} {r : ℝ} {e₀ : Setup} {u₀ : U}
  {e : Hy Setup} {u q : Hy U}
  (h : Perturb m γ P r e₀ u₀ e u q) (n : Counts m k j)
  {v : Hy D} (hv : Ev (v ∈ space P)) (hb : v ≺₀g[Tri k (j+2) univ] 1)
include h n hv hb

theorem compatible : Ev (Compatible q v) := by
  have hd := displacement n hv hb
  unfold Counts at n
  exact (h.conv_q (by omega)).compatible hd (by omega) h.pos h.base.good

theorem shove_converges :
    Converges P (m - 2000) uf (fun _ => shove q v) u₀ := by
  have hd := displacement n hv hb
  unfold Counts at n
  exact (h.conv_q (by omega)).shove hd h.pos h.base.good (by omega)

theorem force_mem : Ev (force e q v ∈ space P) := by
  filter_upwards [h.compatible n hv hb, hv, h.station, h.candidate] with _ hc hv hs hq
  exact hc.force_mem hv (hs.wired (by unfold Counts at n; omega)) hq.echo hq.inner hs.gauge

end Perturb
end

end Interior

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge
