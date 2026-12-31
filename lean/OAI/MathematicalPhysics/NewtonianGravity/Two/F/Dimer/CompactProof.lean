module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Goals

import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Forge.CompactPlate
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Bound

/-!
# Compact dimer: the requested tube, section and estimates

`Dimer.compactSpec` proves the interface in `Goals`. This is the compact-tube
part of the reasoning of "Return on a fixed section": given the dimer inputs
and the auxiliary deck and coat results, make a token for §D. Compare "Size
and regularity of the physical chart", including "Location of the physical
section", and the application of "Modulating the normal rotation".

## Diagram

Soft space (plane + one normal pair)
  → via coat: dimer space (ditto)
  → via gate: dock (before winding)
  → via deck chart: epoch cut in a short wind

We need the composite, `χ`, on a box around a planar compact. The "gate" is
at an input of the strong edge, i.e., a particular short station; it subsumes
several coordinate changes of the manuscript. On a smaller box we also need
the dynamics: one actual passage epoch to epoch. It consists of finishing
the wind, voyaging to the next gate (before winding), starting that wind. In
the diagram:

* at dimer level, the direct dimer step (`tack true`);
* at soft space level, this conjugated by the coat (`P`);
* in epoch coordinates, the token's `step`, i.e. `P` carried there by `χ`.

The *last* step is the one that must be analytic (a return/passage, not
necessarily first return). For `χ` we only need smoothness. For `P` we need
estimates.

## Guide

`Forge` namespace. See `CompactPlate` for the geometric construction from
a `Kit`, in the ordinary reals. In particular:

* `Kit.Ok`: list of tasks. Tube margins given by `Bands`.
* Composition of passages in `fare`; `analytic` and `step_refl` on
  the epoch cut (using local continuation); overall result `build`.

Here we produce such a kit, working in the ultrapower. The `Input`
includes `OnBoard` (only needed on finite planar states). Write `[d]` for
scale exp(-d K), working up to subexponential factors.

* `estimate_up`, `P_near`: on the plane we see `P` is close to the soft model;
  a `[20000]` tube still gives `[15000]` control relative to the *actual*
  planar step thanks to the `[−5000]` cost bound `safe_tack`.
  Thus the output is in a `[6000]` tube (see `adapted`).
* `plot`: `P` has cost `[0]` on good plots in the thin tube. Apply this
  to three plots:
  (1) plane inclusion; (2) isotropic zoom of size `[20000]`;
  (3) plane and vertical perturbation at scale `[20000]`, allowing
  moderation of the normal derivative without cost depending on order.
  This last point matters: we want *sharp* estimates through all
  fixed planar derivative orders on that matrix, so rely on upgrading
  value bounds via interpolation, which needs the uniform cost.
* `bounds` gathers the estimates with rates as in §D.
* `gate_at`: pullback calculation proving the gate is symplectic up to a
  positive constant. `gate_cover`, `patch`, `deck`: positioning the gate
  in the deck patch. `trip` gets tickets for the voyage.
* `Input.product`: apply the kit construction by transfer. Finally
  `funded` also supplies passages along the two pieces of the wind, at
  the requested targets (matching the labels also in the reversed case).

## Scope

This supplies estimates as needed by the formalization, not every assertion
of the intermediate lemma "Return on a fixed section". E.g.:

* We use a smooth chart leading to analytic epoch coordinates. No need to
  assert shrinking physical diameter of the whole box here.
* We pass on only exponential upper and lower bounds for the coupling
  size (though internally we have scale `[coupling]`). And for full spatial
  estimates we pass on bounds at a *single* requested order with tube width
  depending on that order, but the requested planar order is independent.
* See also the rest of the dimer proof for scope of inputs, angles, access,
  etc.; this file alone is only for an already prepared scene (and auxiliary services) in
  an ultrapower, and gives the token but not access.
-/

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Forge

open Ul Scene
open scoped ContDiff Gauge
local notation "st" => Ul.std

section

variable [World] {S : Scene} {q : D.Job} {K : Ul ℝ} {w : Ul Coat}

structure Input (S : Scene) (q : D.Job) (K : Ul ℝ) (w : Ul Coat) : Prop
    extends S.Prepared q K where
  plane : S.OnBoard
  coat : S.Coated w

def direct (S : Scene) := pack (S.tack true).f

@[ultra] def P (S : Scene) (w : Ul Coat) := st Coat.conj w (direct S)

@[ultra] def up := st (⇑pcUp)
@[ultra] def flat := st (fun x => (pcSplit x).1)
@[ultra] def vert := st (fun x => (pcSplit x).2)

/-- Point and its planar reference; distance of order exponential-minus
`d`, reference finite. -/
structure ByPlane (S : Scene) (d : ℚ) (x : Ul (PC 3)) (z : Ul (PC 2)) : Prop where
  finite : un z ≼⟦⊥⟧ 1
  near : un (x - up z) ≼⟦S.g⟧ S.s d

def Thin (S : Scene) (x : Ul (PC 3)) := ∃ z, ByPlane S 20000 x z

variable {x : Ul (PC 3)} {z : Ul (PC 2)} {d : ℚ}

section Linear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Gauge (Ul ℝ)} {r : Ul ℝ} {x y : Ul E}

lemma clm_le (A : E →L[ℝ] F) (hx : un x ≼⟦g⟧ r) : un (st (⇑A) x) ≼⟦g⟧ r := by
  have h : un (st (⇑A) x) ≤ st ‖A‖ * un x := by transfer; exact A.le_opNorm _
  trop [h, hx]

lemma clm_diff (A : E →L[ℝ] F) (hx : un (x - y) ≼⟦g⟧ r) :
    un (st (⇑A) x - st (⇑A) y) ≼⟦g⟧ r := by
  have e : st (⇑A) (x - y) = st (⇑A) x - st (⇑A) y := by transfer; exact map_sub A ..
  rw [← e]
  exact clm_le A hx

end Linear

def flatL : PC 3 →L[ℝ] PC 2 :=
  (ContinuousLinearMap.fst ℝ _ _).comp pcSplit.toContinuousLinearMap

def vertL : PC 3 →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ _ _).comp pcSplit.toContinuousLinearMap

def across : ℂ →L[ℝ] PC 3 :=
  pcSplit.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ..)

lemma flat_up (z) : flat (up z) = z := by transfer; simp only [pcSplit_up]

lemma vert_up (z) : vert (up z) = 0 := by transfer; simp only [pcSplit_up]

omit [World] in
lemma across_split (x : PC 3) : x - pcUp (pcSplit x).1 = across (pcSplit x).2 := by
  apply pcSplit.injective
  change pcSplit _ = pcSplit (pcSplit.symm (0, _))
  rw [map_sub, pcSplit_up, pcSplit.apply_symm_apply]
  exact Prod.ext (sub_self _) (sub_zero _)

lemma ByPlane.of_split (hx : un (flat x) ≼⟦⊥⟧ 1) (hy : un (vert x) ≼⟦S.g⟧ S.s d) :
    ByPlane S d x (flat x) := by
  have e : x - up (flat x) = st (⇑across) (vert x) := by transfer; exact across_split _
  exact ⟨hx, by rw [e]; exact clm_le _ hy⟩

lemma up_finite (hz : un z ≼⟦⊥⟧ 1) : un (up z) ≼⟦⊥⟧ 1 := clm_le pcUp hz

lemma ByPlane.bound (hx : ByPlane S d x z) (hs : S.s.Small) (hd : 0 < d) :
    un x ≼⟦⊥⟧ 1 :=
  ((hx.near.trans_lt (hs.lt_one hd)).mono bot_le).nbound (up_finite hx.finite)

lemma Thin.bound (hx : Thin S x) (hs : S.s.Small) : un x ≼⟦⊥⟧ 1 :=
  hx.elim fun _ hz => hz.bound hs (by decide)

lemma thin_up (S : Scene) (hz : un z ≼⟦⊥⟧ 1) : Thin S (up z) :=
  ⟨z, hz, .nrefl⟩

local notation "onCoat" => st Coat.put w
local notation "offCoat" => st Coat.off w
local notation "soft" => st (fun z => q.model.T z)

omit [World] in
lemma model_smooth (q : D.Job) : ContDiff ℝ ∞ q.model.T :=
  (U.Soft.analytic_T _ _).of_le le_top

lemma soft_good (q : D.Job) (hz : un z ≼⟦⊥⟧ 1) : Good ⊥ ⊤ (st (⇑q.model.T)) z 1 :=
  Good.finite (model_smooth q) hz

/-! ## Values on plane -/

lemma P_eq (x) : P S w x = offCoat (direct S (onCoat x)) := by transfer; rfl

namespace Input

variable (h : Input S q K w)
include h

lemma left (x) : offCoat (onCoat x) = x := by
  transfer [h.coat.valid]
  exact fun hw => hw.left _

lemma put_up (z) : onCoat (up z) = pair (st (⇑S.e) z) 0 := by
  transfer [h.coat.valid]
  exact fun hw => hw.planar _

lemma off_zero (x) : offCoat (pair x 0) = up (st (⇑S.e.symm) x) := by
  transfer [h.coat.valid]
  intro hw
  rw [← hw.left (pcUp _), hw.planar, S.e.apply_symm_apply]

lemma e_finite (hz : un z ≼⟦⊥⟧ 1) : un (st (⇑S.e) z) ≼⟦⊥⟧ 1 := by
  have a := (h.coat.put (up_finite hz)).val
  rw [h.put_up] at a
  simpa only [fst_pair] using a.vfst

lemma direct_app : app (direct S) = (S.tack true).f := by
  have hd := (h.plane.runs (x := 0) (by trop)).dom
  exact ((h.safe_tack true).diff hd).internal.app_pack

lemma match_up (z) :
    pair (st (weak S.m S.b ∘ strong) (st (⇑S.e) z)) 0 = onCoat (up (soft z)) := by
  rw [h.put_up]
  transfer
  rw [Function.comp_apply, h.conj.step, D.Model.T, h.m, h.b]

lemma up_runs (hz : un z ≼⟦⊥⟧ 1) :
    (S.tack true).Runs (onCoat (up z)) (pair (S.run true (st (⇑S.e) z)) 0) := by
  rw [h.put_up]
  exact h.plane.runs (h.e_finite hz)

lemma direct_up (hz : un z ≼⟦⊥⟧ 1) :
    un (direct S (onCoat (up z)) - onCoat (up (soft z))) ≼⟦S.g⟧ S.s 0.01 := by
  rw [h.direct_app, (h.up_runs hz).eqn, ← h.match_up]
  exact (h.plane.estimate (h.e_finite hz)).npair .nrefl

lemma model_finite (hz : un z ≼⟦⊥⟧ 1) : un (onCoat (up (soft z))) ≼⟦⊥⟧ 1 :=
  (h.coat.put (up_finite (soft_good q hz).val)).val

lemma estimate_up (hz : un z ≼⟦⊥⟧ 1) :
    un (P S w (up z) - up (soft z)) ≼⟦S.g⟧ S.s 0.01 := by
  rw [P_eq, ← h.left (up (soft z))]
  exact (h.direct_up hz).nmap ((h.coat.off (h.model_finite hz)).gauge bot_le)
    (h.small.lt_one (by norm_num))

lemma P_up (hz : un z ≼⟦⊥⟧ 1) : ∃ y, P S w (up z) = up y := by
  rw [P_eq, h.direct_app, (h.up_runs hz).eqn]
  exact ⟨_, h.off_zero _⟩

lemma anchor : st (⇑pcRefl) (P S w 0) = P S w 0 := by
  have u : up 0 = 0 := by transfer; exact map_zero _
  obtain ⟨y, hy⟩ := h.P_up (z := 0) (by trop)
  rw [← u, hy]
  transfer
  exact pcRefl_up _

/-! ## Thin inputs -/

lemma put_near (hx : ByPlane S d x z) (hd : 0 < d) :
    un (onCoat x - onCoat (up z)) ≼⟦S.g⟧ S.s d :=
  hx.near.nmap ((h.coat.put (up_finite hx.finite)).gauge bot_le) (h.small.lt_one hd)

lemma thicken (hx : ByPlane S 20000 x z) :
    (S.tack true).dom (onCoat x) ∧
      un (direct S (onCoat x) - direct S (onCoat (up z))) ≼⟦S.g⟧ S.s 15000 := by
  have e := h.put_near hx (by decide)
  have out := (h.safe_tack true).lip (h.up_runs hx.finite).dom
    (e.trans_lt (h.small.lt (by decide)))
  rw [h.direct_app]
  exact ⟨out.1, out.2.trans (by tide [e])⟩

lemma dom (hx : Thin S x) : (S.tack true).dom (onCoat x) :=
  hx.elim fun _ hz => (h.thicken hz).1

lemma direct_finite (hx : Thin S x) : un (direct S (onCoat x)) ≼⟦⊥⟧ 1 := by
  obtain ⟨z, hx⟩ := hx
  have a := (h.thicken hx).2.trans_lt (h.small.lt_one (by decide))
  have b := (h.direct_up hx.finite).trans_lt (h.small.lt_one (by norm_num))
  exact ((a.ntrans b).mono bot_le).nbound (h.model_finite hx.finite)

lemma P_near (hx : ByPlane S 20000 x z) :
    un (P S w x - P S w (up z)) ≼⟦S.g⟧ S.s 15000 := by
  rw [P_eq, P_eq]
  exact (h.thicken hx).2.nmap
    ((h.coat.off (h.direct_finite (thin_up _ hx.finite))).gauge bot_le)
    (h.small.lt_one (by decide))

lemma vert_estimate (hx : ByPlane S 20000 x z) :
    un (vert (P S w x)) ≼⟦S.g⟧ S.s 15000 := by
  obtain ⟨y, hy⟩ := h.P_up hx.finite
  rw [← sub_zero (vert _), ← vert_up y, ← hy]
  exact clm_diff vertL (h.P_near hx)

lemma flat_estimate (hx : ByPlane S 20000 x z) :
    un (flat (P S w x) - soft z) ≼⟦S.g⟧ S.s 0.01 := by
  rw [← flat_up (soft z)]
  exact clm_diff flatL
    (((h.P_near hx).trans (h.small.le (by norm_num))).ntrans (h.estimate_up hx.finite))

/-! ## The plot principle -/

/-- Any good plot staying thin gives good output. -/
lemma plot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Ul E → Ul (PC 3)} {a} (hp : Good S.g ⊤ p a 1)
    (ht : ∀ y, un (y - a) ≺⟦S.g⟧ 1 → Thin S (p y)) :
    Good S.g ⊤ (fun y => P S w (p y)) a 1 := by
  have hx := ht a .nrefl
  have hf := hp.post ((h.coat.put (hx.bound h.small)).gauge bot_le) le_top
  simp only [P_eq]
  suffices Good S.g ⊤ (fun y => direct S (onCoat (p y))) a 1 from
    this.post ((h.coat.off (h.direct_finite hx)).gauge bot_le) le_top
  refine Moderate.one ?_ h.small (fun y hy => (h.direct_finite (ht y hy)).mono bot_le)
  rw [h.direct_app]
  exact (h.safe_tack true).plot ⟨0, by rwa [S.s.zero]⟩ fun y hy => h.dom (ht y hy)

/-! ## Plane and spatial jet estimates -/

lemma plane_error (hz : un z ≼⟦⊥⟧ 1) :
    Good S.g ⊤ (fun y => flat (P S w (up y)) - soft y) z (S.s 0.01) := by
  have fin y (hy : un (y - z) ≺⟦S.g⟧ 1) := (hy.mono bot_le).nbound hz
  have hp : Good S.g ⊤ (fun y => P S w (up y)) z 1 :=
    h.plot ((Good.id (hz.mono bot_le)).clm pcUp) (fun y hy => thin_up _ (fin y hy))
  refine Moderate.improve_scale ⟨0, ?_⟩ h.small
    (fun y hy => h.flat_estimate ⟨fin y hy, .nrefl⟩)
  rw [S.s.zero]
  exact (hp.clm flatL).sub ((soft_good q hz).gauge bot_le)

lemma spatial_zoom (hx : Thin S x) :
    Good S.g ⊤ (fun v => P S w (around S.s x 20000 v)) 0 1 := by
  apply h.plot
  · rw [← S.s.zero]
    exact good_around (by rw [S.s.zero]; exact (hx.bound h.small).mono bot_le)
      (h.small.le (by decide))
  · intro y hy
    rw [sub_zero] at hy
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, hz.finite, (around_lt hy).le.ntrans hz.near⟩

end Input

/-! ## Normal jets via spatial probe -/

abbrev Test := PC 2 × ℂ

/-- Restrict a derivative to the vertical subspace. -/
def restrict : (Test →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
  (ContinuousLinearMap.compL ℝ ℂ Test ℂ).flip (ContinuousLinearMap.inr ..)

omit [World] in
/-- Compute the normal derivative by restricting the full derivative
of the probe map (`g`). -/
lemma normal_rescale (f : PC 3 → PC 3) (y : PC 2) {r : ℝ} (hr : r ≠ 0) :
    let g (p : Test) := vertL (f (pcUp p.1 + r • across p.2))
    DifferentiableAt ℝ g (y, 0) →
    D.normal f y = r⁻¹ • restrict (fderiv ℝ g (y, 0)) := by
  intro g hd
  let L : ℂ →L[ℝ] Test := r⁻¹ • ContinuousLinearMap.inr ℝ _ _
  let i n := (y, (0 : ℂ)) + L n
  have iz : i 0 = (y, 0) := by unfold i; rw [map_zero, add_zero]
  have ii : HasFDerivAt i L 0 := L.hasFDerivAt.const_add _
  have eq : (fun n => vertL (f (pcJoin y n))) = g ∘ i := by
    funext n
    apply congrArg (vertL ∘ f)
    change pcJoin y n = pcUp (y + r⁻¹ • 0) + r • across (0 + r⁻¹ • n)
    rw [zero_add, map_smul, smul_smul, mul_inv_cancel₀ hr, one_smul, smul_zero, add_zero]
    have h := across_split (pcJoin y n)
    rw [pcSplit_join] at h
    exact sub_eq_iff_eq_add'.mp h
  change fderiv ℝ (fun n => vertL (f (pcJoin y n))) 0 = _
  rw [eq, ← iz]
  rw [← iz] at hd
  rw [(hd.hasFDerivAt.comp _ ii).fderiv]
  apply ContinuousLinearMap.ext
  intro n
  exact map_smul (fderiv ℝ g (i 0)) r⁻¹ ((ContinuousLinearMap.inr ℝ (PC 2) ℂ) n)

@[ultra] def test (S : Scene) (p : Ul Test) :=
  up p.fst + S.s 20000 • st (⇑across) p.snd

@[ultra] def probe (S : Scene) (w : Ul Coat) (p : Ul Test) :=
  vert (P S w (test S p))

lemma test_thin {p : Ul Test} (hp : un p ≼⟦⊥⟧ 1) : Thin S (test S p) := by
  refine ⟨_, hp.vfst, ?_⟩
  rw [test, add_sub_cancel_left]
  tide [clm_le across hp.vsnd]

namespace Input

variable (h : Input S q K w)
include h

lemma probing (hz : un z ≼⟦⊥⟧ 1) : Good S.g ⊤ (probe S w) (pair z 0) 1 := by
  have hp : un (pair z (0 : Ul ℂ)) ≼⟦⊥⟧ 1 := by trop [hz]
  have a := Good.id (k := ⊤) (g := S.g) (hp.mono bot_le)
  have ht : Good S.g ⊤ (test S) (pair z 0) 1 :=
    (a.fst.clm pcUp).add (((Good.const _).smul (a.snd.clm across)).mono
      (by tide [h.small.tiny]))
  exact (h.plot ht fun y hy => test_thin ((hy.mono bot_le).nbound hp)).clm vertL

lemma normal_eq (hz : un z ≼⟦⊥⟧ 1) :
    st D.normal (P S w) z = (S.s 20000)⁻¹ •
      st (⇑restrict) (ufderiv (probe S w) (pair z 0)) := by
  transfer [(S.s.pos 20000).ne', ((h.probing hz).ucont.of_le le_top).diff]
  exact fun hr hd => normal_rescale _ _ hr hd

lemma normal (hz : un z ≼⟦⊥⟧ 1) :
    Good S.g ⊤ (st D.normal (P S w)) z (S.s (-20000)) := by
  have hp := (Good.id (k := ⊤) (g := S.g) (hz.mono bot_le)).pair
    ((Good.const (0 : Ul ℂ)).mono (by trop))
  have hd := hp.post ((h.probing hz).fderiv le_top) le_top
  have hn := (Good.const (S.s 20000)⁻¹).smul (hd.clm restrict)
  exact (hn.mono (by tide)).congr ⟨_, (S.s.pos 1).ne', h.small.tiny⟩
    (internal_app _) (fun y hy => h.normal_eq ((hy.mono bot_le).nbound hz))

end Input

abbrev Vars := ℂ × ℝ × ℂ

def coeff (w : Coat) : Vars :=
  (Complex.exp (w.θ * Complex.I), w.ε, w.a)

/-- Smooth family giving `Coat.lead` when specialized to `coeff`. -/
def leading (p : Vars × PC 2) : ℂ →L[ℝ] ℂ :=
  p.1.1 • (1 + (p.1.2.1 * D.obsX p.2) •
    (p.1.2.2 • Complex.conjCLE.toContinuousLinearMap))

omit [World] in
lemma leading_smooth : ContDiff ℝ ∞ leading :=
  contDiff_fst.fst.smul (contDiff_const.add
    ((contDiff_fst.snd.fst.mul ((contDiff_apply ..).comp contDiff_snd.fst)).smul
      (contDiff_fst.snd.snd.smul contDiff_const)))

lemma lead_good (hz : un z ≼⟦⊥⟧ 1) (hw : un (st coeff w) ≼⟦⊥⟧ 1) :
    Good ⊥ ⊤ (st Coat.lead w) z 1 := by
  have eq : app (st Coat.lead w) = fun z => st leading (pair (st coeff w) z) := by
    funext z
    transfer
    rfl
  rw [eq]
  exact (((Good.const _).mono hw).pair (Good.id hz)).post
    (Good.finite leading_smooth (hw.vpair hz)) le_top

namespace Input

variable (h : Input S q K w)
include h

lemma coeff_bound : un (st coeff w) ≼⟦⊥⟧ 1 := by
  have hε : st Coat.ε w ≺⟦⊥⟧ 1 :=
    (h.coat.size.1.trans_lt (h.small.lt_one (by norm_num [coupling]))).mono bot_le
  have e : un (st coeff w) = max 1 |st Coat.ε w| := by
    transfer [h.coat.valid]
    intro hw
    simp [coeff, Prod.norm_def, hw.unit, max_comm]
  trop [e, hε]

/-- Interpolate the normal error at the sharp scale. -/
lemma normal_error (hz : un z ≼⟦⊥⟧ 1) :
    Good S.g ⊤ (fun y => st D.normal (P S w) y - st Coat.lead w y) z
      (S.s (coupling + 2 * hRate)) := by
  have lead := ((lead_good hz h.coeff_bound).gauge (bot_le : _ ≤ S.g)).mono
    (show 1 ≼⟦S.g⟧ S.s (-20000) by tide [h.small.tiny])
  apply ((h.normal hz).sub lead).improve_scale h.small
  intro y hy
  have fin := (hy.mono bot_le).nbound hz
  have hm := h.plane.matrix (h.e_finite fin)
  rw [S.s.add]
  exact (h.coat.error _ _ fin hm).trans (h.coat.size.1.mul (.refl ..))

end Input

/-! ## Conversion to ordinary bounds -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : Gauge (Ul ℝ)} {k : ℕ} {A : Ul (Set E)} {M : Ul ℝ}

/-- To get strict smallness, it is enough to get a pointwise bound which
is infinitesimal in the desired units. -/
lemma small {f : Ul E → Ul F} (pos : 0 < M)
    (h : ∀ x ∈ A, ∃ m, m ≺⟦g⟧ M ∧ ubound k f x m) :
    st (Small k) A M (pack f) := by
  have hp : ∀ x ∈ A, ∃ m < M / 2, st (CBound k) (pack f) x m := by
    intro x hx
    obtain ⟨m, lt, hm⟩ := h x hx
    exact ⟨m, by trop [lt, pos], hm⟩
  generalize pack f = G at *
  transfer [pos, hp]
  intro pos hp
  refine ⟨_, half_lt_self pos, eventually_nhdsSet_iff_forall.mpr ?_⟩
  intro x hx
  obtain ⟨m, lt, hm⟩ := hp x hx
  exact hm.eventually lt

lemma small_good {f : Ul E → Ul F} {v : Ul ℝ} (pos : 0 < M) (hv : v ≺⟦g⟧ M)
    (hf : ∀ x ∈ A, Good g ⊤ f x v) :
    st (Small k) A M (pack f) := by
  apply small (g := g) pos
  intro x hx
  obtain ⟨_, le, hm⟩ := (hf x hx).jets.ubound k le_top
  exact ⟨_, le.trans_lt hv, hm⟩

omit [World] in
lemma unscale {f : E → F} {r m : ℝ} {x : E} (hr : 0 < r) (hr' : r ≤ 1)
    (h : CBound k (fun v => f (x + r • v)) 0 m) : CBound k f x (m * (r ^ k)⁻¹) := by
  have hs := CScaled.of_rescale hr.ne' h
  refine ⟨hs.contDiffAt, fun j hj => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hr _)]
  have hb := hs.bound j hj
  rw [abs_of_pos hr] at hb
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr' hj) (norm_nonneg _)).trans hb

lemma small_zoom {f : Ul (E → F)} {r : Ul ℝ} (hr : 0 < r) (hr' : r ≤ 1) (pos : 0 < M)
    (hv : (r ^ k)⁻¹ ≺⟦g⟧ M)
    (hf : ∀ x ∈ A, Good g ⊤ (fun v => f (x + r • v)) 0 1) :
    st (Small k) A M f := by
  rw [← pack_app f]
  apply small (g := g) pos
  intro x hx
  obtain ⟨m, le, hm⟩ := (hf x hx).jets.ubound k le_top
  refine ⟨m * (r ^ k)⁻¹, ?_, ?_⟩
  · have hl := le.mul (.refl _ (r ^ k)⁻¹)
    rw [one_mul] at hl
    exact hl.trans_lt hv
  transfer [hr, hr', hm]
  exact fun hr hr' hm => unscale hr hr' hm

end

open Metric

lemma finite_disk (hz : z ∈ st q.disk) : un z ≼⟦⊥⟧ 1 := by
  have bound : un z ≤ st q.radius := by
    transfer [hz]
    simp only [D.Job.disk, mem_closedBall, dist_zero_right, imp_self]
  trop [bound]

namespace Input

variable (h : Input S q K w) (low : ℕ)
include h

lemma s_exp (d : ℚ) : S.s d = exp (st (-(d : ℝ)) * K) := by
  rw [h.height, Gauge.Scale.ofHeight_apply]
  transfer
  rw [neg_mul, neg_mul, mul_comm]

lemma width : exp (st (-(rate low).C) * K) < S.s 20000 := by
  have e : (20000 : ℚ) < rateC low := by
    unfold rateC
    linarith only [show (0 : ℚ) ≤ low from Nat.cast_nonneg _]
  exact (h.s_exp _).symm.trans_lt (h.small.strictAnti e)

lemma thin_tube (hx : x ∈ st (q.tube (rate low)) K) : Thin S x := by
  have hx' : flat x ∈ st q.disk ∧ un (vert x) ≤ exp (st (-(rate low).C) * K) := by
    transfer [hx]
    simp only [D.Job.tube, Set.mem_preimage, Set.mem_prod,
      mem_closedBall, dist_zero_right, imp_self]
  exact ⟨_, ByPlane.of_split (finite_disk hx'.1)
    (S.g.of_le (un_nonneg _) (hx'.2.trans (h.width low).le))⟩

lemma plane_bound : st (Small q.high q.disk) (S.s hRate)
    (pack fun y => flat (P S w (up y)) - soft y) :=
  small_good (S.s.pos _) (h.small.lt (by norm_num [hRate])) fun _ hz =>
    h.plane_error (finite_disk hz)

lemma eps_pos : 0 < st Coat.ε w := by
  transfer [h.coat.valid]
  exact Coat.Valid.pos

lemma normal_bound : st (Small low q.disk) (st Coat.ε w * S.s hRate)
    (pack fun y => st D.normal (P S w) y - st Coat.lead w y) := by
  refine small_good (mul_pos h.eps_pos (S.s.pos _)) ?_
    (fun _ hz => h.normal_error (finite_disk hz))
  rw [S.s.add]
  exact h.coat.size.2.mul_lt (h.small.lt (by norm_num [hRate])) h.eps_pos.ne'

lemma full_bound : st (Small low) (st (q.tube (rate low)) K)
    (S.s (-(rateC low))) (P S w) := by
  have hr : S.s 20000 < 1 := S.s.zero ▸ h.small.strictAnti (by decide)
  refine small_zoom (S.s.pos 20000) hr.le (S.s.pos _) ?_
    (fun _ hx => h.spatial_zoom (h.thin_tube low hx))
  rw [← S.s.nat_mul, ← S.s.neg]
  apply h.small.lt
  unfold rateC
  linarith only [show (0 : ℚ) ≤ low from Nat.cast_nonneg _]

lemma constants : |st Coat.θ w - S.θ| ≤ S.s hRate ∧
    S.s 40 ≤ st Coat.ε w ∧ st Coat.ε w ≤ S.s hRate := by
  have ha := h.coat.angle.trans_lt (h.small.lt (show hRate < _ by norm_num [hRate]))
  have hl := (h.small.lt (show coupling < 40 by norm_num [coupling])).trans_le h.coat.size.2
  have hu := h.coat.size.1.trans_lt (h.small.lt (show hRate < _ by norm_num [hRate, coupling]))
  tide [ha, hl, hu, h.eps_pos]

lemma bounds : st (Bounds q low) K S.θ w (direct S) := by
  have hp := h.plane_bound
  have hn := h.normal_bound low
  have hf := h.full_bound low
  have hc := h.constants
  simp only [h.s_exp, Rat.cast_ofNat, Rat.cast_neg, neg_neg] at hp hn hf hc
  transfer [h.coat.valid, hp, hn, hf, hc]
  exact fun hw hp hn hf hc _ _ => ⟨hc.1, hw.unit, hc.2.1, hc.2.2, hp, hn, hf⟩

end Input

/-! ## Choice of tubes

The source can be `[20000]` thick and the target `[6000]` thick, still allowing
room to control the gate throughout the cover.
-/

structure Adapted (S : Scene) (q : D.Job) (low : ℕ) (K : Ul ℝ) (w : Ul Coat)
    (b : Ul Bands) : Prop where
  fit : st (Bands.Fit q low) K b
  src : ∀ x ∈ st (Bands.source q) b, Thin S x
  cover : ∀ x ∈ st Bands.cover b, ∃ z, ByPlane S 6000 x z
  maps : ∀ x ∈ st (Bands.source q) b, P S w x ∈ st Bands.target b

@[ultra] def bands (S : Scene) (R : ℝ) :=
  st Bands.mk (S.s 20000) (S.s 6000) (st R)

omit [World] in
lemma radius (q : D.Job) :
    ∃ R : ℝ, q.radius + 1 ≤ R ∧
      ∀ z, ‖z‖ ≤ q.radius + 1 → ‖q.model.T z‖ + 1 ≤ R := by
  obtain ⟨r, hr⟩ := (isCompact_closedBall 0 (q.radius + 1)).bddAbove_image
    (((model_smooth q).continuous.norm.add continuous_const).continuousOn)
    (f := fun z => ‖q.model.T z‖ + 1)
  exact ⟨_, le_max_left _ r, fun z hz =>
    (hr (Set.mem_image_of_mem _ (by rwa [mem_closedBall, dist_zero_right]))).trans
      (le_max_right _ _)⟩

lemma band_source {R} (hx : x ∈ st (Bands.source q) (bands S R)) :
    un (flat x) ≤ st (q.radius + 1) ∧ ByPlane S 20000 x (flat x) := by
  have hx' : un (flat x) < st (q.radius + 1) ∧ un (vert x) < S.s 20000 := by
    transfer [hx]
    exact id
  exact ⟨hx'.1.le, ByPlane.of_split (by tide [hx'.1]) (by tide [hx'.2])⟩

lemma band_cover {R} (hx : x ∈ st Bands.cover (bands S R)) :
    ByPlane S 6000 x (flat x) := by
  have hx' : un (flat x) < st (R + 1) ∧ un (vert x) < 2 * S.s 6000 := by
    transfer [hx]
    exact id
  exact ByPlane.of_split (by tide [hx'.1]) (by tide [hx'.2])

namespace Input

variable (h : Input S q K w) {R : ℝ}
include h

lemma band_target (hr : ∀ z, ‖z‖ ≤ q.radius + 1 → ‖q.model.T z‖ + 1 ≤ R)
    (hx : x ∈ st (Bands.source q) (bands S R)) :
    P S w x ∈ st Bands.target (bands S R) := by
  obtain ⟨le, near⟩ := band_source hx
  have he := (h.flat_estimate near).trans_lt (h.small.lt_one (by norm_num))
  have dh : un (flat (P S w x) - soft (flat x)) ≤ 1 := by tide [he]
  have vh : un (vert (P S w x)) ≤ S.s 6000 := by tide [h.vert_estimate near, h.small.tiny]
  transfer [le, dh, vh]
  intro le dh vh
  refine ⟨?_, vh⟩
  rw [norm_sub_rev] at dh
  exact (norm_le_norm_add_norm_sub _ _).trans ((add_le_add le_rfl dh).trans (hr _ le))

lemma adapted (low) : ∃ b, Adapted S q low K w b := by
  obtain ⟨R, hr, hR⟩ := radius q
  refine ⟨bands S R, ?_, fun _ hx => ⟨_, (band_source hx).2⟩,
    fun _ hx => ⟨_, band_cover hx⟩, fun _ => h.band_target hR⟩
  transfer [h.width low, h.small.strictAnti (show (6000 : ℚ) < 20000 by decide)]
  exact fun hw hlt => ⟨hw, hlt.le, hr⟩

end Input

end

open Symp

/-!
## Pullback by the gated coordinates

Pass to raw coordinates with the Legendre swap, multiplying the canonical area
by `ρ³`. Then change units on the base, with physical momenta on the dock side
corresponding to minus the raw ones times the appropriate factors. Momentum
shifts, including half of the wind, are gradients. Thus the combined factor is
positive (`-mass * ρ³`); we also scale normals to match.
-/

namespace Geometry

def dot (x y : Bed) := x.1 * y.1 + x.2 * y.2

def can (v w : Raw) := dot v.1 w.2 - dot w.1 v.2

structure Encode (k : ℝ) (f : State → Raw) : Prop where
  smooth : ContDiff ℝ ∞ f
  area x v w : can (fderiv ℝ f x v) (fderiv ℝ f x w) = k * Dimer.area v w

structure Base (sx sy : ℝ) (b : Bed → Bed) : Prop where
  smooth : ContDiff ℝ ∞ b
  diag x v : fderiv ℝ b x v = (sx * v.1, sy * v.2)

structure Gradient (g : Bed → Bed) : Prop where
  smooth : ContDiff ℝ ∞ g
  symm x v w : dot v (fderiv ℝ g x w) = dot w (fderiv ℝ g x v)

def Shear (t : ℝ → ℝ) : Prop :=
  ∀ y, 0 < y → ContDiffAt ℝ ∞ t y

variable (r m sx sy : ℝ) (b g : Bed → Bed) (t : ℝ → ℝ)

/-- The rim change, with abstract base, gradient and shear. -/
def map (x : RawN) : Dock :=
  let y := b x.1.1
  let p := x.1.2 - g x.1.1
  (((y.1, r - m / sx * p.1), x.2), (y.2, -m / sy * p.2 - t y.2 / 2))

lemma port_area (x y : Dock) :
    portForm 3 x y =
      Pair.area x.1.1 y.1.1 + Pair.area x.1.2 y.1.2 + Pair.area x.2 y.2 := by
  rw [portForm, centerForm_three]
  rfl

lemma map_at (hx : sx ≠ 0) (hy : sy ≠ 0) (hb : Base sx sy b) (hg : Gradient g)
    (ht : Shear t) (x : RawN) (pos : 0 < (map r m sx sy b g t x).2.1) :
    let G := map r m sx sy b g t
    ContDiffAt ℝ ∞ G x ∧
      ∀ v w, portForm 3 (fderiv ℝ G x v) (fderiv ℝ G x w) =
        -m * can v.1 w.1 + Pair.area v.2 w.2 := by
  have h := ht (b x.1.1).2 pos
  unfold map
  dsimp only
  constructor
  · cd [hb.smooth, hg.smooth, h]
  intro v w
  fd [hb.smooth, hg.smooth, h]
  simp only [port_area, Pair.area_apply, hb.diag, can, dot]
  have s := hg.symm x.1.1 v.1.1 w.1.1
  unfold dot at s
  vector [s, hx, hy]

lemma gate_at {k bulb : ℝ} {f}
    (hx : sx ≠ 0) (hy : sy ≠ 0) (hb : Base sx sy b) (hg : Gradient g)
    (ht : Shear t) (hf : Encode k f) (hn : bulb ^ 2 = -(m * k)) (x : StateN) :
    let G := map r m sx sy b g t
    let F (x : StateN) := (f x.1, bulb • x.2)
    0 < (G (F x)).2.1 → GateAt (-(m * k)) (G ∘ F) x := by
  intro G F pos
  obtain ⟨cg, form⟩ := map_at r m sx sy b g t hx hy hb hg ht (F x) pos
  have cf : ContDiffAt ℝ ∞ F x := by unfold F; cd [hf.smooth]
  refine ⟨?_, cg.comp x cf, ?_⟩
  · simp only [Function.comp_apply, F, smul_neg]
    rfl
  · rw [fderiv_comp _ (cg.differentiableAt (by decide)) (cf.differentiableAt (by decide))]
    intro v w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, form]
    change _ = -(m * k) * (Dimer.area v.1 w.1 + Pair.area v.2 w.2)
    unfold F
    fd [hf.smooth]
    simp only [hf.area, Pair.area_apply]
    vector [hn]

/-! Checking the pieces directly in their transferred formulas. -/

variable [World] (S : Scene)

omit [World] in
lemma area (x y : State) :
    Dimer.area x y = Pair.area x.1 y.1 + Pair.area x.2 y.2 := rfl

lemma encode : st Encode (S.t.ρ ^ (3 : ℕ)) (pack (S.enc true)) := by
  transfer [show signQ true = 1 from rfl]
  intro s
  rw [s]
  constructor
  · cd
  intro x v w
  fd
  simp only [area, Pair.area_apply, can, dot]
  vector

lemma base : st Base S.sx S.sy (pack (S.seat true)) := by
  unfold Scene.sx Scene.sy
  transfer
  constructor
  · cd
  intro x v
  fd
  vector

lemma gradient : st Gradient (pack (S.t.shift.val true)) := by
  transfer
  constructor
  · cd
  intro x v w
  fd
  unfold dot
  vector

lemma shear (h : S.Valid) : st Shear (pack (S.c.turn S.short.k)) := by
  transfer [h.focus.par]
  intro hpar
  rw [hpar]
  intro y pos
  have hf := Wind.contDiffAt_phase (k := ∞) contDiffAt_const contDiffAt_id h.setup.par_pos pos
  exact hf.neg.sub contDiffAt_const

end Geometry

variable [World] {S : Scene}

lemma gate_at (h : S.Valid) (x : Ul StateN) (pos : 0 < (S.gate true x).snd.fst) :
    st GateAt S.factor (pack (S.gate true)) x := by
  have hx : S.sx ≠ 0 := h.sx.2.ne_zero (S.s.pos _).ne'
  have hy : S.sy ≠ 0 := h.sy.2.ne_zero (S.s.pos _).ne'
  have hn := h.bulb_sq
  unfold factor at hn ⊢
  transfer [hx, hy, Geometry.base S, Geometry.gradient S, Geometry.shear S h,
    Geometry.encode S, hn, pos]
  rename_i i
  intro sx₀ sy₀ base grad shear enc bulb hpos
  exact Geometry.gate_at (S.refShort.rep i) _ _ _ _ _ _ sx₀ sy₀ base grad shear enc bulb _ hpos

/-! ## Positioning the cut in the short wind -/

variable {q : D.Job} {K : Ul ℝ} {w : Ul Coat}

def front (S : Scene) := pack (S.gate true)

namespace Input

variable (h : Input S q K w)
include h

lemma front_app (x) : front S x = S.gate true x :=
  ((h.safe_board true).diff (x := 0) (show un _ ≼⟦S.g⟧ _ from by tide)).internal.pack_apply x

lemma front_inj : ∀ x y, front S x = front S y → x = y := by
  intro x y
  rw [h.front_app, h.front_app]
  exact fun e => (h.ungate_gate true x).symm.trans
    ((congrArg (S.ungate true) e).trans (h.ungate_gate true y))

end Input

def phase (S : Scene) := S.c.Wj S.c.base

def seam (S : Scene) : Ul Dock := pair 0 (pair 0 (phase S))

namespace Input

variable (h : Input S q K w)
include h

lemma dst : un (S.c.dst S.c.point - seam S) ≺⟦⊥⟧ 1 := by
  rw [Focus.point, (h.focus.planar .nrefl).2]
  simp only [dock, Cal.base, Cal.outGrad, seam, phase, fst_pair, snd_pair]
  apply Gauge.LT.npair _ .nrefl
  rw [sub_zero]
  exact (.vpair (.vpair (by change un (0 : Ul ℝ) ≺⟦⊥⟧ _; trop) h.focus.center.vnorm) (by trop))

/-- The wider tube used for the chart fits over positive binding, with
pre-wind label infinitesimally close to one seam label. -/
lemma gate_cover {x z} (hx : ByPlane S 6000 x z) :
    let y := st Coat.put w x
    0 < (S.gate true y).snd.fst ∧ un (S.gate true y - seam S) ≺⟦⊥⟧ 1 := by
  let y := st Coat.put w x
  let y₀ := st Coat.put w (up z)
  have bound : un y₀ ≼⟦S.g⟧ S.s (-6) :=
    ((h.coat.put (up_finite hx.finite)).val.mono bot_le).trans
      (by rw [← S.s.zero]; exact h.small.le (by decide))
  have near := h.put_near hx (by decide)
  obtain ⟨dom, lip⟩ := (h.safe_board true).lip bound (near.trans_lt (h.small.lt (by decide)))
  refine ⟨(h.gate_fits true dom).pos h.spool_short, ?_⟩
  have lip' : un (S.gate true y - S.gate true y₀) ≺⟦S.g⟧ 1 :=
    lip.trans_lt (by tide [near, h.small.tiny] unfolding [y, y₀])
  have seam₀ : un (S.gate true y₀ - S.c.dst S.c.point) ≺⟦S.g⟧ 1 := by
    unfold y₀
    rw [h.put_up]
    exact h.plane.pier (h.e_finite hx.finite)
  exact ((lip'.ntrans seam₀).mono bot_le).ntrans h.dst

lemma patch {η : ℝ} (hη : 0 < η) {x z} (hx : ByPlane S 6000 x z) :
    let y := st Coat.put w x
    st GateAt S.factor (front S) y ∧ front S y ∈ st Deck.patch (phase S) (st η) := by
  intro y
  obtain ⟨pos, close⟩ := h.gate_cover hx
  refine ⟨gate_at h.toValid y pos, ?_⟩
  have hη' : 0 < st η := by transfer; exact hη
  rw [← h.front_app] at pos close
  have lt : un (front S y - seam S) < st η := by tide [close, hη'] unfolding [y]
  change 0 < (front S y).snd.fst at pos
  unfold seam at lt
  transfer [pos, lt]
  exact fun p d => ⟨Metric.mem_ball.mpr (by rwa [dist_eq_norm]), p⟩

end Input

def Sound (T : Setup) (u : ℝ) (d : Deck) (A : Set Dock) : Prop :=
  A.InjOn d.chart ∧ ∀ x ∈ A, d.At T u x

namespace Input

variable (h : Input S q K w)
include h

lemma deck (he : EpochAPI) (hd : DeckSpec) :
    ∃ η : ℝ, 0 < η ∧ ∃ d, st (Sound S.T) S.t.u d (st Deck.patch (phase S) (st η)) := by
  obtain ⟨η, hp, supply⟩ := hd he S.T h.setup h.mass h.energy h.para
  refine ⟨η, hp, ?_⟩
  have n : un (S.t.u - st 1) ≺⟦⊥⟧ 1 := h.near_spin.vnorm
  transfer [near_mem supply n]
  exact fun g => g _

/-! ## To sea -/

lemma after_eq (y) : st (after S.T) S.short.k y = (S.gust S.short).f y := by
  simp only [gust, Cal.turn, h.wind_eq]
  transfer
  rfl

lemma after_gate (y) :
    st (after S.T) S.short.k (front S y) = (S.launch true).f y := by
  rw [h.front_app, h.after_eq]
  rfl

lemma trip :
    ∃ fee, ∀ y, (S.tack true).dom y →
      st (Trip S.T) S.t.u S.short.k (front S) (direct S) fee y := by
  obtain ⟨f, _, t⟩ := h.tickets true
  have dom := (h.plane.runs (x := 0) (by trop)).dom
  obtain ⟨fee, rfl⟩ := (t _ dom).2.2.2.1.internal
  refine ⟨fee, ?_⟩
  intro y hy
  obtain ⟨_, sail, _, hf, _⟩ := t y hy
  rw [← h.front_app, ← h.after_gate, ← h.direct_app] at sail
  have c := ((h.safe_tack true).diff hy).cts
  rw [← h.direct_app] at c
  transfer [sail, hf.cont, c.cont]
  exact fun s f t => ⟨s, f, t⟩

/-! ## Assembling the kit -/

lemma product (he : EpochAPI) (hd : DeckSpec) (low) :
    ∃ p, st (Product S.T q low S.e) K S.θ S.t.u S.short.k (front S) p := by
  obtain ⟨b, hb⟩ := h.adapted low
  obtain ⟨η, hη, d, sound⟩ := h.deck he hd
  obtain ⟨fee, ticket⟩ := h.trip
  have trip := fun x hx => ticket _ (h.dom (hb.src x hx))
  have cover : ∀ x ∈ st Bands.cover b,
      st GateAt S.factor (front S) (st Coat.put w x) ∧
        front S (st Coat.put w x) ∈ st Deck.patch (phase S) (st η) :=
    fun x hx => (hb.cover x hx).elim fun _ hz => h.patch hη hz
  have ok : st (Kit.Ok S.T q low S.e) K S.θ S.t.u
      (st Kit.mk w (direct S) b S.short.k (front S) S.factor d
        (st Deck.patch (phase S) (st η)) fee) := by
    transfer [h.coat.valid, hb.fit, h.factor_pos, h.front_inj, sound, cover,
      trip, hb.maps, h.anchor, h.bounds low]
    intro coat bands pos inj patch cover trip maps anchor bounds
    exact ⟨he, h.setup, h.mass, h.energy, h.ok, coat, bands, pos, fun _ _ => inj _ _,
      patch.1, patch.2, cover, trip, fun x => maps x, anchor, bounds⟩
  transfer [ok]
  exact fun ok => ok.build

/-- For reverse access, the label after winding at a reversed planar
station is the reversed label before winding. -/
lemma reverse (y) : S.castOff false (st turn y) = uback (front S (pair y 0)) := by
  rw [castOff, S.launch_eq, h.front_app, S.gate_plane, ← swapState_eq]
  change S.post (!true) (S.enc (!true) _) = _
  rw [S.swap_enc, h.post_reversed]

lemma via_eq (b) (x) : S.castOff (!b) (st (S.start q b) x) =
    st (via S.T q S.e b) S.short.k (front S) x := by
  cases b
  · rw [castOff, Bool.not_false, ← h.after_gate]
    transfer
    rfl
  · have e : st (S.start q true) x = st turn (st (S.e ∘ q.model.target true) x) := by
      transfer; rfl
    rw [Bool.not_true, e, h.reverse]
    transfer
    rfl

lemma funded (he : EpochAPI) (hd : DeckSpec) (low) : ∃ p, S.Funded q low K p := by
  obtain ⟨p, hp⟩ := h.product he hd low
  refine ⟨p, ?_, fun b => ?_⟩
  · transfer [hp]
    exact fun h => h.1
  obtain ⟨fee, hf⟩ : ∃ fee : Ul (PC 2 → Pair), ∀ x ∈ st q.model.box,
      S.receipts b (st (Plate.here S.T b) S.t.u p x) .past
          (st (via S.T q S.e b) S.short.k (front S) x) (fee x) ∧
        st (ContinuousAt (X := PC 2) (Y := Pair)) fee x := by
    transfer [hp]
    exact fun h => h.2 b
  refine ⟨fee, ?_⟩
  intro x hx
  rw [h.via_eq]
  exact ⟨(hf x hx).1, internal_app fee, by rw [pack_app]; exact (hf x hx).2⟩

end Input
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Forge

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

/-- Compact dimer implementation, including the spatial estimates and
receipts (not yet the access passages). -/
public theorem compactSpec : CompactSpec := by
  intro he hd hc _ S q K hp hon low
  obtain ⟨w, hw⟩ := hc S hp.toValid
  exact (show Forge.Input S q K w from ⟨hp, hon, hw⟩).funded he hd low

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer
