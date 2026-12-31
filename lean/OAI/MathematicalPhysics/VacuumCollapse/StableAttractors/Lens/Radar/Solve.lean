module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Torsion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Wash
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.NodeEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Weigh
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor

/-!
# The two retarded operators and the acceptance game (L4–5)

Full Q (the `Robust.Q` with B.full) uses the principal coefficient
of P, while Q₀ has no fast oscillation and is exactly optical. We
collect coefficient estimates and use the Morawetz estimates for
both operators. We also prove a second-difference bound for the
Q₀ inverse via rotation commutation.

Core of the acceptance argument: the section on acceptance rules.
We accept the large class B (`Game.echo`) using parity twice, then
start the game proper (`Game.start`). We show the matching criterion
suffices to keep going and win (`Game.play`), splitting into two
radial bands.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar

set_option autoImplicit false

noncomputable section

open scoped Est Price

open ER
open scoped Accelerate FastAdditive Fly Weigh
set_option synthInstance.maxSize 512
open Corner (rad)
open Robust (Weak Princip principal flat Ret RP stop sol)
open Topology
open Filter hiding principal
open scoped Real

/-! ## Two-operator splitting -/

def act (a : Pt → EndMat) (u : TenF) (x : Pt) := mulV (a x) (u x)

lemma act_sub (a : Pt → EndMat) (u v : TenF) :
    act a (u-v) = act a u - act a v :=
  funext fun _ => mulV_sub ..

lemma act_both (l : ℝ) (a : Pt → EndMat) (u : TenF) :
    both l (act a u) = act a (gap l u) + act (both l a) (slide l u) := by
  funext x
  simp only [both_apply, gap_apply, act, Pi.add_apply, slide, Function.comp_apply,
    mulV_sub, add_mulV, ← add_assoc, sub_add_cancel]

section
variable (k : ℝ) (R : Pt → Op)

def dg (x : Pt) := k⁻¹ ^ 2 • (R x).2.2

/-- Drift error after taking more of the operator into divergence. -/
def delta (x : Pt) (j : Fin 4) : EndMat :=
  k⁻¹ • (R x).2.1 j - (∑ i, pd i (dg k R) x i j) • eye

/-- Adjusted potential, if the drift too is placed in divergence. -/
def potential (x : Pt) : EndMat :=
  (R x).1 - ∑ i, pd i (delta k R) x i

end

namespace Plate
variable (B : Plate)

/-- Principal coefficient of P. -/
def full (k : ℝ) (x : Pt) := B.W.G x + dg k B.rest x

/-- Raw potential. -/
def V (x : Pt) : EndMat := (B.rest x).1

def driftError (k : ℝ) (u : TenF) (x : Pt) :=
  ∑ i, mulV (delta k B.rest x i) (pd i u x)

/-- This will be `P-Q`. -/
def error (k : ℝ) (u : TenF) := act B.V u + B.driftError k u

def flux (k : ℝ) (u : TenF) (x : Pt) (i : Fin 4) : Val :=
  mulV (delta k B.rest x i) (u x)

end Plate

namespace PlateOK
open scoped ER.Tensor PD

variable {M : ℝ} {B : Plate} (h : PlateOK M B)
include h

lemma smooth_V : Smooth B.V := by
  intro; unfold Plate.V; est [h.smooth_rest]

lemma smooth_dg (k : ℝ) : Smooth (dg k B.rest) := by
  intro; unfold dg; est [h.smooth_rest]

lemma smooth_full (k : ℝ) : Smooth (B.full k) :=
  fun x => (h.smooth_G x).add (h.smooth_dg k x)

lemma smooth_delta (k : ℝ) : Smooth (delta k B.rest) := by
  intro; unfold delta; est [h.smooth_rest, h.smooth_dg k]

lemma smooth_potential (k : ℝ) : Smooth (potential k B.rest) := by
  intro; unfold potential; est [h.smooth_rest, h.smooth_delta k]

lemma pd_full (k : ℝ) (i : Fin 4) (x : Pt) :
    pd i (B.full k) x = pd i B.W.G x + pd i (dg k B.rest) x :=
  pd_add i ((h.smooth_G x).diff le_top) ((h.smooth_dg k x).diff le_top)

lemma split {u : TenF} (hu : Smooth u) (k : ℝ) :
    B.P k u = Robust.Q (B.full k) B.c u + B.error k u := by
  funext x
  rw [Plate.P, Pi.add_apply, Pi.add_apply, Plate.Q₀,
    Q_expand h.smooth_G _ hu, Q_expand (h.smooth_full k) _ hu]
  simp only [low, h.pd_full]
  ein_tensor [applyJet, Op.run, jet, grad4, hes4, principal, pds_cons, pds_nil, Plate.error, act,
    Plate.driftError, Plate.V, delta, Plate.full, dg, mulV, dotProduct]

lemma error_eq {u : TenF} (hu : Smooth u) (k : ℝ) :
    B.error k u = divergence (B.flux k u) + act (potential k B.rest) u := by
  funext x
  have hd := h.smooth_delta k
  unfold divergence Plate.flux mulV dotProduct
  pdiff
  ein_tensor [Plate.error, act, Plate.V, Plate.driftError, potential, mulV, dotProduct]

lemma both_potential (k : ℝ) :
    potential k (both k B.rest) = both k (potential k B.rest) := by
  have he : dg k (both k B.rest) = both k (dg k B.rest) := funext fun _ => smul_add ..
  have hd : delta k (both k B.rest) = both k (delta k B.rest) := by
    funext x j
    simp only [both_apply, Pi.add_apply, delta, he, pd_both k (h.smooth_dg k),
      Prod.snd_add, Prod.fst_add, Finset.sum_add_distrib, add_smul, smul_add]
    exact (sub_add_sub_comm ..).symm
  funext x
  simp only [both_apply, potential, hd, pd_both k (h.smooth_delta k),
    Pi.add_apply, Finset.sum_add_distrib, Prod.fst_add]
  exact (sub_add_sub_comm ..).symm

end PlateOK

/-! ## Coefficient estimates -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Scale}
local notation "k" => (K.val)
local notation "ε" => (a K.val)

section
variable {R : ℋ (Pt → Op)} {s : ℋ ℝ} {x : ℋ Pt}
  (h : K.g.Sym ⊤ R x (fun _ => K.val) (s * K.val / rho K.val x))

include h

lemma sym_dg :
    K.g.Sym ⊤ (dg k R) x (fun _ => k) (s / k / rho k x) := by
  unfold dg
  est; weigh

lemma sym_delta :
    K.g.Sym ⊤ (delta k R) x (fun _ => k) (s / rho k x) := by
  unfold delta
  est [sym_dg h] <;> weigh

lemma dom_potential :
    K.g.Dom (potential k R x) (s * k / rho k x) := by
  unfold potential
  est [h.val, (sym_delta h).iso_grad4.val]
  weigh

end

namespace Table
variable {M : ℝ} {B : ℋ Plate} (t : Table K M B)
include t

lemma rest (x : ℋ Pt) :
    K.g.Sym ⊤ B.rest x (fun _ => k) (ε * k / rho k x) :=
  ((t.slow x).con_fast.mono (by weigh)).add (t.fast x)

lemma V (x : ℋ Pt) : K.g.Dom (B.V x) (ε * k / rho k x) :=
  (t.rest x).val.fst

lemma both_rest (x : ℋ Pt) :
    K.g.Sym ⊤ (both k B.rest) x (fun _ => k) (ε ^ 2 * k / rho k x) := by
  have hb := (t.slow (back k x)).con_fast
  simp only [rho_back] at hb
  simp only [Plate.rest, both_add]
  exact ((t.slow x).con_fast.add (sym_slide hb)).add ((t.parity x).mono (by weigh [radial K x]))

lemma both_V (x : ℋ Pt) :
    K.g.Dom (both k B.V x) (ε ^ 2 * k / rho k x * err k x) := by
  have hb := t.slow0 (back k x)
  simp only [err, rho_back] at hb
  change K.g.Dom ((both k (B.S + B.H)) x).1 _
  simp only [both_add, Prod.fst_add]
  exact ((t.slow0 x).add hb).add (t.parity x).val.fst

lemma V_approx (x : ℋ Pt) (v : ℋ Val) :
    K.g.Dom (mulV (B.V x) v - B.leading k x v)
      (ε * k / rho k x * err k x * ‖v‖) := by
  have hv : K.g.Dom v ‖v‖ := by weigh
  simp only [Plate.V, Plate.rest, Pi.add_apply, Prod.fst_add, add_mulV, add_sub_assoc]
  exact ((dom_mulV (t.slow0 x) hv).trans (by weigh)).add (t.leading x v)

lemma potential_size (x : ℋ Pt) :
    K.g.Dom (potential k B.rest x) (ε * k / rho k x) :=
  dom_potential (t.rest x)

lemma both_potential (x : ℋ Pt) :
    K.g.Dom (both k (potential k B.rest) x) (ε ^ 2 * k / rho k x) := by
  apply (dom_potential (t.both_rest x)).congr
  evt [t.ok] with o
  rw [o.both_potential]

lemma gap_slow (x : ℋ Pt) :
    K.g.Dom (gap k B.S x) (ε ^ 2 / rho k x) :=
  (con_gap k (s := fun r => ε ^ 2 * k / r) t.slow x).val.trans (by weigh)

/-! ## Verification of energy hypotheses -/

lemma goodDrift : Robust.GoodDrift K B.c where
  smooth := t.ok.mono (·.smooth_c.contDiff)
  bounds x := (t.drift x).val
  deriv i x := ((t.drift x).con_grad.val.coord i).trans (by weigh [R_share K x])

lemma good : Robust.GoodG K B.W.G where
  basic := by
    evt [t.ok] with o
    refine ⟨o.smooth_G.contDiff, G_symm _, fun x => ?_⟩
    exact (o.small x).flat.trans (by norm_num)
  bounds := by
    refine ⟨1/4, by norm_num, fun x => ⟨(t.G_dev x).val.trans ?_, fun i =>
      ((t.dG x).val.coord i).trans ?_⟩⟩ <;> weigh [R_share K x]

lemma full_diff (x : ℋ Pt) :
    K.g.Dom (B.full k x - B.W.G x) (ε / k / Robust.R k x) := by
  simp only [Plate.full, add_sub_cancel_left]
  exact (sym_dg (t.rest x)).val.trans (by weigh [R_share K x])

lemma good_full : Robust.GoodG K (B.full k) where
  basic := by
    have hb : Ev (∀ x, ‖B.full k x - B.W.G x‖ ≤ 1 / 200) :=
      Ev.forall_iff.mpr fun x => by weigh [t.full_diff x, radial K x, R_share K x]
    evt [t.ok, hb] with o hb
    refine ⟨(o.smooth_full k).contDiff, ?_, ?_⟩
    · intro x i j
      simp only [Plate.full, dg, Pi.add_apply, Pi.smul_apply]
      rw [G_symm _ x i j, o.symm x i j]
    · intro x
      exact (norm_sub_le_norm_sub_add_norm_sub _ (B.W.G x) _).trans
        ((add_le_add (hb x) (o.small x).flat).trans (by norm_num))
  bounds := by
    refine ⟨1/8, by norm_num, fun x => ⟨?_, fun i => ?_⟩⟩
    · apply reshape
      · evt []
        exact add_sub_right_comm (B.W.G x) (dg k B.rest x) flat
      refine ((t.G_dev x).val.trans ?_).add ?_
      · weigh [R_share K x]
      · weigh [R_share K x, radial K x, (sym_dg (t.rest x)).val]
    · apply reshape
      · evt [t.ok] with o
        exact o.pd_full ..
      refine (((t.dG x).val.coord i).trans ?_).add ?_
      · weigh [R_share K x]
      · have hd := dom_pd (sym_dg (t.rest x)).iso_grad4.val i
        change ordinary.Dom (pd i (dg k B.rest) x) _
        weigh [R_share K x, hd]

end Table

/-! ## Past conditions and stopping -/

lemma Test.RP {M : ℝ} {τ : ScalF} {u : Pt → E} (hu : Test τ u)
    (hc : ClockOK M τ) : RP (-M - 1) u := by
  intro x hx
  apply hu.van
  price! only [hx, hc.shift x]

lemma Test.of_propagates {M : ℝ} {τ : ScalF} {u f : Pt → E} (hf : Test τ f)
    (hc : ClockOK M τ) (hu : Cpt u) (hp : Robust.Propagates u f) : Test τ u := by
  refine make hu hc.continuous fun x hx => hp x fun y hy => hf.van ?_
  apply lt_of_le_of_lt (hc.mono ?_) hx
  have ht := (norm_nonneg _).trans hy
  rw [← X.cons_tail (x - y), X.norm_cons]
  refine max_le ?_ hy
  rw [Pi.sub_apply]; price! only [ht]

lemma back_time (r : ℝ) (hr : 0 ≤ r) (x : Pt) : back r x 0 ≤ x 0 := by
  rw [back, Pi.sub_apply, X.cons_zero]; exact sub_le_self _ (by positivity)

def fade (b : ℝ) (x : Pt) := Real.smoothTransition (b + 1 - x 0)

lemma smooth_fade (b) : Smooth (fade b) :=
  smooth_of (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma Test.finish {τ : ScalF} {u : Pt → E} (hu : Test τ u) (b) : Test τ (stop b u) :=
  hu.smul (smooth_fade b)

lemma stop_at (u : Pt → E) {b : ℝ} {x : Pt} (hx : x 0 ≤ b) :
    stop b u x = u x := by
  rw [stop, Real.smoothTransition.one_of_one_le (by price! only [hx]), one_smul]

lemma stop_eq (u : Pt → E) {b : ℝ} {x : Pt} (hx : x 0 < b) :
    stop b u =ᶠ[𝓝 x] u := by
  exact ((continuous_apply _).continuousAt.eventually (gt_mem_nhds hx)).mono
    fun _ hy => stop_at _ hy.le

lemma stop_sub (b : ℝ) (u v : Pt → E) :
    stop b (u-v) = stop b u - stop b v :=
  funext fun _ => smul_sub ..

lemma Q_congr {G : Princip} (hG : Smooth G) (c : Robust.Drift IdS)
    {u v : TenF} (hu : Smooth u) (hv : Smooth v) {x}
    (h : u =ᶠ[𝓝 x] v) : Robust.Q G c u x = Robust.Q G c v x := by
  rw [Q_expand hG c hu, Q_expand hG c hv]
  exact wave_congr G (low G c) h

lemma turn_stop {u : Pt → E} (hu : Smooth u) (b : ℝ) (m) :
    turn m (stop b u) = stop b (turn m u) := by
  funext x
  have he : turn m (fade b) x = 0 := by
    apply turn_time_only (φ := fun t => Real.smoothTransition (b + 1 - t))
    exact (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _
      |>.comp _ (by fun_prop)
  exact (turn_smul m ((smooth_fade b x).lower le_top) ((hu x).lower le_top)).trans (by
    rw [he, zero_smul, zero_add]; rfl)

/-! ## Retarded responses -/

/-- Data before stopping (solve through a later time). -/
structure Prelude (M : ℝ) (B : Plate) (G : Princip) (f u : TenF) : Prop where
  test : Test B.tau u
  through (x : Pt) : x 0 ≤ M + 6 → Robust.Q G B.c u x = f x

variable (K) in
/-- Stopped retarded solution and estimates. -/
structure Response (M : ℝ) (B : ℋ Plate) (G : ℋ Princip) (r s : ℋ ℝ)
    (f u : ℋ TenF) : Prop where
  test : Ev (Test B.tau u)
  through : Ev (∀ x : Pt, x 0 ≤ M + 3 → Robust.Q G B.c u x = f x)
  energy : ZB K u r
  small : XB K u s
  raw : ∃ v : ℋ TenF, Ev (Prelude M B G f v) ∧ Ev (stop (M+4) v = u)

variable {M : ℝ} {B : ℋ Plate} {G : ℋ Princip} {f u w : ℋ TenF} {r s : ℋ ℝ}

namespace Table
variable (t : Table K M B)
include t

lemma ret (h : Ev (Prelude M B G f u)) :
    Ev (Ret G B.c (-M - 1) (M+4+1) u f) := by
  evt [h, t.ok] with h o
  exact ⟨h.test.toCpt, h.test.RP o.clock, fun x hx => h.through x (by price only [hx])⟩

lemma response (good : Robust.GoodG K G) (hf : Ev (Test B.tau f))
    (hd : DB K f r) (hw : Weak K f s) :
    ∃ u : ℋ TenF, Response K M B G r s f u := by
  let v : ℋ TenF := sol G B.c (M+6) f
  have hv : Ev (Prelude M B G f v) := by
    evt [good.basic, t.ok, hf] with g o hf
    obtain ⟨hr, hp⟩ := Robust.sol_spec g o.smooth_c.contDiff (M+6) hf.toCpt
    have he := hr _ (hf.RP o.clock)
    exact ⟨hf.of_propagates o.clock he.cpt hp, he.eqn⟩
  have ht : Ev (Test B.tau (stop (M+4) v)) :=
    hv.mono fun h => h.test.finish _
  refine ⟨_, ht, ?_, ?_, ?_, v, hv, Ev.all rfl⟩
  · evt [good.basic, hv, ht] with g hv ht
    intro x hx
    rw [Q_congr (smooth_of g.smooth) _ ht.reg hv.test.reg (stop_eq v (by price only [hx]))]
    exact hv.through x (by price only [hx])
  · apply ZB.of_Z (compact ht)
    exact (Robust.ret_energy good t.goodDrift (t.ret hv) (compact hf)).trans hd.norm
  · apply XB.of_X (compact ht)
    exact Robust.ret_dual good t.goodDrift (t.ret hv) (compact hf) hw

lemma compare (hf : Ev (Test B.tau f)) (hd : DB K f r)
    (hu : Response K M B (B.full k) r s f u)
    (hw : Response K M B B.W.G r s f w) :
    XB K (u-w) (ε / k * r) := by
  apply XB.of_X (compact (test_sub hu.test hw.test))
  obtain ⟨u', hu', eu⟩ := hu.raw
  obtain ⟨w', hw', ew⟩ := hw.raw
  apply reshape
  · evt [eu, ew]
    rw [← eu, ← ew, ← stop_sub]
  exact (Robust.ret_resolvent t.good_full t.good t.goodDrift (t.ret hu') (t.ret hw')
    (compact hf) t.full_diff).trans (Gauge.Dom.refl.mul hd.norm)

end Table

/-! ## Coupling to rotations

For Q₀ we also have energy control of first rotations if the
rotated forcing has a D bound (`Table.turn_energy`). Indeed
the array with rotations satisfies the wave equation up to
pointwise errors still admissible in the Morawetz estimate,
by the commutator analysis in Torsion. We use just the estimate
on gradients.
-/

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma principal_clm (A : E →L[ℝ] F) (g : Princip) {v : Pt → E} {x}
    (hv : CAt 2 v x) :
    principal g (fun y => A (v y)) x = A (principal g v x) := by
  simp only [principal, pds_clm A [_, _] hv, map_sum, map_smul]

lemma Test.coord {τ} {ι : Type} [Fintype ι] {v : Pt → ι → E} (hv : Test τ v) (i : ι) :
    Test τ (fun y => v y i) :=
  hv.point_of (by intro; est [hv.reg]) fun _ h => congrFun h i

lemma grad_clm_bound {g : Gauge} (A : E →L[ℝ] F) {v : ℋ (Pt → E)}
    {x : ℋ Pt} (hv : Ev (Smooth v)) (h : g.Dom (grad4 v x) r) :
    g.Dom (grad4 (fun y => A (v y)) x) r := by
  refine .pi fun i => ?_
  apply reshape
  · evt [hv]
    exact pd_clm i A ((hv x).diff le_top)
  exact (h.coord i).clm A

end

/-- Tines of the pinion, i.e. components of the array `(u, Ωu)`. -/
def tine (u : TenF) : Option Rot → TenF
  | none => u
  | some m => turn m u

abbrev Hub := Option Rot × IdS → ℝ

/-- Flattened array satisfying a coupled wave system. -/
def pinion (u : TenF) (x : Pt) : Hub := fun p => tine u p.1 x p.2

def slot (p : Option Rot) : Hub →L[ℝ] Val :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (p, j)

lemma Test.pinion_test {τ} {u : TenF} (hu : Test τ u) : Test τ (pinion u) := by
  apply array
  rintro (⟨_ | m, j⟩)
  · exact hu.coord j
  · exact (hu.turn_right m).coord j

lemma DB.pinion_bound (h : DB K f r) (ht : ∀ m, DB K (turn m f) r) :
    DB K (pinion f) r := by
  apply Size.tuple
  rintro (⟨_ | m, j⟩)
  · exact Size.coord h j
  · exact Size.coord (ht m) j

namespace Table
variable (t : Table K M B)
include t

lemma pinion_point {x : ℋ Pt} (hu : Ev (Test B.tau u))
    (he : Ev (B.Q₀ u =ᶠ[𝓝 x] f))
    (hf : ordinary.Dom (pinion f x) r)
    (hd : ordinary.Dom (grad4 (pinion u) x) s)
    (hs : ordinary.Dom ((1 + ε / rho k x) * s) r) :
    ordinary.Dom (principal B.W.G (pinion u) x) r := by
  have hw : Ev (Smooth (pinion u)) := hu.mono fun h => h.pinion_test.reg
  have h₀ : ordinary.Dom (grad4 u x) s := grad_clm_bound (slot none) hw hd
  suffices ∀ p, ordinary.Dom (slot p (principal B.W.G (pinion u) x)) r from
    .pi fun i => (this i.1).coord i.2
  intro p
  apply reshape
  · evt [hw]
    exact (principal_clm _ _ ((hw x).lower le_top)).symm
  cases p with
  | none =>
    refine t.principal_bound (regular hu) ?_ h₀ hs
    apply reshape
    · evt [he]; exact he.self_of_nhds
    exact hf.clm (slot none)
  | some m =>
    refine t.principal_turn_bound m (regular hu) ?_ h₀
      (fun n => grad_clm_bound (slot (some n)) hw hd) hs
    apply reshape
    · evt [he]; exact turn_congr m he
    exact hf.clm (slot (some m))

lemma wave_bound (hu : Ev (Prelude M B B.W.G f u)) :
    Robust.WaveBound K B.W.G (pinion u) (pinion f) (M + 4 + 1) := by
  refine ⟨1/4, by norm_num, fun x hx => ?_⟩
  let d : ℋ ℝ := ∑ i, ‖pd i (pinion u) x‖
  have hn : Ev (0 ≤ d) := Ev.all (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  apply t.pinion_point (s := d) (hu.mono (·.test))
  · evt [hu, hx]
    have h : x 0 < M + 6 := by price! only [hx]
    filter_upwards [(continuous_apply _).continuousAt.eventually (gt_mem_nhds h)]
      with y hy using hu.through y (le_of_lt hy)
  · weigh! [R_share K x, hn]
  · exact .pi fun i => .of_le (by
      evt [hn]
      rw [abs_of_nonneg hn]
      exact Finset.single_le_sum (f := fun j => ‖pd j (pinion u) x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  · weigh! [R_share K x, hn]

lemma pinion_energy (hu : Ev (Prelude M B B.W.G f u)) (hf : Ev (Test B.tau f))
    (hd : DB K (pinion f) r) :
    ZB K (stop (M+4) (pinion u)) r := by
  have hw : Ev (Test B.tau (pinion u)) := hu.mono fun h => h.test.pinion_test
  apply ZB.of_Z (hw.mono fun h => (h.finish _).toCpt)
  refine (Robust.morawetz (a := -M - 1) t.good (compact hw) ?_ ?_ (t.wave_bound hu)).trans hd.norm
  · evt [hw, t.ok] with hw o
    exact hw.RP o.clock
  · evt [hf]
    exact ⟨hf.pinion_test.smooth.continuous, hf.pinion_test.supp⟩

lemma turn_energy (hu : Response K M B B.W.G r s f u)
    {z : ℋ ℝ} (hf : Ev (Test B.tau f)) (hd : DB K f z)
    (ht : ∀ m, DB K (turn m f) z) (m) :
    XB K (grad4 (turn m u)) z := by
  obtain ⟨w, hw, e⟩ := hu.raw
  have ha := t.pinion_energy hw hf (hd.pinion_bound ht)
  have hm : Ev (Smooth (stop (M+4) (pinion w))) :=
    hw.mono fun h => (h.test.pinion_test.finish _).reg
  have he : Ev (turn m u = fun x => slot (some m) (stop (M+4) (pinion w) x)) := by
    evt [hw, e]
    rw [← e, turn_stop hw.test.reg]
    rfl
  filter_upwards [ha.grad] with p hp
  apply reshape
  · evt [he]; rw [he]
  exact grad_clm_bound _ hm hp

end Table

/-! ## Gap estimate

For class B (`Echo`), the forcing difference has energy better by a
factor ε; transfer this to the Q₀ solution by commuting. To invoke
the Morawetz bound a second time, we stop the solution at an earlier
time (still safely past the lens). Then we take differences once more
and use FTC.
-/

lemma XB.turn_grad {u : ℋ (Pt → E)} (hu : Ev (Smooth u)) (m)
    (h : XB K (grad4 u) r) (ht : XB K (grad4 (turn m u)) r) :
    XB K (turn m (grad4 u)) r := by
  filter_upwards [h, ht] with z h ht
  exact dom_turn_grad m (hu.mono fun u => (u z.x).lower le_top) h ht

namespace Table
variable (t : Table K M B)
include t

/-- Cost of commuting the half-period shift. -/
lemma gap_bound (hu : Ev (Smooth u)) (hd : XB K (grad4 u) r)
    (ht : ∀ m, XB K (turn m (grad4 u)) r) :
    DB K (gap k (B.Q₀ u) - B.Q₀ (gap k u)) (k⁻¹ * r) := by
  have h : ∀ᶠ z in cell K, ∀ m, K.g.Dom (turn m (grad4 u) (back k z.x)) (r / rho k z.x * z.b) :=
    eventually_all.mpr fun m => (ht m).slide
  filter_upwards [hd.slide, h] with z hd h
  change K.g.Dom (grad4 u (back k z.x)) _ at hd
  apply reshape
  · evt [t.ok, hu] with ok hu
    exact ok.gap_comm k hu z.x
  unfold touch
  est [Gauge.Dom.of_ordinary (G := K.g) (t.gap_W z.x),
    Gauge.Dom.of_ordinary (G := K.g) (t.gap_low z.x)]
  weigh [radial K z.x]

lemma gap_test {v : ℋ (Pt → E)} (h : Ev (Test B.tau v)) :
    Ev (Test B.tau (gap k v)) := by
  evt [h, t.ok] with h o
  exact h.gap_test o.clock K.pos.le

lemma Q₀_test (h : Ev (Test B.tau u)) : Ev (Test B.tau (B.Q₀ u)) := by
  evt [h, t.ok] with h o; exact h.operator o.smooth_G o.smooth_c

lemma gap_energy (hu : Response K M B B.W.G r s f u)
    {z b : ℋ ℝ} (hf : Ev (Test B.tau f))
    (hd : XB K (grad4 u) z)
    (ht : ∀ m, XB K (turn m (grad4 u)) z)
    (hb : K.g.Dom (k⁻¹ * z) b)
    (hg : DB K (gap k f) b) :
    ZB K (stop (M+2) (gap k u)) b := by
  let g : ℋ TenF := gap k f - (gap k (B.Q₀ u) - B.Q₀ (gap k u))
  have gd : DB K g b := Size.sub hg ((t.gap_bound (regular hu.test) hd ht).raise hb)
  have hv := t.gap_test hu.test
  have gc : Ev (Cpt g) :=
    compact (test_sub (t.gap_test hf)
      (test_sub (t.gap_test (t.Q₀_test hu.test)) (t.Q₀_test hv)))
  have hr : Ev (Ret B.W.G B.c (-M-1) (M+2+1) (gap k u) g) := by
    evt [hv, hu.through, t.ok] with hv he o
    refine ⟨hv.toCpt, hv.RP o.clock, fun x hx => ?_⟩
    have hx' : x 0 ≤ M + 3 := by price only [hx]
    have hb' := le_trans (back_time k K.pos.le x) hx'
    simp only [g, Pi.sub_apply, gap_apply, Plate.Q₀, he _ hx', he _ hb', sub_sub_cancel]
  exact ZB.of_Z (hv.mono fun h => (h.finish _).toCpt)
    ((Robust.ret_energy t.good t.goodDrift hr gc).trans gd.norm)

/-- For Echo data: second difference after stopping the first
difference, agreeing through time `M`. -/
lemma second_gap {d : ℋ ℝ} (sd : Saving K d) (hf : Echo K B d f)
    (hu : Response K M B B.W.G (d/ε^2) (d*ε^2) f u) :
    ∃ v : ℋ TenF, Ev (Test B.tau v) ∧ XB K v (d * ε^3) ∧
      Ev (∀ x, x 0 ≤ M → gap k (gap k u) x = v x) := by
  have hm : K.g.Dom (d / ε^2) (1 / ε^2) := by weigh [sd]
  have ht := t.turn_energy hu hf.test (hf.bound.raise hm) hf.turn
  have hd := hu.energy.grad.raise hm
  have hg := t.gap_energy hu hf.test hd
    (fun m => hd.turn_grad (regular hu.test) m (ht m)) (by weigh [sd]) hf.gap
  have hv : Ev (Test B.tau (stop (M+2) (gap k u))) :=
    (t.gap_test hu.test).mono fun h => h.finish _
  refine ⟨_, t.gap_test hv, (hg.gap_X (regular hv)).raise (by weigh), ?_⟩
  evt []
  intro x hx
  have hx' : x 0 ≤ M + 2 := by price only [hx]
  have hb := le_trans (back_time k K.pos.le x) hx'
  rw [gap_apply k (gap k u), gap_apply k (stop (M+2) (gap k u)), stop_at _ hx', stop_at _ hb]

end Table

/-! ## Multiplication estimates -/

lemma act_bound {a : ℋ (Pt → EndMat)} (hu : XB K u r)
    (ha : ∀ x : ℋ Pt, K.g.Dom (a x) (s / rho k x)) :
    DB K (act a u) (r * s) := by
  filter_upwards [hu] with z hu
  exact (dom_mulV (ha z.x) hu).trans (by weigh)

namespace Table
variable (t : Table K M B)
include t

lemma test_error (hu : Ev (Test B.tau u)) : Ev (Test B.tau (B.error k u)) := by
  evt [hu, t.ok] with hu o
  exact (hu.matrix o.smooth_V).add (Test.sum fun i =>
    (hu.pd_right i).matrix (by intro; est [o.smooth_delta k]))

lemma test_V (hu : Ev (Test B.tau u)) : Ev (Test B.tau (act B.V u)) := by
  evt [hu, t.ok] with hu o; exact hu.matrix o.smooth_V

lemma test_potential (hu : Ev (Test B.tau u)) :
    Ev (Test B.tau (act (potential k B.rest) u)) := by
  evt [hu, t.ok] with hu o; exact hu.matrix (o.smooth_potential k)

lemma drift_cost (hu : ZB K u r) : DB K (B.driftError k u) (r * ε) := by
  filter_upwards [hu.grad] with z hu
  unfold Plate.driftError
  est [(sym_delta (t.rest z.x)).val]
  weigh

lemma flux_cost (hu : XB K u r) : DB K (B.flux k u) (r * ε) := by
  filter_upwards [hu] with z hu
  unfold Plate.flux
  est [(sym_delta (t.rest z.x)).val]
  weigh

lemma both_test (hu : Ev (Test B.tau u)) : Ev (Test B.tau (both k u)) := by
  evt [hu, t.ok] with hu o; exact hu.add (hu.slide_test o.clock K.pos.le)

end Table

/-! ## Acceptance rules -/

lemma weak_raise (h : Weak K f r) (hs : K.g.Dom r s) : Weak K f s :=
  fun v hv => (h v hv).trans (hs.mul .refl)

variable {d : ℋ ℝ} {acc : (ℋ TenF) → Prop}

/-- A response estimate useful for both classes A and B
(with sizes `b=d` and `b=d/ε` respectively). -/
lemma Response.error_cost {b : ℋ ℝ} (h : Response K M B G r s f u)
    (t : Table K M B) (hr : K.g.Dom (r * ε) b)
    (hs : K.g.Dom (s * (ε * k)) b) :
    DB K (B.error k u) b :=
  Size.add ((act_bound h.small t.V).raise hs) ((t.drift_cost h.energy).raise hr)

namespace Game

variable (g : Game K M B d acc)
include g

lemma agree (hu : acc u) (he : Ev (u = f)) : acc f :=
  g.near hu (by evt [he]; rw [he]; intro _ _; rfl)

lemma fill (hu : acc u) (h : acc (f-u)) : acc f :=
  g.agree (g.add h hu) (Ev.all (sub_add_cancel ..))

lemma replace (hf : Ev (Test B.tau f)) (hu : Ev (Test B.tau u))
    (h : acc u) (hd : DB K (f-u) d) : acc f :=
  g.fill h (g.discard (test_sub hf hu) hd)

lemma replace' (hf : Ev (Test B.tau f)) (hu : Ev (Test B.tau u))
    (h : acc u) (hd : DB K (u-f) d) : acc f :=
  g.agree (g.sub h (g.discard (test_sub hu hf) hd)) (Ev.all (sub_sub_cancel ..))

lemma parity (hs : acc (both k f)) (hd : acc (gap k f)) : acc f :=
  g.half (g.agree (g.add hs hd) (by evt []; exact add_add_sub_cancel ..))

/-- Accept a source by solving with the full principal matrix. -/
lemma full (hu : Response K M B (B.full k) r s f u) (hs : K.g.Dom r (k^2))
    (he : acc (B.error k u)) : acc f := by
  apply g.near (g.sub (g.wave hu.test (hu.energy.raise hs)) he)
  evt [g.table.ok, hu.test, hu.through] with o hu he
  rw [o.split hu.reg, add_sub_cancel_right]
  intro x hx
  exact he x (hx.1.trans (by price only))

/-- Class A sources. -/
lemma gentle (hf : Ev (Test B.tau f)) (hd : DB K f (d/ε))
    (hw : Weak K f (d * ε^3)) : acc f := by
  obtain ⟨u, hu⟩ := g.table.response g.table.good_full hf hd hw
  apply g.full hu (by weigh [g.saving])
  exact g.discard (g.table.test_error hu.test) (hu.error_cost g.table (by weigh) (by weigh))

/-- Differences enjoy weak smallness by dual FTC. -/
lemma shift_rule (hf : Ev (Test B.tau f)) (hd : DB K f (d/ε)) :
    acc (gap k f) :=
  g.gentle (g.table.gap_test hf) (Size.sub hd hd.slide)
    (weak_raise (hd.weak_gap (compact hf)) (by weigh))

lemma replace_gap (hf : Ev (Test B.tau f)) (hu : Ev (Test B.tau u))
    (h : acc (gap k u)) (hd : DB K (f-u) (d/ε)) :
    acc (gap k f) := by
  apply g.fill h
  apply g.agree (g.shift_rule (test_sub hf hu) hd)
  evt []
  exact sub_sub_sub_comm ..

/-- The parity mechanism at full strength: for a product of
an approximately odd coefficient (the potential) with a response on
the Echo scale, accept the odd part by `shift_rule`; the even part
reduces to accepting the original product with the second factor
replaced by its difference. -/
lemma parity_step (hu : Ev (Test B.tau u)) (hx : XB K u (d * ε^2))
    (h : acc (act (potential k B.rest) (gap k u))) :
    acc (act (potential k B.rest) u) := by
  have ht := g.table.test_potential hu
  apply g.parity
  · apply g.replace (g.table.both_test ht) (g.table.test_potential (g.table.gap_test hu)) h
    simp only [act_both, add_sub_cancel_left]
    exact (act_bound hx.slide g.table.both_potential).raise (by weigh)
  · apply g.shift_rule ht
    exact (act_bound hx g.table.potential_size).raise (by weigh)

lemma potential_accept (hf : Echo K B d f)
    (hu : Response K M B (B.full k) (d / ε^2) (d * ε^2) f u) :
    acc (act (potential k B.rest) u) := by
  obtain ⟨w, hw⟩ := g.table.response g.table.good hf.test hf.bound hf.weak
  -- Switch to the slow solution. Then apply the parity step twice.
  have hp : acc (act (potential k B.rest) w) := by
    apply g.parity_step hw.test hw.small
    apply g.parity_step (g.table.gap_test hw.test) (Size.sub hw.small hw.small.slide)
    obtain ⟨v, hv, hx, he⟩ := g.table.second_gap g.saving hf hw
    apply g.near (g.discard (g.table.test_potential hv)
      ((act_bound hx g.table.potential_size).raise (by weigh)))
    evt [he]
    intro x hx
    rw [act, act, he x hx.1]
  apply g.replace (g.table.test_potential hu.test) (g.table.test_potential hw.test) hp
  simp only [← act_sub]
  exact (act_bound (g.table.compare hf.test hf.bound hu hw) g.table.potential_size).raise (by weigh)

/-- Class B acceptance. -/
lemma echo (hf : Echo K B d f) : acc f := by
  obtain ⟨u, hu⟩ := g.table.response g.table.good_full hf.test hf.bound hf.weak
  apply g.full hu (by weigh [g.saving])
  have eq : Ev (B.error k u = divergence (B.flux k u) + act (potential k B.rest) u) := by
    evt [g.table.ok, hu.test] with o hu
    exact o.error_eq hu.reg k
  have hx : Ev (Test B.tau (B.flux k u)) := by
    evt [hu.test, g.table.ok] with hu o
    exact Test.array fun _ => hu.matrix (by intro; est [o.smooth_delta k])
  have ha : acc (divergence (B.flux k u)) := by
    apply g.gentle (hx.mono (·.diverge))
    · have herr : DB K (B.error k u) (d/ε) :=
        hu.error_cost g.table (by weigh) (by weigh)
      exact Size.congr
        (Size.sub herr ((act_bound hu.small g.table.potential_size).raise (by weigh)))
        (by evt [eq]; rw [eq, add_sub_cancel_right])
    · exact weak_divergence (compact hx) ((g.table.flux_cost hu.small).raise (by weigh))
  exact g.agree (g.add ha (g.potential_accept hf hu)) (eq.mono fun h => h.symm)

end Game

/-! ## Starting the game -/

namespace Table
variable (t : Table K M B)
include t

lemma parity_V (sd : Saving K d)
    (hw : Ev (Smooth w)) (hz : ZB K w 1) (hx : XB K w (d^4)) :
    DB K (both k (act B.V w)) d := by
  simp only [act_both]
  refine Size.add ((act_bound (hz.gap_X hw) t.V).raise (by weigh [sd])) ?_
  filter_upwards [hz.slide.val, hx.slide] with z hz hx
  have h : K.g.Dom (slide k w z.x) ‖slide k w z.x‖ := by weigh
  exact (dom_mulV (t.both_V z.x) h).trans (by weigh [sd, radial K z.x, hz, hx])

end Table

namespace Game
variable (g : Game K M B d acc)
include g

/-- Start the game with source `f`. The remaining task is to accept the
half-period difference of the raw V-term on the slow response. -/
lemma start (hf : Ev (Test B.tau f)) (hd : DB K f 1) (hw : Weak K f (d^4))
    (h : ∀ w : ℋ TenF, Response K M B B.W.G 1 (d^4) f w →
      acc (gap k (act B.V w))) :
    acc f := by
  obtain ⟨u, hu⟩ := g.table.response g.table.good_full hf hd hw
  obtain ⟨w, hw⟩ := g.table.response g.table.good hf hd hw
  apply g.full hu (by weigh)
  have ht := g.table.test_V hw.test
  have ha : acc (act B.V w) := by
    apply g.parity
    · exact g.discard (g.table.both_test ht)
        (g.table.parity_V g.saving (regular hw.test) hw.energy hw.small)
    · exact h w hw
  apply g.replace (g.table.test_error hu.test) ht ha
  simp only [Plate.error, add_sub_right_comm (act _ _) (Plate.driftError _ _ _),
    ← act_sub]
  exact Size.add
    ((act_bound (g.table.compare hf hd hu hw) g.table.V).raise (by weigh [g.saving]))
    ((g.table.drift_cost hu.energy).raise (by weigh [g.saving]))

end Game

/-! ## The matching criterion suffices -/

lemma XB.jet_Z {u : ℋ (Pt → E)} (h : XB K (jet k u) r) : ZB K u (k*r) where
  val := by
    filter_upwards [h] with z hz
    exact (jet_dom0 hz).trans (by weigh [radial K z.x])
  grad := by
    filter_upwards [h] with z hz
    exact (jet_dom1 hz).trans (by weigh)

lemma comm_applyJet (l : ℝ) (a : Pt → Op) {u : TenF} (hu : Smooth u) (x : Pt) :
    gap l (applyJet l a u) x - applyJet l a (gap l u) x =
      (gap l a x).run (slide l (jet l u) x) := by
  rw [gap_apply, applyJet, applyJet, applyJet, jet_gap l hu, gap_apply, gap_apply,
    Op.run_sub, Op.sub_run, sub_sub_sub_cancel_left]
  rfl

lemma parity_applyJet (l : ℝ) (a : Pt → Op) {u : TenF} (hu : Smooth u) (x : Pt) :
    applyJet l a u x + applyJet l a u x - applyJet l a (gap l u) x =
      (a x).run (both l (jet l u) x) := by
  rw [applyJet, applyJet, jet_gap l hu, gap_apply, Op.run_sub, both_apply, Op.run_add]
  abel

namespace Table
variable (t : Table K M B)
include t

lemma S_test (h : Ev (Test B.tau u)) :
    Ev (Test B.tau (applyJet k B.S u)) := by
  evt [h, t.ok] with h o; exact h.applyJet_test k o.smooth_S

lemma H_test (h : Ev (Test B.tau u)) :
    Ev (Test B.tau (applyJet k B.H u)) := by
  evt [h, t.ok] with h o; exact h.applyJet_test k o.smooth_H

lemma source_test {F : ℋ (Bool → ScalF)} (h : ∀ s : Bool, Ev (Test B.tau (F s))) :
    Ev (Test B.tau (B.source k F)) := by
  evt [ev_bool (p := fun s => Test B.tau (F s)) h, t.ok] with h o
  exact o.source_test h k

end Table

namespace Game
variable (g : Game K M B d acc)
include g

variable {F : ℋ (Bool → ScalF)} {v : ℋ TenF} (h : Match K B d F v)
include h

/-- Pass `gap` through the slow perturbation and appeal to `shift_rule`. -/
lemma matched_slow : acc (applyJet k B.S (gap k v)) := by
  have ht := g.table.S_test h.test
  apply g.replace' (g.table.S_test (g.table.gap_test h.test)) (g.table.gap_test ht)
  · apply g.shift_rule ht
    filter_upwards [h.size] with z hz
    exact (dom_run (g.table.slow z.x).val hz).trans (by weigh)
  · filter_upwards [h.size.slide] with z hz
    apply reshape
    · evt [h.test] with ht; exact comm_applyJet _ _ ht.reg z.x
    exact (dom_run (g.table.gap_slow z.x) hz).trans (by weigh)

/-- Matched correction is odd enough for this to reduce to the Echo condition. -/
lemma matched_fast : acc (applyJet k B.H (gap k v)) := by
  have ht := g.table.H_test h.test
  obtain ⟨f, hf, he⟩ := h.echo
  have ha := g.replace ht hf.test (g.echo hf) he
  refine g.replace' (g.table.H_test (g.table.gap_test h.test)) ?_ (g.add ha ha) ?_
  · evt [ht]; exact ht.add ht
  · filter_upwards [h.parity] with z hz
    apply reshape
    · evt [h.test] with ht; exact parity_applyJet _ _ ht.reg z.x
    exact (dom_run (g.table.fast z.x).val hz).trans (by weigh)

/-- Subtract both perturbations from accepted P, then commute `gap` back out. -/
lemma matched_gap : acc (gap k (B.Q₀ v)) := by
  have hz := h.size.jet_Z
  have ht := g.table.gap_test h.test
  have hp := g.wave ht ((hz.gap (regular h.test)).raise (by weigh [g.saving]))
  apply g.replace (g.table.gap_test (g.table.Q₀_test h.test)) (g.table.Q₀_test ht)
  · apply g.agree (g.sub hp (g.add (g.matched_slow h) (g.matched_fast h)))
    evt []
    funext x
    simp only [Plate.P, Pi.add_apply, Pi.sub_apply, applyJet, Plate.rest, Op.add_run,
      add_sub_cancel_right]
  · exact (g.table.gap_bound (regular h.test) (hz.grad.raise (by weigh [g.saving]))
      h.turn).raise (by weigh [g.saving])

/-- The half-period difference of the beam source is acceptable. -/
lemma matched (hf : ∀ s : Bool, Ev (Test B.tau (F s))) :
    acc (gap k (B.source k F)) := by
  have ht := test_sub (g.table.Q₀_test h.test) (g.table.source_test hf)
  let r : ℋ TenF := fun x => B.cut x • (B.Q₀ v x - B.source k F x)
  have hr : Ev (Test B.tau r) := by
    evt [ht, g.table.ok] with ht o; exact ht.smul o.cut
  apply g.near (g.sub (g.matched_gap h) (g.shift_rule hr h.residual))
  evt []
  intro x hx
  simp only [Pi.sub_apply, gap_apply, r, hx.2.1, hx.2.2, one_smul]
  abel

end Game

/-! ## The drivers obtained from retarded energy -/

/-- Modulate by a row of conormal symbols. -/
def shape (q : Pt → Val) (w : TenF) (x : Pt) := q x ⬝ᵥ w x

lemma Test.shape_test {τ} {q : Pt → Val} {w : TenF} (hw : Test τ w) (hq : Smooth q) :
    Test τ (shape q w) := by
  unfold shape
  exact hw.point_of (by intro; est [hw.reg]) (fun _ h => by rw [h, dotProduct_zero])

section
variable {q : ℋ (Pt → Val)}
  (hq : Ev (Smooth q)) (hs : ∀ x : ℋ Pt, K.g.Sym ⊤ q x (con K.val x) 1)
include hs

lemma Size.shaped {a : ℋ ScalF} (h : Size K w a) : Size K (shape q w) a := by
  filter_upwards [h] with z h
  unfold shape
  est [(hs z.x).val]
  weigh

include hq

attribute [local est] Gauge.Dom.bilinear

lemma ZB.shaped (hw : Ev (Smooth w)) (h : ZB K w r) :
    ZB K (shape q w) r where
  val := h.val.shaped hs
  grad := by
    filter_upwards [h.val, h.grad] with z hz hgrad
    refine .pi fun i => ?_
    apply reshape
    · evt [hw, hq]
      exact pd_bilinear (dotCLM IdS) i ((hq z.x).diff le_top) ((hw z.x).diff le_top)
    est [(hs z.x).val, (hs z.x).con_grad.val]
    weigh

/-- Through `M`, use the equation; later `q` vanishes. -/
lemma Table.shape_wave (t : Table K M B)
    (late : Ev (∀ x, M < x 0 → q x = 0))
    (hf : DB K f r)
    (hw : Response K M B B.W.G r s f w) :
    DB K (principal B.W.G (shape q w)) r := by
  filter_upwards [hf, hw.energy.val, hw.energy.grad] with z hf hv hd
  have hw₁ := regular hw.test
  have h : K.g.Dom (dotCLM IdS (q z.x) (principal B.W.G w z.x)) (r / rho k z.x ^ 2 * z.b) := by
    by_cases hz : Ev (z.x 0 ≤ M)
    · have hq : K.g.Dom (B.Q₀ w z.x) (r / rho k z.x ^ 2 * z.b) := hf.congr (by
        evt [hw.through, hz] with he hz
        exact (he z.x (by price only [hz])).symm)
      have hp := t.principal_bound hw₁ hq hd (by weigh [radial K z.x])
      exact ((hs z.x).val.bilinear hp (dotCLM IdS)).trans (by weigh)
    · refine Gauge.Dom.congr .zero ?_
      evt [late, Ev.not_iff.mpr hz] with late hz
      rw [late _ (lt_of_not_ge hz), map_zero]; rfl
  apply reshape
  · evt [hq, hw₁]
    exact principal_bilin (u := q) (v := w) B.W.G (dotCLM IdS)
      ((hq z.x).lower le_top) ((hw₁ z.x).lower le_top)
  est [(hs z.x).con_grad.val, (hs z.x).con_hes.val,
    (t.G z.x).val.of_ordinary (G := K.g)]
  weigh [radial K z.x]

end

/-- The driving profile corresponding to a radial partition function. -/
def Plate.driver (B : Plate) (χ : ScalF) (w : TenF) (s : Bool) : ScalF :=
  shape (fun x => χ x • B.lam s x) w

lemma Plate.source_driver (B : Plate) (l : ℝ) (χ : ScalF) (w : TenF) (x) :
    B.source l (B.driver χ w) x = χ x • B.leading l x (w x) := by
  simp only [source, driver, shape, leading, smul_dotProduct, Finset.smul_sum, smul_assoc]

/-- A localization adapted to the profile bands. -/
structure Opening (K : Scale) (d L b : ℋ ℝ) (χ : ℋ ScalF) : Prop where
  bands : Bands K d L b
  smooth : Ev (Smooth χ)
  sym (x : ℋ Pt) : K.g.Sym ⊤ χ x (con K.val x) 1
  supp : Ev (∀ x, (rad x < 100*b ∨ L < rad x) → rad x ≤ 1/4 → χ x = 0)

namespace Table
variable (t : Table K M B)
include t

lemma drive {L b : ℋ ℝ} {χ : ℋ ScalF} (o : Opening K d L b χ)
    (hf : DB K f 1) (hw : Response K M B B.W.G 1 (d^4) f w) :
    Drive K B d L b (B.driver χ w) := by
  have reg (s) : Ev (Smooth (fun x => χ x • B.lam s x)) := by
    evt [o.smooth, t.ok] with h ok
    intro; est [smooth_cpt (ok.lam s)]
  have sym (s) (x : ℋ Pt) :
      K.g.Sym ⊤ (fun y => χ y • B.lam s y) x (con k x) 1 :=
    ((o.sym x).smul (t.lam s x)).mono (by weigh)
  refine ⟨o.bands, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · evt [hw.test, reg s] with hw hr
    exact hw.shape_test hr
  · evt [t.ok, o.supp] with ok hs
    intro x hx
    simp only [Plate.driver, shape]
    by_cases hr : 1/4 < rad x
    · rw [ok.lam_supp s x (.inr hr), smul_zero, zero_dotProduct]
    · have hz := hs x (hx.imp_right fun h => h.resolve_right hr) (le_of_not_gt hr)
      rw [hz, zero_smul, zero_dotProduct]
  · exact hw.energy.shaped (reg s) (sym s) (regular hw.test)
  · exact Size.shaped (sym s) hw.small
  · refine t.shape_wave (reg s) (sym s) ?_ hf hw
    evt [t.ok] with ok
    intro x hx
    rw [ok.lam_supp s x (.inl hx), smul_zero]

end Table

namespace Saving
variable (h : Saving K d)
include h

lemma near : Bands K d (d^2) (ε^2 * d) := by
  refine ⟨h, Ev.all le_rfl, ?_, ?_⟩
  · evt [h.pos, h.small] with hp hs
    exact pow_le_one₀ hp.le hs
  · evt [h.pos] with hp
    rw [eq_div_iff hp.ne']
    ring

lemma far : Bands K d 1 (ε^2 / d) :=
  ⟨h, h.near.max, Ev.all le_rfl, Ev.all (by intro; rw [mul_one])⟩

lemma mid : Ev (k⁻¹ ≤ d^2/2 ∧ d^2/2 ≤ 1) :=
  Ev.and_iff.mpr ⟨by weigh [h], by evt [h.near.max] with hm; price only [hm]⟩

lemma inner : Ev (k⁻¹ ≤ 100 * (ε^2 * d) ∧ 100 * (ε^2 * d) ≤ 1) :=
  Ev.and_iff.mpr ⟨by weigh [h], by weigh [h]⟩

lemma far_open : Opening K d 1 (ε^2 / d) (iris (d^2/2)) where
  bands := h.far
  smooth := Ev.all (iris_smooth _)
  sym := sym_iris h.mid
  supp := by
    have hlo : Ev (100 * (ε^2 / d) < d^2/2) := by weigh [h]
    evt [hlo, h.pos] with hlo hp
    intro x hx hr
    rcases hx with hx|hx
    · exact iris_zero (by positivity) (hx.trans hlo).le
    · price only [hx, hr]

lemma near_open :
    Opening K d (d^2) (ε^2 * d) (iris (100 * (ε^2 * d)) - iris (d^2/2)) where
  bands := h.near
  smooth := Ev.all ((iris_smooth _).sub (iris_smooth _))
  sym x := (sym_iris h.inner x).sub (sym_iris h.mid x)
  supp := by
    have hlo : Ev (100 * (ε^2 * d) < d^2/2) := by weigh [h]
    evt [h.inner, hlo] with hi hlo
    have hp := lt_of_lt_of_le (inv_pos.mpr K.pos) hi.1
    have hm := hp.trans hlo
    intro x hx _
    rw [Pi.sub_apply]
    rcases hx with hx|hx
    · rw [iris_zero hp hx.le, iris_zero hm (hx.trans hlo).le, sub_self]
    · rw [iris_one hp (by price only [hx, hlo, hm]), iris_one hm (by price only [hx, hm]), sub_self]

end Saving

/-- Approximate V by the sum of both band sources. -/
lemma Table.prune (t : Table K M B) (sd : Saving K d)
    (hz : ZB K w 1) (hx : XB K w (d^4)) (ψ : ℋ ScalF) :
    DB K (act B.V w -
      (B.source k (B.driver (iris (100 * (ε^2 * d)) - ψ) w) +
        B.source k (B.driver ψ w))) (d / ε) := by
  let χ : ℋ ScalF := iris (100 * (ε^2 * d))
  filter_upwards [hz.val, hx] with z hz hx
  simp only [Pi.sub_apply, Pi.add_apply, Plate.source_driver, ← add_smul, sub_add_cancel, act]
  have hχ : K.g.Dom (χ z.x) 1 := (sym_iris sd.inner z.x).val
  have hv := dom_mulV (t.V z.x) hz
  apply reshape
  · evt []
    exact split (χ z.x) _ _
  apply Gauge.Dom.add
  · exact (hχ.smul (t.V_approx z.x (w z.x))).trans (by weigh [sd, radial K z.x, hz, hx])
  · -- Near-core truncation costs a factor of its radius.
    by_cases hc : Ev (101/100 * (100 * (ε^2 * d)) ≤ rad z.x)
    · refine Gauge.Dom.congr .zero ?_
      evt [hc, sd.inner] with hc hi
      rw [show χ z.x = 1 from iris_one ((inv_pos.mpr K.pos).trans_le hi.1) hc, sub_self, zero_smul]
    · have hr : Ev (rho k z.x ≤ 300 * (ε^2 * d)) := by
        evt [Ev.not_iff.mpr hc, sd.inner] with hc hi
        unfold rho
        price only [hc, hi, K.pos]
      exact ((Gauge.Dom.refl.sub hχ).smul hv).trans (by weigh [hr, radial K z.x, sd])
where
  split (c : ℝ) (v g : Val) : v - c • g = c • (v-g) + (1-c) • v := by
    rw [smul_sub, sub_smul, one_smul]; abel

/-- Key game argument: drive two matched responses and conclude. -/
public theorem Game.play (g : Game K M B d acc) (h : Bridgeable K B d)
    (hf : Ev (Test B.tau f)) (hd : DB K f 1) (hw : Weak K f (d^4)) :
    acc f := by
  apply g.start hf hd hw
  intro w hw
  have h₁ := g.table.drive g.saving.near_open hd hw
  have h₂ := g.table.drive g.saving.far_open hd hw
  obtain ⟨_, v₁⟩ := h h₁
  obtain ⟨_, v₂⟩ := h h₂
  refine g.replace_gap (g.table.test_V hw.test) ?_ ?_
    (g.table.prune g.saving hw.energy hw.small (iris (d^2/2)))
  · evt [g.table.source_test h₁.test, g.table.source_test h₂.test] with h₁ h₂
    exact h₁.add h₂
  · apply g.agree (g.add (g.matched v₁ h₁.test) (g.matched v₂ h₂.test))
    evt []
    exact (sub_add_sub_comm ..)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar
