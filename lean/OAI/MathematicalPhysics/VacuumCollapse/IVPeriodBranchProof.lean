module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PeriodBranch.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PeriodBranch.Chart.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.IVSquareAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trim.SquareTrimAPI
public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.IVRoundColumn
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastMooring
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastBase
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.PeriodBranch.Model
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVBorderPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.IVSquareCyclicCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareSafety
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Ignition
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Patterned branching in a fixed reduced gauge

Cf. the theorem "Local equation for periodic extensions" (thm:obstruction-local
in Paper IV). Here we need the part that produces the branches, in reduced
variables, with neighborhood exhaustion and linear-return asymptotics. We
only need designed patterns (where all roots are hyperbolic, no roots at
infinity), and we don't need smoothness of branches: thus we're free to argue
on any germ of data having the required leading behavior.

* As in that proof we use finitely many readings of the field for coordinates
  and allow finitely many forced residuals. We may work directly in wave
  acceleration units; the extra residuals needn't satisfy conservation laws.
  The border is well adapted at the reference; all that matters is that the
  readings see mode coordinates and the knobs kick mode coordinates
  (see `East.Mooring`).
* The nonlinear solve producing the chart (`ChartProof`) works like Ha4 but
  with matching, readings and knobs built directly into the solver, rather
  than stabilizing by additional feedback then zeroing it by IFT. We still
  use compactness and chord linearizations. The needed high-frequency
  damping is provided by coldness of the unmodified background; for its
  use with arbitrary borders see `Border.Proof`.
* Then, instead of differentiating the chart as for eq:branch-return in the
  manuscript, we take a secant and prove a normalized second-order identity
  (`Session.model`). At its heart is precisely the same matching calculation
  with forced response. The identity suffices both to scale-classify roots
  of the reduced finite equations and to compute linear returns there; see
  `Model` file for that algebra (and `Algebra.Branch`, `Algebra.Spectrum`).
* Finally `Session.solve` transfers back at the exact finite regularities we
  want. `API` doesn't mention coordinates or residual knobs: intrinsically
  to this fixed gauge, it gives all small periodic solutions with unchanged
  inflow and residual.
-/

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix SmoothBranching.FilterAll

open Set SmoothBranching Stabilization.Branching SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha Topology
open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)
local notation:50 x:51 " ⇝ " y:51 => Near (𝓝 y) x

/-!
## Limit bookkeeping for the scaled equations
-/

section
namespace Stabilization.PeriodBranch

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {p : Gauge E} {q : Gauge F}
  {x y : Hy E} {a b : E}

/-- Convergence in gauge to an element in its domain. -/
structure Lim (p : Gauge E) (x : Hy E) (a : E) : Prop where
  mem : p.mem a
  err : x - a ≺₀g[p] 1

namespace Lim

theorem const (hp : p.Valid) (ha : p.mem a) : Lim p a a :=
  ⟨ha,hp.evValid.zero.congr (.of_forall (sub_self _).symm)⟩

omit [Module ℝ E] in
theorem congr (h : Lim p x a) (e : Ev (x = y)) : Lim p y a :=
  ⟨h.mem,h.err.congr (e.mono fun e => by rw [e])⟩

theorem bound (hp : p.Valid) (h : Lim p x a) : x ≲g[p] 1 :=
  (hp.evValid.add h.err.bound (hp.bound_const h.mem)).congr (.of_forall (sub_add_cancel ..))

theorem add (hp : p.Valid) (h : Lim p x a) (g : Lim p y b) : Lim p (x+y) (a+b) :=
  ⟨hp.add_mem h.mem g.mem,(hp.evValid.add h.err g.err).congr (.of_forall (sub_add_sub_comm ..))⟩

theorem smul (hp : p.Valid) (h : Lim p x a) (c : ℝ) : Lim p (c • x) (c • a) := by
  refine ⟨hp.smul_mem c h.mem,?_⟩
  simpa only [smul_sub,one_mul] using hp.evValid.smul (.const c) h.err

theorem perturb (hp : p.Valid) (h : Lim p x a) (e : y-x ≺₀g[p] 1) : Lim p y a :=
  ⟨h.mem,(hp.evValid.add e h.err).congr (.of_forall (sub_add_sub_cancel ..))⟩

theorem apply {L : E →ₗ[ℝ] F} (h : Lim p x a) (hl : (p.op q).mem L) :
    Lim q (L x) (L a) :=
  ⟨⟨_,hl.choose_spec.2 h.mem.choose_spec⟩,(h.err.of_op_mem hl).congr (.of_forall (map_sub ..))⟩

omit [Module ℝ E] in
theorem mono {r : Gauge E} (h : Lim p x a) (le : ∀ ⦃y c⦄, p y c → r y c) : Lim r x a :=
  ⟨h.mem.imp fun _ g => le g,h.err.map (.of_forall fun _ g => le g)⟩

end Lim
end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : Hy E} {a : E} {r : Hy ℝ}

omit [NormedSpace ℝ E] in
theorem lim_norm : Lim Gauge.ofNorm x a ↔ x ⇝ a := by
  have : x - a ≺₀g[Gauge.ofNorm] 1 ↔ x ⇝ a :=
    gbound_ofNorm_iff.trans (Budget.little_base.trans
      (small_iff.trans tendsto_sub_nhds_zero_iff))
  exact ⟨fun h => this.mp h.err,fun h => ⟨⟨_,le_rfl⟩,this.mpr h⟩⟩

theorem scaled_bound (nr : Ev (r ≠ 0)) (hx : r⁻¹ • x ⇝ a) :
    ‖x‖ ≲ r := by
  have hp := Gauge.ofNorm_valid (E := E)
  have g := hp.evValid.smul (.refl r) ((lim_norm.mpr hx).bound hp)
  simp only [mul_one] at g
  exact Budget.bound_base.mp (gbound_ofNorm_iff.mp (g.congr (nr.mono fun h => smul_inv_smul₀ h _)))

end

theorem rescale {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E} (hp : p.Valid)
    {R : Hy ℝ → Hy ℝ → Prop} [GRel R .base] {r : Hy ℝ} {x : Hy E}
    (nr : Ev (r ≠ 0)) (hx : GBound R p x r) :
    GBound R p (r⁻¹ • x) 1 :=
  (hp.evValid.smul (.refl r⁻¹) hx).trans_base
    (.of_abs_le (nr.mono fun h => by rw [inv_mul_cancel₀ h]))

variable {E : Type} [NormedAddCommGroup E]
  {P : ℝ} {j k : ℕ} {u : Hy (Ground E)} {v : Ground E} {c : Shop}

namespace Lim

theorem iso_down (h : Lim (Iso k univ) u v) (le : j ≤ k) : Lim (Iso j univ) u v :=
  h.mono (fun _ _ g => Iso_of_le g le)

theorem iso_point (h : Lim (Iso k univ) u v) (t : ℝ) (x : V 3) :
    u t x ⇝ v t x := by
  refine lim_norm.mp ⟨⟨_,le_rfl⟩, h.err.map (.of_forall fun C g => ?_)⟩
  have : ‖(u-v).uncurry (tx t x)‖ ≤ C := Gauge.cube_apply g (mem_univ _)
  rwa [uncurry_tx] at this

theorem iso_unique {w : Ground E} (h : Lim (Iso k univ) u v) (g : Lim (Iso k univ) u w) :
    v = w := funext fun t => funext fun x => (h.iso_point t x).unique (g.iso_point t x)

theorem per (h : Lim (Iso k univ) u v) (hp : Ev (u.Per univ)) : v.Per univ :=
  fun t ht x i => (h.iso_point t _).eq_of_eq (h.iso_point t x) (hp.mono fun hp => hp t ht x i)

theorem safe (h : Lim (Iso k univ) u v) (hs : Ev (∀ t, c.Safe t (u t))) :
    ∀ t, c.Safe t (v t) :=
  fun t x hx => (h.iso_point t x).eq_of_const (hs.mono fun hs => hs t x hx)

theorem tube (h : Lim (Iso k univ) u v) (ht : Ev (c.Tube P j u)) :
    c.Tube P k v :=
  ⟨h.per (ht.mono fun h => h.per), h.safe (ht.mono fun h => h.safe),
    fun t => funext fun x => (h.iso_point _ x).eq_of_eq (h.iso_point _ x)
      (ht.mono fun h => congrFun (h.periodic t) x),
    h.mem⟩

end Lim

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem capture_field (hP : 0 < P) (h : u ≲g[Iso k univ] 1)
    {m} (ht : Ev (c.Tube P m u)) (hle : j+2 ≤ k) :
    ∃ v : Ground E, Lim (Iso j univ) u v := by
  obtain ⟨C,_,hc⟩ := Iso_valid.evValid.bound_one.mp h
  obtain ⟨v,hv,hg⟩ := (cyclic_compact (C := C) hP hle).lim
    (f := @u) (u := ultra) (by
      filter_upwards [ht,hc] with _ ht hc using ⟨⟨ht.per,ht.periodic⟩, hc⟩)
  have d := cyclic_of_le hv (show j ≤ k by omega)
  exact ⟨v, ⟨_, d.2⟩, (cyclic_valid.tendsto_uf_iff.mp hg).map (.of_forall fun _ g => g.2)⟩

variable [RegAPI] {s : ℝ}

theorem Lim.wave (h : Lim (Iso k univ) u v) (hp : Ev (u.Per univ)) (lo : 2 ≤ k)
    (hs : s+1 ≤ k) : Lim (Wave s univ) u v :=
  have p := h.per hp
  ⟨Iso_wave_mem h.mem .univ p
    (Iso_class (Iso_of_le h.mem.choose_spec lo) isOpen_univ) lo hs,
   h.err.iso_wave_univ (hp.mono fun g t h => (g t h).sub (p t h)) lo hs⟩

theorem Lim.force (h : Lim (Iso k univ) u v) (hp : Ev (u.Per univ))
    (hs : Ev (∀ t, c.Safe t (u t))) (lo : 2 ≤ k) (hi : s ≤ k) :
    Lim (c.force s univ) u v :=
  have hw := h.wave hp lo ((sub_add_cancel s 1).le.trans hi)
  have sf := h.safe hs
  ⟨hw.mem.imp fun _ b => Wave_force b (fun t _ => sf t) le_rfl,
   hw.err.wave_force (hs.mono fun g t _ => (g t).sub (sf t)) le_rfl⟩

end Stabilization.PeriodBranch
end

/-!
## Taylor estimates at converging hubs
-/

namespace SmoothBranching.Ha.Reactor
open Stabilization.Branching.Ha.Reactor

open Stabilization Stabilization.PeriodBranch

set_option synthInstance.maxSize 2048

variable {j k γ : ℕ} {P : ℝ} {h : Cell} {x : Hy Cell}

theorem Hub.stage (hh : Hub γ P h k) (le : j+1 ≤ k) : Taylor.Stage j univ h.scene :=
  .fixed (.of_forall .univ) (hh.shape.of_le (by exact_mod_cast le)) hh.period.scene

theorem HubNear.nearStage (g : HubNear γ P h k x) (le : j+1 ≤ k) :
    Taylor.NearStage j univ h.scene x.scene :=
  let c := g.lit.calm
  ⟨g.hub.stage le, c.shape.mono fun h => h.of_le (by exact_mod_cast le), c.keys,
    c.sheet.map (.of_forall fun _ h => score_of_le h le)⟩

theorem HubNear.stage (g : HubNear γ P h k x) (le : j+1 ≤ k) :
    Taylor.Stage j univ x.scene :=
  let n := g.nearStage le
  ⟨.of_forall .univ, n.shape',
    n.base.size.congr (n.keys.mono fun h => by rw [h.total,h.span]) (.of_forall rfl),
    (Score_valid.evValid.add n.diff.bound n.base.score).congr (.of_forall (sub_add_cancel ..))⟩

theorem HubNear.fieldLim (g : HubNear γ P h k x) : Lim (Iso k univ) x.u h.u :=
  ⟨g.hub.iso,g.lit.calm.u⟩

theorem Firm.deval_tube [Taylor.API] (hh : Firm γ P h k) {v : U}
    (hv : h.shop.Tube P (j+2) v) (lo : 1 ≤ j) (hi : j+2 ≤ k) :
    h.shop.Tube P j ((clip γ).deval h.scene h.u v) := by
  have est := ((Taylor.API.wave_est γ).point
    (hh.hub.stage (j := j) (by omega))).first
    (.univ (Iso_valid.bound_const hh.hub.iso) hi (by omega))
    (a := 1) (.univ (Iso_valid.bound_const hv.iso) le_rfl (by omega))
  refine ⟨(Taylor.API.wave γ).per1 hh.based hh.hub.per
      (Iso_class (Iso_of_le hv.iso.choose_spec (by omega)) isOpen_univ) hv.per,
    hh.deval_safe _ hv.safe, fun t => ?_, ev_const.mp est.mem⟩
  simpa only [Int.cast_one, one_mul, hh.hub.period.u _, hv.periodic _] using
    hh.hub.period.scene.deval_shift (clip γ) h.u v 1 t

namespace HubNear

variable (g : HubNear γ P h k x) {v w : Hy U} {p q : U} {r d : Hy ℝ}

local notation "I" => Iso 42 univ
local notation "J" => Iso 40 univ
local notation "F" => Doctrine.eval (clip γ) x.scene
local notation "D" => Doctrine.deval (clip γ) x.scene x.u
local notation "D2" => Doctrine.d2eval (clip γ) x.scene x.u

theorem inp (hv : Lim I v p) : Taylor.Input 40 univ v 1 :=
  .univ (hv.bound Iso_valid) le_rfl (by decide)

theorem nearInp (hv : Lim I v p) : Taylor.NearInput 40 univ p v 1 :=
  ⟨.univ (Iso_valid.bound_const hv.mem) le_rfl (by decide), (inp hv).cd, hv.err⟩

theorem scaled (nr : Ev (r ≠ 0)) (hv : Lim I (r⁻¹ • v) p) :
    Taylor.Input 40 univ v r := by
  have e := Iso_valid.evValid.smul (.refl r) (hv.bound Iso_valid)
  simp only [mul_one] at e
  exact .univ (e.congr (nr.mono fun h => smul_inv_smul₀ h _)) le_rfl (by decide)

include g

theorem field_lim : Lim I x.u h.u :=
  g.fieldLim.iso_down ((by decide : 42 ≤ 500100).trans g.level)

theorem based : Ev (Taylor.Based univ univ x.scene x.u) :=
  let s := g.stage (j := 0) (le_trans (by decide) g.level)
  filter_all _i => .clip ¡(s.shape) ¡(s.time) ¡((inp g.field_lim).cd)

variable [Taylor.API]

theorem deriv_lim (hv : Lim I v p) :
    Lim J (D v) ((clip γ).deval h.scene h.u p) := by
  have n := g.nearStage (j := 40) (le_trans (by decide) g.level)
  have un := nearInp g.field_lim
  have vn := nearInp hv
  have est := Taylor.API.wave_est γ
  exact ⟨ev_const.mp (((est.point n.base).first un.base vn.base).mem),
    (est.near n).first un vn⟩

theorem quad_lim (hv : Lim I v p) (hw : Lim I w q) :
    Lim J (D2 v w) ((clip γ).d2eval h.scene h.u p q) := by
  have n := g.nearStage (j := 40) (le_trans (by decide) g.level)
  have un := nearInp g.field_lim
  have vn := nearInp hv
  have wn := nearInp hw
  have est := Taylor.API.wave_est γ
  exact ⟨ev_const.mp (((est.point n.base).second un.base vn.base wn.base).mem),
    by simpa only [mul_one] using (est.near n).second un vn wn⟩

/-- Sequential first derivative at a converging cell. -/
theorem first_lim (nr : Ev (r ≠ 0)) (sr : r ≺₀ 1)
    (hv : Lim I (r⁻¹ • v) p) :
    Lim J (r⁻¹ • (F (x.u + v) - F x.u)) ((clip γ).deval h.scene h.u p) := by
  refine (g.deriv_lim hv).perturb Iso_valid ?_
  have s := g.stage (j := 40) (le_trans (by decide) g.level)
  have vi := scaled nr hv
  have e := ((Taylor.API.wave_est γ).point s).linear (inp g.field_lim) vi sr.bound
  have sm : r^2 ≺₀ r := by simpa only [sq,one_mul] using sr.mul_bound (.refl r)
  apply (rescale Iso_valid nr (e.trans_rel (Budget.little_base.mpr sm))).congr
  filter_upwards [vi.cd, g.based] with _ cd b
  rw [(eqOn_univ _ _).mp (((Taylor.API.wave γ).atBase b).d_smul cd _), smul_sub]

/-- Second-order limit of secant error. We use two scales, r for the
separate perturbations, d for the difference (which may involve
cancellations at the coarser scale). -/
theorem second_lim {z : U} (nr : Ev (r ≠ 0)) (nd : Ev (d ≠ 0)) (sr : r ≺₀ 1)
    (hv : Lim I (r⁻¹ • v) p) (hw : Lim I (r⁻¹ • w) q)
    (hz : Lim I (d⁻¹ • (v-w)) z) :
    Lim J ((r*d)⁻¹ • (F (x.u+v) - F (x.u+w) - D (v-w)))
      ((1/2 : ℝ) • (clip γ).d2eval h.scene h.u (p+q) z) := by
  have hpq : Lim I (r⁻¹ • (v+w)) (p+q) := by
    simp only [smul_add]; exact hv.add Iso_valid hw
  refine ((g.quad_lim hpq hz).smul Iso_valid _).perturb Iso_valid ?_
  have s := g.stage (j := 40) (le_trans (by decide) g.level)
  have vi := scaled nr hv
  have wi := scaled nr hw
  have e := ((Taylor.API.wave_est γ).point s).secant (inp g.field_lim)
    vi wi (scaled nd hz).iso sr.bound
  have sm : r^2*d ≺₀ r*d := by simpa only [sq,mul_assoc,one_mul] using sr.mul_bound (.refl (r*d))
  have ne : Ev (r*d ≠ 0) := filter_all _i => mul_ne_zero ¡nr ¡nd
  apply (rescale Iso_valid ne (e.trans_rel (Budget.little_base.mpr sm))).congr
  filter_upwards [vi.cd, wi.cd, g.based] with _ cv cw b
  have a := (Taylor.API.wave γ).atBase b
  rw [smul_sub, smul_comm (r*d)⁻¹, mul_inv, mul_smul _ _ (D2 _ _),
    (eqOn_univ _ _).mp (a.d2_smul_left (cv.add cw) ((cv.sub cw).smul _) _),
    (eqOn_univ _ _).mp (a.d2_smul_right (cv.add cw) (cv.sub cw) _)]

end HubNear
end SmoothBranching.Ha.Reactor

/-!
## Passing to limits in seam projections
-/

section
namespace Stabilization.PeriodBranch

variable {I : Type} [Fintype I]

local notation "H" => Phase (I → ℝ)
local notation "W" => Ground (I → ℝ)

variable {x : Return I} {r : ℝ} {y : Hy (Return I)} {n : ℕ}
  {R : Phase (I → ℝ) →ₗ[ℝ] V n}

theorem lo (hx : x.Base r) : 32 ≤ r :=
  le_trans (by norm_num [Machine.threshold]) hx.est.level

theorem Lim.get (hx : x.Base r) (hy : x.Limit r y) (h : x.FrameNearby r R y)
    {v : Hy H} {w : H} (hv : Lim (x.X 32) v w) :
    y.get R v ⇝ x.get R w := by
  have l := lo hx
  have op : (fun [UIdx] => (y.get R : H → V n)) ≲g[(x.X 32).op Gauge.ofNorm] 1 := by
    obtain ⟨C,hC⟩ := h.bound le_rfl (by linarith only [l]) (.inl l)
    refine ⟨C,?_,Budget.bound_base.mpr (.const _)⟩
    filter_upwards [hC,hy.shop] with _ hc hs
    change ((x.c.state _ _).op _) _ _
    rw [← hs]
    exact hc.get
  have hw : Lim Gauge.ofNorm (y.get R w) (x.get R w) :=
    ⟨⟨_,le_rfl⟩,gbound_ofNorm_iff.mpr (Budget.little_base.mpr (h.get hv.mem).little)⟩
  apply lim_norm.mp (hw.perturb Gauge.ofNorm_valid _)
  simpa only [map_sub, mul_one] using op.apply_right hv.err

section

variable [RunAPI] [Return.API]

theorem kick_bound {S : Hy ℝ → Hy ℝ → Prop} [GRel S .base] {f : Hy W}
    (hx : x.Base r) (hy : x.Limit r y)
    (hf : GBound S (x.Y (32+1)) f 1) : GBound S (x.X 32) (y.kick f) 1 := by
  have f32 : GBound S (x.Y 32) f 1 :=
    hf.map (.of_forall fun _ h => Shop.force_of_le h (by norm_num))
  have g := (hx.dynamics.nearby hy).plan.kick (by norm_num)
    (.of_forall (.inl (by linarith only [lo hx]))) f32
  rw [(hx.periodic.state _).eq] at g
  refine g.congr ?_
  filter_upwards [hy.shop,hy.period] with _ hs hp
  rw [← hs, ← hp]
  rfl

theorem Lim.kick (hx : x.Base r) (hy : x.Limit r y)
    {f : Hy W} {w : W} (hf : Lim (x.Y (32+1)) f w) :
    Lim (x.X 32) (y.kick f) (x.kick w) := by
  have hw : Lim (x.X 32) (y.kick w) (x.kick w) :=
    ⟨ev_const.mp (kick_bound hx hx.limit (Shop.force_valid.bound_const hf.mem)).mem,
      (hx.dynamics.nearby hy).kick le_rfl (by linarith only [lo hx]) (.inl (lo hx)) hf.mem⟩
  exact hw.perturb Shop.state_valid ((kick_bound hx hy hf.err).congr (.of_forall (map_sub ..)))

end

variable {j : ℕ} {f : Hy (Ground (I → ℝ))} {w : Ground (I → ℝ)}
  {c : Shop} {P : ℝ}

open SmoothBranching.Micro Stabilization.Branching.Micro

theorem trace_state [ParaPhysAPI] (hc : c.Torus) {a} (hw : Wave 32 univ w a)
    (hs : ∀ t, c.Safe t (w t)) : c.state 32 0 (trace 0 w) a := by
  rw [((show WaveBall .. from hw).smooth.trace_eq (mem_univ _))]
  exact ⟨hc.fits .univ ⟨_, Wave_of_le hw (by norm_num)⟩ (fun t _ => hs t) _ (mem_univ _),
    WaveBall.pair hw _ (mem_univ _)⟩

theorem Lim.trace_lim [ParaPhysAPI] [RegAPI] (hc : c.Torus) (hf : Lim (Iso 42 univ) f w)
    (ht : Ev (c.Tube P j f)) : Lim (c.state 32 0) (trace 0 f) (trace 0 w) := by
  have hw := hf.tube ht
  have l := hf.wave (s := 32) (ht.mono fun h => h.per) (by decide) (by norm_num)
  refine ⟨⟨_, trace_state hc l.mem.choose_spec hw.safe⟩, l.err.map ?_⟩
  filter_upwards [ht] with _ ht a h
  rw [← map_sub]
  exact trace_state hc h (fun t => (ht.safe t).sub (hw.safe t))

theorem Lim.kick_lim [RunAPI] [Return.API] [RegAPI] (hx : x.Base r)
    (hy : x.Limit r y) (hf : Lim (Iso 40 univ) f w)
    (ht : Ev (x.c.Tube P j f)) : Lim (x.X 32) (y.kick f) (x.kick w) := by
  exact Lim.kick hx hy ((hf.force (s := 32+1) (ht.mono fun h => h.per)
    (ht.mono fun h => h.safe) (by decide) (by norm_num)).mono
      (fun _ _ h => Shop.force_mono h (subset_univ _)))

end Stabilization.PeriodBranch
end

/-!
## Lyapunov-Schmidt chart in a germ

Packaging all the fixed and moving data in `Session`, we get exact
residual equations for a parametrization around the moving station. It
is defined at each index, valid for any tiny parameter, and also captures
solutions specified only in the weaker neighborhood used for exhaustion.
-/

section
namespace Stabilization.PeriodBranch

open Stabilization.East Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor

structure Session (d : ℕ) where
  θ : Turf
  γ : ℕ
  P : ℝ
  k : ℕ
  s₀ : Setup
  u₀ : U
  β : ℝ
  R : Reader d
  Q : V d →L[ℝ] V d →L[ℝ] V d
  s : Hy Setup
  u : Hy U
  center : Center θ γ P k s₀ u₀ β R Q
  close : Close P k s₀ u₀ s u
  B : Machine.Border SymIx d
  reg : B.Regular shop P 32
  noKernel : B.NoKernel (machine γ (cell s₀ u₀)) shop P 32
  emit_tube (b) : shop.Tube P (k-1000) (B.emit b)
  read_mode (b) : B.read ((ret γ P β s₀ u₀).mode R b) = b
  kick_emit (b) : let r := ret γ P β s₀ u₀; r.get R (r.kick (B.emit b)) = b

namespace Session

variable {d : ℕ} (p : Session d)

abbrev ref := ret p.γ p.P p.β p.s₀ p.u₀
abbrev hub := cell p.s₀ p.u₀
abbrev here : Hy Cell := cell p.s p.u

abbrev top := p.k - 1000

abbrev mid := p.top - 100
abbrev final := p.k - 2000

def eqn : Hy (V d → (U × V d) → Prop) :=
  fun x z => Chart.Equation p.γ p.P p.here p.B p.mid x z.1 z.2

irreducible_def pick : Hy (V d → U × V d) :=
  fun x => Classical.epsilon fun z =>
    p.eqn x z ∧ ∀ y a, p.eqn x y → Iso p.mid univ y.1 a → Iso p.mid univ z.1 a

def w : Hy (V d → U) := fun x => (p.pick x).1
def b : Hy (V d → V d) := fun x => (p.pick x).2

def F : Hy (V d → V d) := fun x => -(p.b x)
def v : Hy (V d → U) := fun x => p.u + p.w x

abbrev there : Hy (V d → Return SymIx) := fun x => ret p.γ p.P p.β p.s (p.v x)

abbrev N : Hy (V d → V d →L[ℝ] V d) := fun x => (p.there x).action p.R

theorem floors : 600000 ≤ p.final := by have := p.center.level; unfold final; omega
theorem room : p.final < p.mid := by have := p.center.level; unfold final mid top; omega

theorem mid_lo : 600000 ≤ p.mid := p.floors.trans p.room.le

theorem top_lo : 600000 ≤ p.top := p.mid_lo.trans (Nat.sub_le ..)

theorem pos : 0 < p.P := zero_lt_one.trans_le p.center.frame.one

attribute [local irreducible] Nat.sub

variable [BaseAPI]

theorem fit {j} (lo : 600000 ≤ j) (hi : j ≤ p.top) :
    Chart.Fit p.γ p.P p.hub j p.here p.B :=
  have le := hi.trans (Nat.sub_le ..)
  have r := p.center.frame.toBase.mono lo le
  ⟨r.hubNear (p.close.lower le), r.strong.torus,
    r.cold (by omega) (Nat.sub_le ..), p.reg, p.noKernel,
    fun a => (p.emit_tube a).of_le hi⟩

variable [Chart.API]
  {x y : Hy (V d)}

theorem same {z : Hy (Ground (Ten ℝ) × V d)}
    (h : Chart.TinySol p.γ p.P p.here p.B p.mid x z.1 z.2) :
    Ev (p.w x = z.1 ∧ p.b x = z.2) := by
  suffices e : Ev (p.pick x = z) from e.mono fun e => Prod.mk.inj e
  simp only [pick]
  apply select_small (p.eqn x) _ Iso_valid Prod.fst h.eqn h.tiny
  intro t ht tiny
  have sol : Chart.TinySol p.γ p.P p.here p.B p.mid x t.1 t.2 := ⟨ht,tiny⟩
  have g := ((p.fit p.mid_lo (Nat.sub_le ..)).diff sol h).2.2 (.of_forall rfl)
  exact g.mono fun e => Prod.ext e.1 e.2

theorem spec (hx : ‖x‖ ≺₀ 1) :
    Chart.TinySol p.γ p.P p.here p.B p.mid x (p.w x) (p.b x) ∧
      p.w x ≲g[Iso p.mid univ] ‖x‖ := by
  obtain ⟨v,b,h,g⟩ := (p.fit p.top_lo le_rfl).solve hx
  have e : Ev (p.w x = v ∧ p.b x = b) := p.same (z := (v,b)) h
  have f := e.mono fun e => e.1.symm
  refine ⟨⟨?_,h.tiny.congr f⟩,g.congr f⟩
  filter_upwards [e,h.eqn] with _ e h
  rw [e.1,e.2]; exact h

theorem zero : Ev (p.v 0 = p.u ∧ p.F 0 = 0) :=
  (p.same (x := 0) (z := (0,0)) .zero).mono fun e =>
    ⟨(congrArg (p.u + ·) e.1).trans (add_zero _), neg_eq_zero.mpr e.2⟩

theorem equation (hx : ‖x‖ ≺₀ 1) :
    Ev (Chart.Equation p.γ p.P p.here p.B p.mid x (p.w x) (p.b x)) :=
  (p.spec hx).1.eqn

theorem size (hx : ‖x‖ ≺₀ 1) : p.v x - p.u ≲g[Iso p.final univ] ‖x‖ :=
  ((p.spec hx).2.congr (.of_forall (add_sub_cancel_left ..).symm)).map
    (.of_forall fun _ h => Iso_of_le h p.room.le)

theorem diff (hx : ‖x‖ ≺₀ 1) (hy : ‖y‖ ≺₀ 1) :
    p.w x - p.w y ≲g[Iso 100 univ] ‖x - y‖ ∧ ‖p.b x - p.b y‖ ≲ ‖x - y‖ :=
  let t := (p.fit p.mid_lo (Nat.sub_le ..)).diff (p.spec hx).1 (p.spec hy).1
  ⟨t.1.map (.of_forall fun _ h => Iso_of_le h (by have := p.mid_lo; omega)), t.2.1⟩

theorem shift (hx : ‖x‖ ≺₀ 1) :
    Close p.P p.final p.s₀ p.u₀ p.s (p.v x) := by
  have le : p.final ≤ p.k := Nat.sub_le ..
  have h := p.close.lower le
  have e := p.equation hx
  refine ⟨h.keys,h.setup,h.wires,?_,
    filter_all _i => (¡(h.periodic)).add (¡e).tube.periodic,?_⟩
  · filter_upwards [h.profile,e] with _ hp e
    have cd := Iso_class (Iso_of_le e.tube.iso.choose_spec p.room) isOpen_univ
    exact hp.add ⟨contDiff_iff_contDiffAt.mpr (fun z => cd.at (mem_univ _)),
      fun t => e.tube.per t trivial⟩
  · exact (Iso_valid.evValid.add
      ((p.size hx).trans_rel (Budget.little_base.mpr hx)) h.field).congr
        (.of_forall (sub_add_sub_cancel ..))

omit [Chart.API] in
theorem ready : Ev (Ready p.γ univ p.u) :=
  (p.center.frame.toBase.persist p.close).mono fun h => h.ready

variable [ClipAPI]

omit [BaseAPI] [Chart.API] in
theorem clip_eval {γ : ℕ} {a : U} (ha : Ready γ univ a) (s : Scene) :
    (clip γ).eval s a = s.F a :=
  funext fun t => funext fun y => (ClipAPI.match_ready ha (fun _ _ => trivial)).eval (ha t y trivial)

theorem root (hx : ‖x‖ ≺₀ 1) (hz : Ev (p.F x = 0)) :
    Ev (Root p.γ p.P p.final p.s p.u (p.v x)) := by
  have r := (p.center.frame.toBase.mono p.floors (Nat.sub_le ..)).persist (p.shift hx)
  filter_upwards [r,hz,p.equation hx,p.ready] with _ r z e h
  have eq : (clip p.γ).eval (p.s.expand 0) (p.v x) -
      (clip p.γ).eval (p.s.expand 0) p.u = p.B.emit (p.b x) := e.eval
  rw [clip_eval h, clip_eval r.ready, show p.b x = 0 from neg_eq_zero.mp z, map_zero] at eq
  refine ⟨?_,r.ready,sub_eq_zero.mp eq⟩
  rw [v, add_sub_cancel_left]
  exact e.tube.of_le p.room.le

/-- Even at the weaker comparison level all tiny same-residual solutions
occur in this chart. -/
theorem cover [RegAPI] {a : Hy U}
    (hr : Ev (Root p.γ p.P 600000 p.s p.u a))
    (ha : a - p.u ≺₀g[Iso 600000 univ] 1) :
    ∃ x : Hy (V d), ‖x‖ ≺₀ 1 ∧ Ev (p.F x = 0 ∧ a = p.v x) := by
  let x : Hy (V d) := p.B.read (a - p.u)
  have hx : ‖x‖ ≺₀ 1 := Budget.little_base.mp (p.reg.read_bound le_rfl
    (ha.iso_wave_univ (hr.mono fun h => h.tube.per) (by decide) (by norm_num)))
  have sol : Chart.TinySol p.γ p.P p.here p.B 600000 x (a - p.u) 0 := by
    refine ⟨?_,ha⟩
    filter_upwards [hr,p.ready] with _ h g
    refine ⟨h.tube, ?_, rfl⟩
    change (clip p.γ).eval (p.s.expand 0) (p.u + (a - p.u)) -
      (clip p.γ).eval (p.s.expand 0) p.u = _
    rw [add_sub_cancel, clip_eval h.ready, clip_eval g, h.solves, sub_self, map_zero]
  have e := ((p.fit le_rfl p.top_lo).diff ((p.spec hx).1.of_le p.mid_lo) sol).2.2 (.of_forall rfl)
  exact ⟨x,hx,e.mono fun e => ⟨neg_eq_zero.mpr e.2, by rw [v,e.1,add_sub_cancel]⟩⟩

end Session
end Stabilization.PeriodBranch
end

/-!
## Reduction and normalized secant identity

We prove an exact asymptotic identity for the knob residual in the
periodic chart. The secant is taken between points x,y at scale r tending
to zero, with x-y at possibly finer scale s, and we can independently
recenter it at a point a (also at scale r).

1. The secant of the *fields* divided by s tends (in a lower norm) to
   the neutral mode for the limit coordinate secant. Compactness via
   periodicity and chart bounds, and Taylor to first order, force this:
   the limit solves the linear border, and readings recover the input.
2. Now unsolve by Taylor up to second order. Besides the field secant
   / s we use also the field secants relative to a / r; this suffices
   for a strong limit of the second-order defect at the mixed scale.
3. Pass through the moving seam projection (kick + spectral coordinate
   extraction). A linear residual contributes exactly (1-action at a)
   applied to the initial seam coordinate; a border actuator goes through
   a matrix tending to identity. This uses the exact linear return; in
   particular we needn't sum secular growth on perturbed orbits here.

The resulting model is finite dimensional; cf. PeriodBranch.Model.

-/

section
namespace Stabilization.PeriodBranch.Session

open Stabilization.East SmoothBranching.Micro Stabilization.Branching.Micro

attribute [local irreducible] Nat.sub

variable {d : ℕ} (p : Session d)

abbrev mode := p.ref.mode p.R

/-- Seam projection of forced residual, around another point in the chart. -/
def project : Hy (V d → (U →ₗ[ℝ] V d)) :=
  fun a => (p.there a).get p.R ∘ₗ (p.there a).kick

def matrix : Hy (V d → (V d →L[ℝ] V d)) :=
  fun a => (p.project a ∘ₗ p.B.emit).toContinuousLinearMap

def coord : Hy (V d → (U →ₗ[ℝ] V d)) :=
  fun a => (p.there a).get p.R ∘ₗ trace 0

abbrev E : Hy (U → U) :=
  (clip p.γ).eval (p.s.expand 0)
abbrev D : Hy (V d → U → U) :=
  fun a => (clip p.γ).deval (p.s.expand 0) (p.v a)

theorem emit (b) : shop.Tube p.P 40 (p.B.emit b) :=
  (p.emit_tube b).of_le (le_trans (by decide) p.top_lo)

theorem recenter [UIdx] (a x : V d) :
    p.v a + (p.w x - p.w a) = p.v x := by
  unfold v
  rw [add_assoc,add_sub_cancel]

variable {x y a : Hy (V d)} {z : V d} {r : Hy ℝ} [BaseAPI]

theorem frame : Frame p.θ p.γ p.P p.final p.s₀ p.u₀ p.β p.R :=
  p.center.frame.mono p.floors (Nat.sub_le ..)

theorem identify [Square.API] {w : U} {b : V d}
    (hw : shop.Tube p.P 40 w) (read : p.B.read w = z)
    (e : (clip p.γ).deval (p.s₀.expand 0) p.u₀ w = p.B.emit b) :
    w = p.mode z := by
  have sq := p.frame.packet.facts
  have seam : p.ref.get p.R (w.pair 0) =
      p.ref.action p.R (p.ref.get p.R (w.pair 0)) +
        p.ref.get p.R (p.ref.kick (p.B.emit b)) :=
    sq.periodic hw e
  rw [p.kick_emit, p.center.neutral] at seam
  have hb : b = 0 := add_left_cancel (seam.symm.trans (add_zero _).symm)
  rw [hb,map_zero] at e
  have m := sq.neutral p.center.neg.le p.center.neutral
  have id : w = p.mode (p.ref.get p.R (w.pair 0)) :=
    m.identify hw e
  rw [id,p.read_mode] at read
  exact read ▸ id

variable [Chart.API]

theorem tube (hx : ‖x‖ ≺₀ 1) (hy : ‖y‖ ≺₀ 1) :
    Ev (shop.Tube p.P 42 (p.w x - p.w y)) := by
  filter_upwards [p.equation hx,p.equation hy] with _ hx hy using
    (hx.tube.sub hy.tube).of_le (le_trans (by decide) p.mid_lo)

theorem residual (hx : ‖x‖ ≺₀ 1) (hy : ‖y‖ ≺₀ 1) :
    Ev (p.E (p.v x) - p.E (p.v y) = p.B.emit (p.b x - p.b y)) := by
  filter_upwards [p.equation hx,p.equation hy] with _ hx hy
  rw [map_sub, ← hx.eval, ← hy.eval, sub_sub_sub_cancel_right]
  rfl

section
variable [RegAPI] [Square.API] [Taylor.API]

/-- Every scaled chart secant is tangent in the limit to the reference mode.
Use compactness with room: the solved fields (even normalized differences)
have much more regularity than is needed to use the seam return. -/
theorem tangent (hx : ‖x‖ ≺₀ 1) (hy : ‖y‖ ≺₀ 1) (nr : Ev (r ≠ 0)) (sr : r ≺₀ 1)
    (hz : r⁻¹ • (x-y) ⇝ z) :
    Lim (Iso 42 univ) (r⁻¹ • (p.w x - p.w y)) (p.mode z) := by
  have tube : Ev (shop.Tube p.P 42 (r⁻¹ • (p.w x - p.w y))) :=
    (p.tube hx hy).mono fun t => t.smul _
  obtain ⟨bd,bb⟩ := p.diff hx hy
  have sz := scaled_bound nr hz
  obtain ⟨w,l⟩ := capture_field (j := 42) p.pos
    (rescale Iso_valid nr (bd.trans_base sz)) tube (by decide)
  obtain ⟨b,lb⟩ : ∃ b : V d, r⁻¹ • (p.b x - p.b y) ⇝ b := by
    have g := rescale Gauge.ofNorm_valid nr
      (gbound_ofNorm_iff.mpr (Budget.bound_base.mpr (bb.trans sz)))
    obtain ⟨C,_,hc⟩ := Gauge.ofNorm_valid.evValid.bound_one.mp g
    exact exists_near_of_norm_le hc
  have read : p.B.read w = z := by
    have per := tube.mono fun t => t.per
    have wave := l.wave (s := 20) per (by decide) (by norm_num)
    have lr := lim_norm.mp (wave.apply (p.reg.read_mem le_rfl))
    apply lr.eq_of_eq hz
    filter_upwards [p.equation hx,p.equation hy] with _ hx hy
    rw [map_smul, map_sub, hx.read, hy.read]
  have first := (p.frame.hubNear (p.shift hy)).first_lim nr sr l
  have emitted := (lim_norm.mpr lb).apply (Iso_valid.on_Rpi (L := p.B.emit) (fun b => (p.emit b).iso))
  have id : w = p.mode z := p.identify ((l.tube tube).of_le (by decide)) read
    (first.iso_unique (emitted.congr (by
      filter_upwards [p.residual hx hy] with _ e
      change p.B.emit _ = r⁻¹ • (p.E (p.v y + _) - p.E (p.v y))
      rw [p.recenter,e,map_smul])))
  exact id ▸ l

end

variable [RegAPI] [Return.API]

theorem coord_lim [ParaPhysAPI] (ha : ‖a‖ ≺₀ 1) {u : Hy U}
    (tube : Ev (shop.Tube p.P 42 u)) (hu : Lim (Iso 42 univ) u (p.mode z)) :
    p.coord a u ⇝ z := by
  have ca := p.shift ha
  have g := (hu.trace_lim p.frame.strong.torus tube).get p.frame.frozen.toBase
    (p.frame.limit_ret ca p.β) (p.frame.nearby ca)
  have cd := Iso_class (Iso_of_le hu.mem.choose_spec (by decide : 1+1 ≤ 42)) isOpen_univ
  rw [cd.trace_eq (mem_univ _), p.frame.facts.mode_pair] at g
  have e : p.ref.get p.R (p.ref.emb p.R z) = z := p.frame.facts.frames.left z
  rw [e] at g
  exact g

variable [RunAPI]

theorem project_lim (ha : ‖a‖ ≺₀ 1) {u : Hy U} {f : U}
    (tube : Ev (shop.Tube p.P 40 u)) (hu : Lim (Iso 40 univ) u f) :
    p.project a u ⇝ p.ref.get p.R (p.ref.kick f) :=
  have ca := p.shift ha
  have b := p.frame.frozen.toBase
  have l := p.frame.limit_ret ca p.β
  (hu.kick_lim b l tube).get b l (p.frame.nearby ca)

theorem matrix_lim (ha : ‖a‖ ≺₀ 1) : p.matrix a ⇝ 1 := by
  refine frame_limit (fun z => ⟨z, .const z, ?_⟩)
  have h := p.project_lim ha (.of_forall (p.emit z)) (.const Iso_valid (p.emit z).iso)
  rw [p.kick_emit] at h
  exact h

variable [Square.API] [Taylor.API] {s : Hy ℝ}

theorem via_seam (ha : ‖a‖ ≺₀ 1) {u : Hy U} {b : Hy (V d)} {f : U}
    (tube : Ev (shop.Tube p.P 42 u))
    (defect : Lim (Iso 40 univ) ((r*s)⁻¹ • (p.B.emit b + p.D a u)) f) :
    p.matrix a ((r*s)⁻¹ • b) - (r⁻¹ • (p.N a - 1)) (p.coord a (s⁻¹ • u))
      ⇝ p.ref.get p.R (p.ref.kick f) := by
  have g := p.frame.persist (p.shift ha)
  have sup : Ev (shop.Tube p.P 40 (p.D a u)) := by
    filter_upwards [g,tube] with _ g tube
    exact g.packet.firm.deval_tube tube (by decide) (le_trans (by decide) p.floors)
  have sup' : Ev (shop.Tube p.P 40 ((r*s)⁻¹ • (p.B.emit b + p.D a u))) :=
    sup.mono fun h => ((p.emit _).add h).smul _
  apply (p.project_lim ha sup' defect).congr
  filter_upwards [g,tube] with _ g tube
  have seam := g.packet.facts.periodic (tube.of_le (by decide : 40 ≤ 42)) rfl
  have cd := Iso_class (Iso_of_le tube.iso.choose_spec (by decide : 1+1 ≤ 42)) isOpen_univ
  rw [← cd.trace_eq (mem_univ _)] at seam
  change p.coord a u = p.N a (p.coord a u) + p.project a (p.D a u) at seam
  have neg : (p.N a - 1) (p.coord a u) = - p.project a (p.D a u) :=
    (neg_sub _ _).symm.trans (congrArg Neg.neg (sub_eq_of_eq_add' seam))
  rw [map_smul, map_add, map_smul, map_smul, smul_apply,
    map_smul, neg, ← mul_smul, ← mul_inv, smul_neg, sub_neg_eq_add, smul_add]
  rfl

omit [RegAPI] [Return.API] [RunAPI] [Square.API] [Chart.API] [BaseAPI] in
theorem quad (Y Z : V d) :
    p.ref.get p.R (p.ref.kick
      ((-(1/2):ℝ) • (clip p.γ).d2eval p.hub.scene p.u₀ (p.mode Y) (p.mode Z))) =
    p.Q Y Z := by
  have r := p.center.frame.ready
  have e : (clip p.γ).d2eval p.hub.scene p.u₀ (p.mode Y) (p.mode Z) =
      p.hub.scene.d2F p.u₀ (p.mode Y) (p.mode Z) :=
    funext fun _ => funext fun _ => (Taylor.API.clip_eq
      (fun _ _ => r _ _ trivial) _ _ (r _ _ trivial)).1
  rw [e]
  exact p.center.quad Y Z

theorem model [ParaPhysAPI]
    {A : V d →L[ℝ] V d} {σ : Hy ℝ}
    (nn : Ev (0 ≤ σ)) (small : σ ≺₀ 1)
    (linear : ‖(ret p.γ p.P p.β p.s p.u).action p.R - 1 - σ • A‖ ≺₀ σ) :
    Model A p.Q σ p.F p.N := by
  refine ⟨nn,small,p.zero.mono And.right,?_,?_⟩
  · refine Bound.trans_little (.of_ev_eq ?_) linear
    filter_upwards [p.zero] with _ e
    rw [← e.1]
  intro r s nr ns sr ss x y a X Y C Z hx hy ha hz
  have tx := (scaled_bound nr hx).trans_little sr
  have ty := (scaled_bound nr hy).trans_little sr
  have ta := (scaled_bound nr ha).trans_little sr
  have tangent := p.tangent tx ty ns ss hz
  have tube := p.tube tx ty
  refine ⟨p.matrix a, p.coord a (s⁻¹ • (p.w x - p.w y)), p.matrix_lim ta,
    p.coord_lim ta (tube.mono fun t => t.smul _) tangent, ?_⟩
  rw [← p.quad, map_add]
  apply p.via_seam ta tube
  have vx := p.tangent tx ta nr sr (z := X-C) (by simpa only [smul_sub] using hx.sub ha)
  have vy := p.tangent ty ta nr sr (z := Y-C) (by simpa only [smul_sub] using hy.sub ha)
  have h := (p.frame.hubNear (p.shift ta)).second_lim (z := p.mode Z) nr ns sr vx vy
    (by simpa only [sub_sub_sub_cancel_right] using tangent)
  rw [neg_smul, ← neg_one_smul ℝ]
  apply ((h.smul Iso_valid (-1)).congr)
  filter_upwards [p.residual tx ty] with _ e
  rw [sub_sub_sub_cancel_right]
  change (-1:ℝ) • ((r*s)⁻¹ • (p.E (p.v a + _) - p.E (p.v a + _) - p.D a _)) = _
  rw [p.recenter,p.recenter,e,neg_one_smul,← smul_neg,neg_sub,sub_eq_add_neg,← map_neg]
  unfold F
  rw [neg_sub, neg_sub_neg, add_comm]

end Stabilization.PeriodBranch.Session
end

/-!
## Assembling and uniformizing
-/

section
namespace Stabilization.PeriodBranch

open Filter Stabilization.East SmoothBranching.Micro Stabilization.Branching.Micro

attribute [local irreducible] Nat.sub

theorem ev_cost {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E}
    (hp : p.Valid) {x : Hy E} {r : Hy ℝ} (nn : Ev (0 ≤ r)) (h : x ≲g[p] r) :
    ∀ᶠ C : ℝ in atTop, Ev (p x (C*r)) := by
  obtain ⟨a,_,hc⟩ := hp.evValid.bound_iff.mp h
  filter_upwards [eventually_ge_atTop a] with C le
  filter_upwards [nn,hc] with _ n g
  rw [abs_of_nonneg n] at g
  exact hp.mono g (mul_le_mul_of_nonneg_right le n)

theorem radius (Q : Hy (ℝ → Prop))
    (h : ∀ δ : Hy ℝ, δ ≺₀ 1 → Ev (Q δ)) :
    ∃ δ > (0 : ℝ), Ev (Q δ) := by
  obtain ⟨s,hs,e⟩ := exists_set_of_near (l := 𝓝 (0:ℝ)) Q fun δ hd =>
    h δ (by rw [little_iff_isLittleO, Asymptotics.isLittleO_one_iff]; exact hd)
  obtain ⟨δ,hδ,m⟩ := (Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hs) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ∈ s).exists
  exact ⟨δ,hδ,e.mono fun e => e δ m⟩

variable [BaseAPI] [Return.API] [RegAPI] [ClipAPI] [RunAPI] [ParaPhysAPI]
  [Square.API] [Taylor.API] [Chart.API]

theorem Session.solve {d : ℕ} (p : Session d)
    {ι : Type} [Finite ι] {A : V d →L[ℝ] V d} {indices : ι → ℕ} {y : ι → V d}
    (design : RootDesign A p.Q indices y)
    {σ : Hy ℝ} (nn : Ev (0 ≤ σ)) (hσ : σ ≺₀ 1)
    (linear : ‖(ret p.γ p.P p.β p.s p.u).action p.R - 1 - σ • A‖ ≺₀ σ) :
    ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ),
      Ev (∃ v, Family p.θ p.γ p.P p.final p.s p.u p.β p.R indices y δ C σ v) := by
  obtain ⟨x,h⟩ := (p.model nn hσ linear).roots design
  have t := h.tiny hσ
  let covers : Hy (ℝ → Prop) := fun δ =>
    ∀ w, Root p.γ p.P 600000 p.s p.u w → Iso 600000 univ (w - p.u) δ →
      ∃ i, w = p.v (x i)
  obtain ⟨δ,hδ,all⟩ := radius covers (by
    intro _ hr
    refine ev_forall.mpr fun w => ev_imp.mpr fun root => ev_imp.mpr fun size => ?_
    obtain ⟨z,g,e⟩ := p.cover root ⟨_,size,Budget.little_base.mpr hr⟩
    obtain ⟨i,eq⟩ := h.all g (e.mono And.left)
    filter_upwards [e,eq] with _ e eq using ⟨i,e.2.trans (congrArg _ eq)⟩)
  have cost := eventually_all.mpr fun i =>
    ev_cost Iso_valid nn ((p.size (t i)).trans_base (h.size i))
  have norm := eventually_all.mpr fun i =>
    ev_cost Gauge.ofNorm_valid nn (gbound_ofNorm_iff.mpr (Budget.bound_base.mpr (h.action i)))
  obtain ⟨C,hC,hv,hn⟩ := ((eventually_gt_atTop 0).and (cost.and norm)).exists
  have frame := p.center.frame.mono p.floors (Nat.sub_le ..)
  exact ⟨δ,hδ,C,hC,
    filter_all _j => ⟨fun i => p.v (x i),
      ¡(eventually_all.mpr fun i => frame.persist (p.shift (t i))),
      ¡(eventually_all.mpr fun i => p.root (t i) (h.root i)),
      ¡(eventually_all.mpr hv),
      fun i z => (congrArg _ ((¡(eventually_all.mpr h.zero)) i z)).trans (¡(p.zero)).1,
      fun {w} => (¡all) w,
      ¡(eventually_all.mpr hn),
      ¡(eventually_all.mpr h.index),
      ¡(eventually_all.mpr (h.det_pos hσ)),
      ¡(h.distinct)⟩⟩

public theorem provide [Trim.API] [Machine.ColumnAPI] : API := by
  constructor
  intro d ι _ A Q indices y θ γ P k s u β R c design σ nn hσ s' u' close linear
  have hk := c.level
  have lo : 600000 ≤ k-1000 := by omega
  have ret₀ : (ret γ P 0 s u).Frozen (((k-1000:ℕ):ℝ)-20) := by
    apply c.frame.toBase.frozen (by norm_num)
    · apply le_sub_iff_add_le.mpr
      exact le_trans (by norm_num [Machine.threshold]) (Nat.cast_le.mpr lo)
    · rw [sub_add_cancel]
      exact Nat.cast_le.mpr (Nat.sub_le ..)
  obtain ⟨t,ht,_,aim,read⟩ := Trim.exists_aligned c.frame.packet c.neg.le c.neutral
    (le_trans (by decide) lo) (by omega) ret₀
  have wires := ht.wired.wires (by omega) c.frame.one
  let p : Session d := ⟨θ,γ,P,k,s,u,β,R,Q,s',u',c,close,t.border P,
    wires.regular.of_le (le_trans (by norm_num) (Nat.cast_le.mpr lo)),
    ht.noKernel,wires.emit,read, fun b => DFunLike.congr_fun aim b⟩
  exact p.solve design nn hσ linear

end Stabilization.PeriodBranch
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.PeriodBranch.provide

end

end OAI.MathematicalPhysics.VacuumCollapse
