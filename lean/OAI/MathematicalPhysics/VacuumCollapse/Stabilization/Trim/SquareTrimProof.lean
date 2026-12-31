module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trim.SquareTrimAPI
public import OAI.MathematicalPhysics.VacuumCollapse.IVSquareCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.Border.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.DualSeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.DampAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Reactor.Voltage
import OAI.MathematicalPhysics.VacuumCollapse.IVDualReverse
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Tools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVBorderPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.Border.Proof
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.BoxProof
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trim

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Provider for the fixed trim

Part of IV Ha7 (periodic obstruction polynomial) and its use in Mc.
See `TrimAPI` for the definitions. Provides `Trim.API`.
The columns are RHS forces (with the sign that the primal residual
**equals** the source). We also subtract background residual while
varying the base. Thus in order one we solve the linearized equation
with unknown source coefficients D1 and prescribe readings x; in
order two there is a known additional forcing term (negative half
the Hessian applied to order-one solutions). Here we use the clipped
reduced wave equation, also for base cells not necessarily on-shell.

This file:

* A border solving the period problem under no-kernel; estimates;
  basic facts of the defects.
* Box estimates for variation through a family of machines.
* Transfer of the border to the literal dual machine on the
  complementary domain; adjoint tests.

As in the paper we use a finite-rank border. Its construction in
the neutral case, the seam projection formulas relating D1, D2
to the return, and their use for rank hypotheses, are not in
this file. Here we assume given columns and reading functionals
specified by periodic Tube fields (so not requiring localization
any stricter than the homogeneous chamber support condition),
forming a good border with no kernel. In particular we analyze
regularity of D1, D2 under variation *without* assuming a neutral
center. Like in `Square`, we use cube estimates with regularity
loss instead of differentiating an inverse on fixed spaces.

The adjoint test fields let us compute how much a source costs in
the border. In the basic identity, the primal solution takes readings
x and prescribed forcing f, plus source with coefficients y chosen
to make the seam periodic. The dual solution takes readings a,
zero prescribed forcing, and has source coefficients b. Then Green
gives

    〈f, Z(a)〉 + a·y = b·x.

In particular b = D1ᵀa. Taking an arbitrary primal periodic
perturbation u, its linearized residual thus satisfies

    〈Lu, Z(a)〉 = a·D1(read u).

This also works off the neutral set; the dual machine fields now
have sources, given by summing the primal reading rows against b
(and time-reversing). They too vary smoothly via the border
estimate, now in the opposite shop.

Technical choices: same seam time zero in both clocks; reverse
the fields before pairing; adjoint equations in the opposite
shop (so field values outside the shop play no role); cube and
smoothness estimates for high canonical representatives; the
same fixed columns/readings while varying reactor fields, local
settings and (for some estimates) the delayed feedback.
-/

set_option autoImplicit false

noncomputable section
section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.FilterAll
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

set_option synthInstance.maxSize 1024

variable {d : ℕ} {t : Trim d} {P : ℝ} {c : Shop} {k : ℕ} {γ : ℕ} {h : Cell}
  {l : Machine SymIx}

section

/-!
## Fixed row and column estimates for trim

The same solver estimates are used for the defect and for the adjoint
test. Common hypotheses (`Pact`): square bordered system with
no kernel, high-frequency cold, high regularity. We deduce
invertibility through a range of regularities and persistence
under perturbation. This already gives the basic rules of the
two defects (`Facts`) in the primal problem.
-/

theorem cls_cont {u : U} {j} (h : u.Class j univ) : Continuous u.uncurry :=
  continuous_iff_continuousAt.mpr fun x => tx_sp x ▸ (h _ trivial _).continuousAt

namespace Wired

theorem lower (ht : t.Wired c P k) {j} (hj : j ≤ k) : t.Wired c P j :=
  ⟨fun i => (ht.row i).of_le hj, fun i => (ht.col i).of_le hj⟩

theorem emits (ht : t.Wired c P k) (x : V d) : c.Tube P k (t.emit x) := by
  rw [emit, LinearMap.sum_apply]
  exact Shop.tube_mem.mp ((Shop.tube_valid (c := c) (P := P) (k := k)).dom.sum_mem
    fun i _ => Shop.tube_mem.mpr ((ht.col i).smul _))

theorem reads (ht : t.Wired c P k) (lo : 0 < k) :
    ∀ {u : U}, Continuous u.uncurry → ∀ i, t.read P u i = brickPair 0 P (t.row i) u :=
  Classical.epsilon_spec (p := fun (L : U →ₗ[ℝ] V d) =>
    ∀ w, Continuous w.uncurry → ∀ i, L w i = brickPair 0 P (t.row i) w)
    ⟨LinearMap.pi (fun i => brickForm 0 P (t.row i)), fun _ hw i =>
      brickForm_eq_of_cont (continuousOn_finsetSum _ fun j _ =>
        ((continuous_pi_iff.mp (cls_cont ((ht.row i).cd lo)) j).mul
          (continuous_pi_iff.mp hw j)).continuousOn)⟩ _

open Filter MeasureTheory in
theorem facts [RegAPI] (ht : t.Wired c P k) (lo : 0 < k) : t.WireFacts c P k := by
  refine ⟨ht.reads lo, ht.emits,
    fun x => (ht.emits x).periodic,
    fun x => ((ht.emits x).live lo).force_mem (ht.emits x).iso lo le_rfl, ?_⟩
  obtain ⟨D, hD, h⟩ := Tri_iso (E := Ten ℝ) 0
  choose A hA using fun i => (ht.row i).iso
  let D' i := (Fintype.card SymIx : ℝ) * (A i * D) * volume.real (brick 0 P)
  have ev : ∀ᶠ C in atTop, ∀ i, D' i ≤ C := eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨C, hC, hD'⟩ := ((eventually_ge_atTop (0:ℝ)).and ev).exists
  refine ⟨C, fun u B hu => (pi_norm_le_iff_of_nonneg
    (mul_nonneg hC (Wave_valid.nonneg hu))).mpr fun i => ?_⟩
  have hh := h (WS_tri (WS_of_le (Wave_iff.mp hu).2.1 (by norm_num) le_rfl))
  change ‖t.read P u i‖ ≤ _
  rw [ht.reads lo (cls_cont (Wave_iff.mp hu).1)]
  refine le_trans (brickPair_bound (fun _ _ => Iso_eval (hA i) trivial _)
    (fun _ _ => Iso_eval hh trivial _)) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hD' i) (Wave_valid.nonneg hu))
  dsimp [D']
  ac_rfl

end Wired

open Stabilization.Branching.Ha.Machine SmoothBranching.Ha.Machine

/-- A regular square problem with high bounds. `k` is the level of
establishment and we have wave results through `k+1`. -/
structure Pact (t : Trim d) (l : Machine SymIx) (c : Shop) (P : ℝ) (k : ℕ) : Prop where
  hot : Hot (k+1)
  shiny : l.Shiny P (k+1)
  frozen : Return.Frozen ⟨l, c, P, 0⟩ k
  wired : t.Wired c P (k+1)
  nk : (t.border P).NoKernel l c P 32

namespace Pact

variable (ht : t.Pact l c P k)
include ht

theorem fit : l.Fit c := ht.frozen.fit

theorem post [LabelAPI] : l.Post c P k := ht.frozen.toBase.post

theorem window [LabelAPI] : l.Window univ := ht.post.ready.window_univ

variable [ThermalAPI] {v : Hy (Machine SymIx)}
  (hv : l.ShinyNear P (k+1) v) (hf : Ev (v.Fit c))
include hv hf

theorem limit : Return.Limit ⟨l, c, P, 0⟩ k ⟨v, c, P, 0⟩ :=
  ⟨.of_forall rfl, .of_forall rfl, .of_forall rfl, hv.moving.mono fun h => h.period, hf,
   hv.similar ht.hot (by simp)⟩

variable [RegAPI] [Border.API] [Return.API]

theorem uniform {s : ℝ} (lo : 32 ≤ s) (hi : s ≤ k+1) :
    Border.Uniform (t.border P) v c P s :=
  (ht.nk.mono lo).persist ((ht.wired.facts (by omega)).regular.of_le (by simpa))
    ht.frozen.est ht.fit ht.frozen.periodic lo hi
    (ht.frozen.spectral.cold ((by norm_num : (1:ℝ) ≤ 32).trans lo) hi)
    (ht.limit hv hf).similar hf (ht.limit hv hf).periodic

theorem near : Ev (t.Pact v c P k) := by
  have lo : 32 ≤ threshold := by norm_num [threshold]
  obtain ⟨C, hC⟩ := ht.uniform hv hf le_rfl
    ((lo.trans ht.frozen.est.level).trans (le_add_of_nonneg_right zero_le_one))
  have fr := (ht.frozen.spectral.nearby (ht.limit hv hf)).frozen
  filter_upwards [hC, hv.moving, fr] with _ hw hs h
    using ⟨ht.hot, hs, h, ht.wired, hw.noKernel⟩

omit hv hf
variable {j : ℕ} {f : U}

theorem spec {s : ℝ} (lo : 32 ≤ s) (hi : s ≤ k+1)
    (hj : 0 < j) (hs : s ≤ j) (h : c.Tube P j f) (x) :
    (t.border P).Solution l c P s f x ((t.border P).solve l c P (f, x)).1
      ((t.border P).solve l c P (f, x)).2 :=
  let hw := ht.uniform ht.shiny.near_self (.of_forall ht.fit) lo hi
  hw.choose_spec.exists.choose_spec.spec
    ((h.live hj).force_mem h.iso hj hs) h.periodic x

theorem tube [LabelAPI] (lo : 12 ≤ j) (hi : j+20 ≤ k+1)
    (h : c.Tube P (j+20) f) (x) :
    c.Tube P j ((t.border P).solve l c P (f, x)).1 :=
  have sp := ht.spec (s := j+20)
    (by exact_mod_cast (by omega : 32 ≤ j+20)) (by exact_mod_cast hi)
    (by omega) (by simp) h x
  have g := h.add ((ht.wired.emits ((t.border P).solve l c P (f, x)).2).of_le hi)
  ⟨sp.sol.live.per, fun _ => sp.sol.live.safe _ trivial, sp.periodic,
    ht.shiny.iso ht.hot ht.fit .univ ht.window hi sp.sol g.per g.iso⟩

end Pact

namespace Primed

variable (ht : t.Primed γ P h k)
include ht

theorem big : 500100 ≤ k := ht.firm.level

theorem pact [ThermalAPI] : t.Pact (machine γ h) h.shop P (k-20) := by
  have b := ht.big
  exact ⟨by unfold Hot; omega, (ht.firm.hub.shiny b).of_le (by omega),
    by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; exact ht.frozen,
    ht.wired.lower (by omega), ht.noKernel⟩

theorem lower [Return.API] {j} (lo : HubLevel j) (hi : j ≤ k) : t.Primed γ P h j :=
  have b : (500100:ℝ) ≤ j := by exact_mod_cast (show 500100 ≤ j from lo)
  ⟨ht.firm.of_le lo hi, ht.frozen.of_le (by unfold threshold; linarith only [b])
    (sub_le_sub_right (by exact_mod_cast hi) _),
    ht.wired.lower hi, ht.noKernel⟩

theorem near_fit [LabelAPI] {v : Hy Cell} (hv : HubNear γ P h k v) :
    Ev ((machine γ v).Fit h.shop) := by
  filter_upwards [hv.persist, hv.shop] with _ b e
  rw [← e]
  exact b.fit ht.big

theorem near_shiny [ThermalAPI] {v : Hy Cell} (hv : HubNear γ P h k v) :
    (machine γ h).ShinyNear P (k-20+1) (machine γ v) :=
  hv.shiny_near.of_le (by have := ht.big; omega)

variable [RegAPI] [Return.API] [Border.API] [ThermalAPI]

variable [LabelAPI] [ClipAPI]

theorem persists {v : Hy Cell} (hv : HubNear γ P h k v) :
    Ev (t.Primed γ P v k) := by
  filter_upwards [ht.firm.persists_firm hv, hv.shop,
    ht.pact.near (ht.near_shiny hv) (ht.near_fit hv)] with _ f e p
  rw [← e] at p
  refine ⟨f, ?_, e ▸ ht.wired, p.nk⟩
  have b := p.frozen
  rw [Nat.cast_sub (by have := ht.big; omega), Nat.cast_ofNat] at b
  exact b

theorem edit (lo : HubLevel (k-1)) (hs : Strong γ P h k) :
    ∀ᶠ q in (dialGauge P k).around h.dial, t.Primed γ P (h.edit q) (k-1) :=
  dial_valid.around_uf_iff.mpr fun _ hq =>
    (ht.lower lo (by omega)).persists (hs.edit_near lo hq)

variable [RunAPI]

theorem holds {j : ℕ} (lo : 200 ≤ j) (hi : j ≤ k)
    {f} (hf : h.shop.Tube P j f) (x) :
    t.Holds γ P h (j-100) f x (t.solve γ P h (f, x)).1 (t.solve γ P h (f, x)).2 :=
  have sp := ht.pact.spec le_rfl (by exact_mod_cast (by omega : 32 ≤ k-20+1))
    (by omega) (by exact_mod_cast (by omega : 32 ≤ j)) hf x
  ⟨ht.pact.tube (by omega) (by omega) (hf.of_le (by omega)) x,
   ht.firm.deval_of_sol sp.sol, sp.read⟩

theorem one (x) : t.Holds γ P h (k-100) 0 x (t.Y γ P h x) (t.D1 γ P h x) :=
  ht.holds (by have := ht.big; omega) le_rfl .zero _

theorem y_class (x) : (t.Y γ P h x).Class 2 univ :=
  (ht.one x).tube.cd (by have := ht.big; omega)

theorem y_sol [Micro.ParaPhysAPI] (hz : t.D1 γ P h = 0) (x) :
    (machine γ h).Sol h.shop 32 univ 0 (t.Y γ P h x) :=
  ht.firm.sol_tube (ht.one x).tube (by norm_num)
    (by exact_mod_cast (by have := ht.big; omega : 32+1 ≤ k-100))
    (by simp only [(ht.one x).eqn, hz, zero_apply, map_zero, add_zero])

theorem y_inj (x) (hx : ∀ s, EqOn (t.Y γ P h x s) 0 h.shop.out) : x = 0 :=
  have hz : t.Y γ P h x = 0 := funext fun s => funext fun _ => hx s (by rw [ht.firm.torus.out]; trivial)
  (ht.one x).read.symm.trans (by rw [hz, map_zero])

variable [Taylor.API]

theorem source_symm (x y) : t.source γ P h x y = t.source γ P h y x :=
  funext fun _ => ht.firm.force_symm .univ (ht.y_class _) (ht.y_class _) trivial

theorem D2_eq : ∀ x y, t.D2 γ P h x y = (t.solve γ P h (t.source γ P h x y, 0)).2 := by
  let r := LinearMap.snd .. ∘ₗ t.solve γ P h ∘ₗ LinearMap.inl ..
  refine Classical.epsilon_spec (p := fun q : V d →L[ℝ] V d →L[ℝ] V d =>
    ∀ x y, q x y = r (t.source γ P h x y)) ?_
  refine Square.bilinear (fun x y => r (t.source γ P h x y)) (fun x y => by rw [ht.source_symm])
    (fun x y z => ?_) (fun x y a => ?_)
  · rw [← map_sub]
    apply congrArg
    unfold source
    rw [map_sub]
    exact funext fun _ => ht.firm.force_sub .univ (ht.y_class _) (ht.y_class _) (ht.y_class _) trivial
  · rw [← map_smul]
    apply congrArg
    unfold source
    rw [map_smul]
    exact funext fun _ => ht.firm.force_smul .univ (ht.y_class _) (ht.y_class _) a trivial

theorem facts [Micro.ParaPhysAPI] : t.Facts γ P h k := by
  have b := ht.big
  have src (x y) : h.shop.Tube P (k-200) (t.source γ P h x y) :=
    ht.firm.force_tube (by omega) (by omega)
      ((ht.one x).tube.of_le (by omega)) ((ht.one y).tube.of_le (by omega))
  refine ⟨ht.holds, ?_, ht.one, fun x y => ?_, fun x y => ?_⟩
  · intro j lo f x w b hw
    exact ht.noKernel.solve_eq
      ⟨hw.tube.periodic,
        ht.firm.sol_tube hw.tube (by norm_num) (by exact_mod_cast (by omega : 32+1 ≤ j)) hw.eqn,
        hw.read⟩
  · rw [ht.D2_eq, show k-300 = k-200-100 by omega]
    exact ht.holds (by omega) (by omega) (src x y) 0
  · rw [ht.D2_eq, ht.D2_eq, ht.source_symm]

end Primed

section Cost

variable [RegAPI] [Return.API] [Border.API] [ThermalAPI] [LabelAPI] {s : ℝ} {j : ℕ}

theorem tri_cost {v : Hy (Machine SymIx)}
    (ht : t.Pact l c P k) (hv : l.ShinyNear P (k+1) v) (hc : Ev (v.Fit c))
    (lo : 32 ≤ s) (hj : j+20 ≤ s) (hi : s ≤ k+1)
    {f : Hy U} {x : Hy (V d)} {A : Hy ℝ}
    (hf : Ev (c.Tube P 100 f)) (htf : Ev (Tri (s-1) j univ f A)) (hx : Ev (‖x‖ ≤ A)) :
    ((t.border P).solve v c P (f, x)).1 ≲g[Tri s (j+2) univ] A ∧
    ‖((t.border P).solve v c P (f, x)).2‖ ≲[Budget.base] A := by
  have hf' : f ≲g[c.force s univ] A :=
    ⟨A, filter_all _i => ⟨fun _ _ => (¡hf).safe _,
        continuousOn_pi.mpr (fun x _ ht =>
          (((¡hf).cd (by decide : 0 < 100)).time ht x).continuousAt.continuousWithinAt),
        Tri_ws_zero ¡htf⟩, .refl _⟩
  have hw := ht.uniform hv hc lo hi
  have hz := hw.spec hf'.mem (hf.mono fun h => h.periodic) x
  obtain ⟨w, b⟩ := hw.cost hz hf' (gbound_ofNorm_iff.mp ⟨A, hx, .refl _⟩)
  have boot := hv.near_boot ht.hot hc (.of_forall .univ)
    ((ht.near hv hc).mono fun h => h.window)
  refine ⟨boot.tri hj (by simpa) (hz.mono fun h =>
    h.sol.of_le ((by norm_num : (20:ℝ) ≤ 32).trans lo)) w ?_, b⟩
  refine Tri_evValid.add
    ⟨A, htf.mono (fun h => Tri_of_le h (sub_le_sub_left (by norm_num) _) le_rfl), .refl _⟩
    ((gbound_ofNorm_iff.mpr b).of_op_mem (Tri_valid.on_Rpi fun y => ?_))
  have hy := ht.wired.emits y
  obtain ⟨D, _, hd⟩ := Iso_tri (E := Ten ℝ) k
  have jk : (j:ℝ) ≤ k := by linarith only [hj, hi]
  exact ⟨_, Tri_of_le (hd hy.iso.choose_spec hy.per)
    (by linarith only [hi]) (by exact_mod_cast jk)⟩

omit [RegAPI] [Return.API] [Border.API] [ThermalAPI] [LabelAPI] in
theorem large {r A C : Hy ℝ} (hc : ∀ d : ℝ, Ev (d ≤ C))
    (h : r ≲[Budget.base] A) (ha : Ev (0 ≤ A)) : Ev (r ≤ C * A) := by
  obtain ⟨D, _, hd⟩ := Budget.bound_base.mp h
  filter_upwards [hd, ha, hc D] with _ hd ha hc
  rw [abs_of_nonneg ha] at hd
  exact (le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_right hc ha))

theorem Primed.cost (ht : t.Primed γ P h k)
    (hk : HubLevel (k-1)) (hs : Strong γ P h k)
    (lo : 32 ≤ s) (hj : j+20 ≤ s) (hi : s+20 ≤ k) :
    ∃ C > (0 : ℝ), ∀ᶠ q in (dialGauge P k).around h.dial, t.Cost γ P (h.edit q) s j C := by
  have high : s ≤ ↑(k-1-20) + 1 := by
    have := ht.big
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat]
    linarith only [hi]
  let C : Hy ℝ := UIdx.index
  have hc (d : ℝ) : Ev (d ≤ C) :=
    (ev_index ⌈d⌉₊).mono fun h => (Nat.le_ceil d).trans (Nat.cast_le.mpr h)
  suffices he : Ev (∀ᶠ q in (dialGauge P k).around h.dial, t.Cost γ P (h.edit q) s j C) by
    obtain ⟨i, hc', he'⟩ := ((hc 1).and he).exists
    exact ⟨_, zero_lt_one.trans_le hc', he'⟩
  refine dial_valid.evValid.around fun q hq =>
    ev_forall.mpr fun f => ev_forall.mpr fun A => ev_forall.mpr fun x =>
      ev_imp.mpr fun hf => ev_imp.mpr fun htf => ev_imp.mpr fun hx => ?_
  have h₀ := ht.lower hk (by omega)
  have hv := hs.edit_near hk hq
  obtain ⟨⟨_, hw, hbound⟩, hb⟩ := tri_cost h₀.pact (h₀.near_shiny hv) (h₀.near_fit hv)
    lo hj high hf htf hx
  have ha := htf.mono fun h => Tri_valid.nonneg h
  filter_upwards [hw, large hc hbound ha, large hc hb ha] with _ hw hl hb
  exact ⟨Tri_valid.mono hw hl, hb⟩

end Cost

end

section

/-!
## Box estimates for a fixed trim

Hypotheses (`Pact`): fixed border at reference machine,
high-frequency control, no kernel. Solutions of periodic
problems near the reference then have uniform bounds. Here:
also bounds on mixed differences on regular boxes of machines
and data, costing regularity with dimension. We pay one wave
level per axis: freeze at initial vertex and treat the mixed
commutator as modified forcing, exactly as in the workshop.
The machine must also respect support (`Guard`). No extra
cost in the border, since it is fixed.
-/

open Stabilization.Branching.Ha.Machine SmoothBranching.Ha.Machine

/-- For any full-line solution the RHS must be safe. -/
def Guard (l : Machine SymIx) (c : Shop) : Prop :=
  ∀ {s f u}, l.Sol c s univ f u → ∀ r, c.Safe r (f r)

namespace Pact

open Stabilization.Branching.Ha.BoxProof

theorem top {B : Box} {v : Cu (Machine SymIx)} {s : ℝ} {f u : Cu U} {x b : Cu (V d)}
    (h : B.At ((t.border P).Solution v c P s f x u b)) :
    (t.border P).Solution (vertex ∅ v) c P s
      (B.coeff B.axes f - B.coeff B.axes (v.op (fill B u))) (B.coeff B.axes x)
      (B.coeff B.axes u) (B.coeff B.axes b) where
  periodic := B.coeff_closed (Function.Periodic · P) (fun _ => rfl)
    (fun h h' => h.add h') (fun a _ h r => congrArg (a • ·) (h r)) (fun _ hi => (h hi).periodic)
  sol := by
    have add (g : Cu U) : B.coeff B.axes (f + g) = B.coeff B.axes f + B.coeff B.axes g := by
      simp only [Box.coeff, cdif_add, smul_add]
    rw [Box.map_coeff_linear, sub_add_eq_add_sub, ← add]
    exact coeff_sol (fun _ hi => (h hi).sol)
  read := by
    rw [Box.map_coeff_linear]
    exact B.coeff_congr (fun _ hi => (h hi).read)

/-- Box variation of the machine, with fixed reference pact. -/
structure Pack (t : Trim d) (l : Machine SymIx) (c : Shop) (P : ℝ) (k : ℕ)
    (B : Hy Box) (v : HC (Machine SymIx)) : Prop extends t.Pact l c P k where
  box : l.ShinyBox P (k+1) B v
  fitAt : Ev (B.At (v.Fit c))
  guard : Ev (B.At (Guard v c))

namespace Pack

variable {B : Hy Box} {v : HC (Machine SymIx)} (hp : Pack t l c P k B v)
include hp

theorem pull {F : Hy Face} (hf : Ev (F.In B.axes)) :
    Pack t l c P k (F.box B) (F.pull v) :=
  ⟨hp.toPact,
   ⟨fun a _ => hp.box.vertex _ (hf.mono fun h => h.map a),
    hp.box.lc.box_restrict Iso_evValid hf,
    fun _ h => (hp.box.sensor _ h).box_restrict Iso_evValid hf,
    fun _ h => (hp.box.sender _ h).box_restrict Iso_evValid hf⟩,
   filter_all _ => fun _ _ => (¡hf).pull ¡(hp.fitAt),
   filter_all _ => fun _ _ => (¡hf).pull ¡(hp.guard)⟩

variable [RegAPI] [Return.API] [ThermalAPI] [Border.API]

theorem persists : Ev (B.At (t.Pact v c P k)) :=
  ev_at.mpr fun a ha => hp.toPact.near (hp.box.vertex a ha) (ev_at.mp hp.fitAt a ha)

variable [LabelAPI]

theorem fleet : Fleet B v c univ :=
  ⟨hp.persists.mono fun h _ hi => (h hi).post.ready.of_le le_rfl hp.frozen.est.level,
   hp.persists.mono fun h _ hi => (h hi).window⟩

variable [Micro.WaveRegAPI] [Micro.TorBoxAPI] [He.DampAPI] [DelayAPI]
  {f u : HC U} {x b : HC (V d)} {A : Hy ℝ} {s : ℝ} {n : ℕ}

theorem step (lo : 32 ≤ s) (hi : s ≤ k+1) (hn : Ev (B.dim ≤ n))
    (hu : Ev (B.At ((t.border P).Solution v c P s f x u b)))
    (hf : B.coeff B.axes f ≲g[c.force s univ] A)
    (hx : B.coeff B.axes x ≲g[Gauge.ofNorm] A)
    (hr : Rim Budget.base.Bound B (Wave (s+1) univ) u A) :
    (B.coeff B.axes u ≲g[Wave s univ] A) ∧ (B.coeff B.axes b ≲g[Gauge.ofNorm] A) := by
  have z : Ev ((∅ : Finset ℕ) ⊆ B.axes) := .of_forall fun h => Finset.empty_subset _ h
  have hwork := hp.toPact.uniform (hp.box.vertex ∅ z) (ev_at.mp hp.fitAt ∅ z) lo hi
  have ht := hu.mono fun h => top h
  have hm := coeff_miss (.inr (hp.box.sync hp.hot (by simpa) c univ)) hp.fleet
    ((by norm_num : (20:ℝ) ≤ 32).trans lo) (.of_forall .univ) hn
    (hu.mono fun h _ hi => (h hi).sol.smooth) hr
  have he := Shop.force_valid.evValid.sub
    (hf.map (.of_forall fun _ h => Shop.force_erase h)) hm
  rw [gbound_ofNorm_iff]
  refine hwork.cost ht (he.map ?_) (gbound_ofNorm_iff.mp hx)
  filter_upwards [ev_at.mp hp.guard ∅ z, ht] with _ hg ht _ g
  refine ⟨fun r _ => ?_, (Shop.forceBall g).cont, (Shop.forceBall g).ws⟩
  have safe := hg ht.sol r
  rw [Pi.add_apply] at safe
  have he' : c.Safe r ((t.border P).emit (B.coeff B.axes b) r) := (hp.wired.emits _).safe r
  have hs := safe.sub he'
  rwa [add_sub_cancel_right] at hs

theorem wave {q : ℝ} (hi : q ≤ k+1) (lo : 32 ≤ s)
    (hs : s+n ≤ q) (hn : Ev (B.dim < n))
    (hu : Ev (B.At ((t.border P).Solution v c P q f x u b)))
    (hf : f ≲g[(c.force q univ).box B] A)
    (hx : x ≲g[Gauge.ofNorm.box B] A) :
    (u ≲g[(Wave s univ).box B] A) ∧ (b ≲g[Gauge.ofNorm.box B] A) := by
  induction n generalizing B v s f x u b with
  | zero =>
      obtain ⟨_, hn⟩ := hn.exists
      exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
      have sub (F : Hy Face) (he : Ev (F.In B.axes)) (he' : Ev (F.axes ⊂ B.axes)) :
          (F.pull u ≲g[(Wave (s+1) univ).box (F.box B)] A) ∧
          (F.pull b ≲g[Gauge.ofNorm.box (F.box B)] A) := by
        refine ih (hp.pull he) (lo.trans (le_add_of_nonneg_right zero_le_one)) ?_ ?_ ?_
          (hf.box_restrict Shop.force_valid.evValid he)
          (hx.box_restrict Gauge.ofNorm_valid.evValid he)
        · rwa [add_assoc, add_comm 1, ← Nat.cast_succ]
        · filter_upwards [he', hn] with _ h hn
            using (Finset.card_lt_card h).trans_le (Nat.lt_succ_iff.mp hn)
        · exact filter_all _ => fun _ _ => (¡he).pull ¡hu
      have ru : Rim Budget.base.Bound B (Wave (s+1) univ) u A :=
        .of_faces fun F e e' => (sub F e e').1
      have rb : Rim Budget.base.Bound B Gauge.ofNorm b A :=
        .of_faces fun F e e' => (sub F e e').2
      have hsq : s ≤ q := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hs
      obtain ⟨tu, tb⟩ := hp.step lo (hsq.trans hi) (hn.mono fun h => h.le)
        (hu.mono fun h _ i => (h i).of_le hsq)
        ((hf.coeff .subset_fin_rfl).map (.of_forall fun _ h => Shop.force_of_le h hsq))
        (hx.coeff .subset_fin_rfl) ru
      exact ⟨(ru.map (.of_forall fun _ _ h => Wave_of_le h (le_add_of_nonneg_right zero_le_one))
        ).finish Wave_valid.evValid tu, rb.finish Gauge.ofNorm_valid.evValid tb⟩

end Pack
end Pact

section

variable {B : Hy Box} {j : ℕ} {A : Hy ℝ} {u : HC U}

theorem tube_box :
    (u ≲g[(c.tube P j).box B] A) ↔
      Ev (B.At (c.Tube P j u)) ∧ (u ≲g[(Iso j univ).box B] A) := by
  constructor
  · intro h
    refine ⟨ev_at.mpr fun a ha => ((h.vertex ha).mem.mono fun hm => Shop.tube_mem.mp hm),
      h.map (.of_forall fun _ h _ he => (h _ he).2.2)⟩
  · rintro ⟨hu, hi⟩
    refine hi.map (hu.mono fun h _ hi _ he => ?_)
    have z := he.coeff_mem (c.Tube P j) Shop.Tube.sub (fun h a => h.smul a) h
    exact ⟨z.safe, ⟨z.per, z.periodic⟩, hi _ he⟩

theorem tube_lower (h : u ≲g[(c.tube P k).box B] A) (hj : j ≤ k) :
    u ≲g[(c.tube P j).box B] A :=
  h.map (.of_forall fun _ h _ he => Shop.tube_of_le (h _ he) hj)

theorem g_box {z : HC (U × V d)} :
    (z ≲g[(g c P k d).box B] A) ↔
      (z.1 ≲g[(c.tube P k).box B] A) ∧ (z.2 ≲g[Gauge.ofNorm.box B] A) :=
  Shop.tube_valid.evValid.box_prod_iff Gauge.ofNorm_valid.evValid

theorem g_lower {z : HC (U × V d)} (h : z ≲g[(g c P k d).box B] A) (hj : j ≤ k) :
    z ≲g[(g c P j d).box B] A :=
  g_box.mpr ⟨tube_lower (g_box.mp h).1 hj, (g_box.mp h).2⟩

theorem g_valid : (g c P k d).Valid :=
  Shop.tube_valid.prod Gauge.ofNorm_valid

theorem g_mem (x : V d) : (g c P k d).mem (0, x) :=
  ⟨‖x‖, Shop.tube_valid.mono Shop.tube_valid.zero (norm_nonneg x), le_rfl⟩

theorem g_const (x : V d) : (0, x) ≲g[(g c P k d).box B] 1 :=
  (g_valid.bound_const (g_mem x)).const_box g_valid.evValid B

end

namespace Pact.Pack

variable {B : Hy Box} {v : HC (Machine SymIx)}
  [LabelAPI] [RegAPI] [Return.API] [ThermalAPI] [Border.API]
  [Micro.WaveRegAPI] [Micro.TorBoxAPI] [He.DampAPI] [DelayAPI]

/-- Cube estimate for the bordered solver. -/
theorem solve (hp : Pack t l c P k B v) (hn : Ev (B.dim ≤ 10))
    {j} (lo : 12 ≤ j) (hi : j+31 ≤ k+1)
    {z : HC (U × V d)} {A : Hy ℝ} (hz : z ≲g[(g c P (j+31) d).box B] A) :
    (t.border P).solve v c P z ≲g[(g c P j d).box B] A := by
  obtain ⟨hf, hx⟩ := g_box.mp hz
  obtain ⟨hf₀, hf₁⟩ := tube_box.mp hf
  let w : HC (U × V d) := (t.border P).solve v c P z
  have lo' : (32:ℝ) ≤ j+20 := by exact_mod_cast (by omega : 32 ≤ j+20)
  have lo'' : (32:ℝ) ≤ j+31 := by exact_mod_cast (by omega : 32 ≤ j+31)
  have hi' : (j:ℝ)+31 ≤ k+1 := by exact_mod_cast hi
  have sp : Ev (B.At ((t.border P).Solution v c P (j+31) z.1 z.2 w.1 w.2)) :=
    filter_all _ => fun _ i => ((¡(hp.persists)) i).spec lo'' hi'
      (by omega) (by simp) ((¡hf₀) i) _
  obtain ⟨hw, hb⟩ := hp.wave (n := 11) hi' lo' (by exact_mod_cast (show j+20+11 ≤ j+31 by omega))
    (hn.mono fun h => Nat.lt_succ_of_le h) sp
    (Shop.Live.force_box (hf₀.mono fun h _ i =>
      (h i).live (by omega : 0 < j+31)) hf₁ (by omega) (by simp)) hx
  refine g_box.mpr ⟨tube_box.mpr ⟨?_, ?_⟩, hb⟩
  · exact filter_all _ => fun _ i => ((¡(hp.persists)) i).tube lo (by omega)
      (((¡hf₀) i).of_le (by omega)) _
  · have boot := hp.box.box_boot hp.hot hp.fitAt (.of_forall .univ) hp.fleet.window hn
    have low : (20:ℝ) ≤ j+31 := (by norm_num : (20:ℝ) ≤ 32).trans lo''
    have emit : t.emit w.2 ≲g[(c.tube P (k+1)).box B] A :=
      hb.box_map Shop.tube_valid.evValid t.emit fun _ hx =>
        hx.of_op_mem (Shop.tube_valid.on_Rpi fun _ => Shop.tube_mem.mpr (hp.wired.emits _))
    obtain ⟨ht, hg⟩ := tube_box (j := j+20) |>.mp ((Shop.tube_valid.evValid.box B).add
      (tube_lower hf (by omega)) (tube_lower emit (by omega)))
    exact boot.iso (by omega) (sp.mono fun h _ i => (h i).sol.of_le low) hw
      (ht.mono fun h _ i => (h i).per) hg

end Pact.Pack

/-! ## Variation of the primal problem -/

theorem guard_firm [RunAPI] [LabelAPI] [ClipAPI] [Taylor.API] (hf : Firm γ P h k) :
    Guard (machine γ h) h.shop := by
  intro s f u hu r
  rw [← hf.deval_of_sol hu]
  exact (hf.deval_live .univ hu.live).safe r trivial

variable {B : Hy Box} {v : HC Cell}

theorem shop_box (hv : HubBox γ P h k B v) : Ev (B.At (v.shop = h.shop)) :=
  ev_at.mpr fun a ha => (hv.vertex a ha).shop

namespace Primed

variable [Taylor.API]

theorem force_box [ClipAPI] (ht : t.Primed γ P h k) (hv : HubBox γ P h k B v)
    {j} (lo : 0 < j) (hi : j+2 ≤ k) {u w : HC U}
    (hu : u ≲g[(h.shop.tube P (j+2)).box B] 1)
    (hw : w ≲g[(h.shop.tube P (j+2)).box B] 1) :
    v.force2 γ u w ≲g[(h.shop.tube P j).box B] 1 := by
  have hb : Ev (B.At (Firm γ P v k)) :=
    ev_at.mpr fun a ha => ht.firm.persists_firm (hv.vertex a ha)
  obtain ⟨tu, iu⟩ := tube_box.mp hu
  obtain ⟨tw, iw⟩ := tube_box.mp hw
  refine tube_box.mpr ⟨?_, hv.force .univ hb hi
    ⟨tu.mono (fun h _ i => (h i).cd (by omega)), iu⟩
    ⟨tw.mono (fun h _ i => (h i).cd (by omega)), iw⟩⟩
  filter_upwards [hb, shop_box hv, tu, tw] with _ hb he hu hw _ i
  specialize he i; specialize hu i; specialize hw i
  rw [← he] at hu hw ⊢
  exact (hb i).force_tube lo hi hu hw

variable [RunAPI] [ClipAPI]
  [LabelAPI] [RegAPI] [Return.API] [ThermalAPI] [Border.API]
  [Micro.WaveRegAPI] [Micro.TorBoxAPI] [He.DampAPI] [DelayAPI]

section

variable (ht : t.Primed γ P h k) (hv : HubBox γ P h k B v) (hd : Ev (B.dim ≤ 10))
include ht hv hd

theorem solves {j} (lo : 500 ≤ j) (hi : j ≤ k)
    {z : HC (U × V d)} {A : Hy ℝ} (hz : z ≲g[(g h.shop P j d).box B] A) :
    t.solve γ P v z ≲g[(g h.shop P (j-200) d).box B] A := by
  have hp : Pact.Pack t (machine γ h) h.shop P (k-20) B (machine γ v) := by
    refine ⟨ht.pact, hv.shiny_box.of_le (by omega),
      ev_at.mpr (fun a ha => ht.near_fit (hv.vertex a ha)),
      ev_at.mpr fun a ha => ?_⟩
    filter_upwards [ht.firm.persists_firm (hv.vertex a ha), (hv.vertex a ha).shop] with _ f e
    exact e ▸ guard_firm f
  exact (hp.solve hd (by omega) (by omega) (g_lower hz (by omega))).box_congr
    ((shop_box hv).mono fun e _ i => congrArg (fun c => (t.border P).solve _ c P z) (e i).symm)

theorem boxed :
    (∀ x, t.Y γ P v x ≲g[(h.shop.tube P (k-200)).box B] 1) ∧
    (t.D1 γ P v ≲g[Gauge.ofNorm.box B] 1) ∧ (t.D2 γ P v ≲g[Gauge.ofNorm.box B] 1) := by
  have big := ht.big
  have hw (x) := g_box.mp (ht.solves hv hd (by omega) le_rfl (g_const x))
  have hy (x) : t.Y γ P v x ≲g[(h.shop.tube P (k-200)).box B] 1 := (hw x).1
  refine ⟨hy, Return.Build.clm_box (fun x => (hw x).2),
    Return.Build.clm_box (fun x => Return.Build.clm_box fun y => ?_)⟩
  have hz : (t.source γ P v x y, (0:V d)) ≲g[(g h.shop P (k-202) d).box B] 1 :=
    g_box.mpr ⟨ht.force_box hv (by omega) (by omega)
      (tube_lower (hy x) (by omega)) (tube_lower (hy y) (by omega)),
      (Gauge.ofNorm_valid.evValid.box B).zero⟩
  exact (g_box.mp (ht.solves hv hd (by omega) (by omega) hz)).2.box_congr
    (ev_at.mpr fun a ha => (ht.persists (hv.vertex a ha)).mono fun h => (h.D2_eq x y).symm)

theorem fakes {z : HC ((U × V d) × (U × V d))}
    (ha : z.1 ≲g[(g h.shop P k d).box B] 1)
    (hb : z.2 ≲g[(g h.shop P k d).box B] 1) :
    t.fake γ P v z ≲g[Gauge.ofNorm.box B] 1 := by
  have big := ht.big
  obtain ⟨hw, hx⟩ := g_box.mp (ht.solves hv hd (by omega) le_rfl ha)
  have hw' := tube_lower hw (by omega : k-202+2 ≤ k-200)
  obtain ⟨hb₁, hb₂⟩ := g_box.mp (g_lower hb (by omega : k-202 ≤ k))
  let w : HC U := (t.solve γ P v z.1).1
  have hy : (z.2.1 + v.force2 γ w w, z.2.2) ≲g[(g h.shop P (k-202) d).box B] 1 :=
    g_box.mpr ⟨(Shop.tube_valid.evValid.box B).add hb₁
      (ht.force_box hv (by omega) (by omega) hw' hw'), hb₂⟩
  have both : t.fake γ P v z ≲g[(Gauge.ofNorm.prod Gauge.ofNorm).box B] 1 :=
    (Gauge.ofNorm_valid.evValid.box_prod_iff Gauge.ofNorm_valid.evValid).mpr
      ⟨hx, (g_box.mp (ht.solves hv hd (by omega) (by omega) hy)).2⟩
  exact both.map (.of_forall fun _ h _ he => max_le (h _ he).1 (h _ he).2)

end
end Primed

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {p : Gauge E} {q : Gauge F} {x : E}

theorem prodMem (hp : p.Valid) (hq : q.Valid) {y : F} (hx : p.mem x) (hy : q.mem y) :
    (p.prod q).mem (x, y) :=
  ⟨_, hp.mono hx.choose_spec (le_max_left ..), hq.mono hy.choose_spec (le_max_right ..)⟩

theorem smooth (lo : HubLevel (k-1)) (hs : Strong γ P h k)
    (hp : p.Valid) (hq : q.Valid) (hx : p.mem x) (f : Cell → E → F)
    (hf : ∀ {B : Hy Box} {v : HC Cell}, HubBox γ P h (k-1) B v → Ev (B.dim ≤ 10) →
      ∀ {y : HC E}, (y ≲g[p.box B] 1) → (f v y ≲g[q.box B] 1)) :
    ((dialGauge P k).prod p).SmoothNear q 9 (fun z => f (h.edit z.1) z.2) (h.dial, x) := by
  have hv := dial_valid (P := P) (k := k) |>.prod hp
  have hm := prodMem dial_valid hp hs.hub.dial_mem hx
  refine Gauge.SmoothNear.of_ultra hv hq hm ?_
  intro B hd y hy
  have hsub := ((dial_valid.evValid.box_prod_iff hp.evValid).mp hy).1
  have hz : y ≲g[((dialGauge P k).prod p).box B] 1 :=
    ((hv.evValid.box B).add hy.bound ((hv.bound_const hm).const_box hv.evValid B)).box_congr
      (.of_forall fun _ => sub_add_cancel ..)
  obtain ⟨hu, hw⟩ := (dial_valid.evValid.box_prod_iff hp.evValid).mp hz
  exact hf (hs.edit_box lo hd (q := y.1) (fun _ ha => hsub.vertex ha) hu)
    (hd.mono fun h => h.trans (by decide)) hw

end

namespace Primed

variable [Taylor.API] [RunAPI] [ClipAPI]
  [LabelAPI] [RegAPI] [Return.API] [ThermalAPI] [Border.API]
  [Micro.WaveRegAPI] [Micro.TorBoxAPI] [He.DampAPI] [DelayAPI]
  (ht : t.Primed γ P h k)
include ht

theorem turns (lo : HubLevel (k-1)) (hs : Strong γ P h k) :
    t.Turn γ P h k := by
  have b := ht.big
  have ht' := ht.lower lo (by omega)
  refine ⟨ht.edit lo hs, ht.cost lo hs, ?_, ?_, ?_⟩
  · exact Square.smooth_edit lo hs (q := Gauge.ofNorm (E := V d →L[ℝ] V d))
      (Gauge.ofNorm_valid (E := V d →L[ℝ] V d)) (t.D1 γ P)
      fun hv hd => (ht'.boxed hv hd).2.1
  · exact Square.smooth_edit lo hs (q := Gauge.ofNorm (E := V d →L[ℝ] V d →L[ℝ] V d))
      (Gauge.ofNorm_valid (E := V d →L[ℝ] V d →L[ℝ] V d)) (t.D2 γ P)
      fun hv hd => (ht'.boxed hv hd).2.2
  · refine fun x => smooth lo hs (g_valid.prod g_valid) Gauge.ofNorm_valid
      (prodMem g_valid g_valid (g_mem x) (g_mem _)) (t.fake γ P) ?_
    intro _ _ hv hd z hz
    obtain ⟨ha, hb⟩ := (g_valid.evValid.box_prod_iff g_valid.evValid).mp hz
    exact ht'.fakes hv hd (g_lower ha (by omega)) (g_lower hb (by omega))

variable [Micro.ParaPhysAPI]

theorem y_lim {v : Hy Cell} (hv : HubNear γ P h k v) (x : V d) :
    (t.Y γ P v x).pair 0 - (t.Y γ P h x).pair 0 ≺₀g[h.shop.state 32 0] 1 := by
  let w : Hy U := t.Y γ P v x - t.Y γ P h x
  have b := ht.big
  have hw : w ≺₀g[h.shop.tube P (k-200)] 1 :=
    hv.continuous (fun c => t.Y γ P c x) Shop.tube_valid fun _ _ he hd =>
      (ht.boxed he (hd.mono fun h => h.trans (by decide))).1 x
  have hm := hw.mem.mono fun h => Shop.tube_mem.mp h
  have hi : w ≺₀g[Iso (k-200) univ] 1 := hw.map (.of_forall fun _ h => h.2.2)
  refine (hi.iso_wave_univ (hm.mono fun h => h.per) (by omega) (s := 32)
    (by exact_mod_cast (by omega : 32+1 ≤ k-200))).map ?_
  filter_upwards [hm, ht.persists hv] with _ hm hp _ h
  rw [← ((hp.y_class x).of_le (by decide)).trace_eq (mem_univ _),
      ← ((ht.y_class x).of_le (by decide)).trace_eq (mem_univ _), ← map_sub,
      (waveBall h).smooth.trace_eq (mem_univ _)]
  exact ⟨ht.firm.torus.fits .univ ⟨_, Wave_of_le h (by norm_num)⟩
    (fun _ _ => hm.safe _) _ trivial, (waveBall h).pair _ trivial⟩

theorem results : t.Uses γ P h k :=
  ⟨ht.facts, ht.lower, ht.persists, ht.turns, ht.y_sol, ht.y_inj, ht.y_lim⟩

end Primed

end

/-!
## Testing by reverse transfer

The dual border has trivial kernel too. Pair with primal solutions
to see the dual control is zero. Then test the seam jumps obtained
with primal control; these span arbitrary state jumps precisely
because we're using a square border. Nondegeneracy of the seam
pairing gives vanishing dual solution. This allows the same
solve-and-vary construction in reverse (no need to transfer spectral
bases here).
-/

open Stabilization.Branching.Ha.Machine SmoothBranching.Ha.Machine
open scoped Matrix

variable {u z : U}

namespace Backed

variable (ht : t.Backed γ P h k c)
include ht

theorem big : 500100 ≤ k := ht.toPrimed.big

theorem safe (u : U) (s : ℝ) : c.Safe s (u s) := by
  intro x hx
  have h := subset_closure hx
  rw [(ht.shops s).2, ht.firm.torus.out] at h
  exact (h trivial).elim

theorem reverse {j : ℕ} {d' : Shop} (hu : d'.Tube P j u) :
    c.Tube P j u.rev :=
  ⟨hu.per.rev (fun _ _ => trivial), ht.safe _, rev_periodic hu.periodic,
    ⟨_, Iso_rev hu.iso.choose_spec (fun _ _ => trivial)⟩⟩

theorem wires : t.dual.Wired c P k :=
  ⟨fun i => ht.reverse (ht.wired.col i), fun i => ht.reverse (ht.wired.row i)⟩

theorem exchange [Return.SeamAPI] :
    (h.ret γ P 0).Exchange (opposite γ P h c) :=
  Return.SeamAPI.exchange ⟨rfl, rfl, rfl, ht.shops⟩ ht.frozen.toBase ht.dual.toBase

omit ht in
theorem reflect (hp : Function.Periodic u P) : (h.ret γ P 0).reflect u = u.rev :=
  funext fun _ => hp _

omit ht in
theorem rev_emit (x : V d) :
    (t.dual.emit x).rev = ∑ i, x i • t.row i := by
  rw [emit, LinearMap.sum_apply]
  funext s
  rw [rev_apply, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change x i • t.row i (- -s) = x i • _
  rw [neg_neg]

theorem emit_read (b : V d) (hu : u.Class 2 univ) :
    brickPair 0 P u ((h.ret γ P 0).reflect (t.dual.emit b)) = b ⬝ᵥ t.read P u := by
  have lo : 2 < k := by have := ht.big; omega
  have he := ht.wires.emits b
  have hc := hu.mono (subset_univ (Icc 0 P))
  rw [reflect he.periodic, ← brickForm_eq hc (((ht.reverse he).cd lo).mono (subset_univ _)),
      rev_emit, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, brickForm_eq hc (((ht.wired.row i).cd lo).mono (subset_univ _)),
      brickPair_comm, ht.wired.reads (by omega) (cls_cont hu)]
  rfl

omit ht in
theorem brick_rev (hP : 0 ≤ P)
    (hu : u.Class 2 univ) (hp : Function.Periodic u P)
    (hz : z.Class 2 univ) (hq : Function.Periodic z P) :
    brickPair 0 P u z.rev = brickPair 0 P u.rev z := by
  rw [brickPair_eq (hu.mono (subset_univ _)) (hz.rev fun _ _ => trivial),
      brickPair_eq (hu.rev fun _ _ => trivial) (hz.mono (subset_univ _))]
  simp only [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hP, rev_apply]
  have hh := intervalIntegral.integral_comp_sub_left (a := 0) (b := P)
    (fun t => ∫ x in cube, u t x ⬝ᵥ z (-t) x) P
  rw [sub_self, sub_zero] at hh
  rw [← hh]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [neg_sub, sub_eq_add_neg P, add_comm P, hp, sub_eq_add_neg, hq.neg]

section

variable {a b : V d}
  (hz : (t.dual.border P).Solution (machine γ h).dual c P 32 0 a z b)
include hz

theorem col (i : Fin d) :
    brickPair 0 P z.rev (t.col i) = a i := by
  have lo : 2 < k := by have := ht.big; omega
  have hc := ht.wired.col i
  rw [brickPair_comm, brick_rev ht.frozen.toBase.pos.le
    (hc.cd lo) hc.periodic hz.sol.smooth hz.periodic]
  exact (ht.wires.reads (by omega) (cls_cont hz.sol.smooth) i).symm.trans (congrFun hz.read i)

theorem emits (x : V d) :
    brickPair 0 P (t.emit x) z.rev = a ⬝ᵥ x := by
  have lo : 2 < k := by have := ht.big; omega
  have hc := hz.sol.smooth.rev (T' := Icc 0 P) (fun _ _ => trivial)
  rw [brickPair_comm,
    ← brickForm_eq hc (((ht.wired.emits x).cd lo).mono (subset_univ _)),
    emit, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change brickForm _ _ _ (x i • t.col i) = _
  rw [map_smul, brickForm_eq hc (((ht.wired.col i).cd lo).mono (subset_univ _)),
    ht.col hz, smul_eq_mul, mul_comm]

variable [Return.SeamAPI]

theorem seam {f} (hu : (machine γ h).Sol h.shop 20 (Icc 0 P) f u) :
    brickPair 0 P f z.rev =
    brickPair 0 P u ((h.ret γ P 0).reflect (t.dual.emit b)) -
      (h.ret γ P 0).seam (u.pair 0 - u.pair P) (z.pair 0) := by
  have g : (machine γ h).dual.Sol c 20 (Icc 0 P) (t.dual.emit b) z := by
    have q := hz.sol
    rw [zero_add] at q
    exact (q.of_le (by norm_num)).mono (subset_univ _)
  have e := ht.exchange.sol hu g
  have hp : z.pair (opposite γ P h c).P = z.pair 0 := show z.pair P = _ from
    (zero_add P) ▸ pair_periodic hz.periodic 0
  rw [hp, reflect hz.periodic] at e
  rw [map_sub, LinearMap.sub_apply, sub_eq_add_neg, neg_sub]
  exact e

theorem law {f} (hu : (machine γ h).Sol h.shop 20 univ f u) (hp : Function.Periodic u P) :
    brickPair 0 P f z.rev = b ⬝ᵥ t.read P u := by
  have e : u.pair P = u.pair 0 := (zero_add P) ▸ pair_periodic hp 0
  rw [ht.seam hz (hu.mono (subset_univ _)), e, sub_self, map_zero, LinearMap.zero_apply,
    sub_zero, ht.emit_read b hu.smooth]

theorem transpose [RegAPI] [Return.API] [ThermalAPI] [Border.API] (x) :
    b ⬝ᵥ x = a ⬝ᵥ t.D1 γ P h x := by
  have hp := ht.toPrimed.pact
  have y : (t.border P).Solution (machine γ h) h.shop P 32 0 x
      (t.Y γ P h x) (t.D1 γ P h x) :=
    hp.spec le_rfl hp.frozen.toBase.high (j := 32) (by decide) (by norm_num) .zero x
  have f : t.read P _ = x := y.read
  have e := ht.law hz (y.sol.of_le (by norm_num)) y.periodic
  rw [f, zero_add] at e
  exact e.symm.trans (ht.emits hz _)

end

theorem jump [LabelAPI] [RunAPI] [Green.Dichotomy] [RegAPI] [Return.API]
    {v} (hv : ((h.ret γ P 0).X 32).mem v) :
    ∃ u x, (machine γ h).Sol h.shop 20 (Icc 0 P) (t.emit x) u ∧ u.pair 0 - u.pair P = v := by
  have hp := ht.frozen.toBase
  obtain ⟨μ, hμ, hc⟩ := ht.frozen.spectral.clean le_rfl hp.high
  have big := ht.big
  have reg := (ht.wired.facts (by omega)).regular.of_le
    (by exact_mod_cast (by omega : 32 ≤ k) : (32:ℝ) ≤ k)
  have lo : (20:ℝ) ≤ 32 := by norm_num
  have hm : μ < 0 := (show μ < 0 * P from hμ).trans_le (zero_mul _).le
  obtain ⟨y, x, hy, e, _⟩ := ht.noKernel.range reg hp.post.stationary
    (hp.can hp.high) lo hc hm hv 0
  obtain ⟨hu, g⟩ := hp.solve lo hp.high hy
    (Shop.force_mem_mono (reg.force x) (subset_univ _))
  have jump := hp.step lo hu
  refine ⟨_, x, hu.of_le lo, ?_⟩
  exact (congrArg (_ - ·) jump).trans (by
    rw [g, ← sub_sub]
    exact sub_eq_iff_eq_add.mpr e)

section

variable [Return.SeamAPI] [LabelAPI] [RunAPI] [Green.Dichotomy]
  [RegAPI] [Return.API] [ThermalAPI] [Border.API]

theorem nk :
    (t.dual.border P).NoKernel (machine γ h).dual c P 32 := by
  intro z b hz
  have : b = 0 := funext fun i => by
    simpa only [dotProduct_single, mul_one, zero_dotProduct] using!
      ht.transpose hz (Pi.single i 1)
  subst b
  have lo : (20:ℝ) ≤ 32 := by norm_num
  have e : z.pair 0 = 0 := by
    refine ht.exchange.separates_right ((hz.sol.of_le lo).pair_mem (mem_univ _))
      fun v hv => ?_
    obtain ⟨u, x, hu, e⟩ := ht.jump hv
    have p : brickPair 0 P u ((h.ret γ P 0).reflect (t.dual.emit 0)) = 0 := by
      rw [map_zero]
      change brickPair _ _ _ 0 = _
      rw [← brickForm_eq hu.smooth (Class.zero (k := 0)), map_zero]
    have q := ht.seam hz hu
    rw [p, ht.emits hz x, zero_dotProduct, zero_sub, e] at q
    exact neg_eq_zero.mp q.symm
  have s := hz.sol
  rw [zero_add, map_zero] at s
  have lap := ht.dual.toBase.post.stationary.eq_lap lo s hz.periodic
  rw [e, Prod.mk_zero_zero, map_zero] at lap
  exact ⟨lap, rfl⟩

end

theorem lower [Return.API] {j} (lo : HubLevel j) (hi : j ≤ k) :
    t.Backed γ P h j c :=
  have b : (500100:ℝ) ≤ j := by exact_mod_cast (show 500100 ≤ j from lo)
  ⟨ht.toPrimed.lower lo hi, ht.shops,
    ht.dual.of_le (by unfold threshold; linarith only [b]) (sub_le_sub_right (by exact_mod_cast hi) _)⟩

variable [DualAPI]

theorem fit [LabelAPI] [ThermalAPI] {v : Hy Cell} (hv : HubNear γ P h k v) :
    Ev ((machine γ v).dual.Fit c) := by
  have b := ht.big
  filter_upwards [ht.toPrimed.near_fit hv, hv.persist] with _ hf hp
  refine (hp.shiny b).dual_fit (by omega) hf ht.dual.fit.shop ht.shops fun _ _ _ _ h =>
    (h (by rw [ht.firm.torus.out]; trivial)).elim

variable [Return.SeamAPI] [LabelAPI] [RunAPI] [Green.Dichotomy]
  [RegAPI] [Return.API] [ThermalAPI] [Border.API]

theorem pact :
    t.dual.Pact (machine γ h).dual c P (k-100) := by
  have b := ht.big
  exact ⟨by unfold Hot; omega, (ht.firm.hub.shiny b).dual (by omega),
    by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; exact ht.dual,
    ht.wires.lower (by omega), ht.nk⟩

theorem near [ClipAPI] {v : Hy Cell} (hv : HubNear γ P h k v) :
    Ev (t.Backed γ P v k c) := by
  have b := ht.big
  have h := ht.pact.near (hv.shiny_near.dual (by omega)) (ht.fit hv)
  filter_upwards [ht.toPrimed.persists hv, hv.shop, h] with _ p e h
  have f := h.frozen
  rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at f
  exact ⟨p, e ▸ ht.shops, f⟩

theorem turn [ClipAPI] (lo : HubLevel (k-1)) (hs : Strong γ P h k) :
    ∀ᶠ q in (dialGauge P k).around h.dial, t.Backed γ P (h.edit q) (k-1) c :=
  dial_valid.around_uf_iff.mpr fun _ hq =>
    (ht.lower lo (by omega)).near (hs.edit_near lo hq)

theorem spec (a : V d) :
    ∃ b, (t.dual.border P).Solution (machine γ h).dual c P 32 0 a (t.Z γ P h c a).rev b := by
  change ∃ b, (t.dual.border P).Solution _ _ _ _ _ _
    (((t.dual.border P).solve (machine γ h).dual c P (0, a)).1.rev.rev) b
  rw [Ground.rev_rev]
  exact ⟨_, ht.pact.spec le_rfl ht.pact.frozen.toBase.high (j := 32) (by decide) (by norm_num) .zero a⟩

theorem tube (a) : c.Tube P (k-300) (t.Z γ P h c a) :=
  have g := ht.pact.tube (j := k-300) (by have := ht.big; omega)
    (by have := ht.big; omega) .zero a
  ht.reverse g

theorem Zcol (a i) : brickPair 0 P (t.Z γ P h c a) (t.col i) = a i := by
  have e := ht.col (ht.spec a).choose_spec i
  rwa [Ground.rev_rev] at e

theorem test [ClipAPI] [Micro.ParaPhysAPI] {w} (hw : h.shop.Tube P 100 w) (a) :
    brickPair 0 P (t.Z γ P h c a) ((clip γ).deval h.scene h.u w) =
      a ⬝ᵥ t.D1 γ P h (t.read P w) := by
  obtain ⟨b, hb⟩ := ht.spec a
  have e := ht.law hb (ht.firm.sol_tube hw le_rfl (by norm_num) rfl) hw.periodic
  rwa [Ground.rev_rev, brickPair_comm, ht.transpose hb] at e

theorem Zsol (hD : t.D1 γ P h = 0) (a) :
    (machine γ h).dual.Sol c 32 univ 0 (t.Z γ P h c a).rev := by
  obtain ⟨b, hb⟩ := ht.spec a
  have he : b = 0 := funext fun i => by
    simpa only [dotProduct_single, mul_one, hD, zero_apply, dotProduct_zero] using!
      ht.transpose hb (Pi.single i 1)
  simpa only [he, map_zero, add_zero] using hb.sol

theorem Zinj (a) (ha : ∀ s, EqOn (t.Z γ P h c a s) 0 c.out) : a = 0 := by
  have lo : 2 < k := by have := ht.big; omega
  funext i
  have hc := ht.wired.col i
  rw [← ht.Zcol a i, brickPair_congr_shop ht.shops.symm ((hc.cd lo).mono (subset_univ _))
    (fun _ _ => ⟨_, hc.safe _⟩) (u' := 0) (fun _ _ => ha _),
    ← brickForm_eq (Class.zero (k := 0)) ((hc.cd lo).mono (subset_univ _)), map_zero]
  rfl

variable [Micro.WaveRegAPI] [Micro.TorBoxAPI] [He.DampAPI] [DelayAPI]

theorem smooth (lo : HubLevel (k-1)) (hs : Strong γ P h k) (a) :
    (dialGauge P k).SmoothNear (Cyclic P (k-500)) 9 (fun q => t.Z γ P (h.edit q) c a) h.dial := by
  have big := ht.big
  have ht' := ht.lower lo (by omega)
  refine Square.smooth_edit lo hs cyclic_valid (fun v => t.Z γ P v c a) ?_
  intro B v hv hd
  have hp : Pact.Pack t.dual (machine γ h).dual c P (k-1-100) B (machine γ v).dual :=
    ⟨ht'.pact, hv.shiny_box.dual (by omega),
      ev_at.mpr (fun s hs => ht'.fit (hv.vertex s hs)),
      .of_forall fun _ _ => fun _ => ht.safe _⟩
  have hz := (g_box.mp (hp.solve hd (by omega : 12 ≤ k-500) (by omega) (g_const a))).1
  let l : U →ₗ[ℝ] U := ⟨⟨Ground.rev, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  exact hz.box_map cyclic_valid.evValid l fun _ hw =>
    hw.map (.of_forall fun _ h =>
      ⟨⟨h.2.1.1.rev (fun _ _ => trivial), rev_periodic h.2.1.2⟩,
        Iso_rev h.2.2 (fun _ _ => trivial)⟩)

theorem tests [ClipAPI] [Micro.ParaPhysAPI] :
    t.Tests γ P h k c :=
  ⟨ht.lower, ht.tube, ht.Zcol, ht.test, ht.turn, ht.smooth, ht.Zsol, ht.Zinj⟩

end Backed

public theorem make [Taylor.API] [RunAPI] [ClipAPI]
    [LabelAPI] [RegAPI] [Return.API] [ThermalAPI] [Border.API]
    [Micro.WaveRegAPI] [Micro.TorBoxAPI] [He.DampAPI] [DelayAPI]
    [Micro.ParaPhysAPI] [Green.Dichotomy] [Return.SeamAPI]
    [DualAPI] : API where
  wires ht lo _ := ht.facts (by omega)
  uses ht := ht.results
  tests ht := ht.tests

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Trim.make

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trim
