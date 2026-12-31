module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacCabinet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabAlmanacCrate
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.DampAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPhiSolverPrelim
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopRunAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Room

open scoped Names

open_stabilization_methods

/-!
# Bare and matched residual estimates

Supplies `ResidueAPI`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 2048

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab

open Branching.Ultra SmoothBranching.Ultra Set Branching.Ground SmoothBranching.Ground Branching.Ha SmoothBranching.Ha Branching.EAlg SmoothBranching.EAlg Phi Branching.Micro SmoothBranching.Micro
open scoped SmoothBranching.FastInstances FastGround SmoothBranching.Weyl.Fast
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed Cusp.Fast

sb_fix_matrix

local notation "Field" => Ground (Ten ℝ)

/-!
## Uncut tame error estimates

The nonlinear and linear gains used in stabilization and high-regularity
verification, before the reset and chamber extension (Hc, Hf2). We
apply the mixed regularity and boot estimates, with coefficient, field
and feedback controls appropriate to the chamber settings.

In particular:

* Rewrite the `bare` message (without portrait) and its analogue `listen`
  to see the damp terms cancel; we retain them on both sides in the
  definitions, to ease other identities.
* At the high levels the gain uses para cancellation in these
  differences, working at the full number of time derivatives after
  only **one** is spent (second-time derivatives drop out).
* Besides the listening estimate we set up for a more refined linear
  cancellation, the one involving variation of coefficients.
-/

section BareSection
open scoped SmoothBranching.Ultra.UPar

open scoped AlmanacFast
open Branching.WJ SmoothBranching.WJ
open EAlg.Reduced (Param)

scoped macro "billHints[" hs:term,+ "]" : term => do
  let hints := hs.getElems.toList.reverse
  hints.tail.foldlM (fun g f => `(And.intro $f $g)) hints.head!

/-- Like turf_pay but also takes hints. -/
scoped macro "bill " hv:term:max " [" hs:term,+ "]" : tactic =>
  `(tactic|
    (have hints := billHints[$hs,*]
     try dsimp only [Turf.xt, Turf.xlo, Turf.xhi, Turf.cash, Turf.pct, Turf.sound, Turf.pitch,
       Turf.crown, mins, roof, reach] at hints ⊢
     upar at (Turf.Valid.tower $hv) [hints]))

variable {θ : Turf}

section
variable (p : Props) (τ : Take θ)

/-- Nonlinear error before cutting and adjusting for the portrait. -/
def bare : Field := (τ.mach p).op τ.u - τ.cF p

/-- Frozen linear error, without portrait. -/
def listen : Field →ₗ[ℝ] Field := (τ.mach p).op - (τ.real p).op

abbrev formOf := (clip p.γ).form

def atmosphere : Ground Param :=
  (clip p.γ).env τ.scene τ.u

def breeze (fb : Bool) (v : Field) : Ground Param :=
  if fb then (clip p.γ).denv τ.scene τ.u v else 0

def forecast (fb : Bool) (v : Field) : Field :=
  (formOf p).deval (atmosphere p τ) τ.u (breeze p τ fb v) v

def turn (fb : Bool) (v : Field) : Ground (LC SymIx ℝ) :=
  (formOf p).dcoeff (atmosphere p τ) τ.u (breeze p τ fb v) v

theorem mach_apply {v : Field} {T : Set ℝ} (hc : v.Class 2 T) :
    EqOn ((τ.mach p).op v)
      (p.choice.op (τ.mach p).lc v + τ.damp.op τ.k v) T :=
  fun _ ht => (τ.mach_para p).2.op_apply hc ht

theorem mach_op {v : Field} (hc : v.Class 2 univ) :
    (τ.mach p).op v =
      p.choice.op (τ.mach p).lc v + τ.damp.op τ.k v :=
  funext fun _ => mach_apply p τ hc (mem_univ _)

theorem coeff_eq : (formOf p).coeff (atmosphere p τ) τ.u = (τ.mach p).lc :=
  rfl

theorem cF_eq :
    τ.cF p = (formOf p).eval (atmosphere p τ) τ.u + τ.damp.op τ.k τ.u :=
  rfl

theorem clinF_eq [ClipAPI] (fb : Bool) (v : Field) :
    τ.clinF p fb v = forecast p τ fb v + τ.damp.op τ.k v := by
  cases fb
  · unfold Take.clinF
    congr 1
    funext t x
    exact (ClipAPI.regular p.γ).lin_resid _ _
  · rfl

theorem bare_eq (h : τ.u.Class 2 univ) :
    bare p τ = p.choice.op (τ.mach p).lc τ.u -
      (formOf p).eval (atmosphere p τ) τ.u := by
  rw [bare, cF_eq, mach_op _ _ h, add_sub_add_right_eq_sub]

variable [RunAPI] [CabinetAPI]

theorem real_op (hr : (τ.real p).Ready shopI 200000 univ)
    {v : Field} (hc : v.Class 2 univ) :
    (τ.real p).op v = τ.clinF p true v := by
  rw [← τ.real_raw]
  exact funext fun _ => hr.op_eq hr.window_univ hc (mem_univ _)

theorem listen_eq [ClipAPI] (hr : (τ.real p).Ready shopI 200000 univ)
    {v : Field} (hc : v.Class 2 univ) :
    listen p τ v = p.choice.op (τ.mach p).lc v - forecast p τ true v := by
  rw [listen, LinearMap.sub_apply, real_op _ _ hr hc, clinF_eq, mach_op _ _ hc,
    add_sub_add_right_eq_sub]

end

variable {b : Budget} {B : Hy Ultra.Box} {p : Hy Props} {d : ℕ} {τ : HC (Take θ)}
  {T : Set ℝ} {s t : ℝ} {k j : ℕ} {v : HC Field} {a : Hy ℝ}

theorem lower_cd (hc : Ev (B.At (v.Class 2 T))) :
    Ev (B.At (v.Class 1 T)) :=
  hc.mono fun g _ hx => (g hx).of_le (by decide)

theorem local_cd (T : Set ℝ) (hc : Ev (B.At (v.Class 2 univ))) :
    Ev (B.At (v.Class 2 T)) :=
  hc.mono fun g _ hx => (g hx).mono (subset_univ _)

theorem ws_cd [RegAPI] (h : v ≲g[b, (WS s j univ).box B] a)
    (hs : 5 ≤ s ∧ 2 < j) :
    Ev (B.At (v.Class 2 univ)) :=
  h.fit_box_mem.mono fun g _ hx => ws_class (g hx) ⟨by norm_num; exact hs.1, hs.2⟩

theorem visit (T : Set ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : HC (Ground E)} (h : w ≲g[b, (WS s j univ).box B] a) :
    w ≲g[b, (WS s j T).box B] a :=
  h.box_ws_mono (.of_forall fun _ => mem_univ _)

theorem cfg (h : Cloth b B p d τ) :
    ParaCfg.SmallCfg b p.cfg :=
  ⟨⟨ballStencil, .of_forall rfl⟩, h.slow.scale⟩

theorem savings (h : Cloth b B p d τ) :
    b.PowClosed B.dim :=
  .of_le (.const _) h.dim

theorem tt [ClipAPI] : Ev (B.At (∀ y ∈ T, ∀ x, ((τ.mach p).lc y x).a 0 0 = -1)) :=
  .of_forall fun _ _ _ _ => (ClipAPI.regular _).coeff_tt ..

theorem form [ClipAPI] (h : Cloth b B p d τ) :
    ∃ F : Form Param SymIx, F.Regular ∧ Ev (F = formOf p) :=
  let ⟨_, e⟩ := h.slow.γ
  ⟨_, ClipAPI.regular _, e.mono fun g => congrArg (fun l => (clip l).form) g.symm⟩

section

variable [CabinetAPI] (h : Cloth b B p d τ)
include h

theorem compact :
    BoxCompact B T (fun y x => (atmosphere p τ y x, τ.u y x)) := by
  apply BoxCompact.prod
  · exact .of_bound fun _ e _ _ _ => (h.cabinet.env_finite _ e).al_value _ _
  · exact .of_bound fun _ e _ _ _ => h.values _ _ _ e

variable [RegAPI]

theorem env_ws (pos : 0 ≤ s) (le : s + j + 4 ≤ d) :
    atmosphere p τ ≲g[b, (WS s j T).box B] 1 :=
  visit T (h.cabinet.env.fit_box_ws h.cabinet.env_per (by bill h.valid [pos, le]))

theorem breeze_ws {fb : Bool} (pos : 0 ≤ s) (le : s + j + 4 ≤ d)
    (ht : Span T) (hl : fb = true → Ev (B.At (Listens τ.setup.span T)))
    (hc : Ev (B.At (v.Class 2 T))) (hv : v ≲g[b, (Iso 1 T).box B] a) :
    breeze p τ fb v ≲g[b, (WS s j T).box B] a := by
  cases fb
  · exact (WS_evValid.box B).zero
  · obtain ⟨hi, hp⟩ := h.cabinet.denv (.of_forall ht) (hl rfl) (lower_cd hc) hv
    exact hi.fit_box_ws hp (by bill h.valid [pos, le])

variable [ClipAPI]

theorem wsdata (pos : 6 ≤ s) (le : s + j + 4 ≤ d) (ht : Span T)
    (hu : τ.u ≲g[b, (WS (s + 2) (j + 1) T).box B] 1) :
    ∃ F : Form Param SymIx, Ev (F = formOf p) ∧
      F.WSData b B s j T (atmosphere p τ) τ.u := by
  obtain ⟨F, hf, e⟩ := form h
  exact ⟨F, e, hf, by linarith only [pos], ⟨_, h.dim⟩, env_ws h (by linarith only [pos]) le,
    hu.al_j2x (local_cd T h.smooth) (.of_forall ht), compact h⟩

theorem low_wsdata (ht : Span T) :
    ∃ F : Form Param SymIx, Ev (F = formOf p) ∧
      F.WSData b B (θ.pct 60) (θ.xt - 1) T (atmosphere p τ) τ.u :=
  wsdata h (by turf_pay h.valid) (by bill h.valid [h.level]) ht
    ((visit T h.low).box_ws_of_le (by turf_pay h.valid) (by turf_pay h.valid))

omit [CabinetAPI] [RegAPI] [ClipAPI] h in
theorem gain (hv : θ.Valid) (lo : (θ.pct 60 : ℝ) ≤ t) (hi : t ≤ roof θ) :
    NonlinearGain 3 (θ.pct 60) (θ.pct 60) t :=
  ⟨by turf_pay hv, le_rfl, lo, by bill hv [hi]⟩

/-! ### Gains -/

variable [MoserAPI]

section
variable [ParaPhysAPI] [ParaNonlinearAPI]

theorem bare_gain (lo : (θ.pct 60 : ℝ) ≤ t) (hi : t ≤ roof θ)
    (mid : t + ↑(θ.xt - 1 : ℕ) + 4 ≤ d) :
    bare p τ ≲g[b, (WS t (θ.xt - 1) univ).box B] 1 := by
  obtain ⟨F, e, H⟩ := low_wsdata h .univ
  have g := H.remainder (env_ws h (by bill h.valid [lo]) mid) (gain h.valid lo hi)
    (cfg h) (cfg h) (.of_forall rfl)
  refine ((WS_evValid.box B).neg g).box_congr ?_
  filter_upwards [h.smooth, e] with _ hc he _ hx
  dsimp only [Pi.neg_apply]
  rw [bare_eq _ _ (hc hx), he, coeff_eq, neg_sub]
  rfl

theorem bare_good : bare p τ ≲g[b, (Good θ θ.xhi univ).box B] 1 :=
  bare_gain h (by turf_pay h.valid) (by turf_pay h.valid) (by bill h.valid [h.level])

theorem bare_force (lev : 2 * θ.S ≤ d) :
    bare p τ ≲g[b, (shopI.force (roof θ + 1) univ).box B] 1 := by
  have g := bare_gain h (by turf_pay h.valid) le_rfl (by bill h.valid [lev])
  exact g.fit_box_force ((ws_cd g (by turf_pay h.valid)).mono fun e _ hx => class_cont (e hx))
    (by linarith)

end

variable [TorBoxAPI]

/-- The enhanced derivative cancellation. We vary both the local
field and environment, inducing a variation (`turn`) of coefficients.
The derivative of the paralinear wave operator is the para wave
operator of that variation (in particular its TT entry is zero). Here
we estimate this expression formally; we need only estimates, not an
actual derivative theorem. -/
theorem turning [ParaPhysAPI] [ParaNonlinearAPI] {fb : Bool} (lev : 2 * θ.S ≤ d)
    (ht : Span T) (hl : fb = true → Ev (B.At (Listens τ.setup.span T)))
    (hc : Ev (B.At (v.Class 2 T)))
    (hv : v ≲g[b, (Low θ θ.xlo T).box B] a) :
    (forecast p τ fb v - p.choice.op (τ.mach p).lc v -
      p.choice.op (turn p τ fb v) τ.u)
        ≲g[b, (WS (roof θ) (θ.xt - 1) T).box B] a ∧
      turn p τ fb v ≲g[b, (WS (θ.pct 60) (θ.xt - 1) T).box B] a := by
  obtain ⟨F, e, H⟩ := low_wsdata h ht
  have g := gain h.valid (by turf_pay h.valid) le_rfl
  have pos : 0 ≤ roof θ := by turf_pay h.valid
  have mid : roof θ + ↑(θ.xt - 1 : ℕ) + 4 ≤ d := by bill h.valid [lev]
  have dp := breeze_ws h pos mid ht hl hc (hv.fit_box_iso (by turf_pay h.valid))
  have dz : v.j2x ≲g[b, (WS (θ.pct 60) (θ.xt - 1) T).box B] a :=
    (hv.box_ws_of_le (by turf_pay h.valid) (by turf_pay h.valid)).al_j2x hc (.of_forall ht)
  refine ⟨(H.dremainder (env_ws h pos mid) dp dz g (cfg h) (cfg h) (.of_forall rfl)).congr ?_,
      (H.dcoeff (dp.box_ws_of_le g.output le_rfl) dz H.prod).congr ?_⟩
  all_goals
    filter_upwards [e] with _ he
    rw [he]
    rfl

variable [RunAPI] [WaveRegAPI]

/-- Cheaper cancellation without varying the coefficients.
Useful when `t` beats `s` (gain on the listening input `v`),
and we have this extra regularity at the base point. -/
theorem listen_ws (lo : 6 ≤ s) (top : s ≤ t) (ratio : t ≤ 2 * s)
    (mid : t + j + 4 ≤ d)
    (ht : Span T) (hl : Ev (B.At (Listens τ.setup.span T)))
    (hun : τ.u ≲g[b, (WS (t + 2) (j + 1) T).box B] 1)
    (hc : Ev (B.At (v.Class 2 univ)))
    (hv : v ≲g[b, (WS (s + 2) (j + 1) T).box B] a) :
    listen p τ v ≲g[b, (WS t j T).box B] a := by
  obtain ⟨F, e, H⟩ := wsdata h (lo.trans top) mid ht hun
  have g : ParaGain 3 t s t 0 := by
    constructor <;> bill h.valid [lo, top, ratio]
  have loc := local_cd T hc
  have dp := breeze_ws h g.output mid ht (fb := true) (fun _ => hl) loc
    (hv.fit_box_iso (by bill h.valid [lo]))
  have out := H.deval_sub_op dp (hv.al_j2x loc (.of_forall ht)) (by linarith only [lo])
    g (cfg h) (cfg h)
  refine ((WS_evValid.box B).neg out).box_congr ?_
  filter_upwards [e, h.cabinet.real.ready, hc] with _ he hr hv _ hx
  dsimp only [Pi.neg_apply]
  rw [listen_eq _ _ (hr hx) (hv hx), he, coeff_eq, neg_sub]
  rfl

end

section

variable [He.DampAPI] (h : Cloth b B p d τ)
include h

theorem damp_ws (hs : 4 ≤ s)
    (hv : v ≲g[b, (WS (s + 2) j T).box B] a)
    (hd : v.dt ≲g[b, (WS (s + 1) j T).box B] a) :
    τ.damp.op τ.k v ≲g[b, (WS s j T).box B] a := by
  obtain ⟨D, e⟩ := h.damp
  obtain ⟨P, hp, ep⟩ := h.period
  have gd : D.Good P := by
    have e0 : Ev (∅ ⊆ B.axes) := .of_forall fun hx => Finset.empty_subset _ hx
    apply ev_const.mp
    filter_upwards [ev_at.mp h.studio _ e0, ev_at.mp e _ e0, ev_at.mp ep _ e0]
      with _ hst eD eP
    rw [← eD, ← eP]
    exact hst.damp
  refine ((gd.est (E := Ten ℝ) (zero_lt_one.trans_le hp) (D.real)).g_ws_two
    hs h.dim h.two h.freq hv hd).box_congr ?_
  filter_upwards [e] with _ he _ hx
  exact (D.op_eq τ.k v).symm.trans (congrArg (fun d : He.Damp => d.op τ.k v) (he hx).symm)

variable [RegAPI] [WaveRegAPI] [ClipAPI]

/-- Tame `mach` cost without cancellation: only needs coefficient
at low space level. -/
theorem mach_ws (hs : 5 ≤ s) (ht : Span T)
    (lc : (τ.mach p).lc ≲g[b, (WS 6 j T).box B] 1)
    (hc : Ev (B.At (v.Class 2 T)))
    (hv : v ≲g[b, (WS (s + 2) (j + 2) T).box B] a) :
    (τ.mach p).op v ≲g[b, (WS s j T).box B] a := by
  have eu : Ev (Span T) := .of_forall ht
  have ht' := hv.box_ws_dt (lower_cd hc) eu
  have htt := ht'.box_ws_dt (hc.mono fun g _ hx => (g hx).dt) eu
  have g := lc.box_ws_op_para ((hv.box_ws_of_le le_rfl (Nat.le_succ _)).al_j2x hc eu)
    (htt.box_ws_of_le (by linarith only) le_rfl) tt hc hs (cfg h) (cfg h) (savings h)
  refine ((WS_evValid.box B).add g (damp_ws h (by linarith only [hs])
    (hv.box_ws_of_le le_rfl (by omega))
    (ht'.box_ws_of_le (by linarith only) (Nat.le_succ _)))).box_ws_congr ?_
  filter_upwards [hc] with _ hc _ hx
  exact (mach_apply _ _ (hc hx)).symm

end

/-! ### Boot ingredients -/

theorem displacement (h : v ≲g[b, (Wave s T).box B] a) :
    v ≲g[b, (WS s 0 T).box B] a :=
  h.map (.of_forall fun _ hv _ g => (Wave_iff.mp (hv _ g)).2.1)

theorem velocity (h : v ≲g[b, (Wave s T).box B] a) :
    v.dt ≲g[b, (WS (s - 1) 0 T).box B] a := by
  have hc : Ev (B.At (v.Class 1 T)) :=
    h.fit_box_mem.mono fun g _ hx => (Wave_iff.mp (g hx).choose_spec).1
  exact h.map (hc.mono fun hc _ hv _ g =>
    WS_congr (Wave_iff.mp (hv _ g)).2.2 (g.dt_coeff hc))

section
variable [RegAPI]

theorem damp_charge [He.DampAPI] (h : Cloth b B p d τ)
    (hk : Boot.Kit b.Bound B s j T shopI.out a v) :
    Boot.Charge b.Bound B s j T shopI.out a v (τ.damp.op τ.k v) := by
  apply Boot.Charge.of_ws
  intro i hi hv
  exact damp_ws h (by bill h.valid [hk.order, hi]) (hv.box_tri_ws (by linarith) (Nat.le_succ _))
    ((hv.box_tri_dt hk.cd₁ hk.span).box_tri_ws (by linarith) le_rfl)

variable [ParaPhysAPI] [PanelAPI]

theorem kit (order : j + 8 ≤ s) (ht : Span T) (hc : Ev (B.At (v.Class 2 T)))
    (hf : Ev (B.At (shopI.FitsOn T v)))
    (hv : v ≲g[b, (Wave s T).box B] a) :
    Boot.Kit b.Bound B s j T shopI.out a v :=
  Boot.Seed.canon ⟨order, .of_forall ht, hc, displacement hv, velocity hv⟩ shopI.st
    (.of_forall PanelAPI.goodI.out) (hf.mono fun g _ hx _ ht => (g hx _ ht).1.1)

end

end BareSection

/-!
## Cuspidal summands: size and chamber projection

Playback bounds in the profiles for Hf. Also show explicitly that
detuning acts trivially on these summands.
-/

section GlowSection

open scoped AlmanacFast Topology
open Branching.Cusp SmoothBranching.Cusp Filter

variable {θ : Turf} {b : Budget} {B : Hy Ultra.Box} {p : Hy Props} {τ : HC (Take θ)}
  {T : Set ℝ} {η R c P : ℝ} {r : Hy ℝ} {pages : HC (ℤ → Page)} {s : HC (Song θ)}
  {v : HC Field}

abbrev loop (t : Take θ) : ℤ → Page := fun _ => t.tape

abbrev Strip (θ : Turf) (b : Budget) (B : Hy Ultra.Box) (P η R : ℝ)
    (pages : HC (ℤ → Page)) (r : Hy ℝ) : Prop :=
  pages ≲g[b, (tape θ P η R).box B] r

theorem Strip.mono (h : Strip θ b B P η R pages r)
    {R' : ℝ} (hp : 0 < R) (le : R ≤ R') : Strip θ b B P η R' pages r :=
  h.map (.of_forall fun _ g _ hg => tape_mono (g _ hg) hp le le_rfl)

section
variable [Engine]

theorem reel (h : Stack b B p τ) (P : ℝ) (he : 0 ≤ η) :
    ∃ R > 0, Strip θ b B P η R (loop τ) 1 := by
  obtain ⟨R, hR, hm⟩ := h.tape
  refine ⟨R, hR, hm.box_map (.of_forall (tape_valid ..)) (LinearMap.pi (fun _ => .id)) ?_⟩
  exact fun _ g => g.map (.of_forall fun _ hg =>
    tape_mono (η := 0) (fun _ => by rw [zero_mul, Real.exp_zero, mul_one]; exact hg) hR le_rfl he)

theorem still (h : Stack b B p τ) : PassTape b B τ 0 1 (loop τ) := by
  obtain ⟨P, _, he⟩ := h.period
  obtain ⟨R, hR, g⟩ := reel h P le_rfl
  exact ⟨⟨le_rfl, by positivity⟩, P, R, he, hR, g⟩

/-- Combine hypotheses, with standard witnesses to the period,
cutoff and tape conditions exposed. -/
structure Rack (b : Budget) (B : Hy Ultra.Box) (p : Hy Props)
    (τ : HC (Take θ)) (T : Set ℝ) (η P c R : ℝ) : Prop extends
    Cloth b B p (2 * θ.S) τ, Seat b B T τ where
  sv : Sleeve B T c τ.tip
  shutter : Ev (B.At (τ.cut = c ∧ τ.P = P))
  pos : 0 < P
  rad : 0 < R
  span : Span T
  time : Window η T
  growth : ParaReach θ η

theorem rack (h : Cloth b B p (2 * θ.S) τ) (ht : Observe T η)
    (hs : Seat b B T τ) (hg : PassTape b B τ η r pages) :
    ∃ P c R, Rack b B p τ T η P c R ∧ Strip θ b B P η R pages r := by
  obtain ⟨P, R, e, hR, g⟩ := hg.bound
  obtain ⟨c, ec, hv⟩ := hs.sleeve
  refine ⟨P, c, R, ⟨h, hs, hv, ?_, ?_, hR, ?_, ?_, hg.range.1, ?_⟩, g⟩
  · filter_upwards [ec, e] with _ a b _ hx
    exact ⟨a hx, b hx⟩
  · obtain ⟨_, hp, ep⟩ := h.period
    have hx : Ev (∅ ⊆ B.axes) := .of_forall fun h => Finset.empty_subset _ h
    apply ev_const.mp
    filter_upwards [ev_at.mp e _ hx, ev_at.mp ep _ hx] with _ a b
    rw [← a, b]
    exact zero_lt_one.trans_le hp
  · cases ht; exact .Icc ‹_›; exact .univ
  · cases ht; exact .compact _ isCompact_Icc; exact .zero _
  · norm_num
    exact hg.range.2

theorem seat (h : Seat b B univ τ) (T : Set ℝ) : Seat b B T τ :=
  { reg := h.reg.mono fun g _ hx => (g hx).mono (subset_univ _)
    law := h.law.mono fun g _ hx => (g hx).mono (subset_univ _)
    slots := h.slots.mono fun g _ hx => (g hx).mono (subset_univ _)
    foot := h.foot.mono fun g _ hx _ _ => g hx _ (mem_univ _)
    rates := h.rates
    band := h.band.map (.of_forall fun _ g _ hg => Gauge.cube_mono (g _ hg) (subset_univ _))

    sleeve := let ⟨_, e, v⟩ := h.sleeve; ⟨_, e, v.mono (subset_univ _)⟩ }

structure Chordal (b : Budget) (B : Hy Ultra.Box) (p : Hy Props)
    (τ : HC (Take θ)) (T : Set ℝ) (η P c R : ℝ) (r : Hy ℝ) (s : HC (Song θ)) :
    Prop extends Rack b B p τ T η P c R where
  song : PassSong b B T τ η r s
  base : Strip θ b B P η R (loop τ) 1
  back : Strip θ b B P η R s.tape r

theorem chordal (h : Stack b B p τ) (ht : Observe T η)
    (hs : PassSong b B T τ η r s) :
    ∃ P c R, Chordal b B p τ T η P c R r s := by
  obtain ⟨P, c, R, hR, g⟩ := rack h.toCloth ht (seat h.seat T) hs.tape
  obtain ⟨R', hp, hb⟩ := reel h P hR.growth.nonneg
  exact ⟨P, c, max R R', {hR with rad := hp.trans_le (le_max_right ..)}, hs,
    hb.mono hp (le_max_right ..), g.mono hR.rad (le_max_left ..)⟩

end

section
variable {a : Take θ} {u : Field}

/-- Payload with small support. -/
structure Lamp (a : Take θ) (T : Set ℝ) (u : Field) : Prop where
  cd : u.Class 2 T
  little : a.tip.Foot a.cut T u

theorem Lamp.dark (h : Lamp a T u)
    (hf : a.Foot T) {t : ℝ} (ht : t ∈ T) {x : V 3} (hx : x ∈ cube)
    (hd : 0.132 < rad x ∨ t ∈ tsupport a.damp.pulse ∧ x ∈ tsupport a.damp.pad) :
    u t x = 0 := by
  refine h.little.small _ ht _ ((mem_cube.mp hx).trans (by norm_num)) fun hn => ?_
  obtain ⟨hr, -, ha⟩ := hf _ ht _ hn
  rcases hd with hd|⟨hp, he⟩
  · linarith only [hd, hr]
  · exact ha.elim (· hp) (· he)

theorem Lamp.one (h : Lamp a T u) : u.Class 1 T := h.cd.of_le (by decide)

theorem Lamp.snuff (h : Lamp a T u) (sp : Span T) {t : ℝ} (ht : t ∈ T) {x : V 3}
    (he : ∀ᶠ y in 𝓝[T] t, u y x = 0) : u.dt t x = 0 :=
  (sp.uniqueDiffOn _ ht).eq_deriv T (h.one.hasDerivAt ht x).hasDerivWithinAt
    ((hasDerivWithinAt_const ..).congr_of_eventuallyEq he (he.self_of_nhdsWithin ht))

theorem Lamp.off [He.DampAPI] (h : Lamp a T u)
    (hf : a.Foot T) (gd : a.damp.Good a.P) (pos : 0 < a.P) (sp : Span T) :
    EqOn (a.damp.op a.k u) 0 T := by
  have he {x : V 3} {t} (ht : t ∈ T) (hp : a.damp.pulse t ≠ 0) (hx : a.damp.pad x ≠ 0) :
      u t x = 0 := by
    obtain ⟨k, hk⟩ := exists_grid_cube x
    rw [← h.little.per _ ht x k]
    exact h.dark hf ht hk (.inr ⟨subset_tsupport _ hp,
      subset_tsupport _ (show a.damp.pad _ ≠ 0 by rwa [gd.pc x k])⟩)
  intro t ht
  change a.damp.pulse t • a.damp.step a.k (u t, u.dt t) = 0
  by_cases hp : a.damp.pulse t = 0
  · rw [hp, zero_smul]
  rw [(gd.est (E := Ten ℝ) pos a.damp.real).kills _ (h.little.per _ ht)
    (h.little.per.dt h.one sp _ ht) (h.one.space ht) (h.cd.dt.space ht).continuous
    (fun _ => he ht hp) (b := 0), smul_zero]

  intro x hx
  apply h.snuff sp ht
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gd.cp.continuous.continuousAt.eventually_ne hp)] with _ ht hp
  exact he ht hp hx

theorem Lamp.fits [PanelAPI] (h : Lamp a T u) (hf : a.Foot T) (sp : Span T)
    (hu : (Wave 20 T).mem u) : shopI.FitsOn T u := by
  obtain ⟨_, g⟩ := hu
  obtain ⟨_, g, g'⟩ := Wave_iff.mp g
  intro t ht
  refine ⟨⟨PanelAPI.fitsI ⟨_, WS_apply (WS_of_le g (by norm_num) le_rfl) ht⟩
      (fun _ hx hd => h.dark hf ht hx (.inl hd)), ?_⟩,
    PanelAPI.fitsI ⟨_, WS_apply (WS_of_le g' (by norm_num) le_rfl) ht⟩ ?_, ?_⟩
  · exact fun _ hx => hx.elim
  · intro _ hx hd
    apply h.snuff sp ht
    filter_upwards [self_mem_nhdsWithin] with _ ht
    exact h.dark hf ht hx (.inl hd)
  · exact fun _ hx => hx.elim

end

/-! ### Costs -/

def height (θ : Turf) (η : ℝ) (d : ℕ) := ⌊reach θ η d + 2⌋₊

theorem heights (hv : θ.Valid) (hm : ParaReach θ η) {d : ℕ} (hd : d ≤ θ.B) :
    20 ≤ reach θ η d ∧ reach θ η d ≤ height θ η d ∧
      (∀ k ≤ height θ η d + 1 + 2 + d + 1, Reach θ k η) := by
  unfold height
  have lo : η * θ.S ≤ 10 ^ 5 * θ.B := (le_div_iff₀ (by turf_pay hv)).mp hm.small
  refine ⟨?_, ?_, fun k hk => ⟨hm.nonneg, hm.small.trans ?_, ?_⟩⟩
  · bill hv [lo, hd]
  · bill hv [lo, hd]
  · turf_pay hv
  · bill hv [lo, hd, hk]

theorem easy_play {k : ℕ} (hv : θ.Valid) (hk : k ≤ 3) {P : ℝ} {m : ℤ → Page} :
    Plays θ P k m :=
  .inl ⟨by norm_num, le_rfl, by bill hv [hk]⟩

theorem cost (hv : θ.Valid) : 3 + θ.B ≤ buffer θ := by
  unfold buffer N; turf_pay hv

variable [Engine]

namespace Rack

variable (h : Rack b B p τ T η P c R)
include h

theorem size {m : ℕ} (hm : m ≤ 2 * θ.S) (hu : τ.u ≲g[b, (Iso m T).box B] 1) :
    Sized b B T m 2 τ.tip 1 :=
  let g := (Wiring.iso_box_iff.mp h.wires 0).1
  ⟨⟨h.rates,
    ((g.mono b.base_le).box_iso_of_le hm).box_iso_mono
      (.of_forall fun _ => mem_univ _), hu⟩, h.band⟩

theorem sized [RegAPI] : Sized b B T (buffer θ) 2 τ.tip 1 :=
  h.size (by unfold buffer N; turf_pay h.valid) <|
    (visit T h.low).fit_box_iso (by unfold buffer N; turf_pay h.valid)

theorem motion : Ev (B.At (τ.tip.Motion T)) := by
  filter_upwards [h.reg, h.slots, h.law] with _ hr hs hl _ hx
  exact ⟨(hr hx).baseReg, hl hx, hs hx⟩

end Rack

namespace Chordal

variable (h : Chordal b B p τ T η P c R r s)
include h

theorem dsized [RegAPI] : Sized b B T (buffer θ) 2 s.tip r :=
  ⟨⟨h.song.rates, (Iso_evValid.box B).zero,
    h.song.low.fit_box_iso (by unfold buffer N; turf_pay h.valid)⟩, h.song.slots⟩

theorem dmotion : Ev (B.At (τ.tip.DMotion s.tip T)) := by
  filter_upwards [h.song.smooth, h.song.law] with _ hs hl _ hx
  exact ⟨(hs hx).1, hl hx, (hs hx).2.2⟩

end Chordal

theorem Chordal.cd (h : Chordal b B p τ T η P c R r s) :
    Ev (B.At (s.u.Class 2 T)) :=
  h.dmotion.mono fun g _ hx => (g hx).reg.u.of_le (by have := cost h.valid; omega)

/-- Spatial estimate underlying `Shine`. -/
structure Glow (b : Budget) (B : Hy Ultra.Box) (τ : HC (Take θ))
    (T : Set ℝ) (η : ℝ) (r : Hy ℝ) (v : HC Field) : Prop where
  lamp : Ev (B.At (Lamp τ T v))
  level (d : ℕ) : d ≤ θ.B → Ev (B.dim ≤ d) →
    v ≲g[b, (Rg (height θ η d + 1) 2 T).box B] r

namespace Glow

variable (g : Glow b B τ T η r v) (h : Rack b B p τ T η P c R)
include g

omit [Engine] in
theorem cd : Ev (B.At (v.Class 2 T)) :=
  g.lamp.mono fun a _ hx => (a hx).cd

include h

theorem off [He.DampAPI] : Ev (B.At (EqOn (τ.damp.op τ.k v) 0 T)) := by
  filter_upwards [g.lamp, h.foot, h.studio, h.shutter] with _ hl hf hs he _ hx
  exact (hl hx).off (hf hx) (hs hx).damp (by rw [(he hx).2]; exact h.pos) h.span

variable [RegAPI]

theorem wave (d : ℕ) (hd : Ev (B.dim ≤ d)) :
    v ≲g[b, (Wave (reach θ η d) T).box B] r := by
  have hm := min_le_right d θ.B
  have hi := (g.level _ hm ((hd.and h.dim).mono fun a => le_min a.1 a.2)).box_rg_ws
    (g.lamp.mono fun hl _ hx => (hl hx).little.per)

  refine hi.fit_box_wave (lower_cd g.cd) (.of_forall h.span) ⟨le_trans ?_
    (heights h.valid h.growth hm).2.1, by decide⟩
  unfold reach
  gcongr; exact min_le_left ..

theorem cheap : Ev (B.At ((Wave 20 T).mem v)) :=
  ((g.wave h _ h.dim).fit_wave_le (heights h.valid h.growth le_rfl).1).fit_box_mem

theorem shine [PanelAPI] : Shine θ b B T η r v := by
  refine ⟨?_, g.wave h⟩
  filter_upwards [g.lamp, g.cheap h, h.foot] with _ hl hc hf _ hx
  exact ⟨(hl hx).cd, (hl hx).little.per, (hl hx).fits (hf hx) h.span (hc hx)⟩

end Glow

theorem Rack.pass (h : Rack b B p τ T η P c R) (pages : HC (ℤ → Page)) :
    Ev (B.At (τ.tip.play c P pages = τ.pass pages)) := by
  filter_upwards [h.shutter] with _ he _ hx
  rw [←(he hx).1, ←(he hx).2]; rfl

theorem Chordal.dpass (h : Chordal b B p τ T η P c R r s) :
    Ev (B.At (τ.tip.dplay s.tip c P (loop τ) s.tape = τ.dcusp s)) := by
  filter_upwards [h.shutter] with _ he _ hx
  rw [←(he hx).1, ←(he hx).2]; rfl

variable [RegAPI] [PlaybackAPI] [EmitAPI]

theorem Rack.glow (h : Rack b B p τ T η P c R)
    (g : Strip θ b B P η R pages r) : Glow b B τ T η r (τ.pass pages) where
  lamp := by
    filter_upwards [h.reg, h.shutter, h.slots, local_cd T h.smooth] with _ hr he hs hu _ hx
    have hw := (hr hx).toWell
    refine ⟨(EmitAPI.class_play h.valid ?_ (easy_play h.valid (by decide))
      hw (hu hx) (hs hx)).1, (EmitAPI.foot h.valid ?_ hw 0 _ 0).1⟩
    all_goals rw [(he hx).2]; exact h.pos
  level d hd hh :=
    have hh' := cost h.valid
    (PlaybackAPI.play h.valid h.span h.pos h.rad h.time hh
      ((heights h.valid h.growth hd).2.2 _ (Nat.le_succ _)) h.sv.visor
      (h.sized.of_le (by omega) le_rfl).playsBound g).1.box_congr (h.pass pages)

theorem Chordal.dglow (h : Chordal b B p τ T η P c R r s) :
    Glow b B τ T η r (τ.dcusp s) := by
  have hh' := cost h.valid
  constructor
  · filter_upwards [h.reg, h.shutter, h.slots, h.dmotion] with _ hr he hs hd _ hx
    have hw := (hr hx).toWell
    dsimp only
    rw [Take.dcusp_apply]
    refine ⟨(EmitAPI.class_dplay h.valid ?_ (easy_play h.valid (by decide))
      (easy_play h.valid (by decide)) hw ((hr hx).baseReg.reg.u.of_le (by omega))
      (hs hx) ((hd hx).reg.u.of_le (by omega)) (hd hx).qclass).1,
      (EmitAPI.foot h.valid ?_ hw ..).2⟩
    all_goals rw [(he hx).2]; exact h.pos

  · intro d hd hh
    exact (PlaybackAPI.dplay h.valid h.span h.pos h.rad h.time hh
      ((heights h.valid h.growth hd).2.2 _ le_rfl) h.sv.visor
      (lower_cd (local_cd T h.smooth))
      (h.sized.of_le (by omega) le_rfl).playsBound
      (h.dsized.of_le (by omega) le_rfl).playsBound h.base h.back).1.box_congr h.dpass

end GlowSection

/-!
## High residuals after cusp matching

Apply the high cuspidal para estimate. For linearized estimates we
track both the para coefficient variation applied to the field, and
its role in the matched cusp. See Hf2.3.
-/

section PackSection
open SmoothBranching.Extensions

open scoped AlmanacFast Topology
open Branching.Cusp SmoothBranching.Cusp _root_.Filter Branching.WJ SmoothBranching.WJ

variable {θ : Turf} {b : Budget} {B : Hy Ultra.Box} {p : Hy Props} {τ : HC (Take θ)}
  {T : Set ℝ} {η R c P : ℝ} {r : Hy ℝ} {pages : HC (ℤ → Page)} {s : HC (Song θ)}
  {v : HC Field}

section
variable [ClipAPI] {a : Take θ} {l : Props}

omit [ClipAPI] in
theorem air (e : a.scene = a.setup.shrink) (t : ℝ) (x : V 3) :
    a.scene.envBase t x = a.tip.env (tx t x) := by
  rw [e, Ha.Scene.envBase, Input.env, ←uncurry_j1, uncurry_tx]
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ (funext fun _ => pd_const _)) rfl)
  exact congrArg (Pi.single 0) (by norm_num : (2 : ℝ) * (-1) = -2)

/-- The para machine and its variation use the true coefficients
near the tip. Off the senders the feedback contribution vanishes;
this means also that the variation *to frozen feedback* can be
used there just as well as the full variation. -/
theorem germs (e : a.scene = a.setup.shrink) (hf : a.Foot T)
    (hw : a.tip.Well a.cut T) (hr : Ready l.γ ki a.u)
    (fb : Bool) (w : Song θ) (t : ℝ) (ht : t ∈ T) :
    ∀ᶠ x in 𝓝 (sp (a.tip.tip t)),
      (a.mach l).lc t x = a.tip.lc (tx t x) ∧
      turn l a fb w.u t x = a.tip.dlc w.tip (tx t x) := by
  let y := sp (a.tip.tip t)
  have hy : y ∈ a.tip.footprint a.cut t :=
    ⟨0, Metric.mem_closedBall_self hw.pos.le, (sp_tx ..).symm⟩
  obtain ⟨hy, hs, -⟩ := hf _ ht _ hy
  have hz : sp (tx t y) ∈ cube := by
    rw [sp_tx]; exact mem_cube_of_rad (hy.le.trans (by norm_num))
  have hn : tx t y ∉ a.scene.senders := by
    rw [e, Setup.shrink_senders]
    exact fun h => hs (a.setup.senders_subset h)
  have htend : Tendsto (tx t) (𝓝 y) (𝓝 (tx t y)) :=
    (continuous_const.tx continuous_id).continuousAt
  have hbase := ((clip l.γ).env_outside a.u hz hn).comp_tendsto htend

  have hb := (eventually_zero_of_notMem_footprint hz (fun h =>
    hn ((clip l.γ).denvξ_subset _ a.u w.u 0 h))).comp_tendsto htend
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hy), hbase, hb]
    with x hx hbase hb
  simp only [Function.comp_apply, uncurry_tx, Pi.zero_apply] at hbase hb
  have h0 : atmosphere l a t x = a.tip.env (tx t x) := hbase.trans (air e _ _)
  have h1 : breeze l a fb w.u t x = 0 := by cases fb; exact rfl; exact hb
  have hd := hr t x ((show rad x < _ from hx).le.trans (by norm_num : (0.12 : ℝ) ≤ 0.133))
  let z := (atmosphere l a t x, a.u.j2 t x)
  have hg : (formOf l).lin =ᶠ[𝓝 z] Reduced.form.lin := by
    filter_upwards [continuous_snd.fst.fst.continuousAt.eventually
      ((ClipAPI.isOpen_safe _).mem_nhds hd)] with z hz
    exact ClipAPI.lin_eq hz
  rw [Input.lc, Input.dlc, ←h0, ←uncurry_j2, uncurry_tx, ←uncurry_j2, uncurry_tx]
  refine ⟨hg.eq_of_nhds, ?_⟩
  change fderiv ℝ (formOf l).lin z (breeze l a fb w.u t x, w.u.j2 t x) = _
  rw [hg.fderiv_eq, h1]
  have hh : WJ.j1 w.tip.s.uncurry (tx t x) = 0 := Prod.ext rfl (funext fun _ => pd_const _)
  rw [hh]
  rfl

end

theorem refit {w : HC Field} {j : ℝ}
    (h : v ≲g[b, (shopI.force j T).box B] r)
    (he : Ev (B.At (EqOn v w T))) :
    w ≲g[b, (shopI.force j T).box B] r :=
  h.map (he.mono fun e _ g _ hg =>
    Shop.force_congr (g _ hg) (hg.eqOn_coeff e))

variable [RegAPI] {j : ℝ} {fb : Bool}

theorem ws_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {w : HC (Ground E)} (h : w ≲g[b, (WS 8 1 T).box B] r) :
    Ev (B.At (ContinuousOn w T)) := by
  filter_upwards [(h.fit_box_iso (k := 1) (by norm_num)).fit_box_mem] with _ hw _ hx
  have g := (Gauge.cube_ofNorm_iff.mp (show Gauge.ofNorm.cube 1 {z | z 0 ∈ T} w.uncurry _ from
    (hw hx).choose_spec)).2
  apply continuousOn_pi.mpr
  intro x
  have m := (g.uniformContinuousOn one_pos one_pos le_rfl).continuousOn.comp
    ((continuous_id'.tx (continuous_const (y := x))).continuousOn (s := T))
    (fun t ht => show tx t x 0 ∈ T by rwa [tx_zero])
  exact m.congr fun _ _ => (w.uncurry_tx ..).symm

abbrev strikeOp (l : Props) (a : Take θ) : Field → Field :=
  l.choice.op (a.mach l).lc

abbrev spin (fb : Bool) (l : Props) (a : Take θ) (w : Field) : Field → Field :=
  l.choice.op (turn l a fb w)

theorem op_cont [WaveRegAPI] {l : HC Coeff} (p : Hy Props)
    (hl : l ≲g[b, (WS 8 1 T).box B] r)
    (hc : Ev (B.At (v.Class 2 T))) (hv : Ev (B.At ((Wave 20 T).mem v))) :
    Ev (B.At (ContinuousOn (p.choice.op l v) T)) := by
  filter_upwards [hl.fit_box_mem, ws_cont hl, hc, hv] with _ hm hk hc hv _ hx
  obtain ⟨-, g, d⟩ := Wave_iff.mp (hv hx).choose_spec
  exact p.choice.continuousOn_op (hk hx) (hc hx)
    ⟨_, WS_of_le (hm hx).choose_spec (by norm_num) (by decide)⟩
    ⟨_, WS_of_le g (by norm_num) le_rfl⟩ ⟨_, WS_of_le d (by norm_num) le_rfl⟩

omit [RegAPI] in
theorem surplus (hv : θ.Valid) : roof θ ≤ reward θ := by
  unfold reward roof; turf_pay hv

variable [Engine]

namespace Rack

variable (h : Rack b B p τ T η P c R)
include h

omit [RegAPI] in
theorem stencils : Stenciled b p.cfg :=
  let ⟨e, g⟩ := cfg h.toCloth
  ⟨e, g⟩

variable [CabinetAPI]

omit [RegAPI] in
theorem curve :
    (τ.mach p).lc ≲g[b, (WS 8 1 T).box B] 1 :=
  (visit T h.cabinet.low.lc).box_ws_of_le (by turf_pay h.valid) (by turf_pay h.valid)

variable [ClipAPI]

theorem scene : Cusp.Scene b B T c τ.tip (τ.mach p).lc where
  sleeve := h.sv
  motion := h.motion
  sized := h.sized.of_le le_rfl (by decide)
  matched := by
    filter_upwards [h.shrink, h.foot, h.reg, h.ready] with _ e f g i _ hx
    exact ⟨fun _ _ _ => (ClipAPI.regular _).coeff_tt ..,
      fun _ ht => (germs (l := p) (e hx) (f hx) (g hx).toWell (i hx)
        false 0 _ ht).mono fun _ z => z.1⟩
  bound := (visit T h.cabinet.low.lc).box_ws_of_le
    (by unfold buffer N; turf_pay h.valid) (Nat.zero_le _)

variable [Cusp.ParaAPI] [WaveRegAPI] [He.DampAPI]

theorem residual (g : Strip θ b B P η R pages r)
    (k : Glow b B τ T η r (τ.pass pages)) :
    (τ.mach p).op (τ.pass pages) ≲g[b, (shopI.force (roof θ + 1) T).box B] r := by
  have w : strikeOp p τ (τ.pass pages) ≲g[b, (WS (reward θ) 0 T).box B] r := by
    refine (ParaAPI.play h.valid h.dim h.span h.stencils h.stencils h.pos h.rad h.time
      h.growth h.scene g).box_congr ?_
    exact (h.pass pages).mono fun e _ hx => congrArg (strikeOp p τ) (e hx)
  refine refit (w.fit_box_force (op_cont p h.curve k.cd (k.cheap h))
    (by rw [add_sub_cancel_right]; exact surplus h.valid)) ?_
  filter_upwards [k.off h, k.cd] with _ he hc _ hx t ht
  rw [mach_apply p τ (hc hx) ht, Pi.add_apply, he hx ht, Pi.zero_apply, add_zero]

end Rack

section
variable (fb : Bool) (l : Props) (a : Take θ) (w : Song θ)

def variation : Field :=
  forecast l a fb w.u - strikeOp l a w.u - spin fb l a w.u a.u

def duet : Field :=
  spin fb l a w.u a.cusp + strikeOp l a (a.dcusp w)

omit [RegAPI] in
theorem split [ClipAPI] (hc : a.cusp.Class 2 T) (hu : a.u.Class 2 T)
    (hs : w.u.Class 2 T) (hd : (a.dcusp w).Class 2 T)
    (he : EqOn (a.damp.op a.k (a.dcusp w)) 0 T) :
    EqOn (- variation fb l a w - duet fb l a w - spin fb l a w.u a.rem)
      ((a.mach l).op (a.drem w) - a.clinF l fb w.u) T := by
  rw [clinF_eq, a.drem_apply, map_sub, variation, duet, Take.rem]
  intro t ht
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, strikeOp, spin]
  rw [l.choice.op_sub _ hu hc ht, mach_apply l a hs ht, mach_apply l a hd ht]
  simp only [Pi.add_apply, Pi.sub_apply, he ht, Pi.zero_apply]
  abel

end

variable [ClipAPI]

namespace Chordal

variable (h : Chordal b B p τ T η P c R r s)
include h
variable (hot : turn p τ fb s.u ≲g[b, (WS (θ.pct 60) (θ.xt - 1) T).box B] r)
include hot

omit [RegAPI] [ClipAPI] in
theorem slope :
    turn p τ fb s.u ≲g[b, (WS 8 1 T).box B] r :=
  hot.box_ws_of_le (by turf_pay h.valid) (by turf_pay h.valid)

theorem dscene : DScene b B T τ.tip s.tip (turn p τ fb s.u) r where
  motion := h.dmotion
  sized := h.dsized.of_le le_rfl (by decide)
  matched := by
    filter_upwards [h.shrink, h.foot, h.reg, h.ready] with _ e f g i _ hx
    exact ⟨fun _ _ _ => (ClipAPI.regular _).dcoeff_tt ..,
      fun _ ht => (germs (l := p) (e hx) (f hx) (g hx).toWell (i hx)
        fb s _ ht).mono fun _ z => z.2⟩
  bound := hot.box_ws_of_le (by unfold buffer N; turf_pay h.valid) (Nat.zero_le _)

variable [WaveRegAPI]

/-- Rough coefficient variation, but para applies just as well.
Note we don't need TT bounds on the input. -/
theorem spin_force (hj : (θ.S : ℝ) ≤ j) (hc : Ev (B.At (v.Class 2 T)))
    (hv : v ≲g[b, (Wave j T).box B] 1) :
    spin fb p τ s.u v ≲g[b, (shopI.force (j - 3) T).box B] r := by
  have sg := h.slope hot
  suffices spin fb p τ s.u v ≲g[b, (WS (j - 4) 0 T).box B] r from
    this.fit_box_force (op_cont p sg hc (hv.fit_wave_le (by bill h.valid [hj])).fit_box_mem)
      (by linarith only)

  have g : v.j2x ≲g[b, (WS (j - 4) 0 T).box B] 1 :=
    ((displacement hv).box_ws_of_le (by linarith only) le_rfl).box_ws_j2x
      ((velocity hv).box_ws_of_le (by linarith only) le_rfl) hc
  simpa only [mul_one] using!
    (sg.box_ws_of_le (by norm_num) (by decide)).box_ws_op_para_zero_tt (R := b.Bound) g
      (.of_forall fun _ _ _ _ => (ClipAPI.regular _).dcoeff_tt ..)
      (by bill h.valid [hj]) (cfg h.toCloth) (cfg h.toCloth) (savings h.toCloth)
      (fun _ _ _ _ => Budget.Bound.mul)

variable [Cusp.ParaAPI] [CabinetAPI]

theorem duet_force (hj : j ≤ roof θ)
    (k : Glow b B τ T η 1 τ.cusp) (d : Glow b B τ T η r (τ.dcusp s)) :
    duet fb p τ s ≲g[b, (shopI.force (j - 3) T).box B] r := by
  have w : duet fb p τ s ≲g[b, (WS (reward θ) 0 T).box B] r := by
    refine (ParaAPI.dplay h.valid h.dim h.span h.stencils h.stencils h.pos h.rad h.time
      h.growth h.scene (h.dscene hot) h.base h.back).box_congr ?_
    filter_upwards [h.pass (loop τ), h.dpass] with _ e f _ hx
    change spin fb p τ s.u _ + strikeOp p τ _ = _
    rw [e hx, f hx]; rfl
  refine w.fit_box_force ?_ (by linarith only [hj, surplus h.valid])
  filter_upwards [op_cont p (h.slope hot) k.cd (k.cheap h.toRack),
      op_cont p h.curve d.cd (d.cheap h.toRack)] with _ e f _ hx
  exact (e hx).add (f hx)

omit hot
variable [He.DampAPI] [ParaPhysAPI] [MoserAPI] [TorBoxAPI] [ParaNonlinearAPI]
  [EmitAPI] [PlaybackAPI]

theorem residual (hl : fb = true → Ev (B.At (Listens τ.setup.span T)))
    (hj : j ∈ Icc (θ.S : ℝ) (roof θ))
    (hm : τ.rem ≲g[b, (Wave j univ).box B] 1) :
    (τ.mach p).op (τ.drem s) - τ.clinF p fb s.u ≲g[b, (shopI.force (j - 3) T).box B] r := by
  obtain ⟨v, hg⟩ := turning h.toCloth le_rfl h.span hl h.cd h.song.low
  have g : variation fb p τ s ≲g[b, (shopI.force (j - 3) T).box B] r :=
    v.fit_box_force (ws_cont (v.box_ws_of_le (by turf_pay h.valid) (by turf_pay h.valid)))
      (by linarith only [hj.2])
  have k : Glow b B τ T η 1 τ.cusp := h.glow h.base
  have d := h.dglow
  have hu := local_cd T h.smooth
  have hc : Ev (B.At (τ.rem.Class 2 T)) := by
    filter_upwards [hu, k.cd] with _ e f _ hx
    exact (e hx).sub (f hx)
  refine refit ((forceOK.box B).sub ((forceOK.box B).sub ((forceOK.box B).neg g)
    (h.duet_force hg hj.2 k d)) (h.spin_force hg hj.1 hc
      (hm.map (.of_forall fun _ z _ hz => Wave_mono (z _ hz) (subset_univ _))))) ?_
  filter_upwards [k.cd, hu, h.cd, d.cd, d.off h.toRack] with _ a b c d e _ hx
  exact split _ _ _ _ (a hx) (b hx) (c hx) (d hx) (e hx)

end Chordal

/-! ### Last upgrade to spacetime estimates -/

variable [FieldBoxAPI]

omit [ClipAPI] [RegAPI] in
theorem Rack.upper (h : Rack b B p τ univ 0 P c R)
    (hu : τ.u ≲g[b, (Iso (θ.S - 100) univ).box B] 1)
    (hm : τ.rem ≲g[b, (Wave θ.crown univ).box B] 1) :
    τ.image ≲g[b, (Take.brightness θ).box B] 1 := by
  have hi := (h.size (by turf_pay h.valid) hu).of_le
    (show θ.pitch + buffer θ ≤ _ by unfold buffer N; turf_pay h.valid)
    (show 0 ≤ _ from Nat.zero_le _)
  have hv : EvValid ((Gauge.ofNorm (E := Cusp.Slots θ)).cube θ.pitch (univ : Set ℝ)) :=
    .of_forall (Gauge.ofNorm_valid.cube _ _)
  have he : τ.tip.err ≲g[b, (Gauge.ofNorm.cube θ.pitch univ).box B] 1 := by
    refine (hv.box B).zero.box_congr ?_
    filter_upwards [h.law] with _ hl _ hx
    funext t
    exact (sub_eq_zero.mpr (hl hx t (mem_univ _)).deriv).symm
  have hi' := FieldBoxAPI.boot h.valid h.dim h.span h.sv.focused
    (h.motion.mono fun g _ hx => (g hx).reg) hi
    (h.law.mono fun g _ hx _ ht => (g hx _ ht).differentiableAt) he
  exact (Iso_evValid.box_prod_iff (.of_forall ((Gauge.ofNorm_valid.cube _ _).prod Wave_valid))).mpr
    ⟨hu, (hv.box_prod_iff waveOK).mpr ⟨hi'.map (.of_forall fun _ g _ hg =>
      Gauge.cube_of_le (g _ hg) (Nat.le_succ _)), hm⟩⟩

variable [EmitAPI] [PlaybackAPI] [PanelAPI] [CabinetAPI] [MoserAPI] [ParaPhysAPI] [He.DampAPI]

theorem bright (h : Stack b B p τ) (hd : Ev (B.dim ≤ 16))
    (he : Ev (B.At (∀ t, EqOn (τ.F t) (v t) ki)))
    (hp : Ev (B.At (v.Per univ)))
    (hf : v ≲g[b, (Iso θ.S univ).box B] 1)
    (hm : τ.rem ≲g[b, (Wave θ.crown univ).box B] 1) :
    τ.image ≲g[b, (Take.brightness θ).box B] 1 := by
  obtain ⟨_, _, _, a, g⟩ := rack h.toCloth .univ h.seat (still h)
  have k : Glow b B τ univ 0 1 τ.cusp := a.glow g
  have hu : τ.u ≲g[b, (Wave (θ.S - (40 : ℝ)) univ).box B] 1 :=
    ((waveOK.box B).add (hm.fit_wave_le (by turf_pay h.valid))
      ((k.wave a _ hd).fit_wave_le (by unfold reach; turf_pay h.valid))).box_congr
      (.of_forall fun _ => sub_add_cancel ..)
  have hk := kit (j := θ.S - 100) (by turf_pay h.valid) .univ h.smooth
    (h.basic.mono fun g _ hx => (g hx).fits) hu
  obtain ⟨F, hF, e⟩ := form h.toCloth
  refine a.upper ((hk.boot_form hF h.dim (compact h.toCloth)
    (fun i hi _ => env_ws h.toCloth (by bill h.valid [hi]) (by bill h.valid [hi]))
    ?_).box_tri_of_le (by turf_pay h.valid) (by omega)).box_tri_iso hm

  have hrf := (hf.box_iso_of_le (by turf_pay h.valid)).box_iso_tri (k := θ.S - 1) hp
  refine ((Boot.Charge.of_tri (hrf.box_tri_of_le (by turf_pay h.valid)
    (by turf_pay h.valid))).sub (damp_charge h.toCloth hk)).congr ?_
  have dm := damp_ws h.toCloth (s := 4) le_rfl
    ((displacement hu).box_ws_of_le (by turf_pay h.valid) le_rfl)
    ((velocity hu).box_ws_of_le (by turf_pay h.valid) le_rfl)
  have cp : Ev (B.At ((τ.cF p).Per univ)) := by
    filter_upwards [dm.fit_box_mem, h.cabinet.env_per, h.per, h.smooth] with _ hd ha hu hc _ hx t ht
    rw [cF_eq, Pi.add_apply]
    exact TPer.add (fun x k => congrArg (formOf p).resid (Prod.ext (ha hx _ ht x k)
      ((hu hx).j2 (hc hx) .univ _ ht x k))) (WS_per (hd hx).choose_spec _ ht)
  filter_upwards [he, e, h.studio, h.ready, hp, cp] with _ he e hs hr hp cp _ hx t ht x hd
  have m := CabinetAPI.match_clip (p := p) (τ := τ) (hs hx) (hr hx)
  have hm := out_of_ki ((m.cF t).trans (he hx t)) (cp hx _ ht) (hp hx _ ht) hd
  rw [cF_eq] at hm
  change v t x - τ.damp.op τ.k τ.u t x = _
  rw [e, ←hm, Pi.add_apply, Pi.add_apply, add_sub_cancel_right]

theorem makeResidueAPI [WaveRegAPI] [TorBoxAPI] [ParaNonlinearAPI] [Cusp.ParaAPI] :
    ResidueAPI where
  norm h := bare_force h le_rfl
  cusp h ht hs hg :=
    let ⟨_, _, _, a, g⟩ := rack h ht hs hg
    let k := a.glow g
    ⟨k.shine a, a.residual g k⟩
  dshine h ht hs :=
    let ⟨_, _, _, a⟩ := chordal h ht hs
    a.dglow.shine a.toRack
  linear h ht hl hs hj hm :=
    let ⟨_, _, _, a⟩ := chordal h ht hs
    a.residual hl hj hm
  stationary h :=
    let ⟨_, _, _, a, g⟩ := rack h.toCloth .univ h.seat (still h)
    let k := a.glow g
    ⟨k.shine a, a.residual g k⟩
  light := bright

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Room.makeResidueAPI

end PackSection

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Room
