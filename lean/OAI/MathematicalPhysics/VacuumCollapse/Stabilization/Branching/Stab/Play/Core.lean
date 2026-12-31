module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.RenderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PlayFoundation
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.PhiListen
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.RetakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.AlmanacLoader
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play

open scoped Names

open_stabilization_methods

/-!
# Playback: nonlinear existence

For `RenderAPI`, following Hc, Hf and Hg.

We want a trial field near a given rough solution, solving a finite
output problem, and at the same time recovered by the period fitter
`phi`. This file derives it (`Desk.hit`) assuming `RentAPI` and
other contracts. Ranks on played variations come later.

* `Root`: trial pair (field, auxiliary), near the seed, with
  output zero and rates unchanged. For every root and candidate
  tape, `draw` supplies slots and makes an admissible trial for `phi`.
* `Desk`: initial hypotheses, including a choice of uniform
  equipment (`p`). `RentAPI`: the key estimate of rich size,
  **modulo tape columns**. Stated here and put in uniform form.
* Build a continuous family of roots (`Schedule`), depending on
  a codec parameter `x`. Use a pad (linear correction) to make
  this possible, and to keep a particular error small. The root field
  has the form
  `τ.u + δ • (read x + correction)`.
  Later, the *target for recovery*, before fixed point, will be
  `τ.u + δ • correction`; the error controlled by `Pad`
  is a linearization of the period-fitting residual for this
  target when using the trial. It is important that we can make
  the error as small as desired with the same sweep of `x` and
  without changing the rent estimate.
* Rent then allows us to find tapes nearly recovering these
  targets. With the help of convexity and a fixed point argument
  we get one trial field itself recovered exactly.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab

open Phi Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Codec Branching.Micro SmoothBranching.Micro Branching.Ultra SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground Set Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.Cx ENat Quick

local notation "F" => Ground (Ten ℝ)

variable {θ : Turf} {τ : Take θ} {p : Props}

/-- Linear total extension, correct on low fields on the chamber. -/
def act (p : Props) (τ : Take θ) : F →ₗ[ℝ] F := τ.send p - τ.echo p

theorem act_eq [Cusp.Engine] [TaylorAPI] (h : Trial p τ)
    {u} (hu : (Low θ θ.xlo univ).mem u) (t : ℝ) :
    EqOn (act p τ u t) (τ.dF u t) Ha.ki := by
  have hc := TaylorAPI.correct h
  intro x hx
  change τ.send p u t x - τ.echo p u t x = _
  rw [hc.send hu t hx, hc.echo hu t hx, Pi.sub_apply, Pi.sub_apply, sub_sub_cancel]

theorem linearWave_iff [Cusp.Engine] [TaylorAPI] (h : Trial p τ)
    {u f} (hu : (Low θ θ.xlo univ).mem u) :
    LinearWave τ u f ↔ ∀ t, EqOn (act p τ u t) (f t) Ha.ki :=
  ⟨fun g t => (act_eq h hu t).trans (g t),
    fun g t => (act_eq h hu t).symm.trans (g t)⟩

/-! ## Qualified fields

We use `Filed` to record the chamber convention (slice-wise; at the
regularity in question it also gives canonical time derivatives).
`Drop` records an inclusion of gauge balls.
-/

section

structure Drop {E : Type} (p q : Gauge E) : Prop where
  ball {x r} : p x r → q x r

namespace Drop

variable {E : Type} {i j k : Gauge E}

lemma mem (d : Drop i j) {x} (h : i.mem x) : j.mem x :=
  h.imp fun _ => d.ball

lemma trans (d : Drop i j) (e : Drop j k) : Drop i k :=
  ⟨fun h => e.ball (d.ball h)⟩

lemma cx [AddCommGroup E] [Module ℝ E] (d : Drop i j) :
    Drop i.cx j.cx :=
  ⟨fun h => ⟨h.1, fun _ _ g => d.ball (h.2 g)⟩⟩

lemma ultra (d : Drop i j) {R : Hy ℝ → Hy ℝ → Prop} {x : Hy E} {r : Hy ℝ}
    (h : GBound R i x r) : GBound R j x r :=
  h.map (.of_forall (fun _ => d.ball))

end Drop

structure Band (q : Gauge F) (P : ℝ) (u : F) : Prop where
  filed : Filed u
  periodic : Function.Periodic u P
  mem : q.mem u

structure Chord (q : Gauge F) (P : ℝ) (z : ℂ) (v : Cx F) : Prop extends Key P z v where
  mem : q.cx.mem v

variable {q q' : Gauge F} {P : ℝ} {z : ℂ} {u u' : F} {v v' : Cx F}

lemma OK.band (h : OK q P u) : Band q P u :=
  ⟨filed h.canon, h.periodic, h.mem⟩

lemma WindOK.chord (h : WindOK q P z v) : Chord q P z v :=
  ⟨⟨h.twist, fun w => filed (h.canon w)⟩, h.mem⟩

namespace Band

lemma drop (h : Band q P u) (d : Drop q q') : Band q' P u :=
  { h with mem := d.mem h.mem }

variable (hq : q.Valid)
include hq

lemma zero : Band q P 0 :=
  ⟨fun _ => map_zero _, fun _ => rfl, hq.zero_mem⟩

lemma add (h : Band q P u) (g : Band q P u') : Band q P (u + u') :=
  ⟨h.filed.add g.filed, h.periodic.add g.periodic, hq.add_mem h.mem g.mem⟩

lemma sub (h : Band q P u) (g : Band q P u') : Band q P (u - u') :=
  ⟨h.filed.sub g.filed, h.periodic.sub g.periodic, hq.sub_mem h.mem g.mem⟩

lemma smul (r : ℝ) (h : Band q P u) : Band q P (r • u) :=
  ⟨h.filed.smul r, h.periodic.smul r, hq.smul_mem r h.mem⟩

end Band

namespace Chord

lemma drop (h : Chord q P z v) (d : Drop q q') : Chord q' P z v :=
  ⟨h.toKey, d.cx.mem h.mem⟩

lemma one (h : Chord q P 1 v) (w) : Band q P (v w) :=
  ⟨h.filed w, Cx.twist_one_iff.mp h.twist w, mem_probe h.mem w⟩

variable (hq : q.Valid)
include hq

lemma of_one (h : ∀ w, Band q P (v w)) : Chord q P 1 v :=
  ⟨⟨Cx.twist_one_iff.mpr (fun w => (h w).periodic), fun w => (h w).filed⟩,
    mem_cx hq (fun w => (h w).mem)⟩

lemma add (h : Chord q P z v) (g : Chord q P z v') : Chord q P z (v + v') :=
  ⟨h.toKey.add g.toKey, hq.cx.add_mem h.mem g.mem⟩

lemma sub (h : Chord q P z v) (g : Chord q P z v') : Chord q P z (v - v') :=
  ⟨h.toKey.sub g.toKey, hq.cx.sub_mem h.mem g.mem⟩

end Chord

lemma Band.single (h : Band q P u) (hq : q.Valid) : Chord q P 1 (Cx.single u) :=
  .of_one hq (fun w => by rw [Cx.single_apply]; exact h.smul hq w.re)

end

/-! ## Regularity scales -/

-- Shortcuts for global gauges.

abbrev Soft (θ : Turf) (k : ℕ) := Low θ k univ
abbrev Limp (θ : Turf) := Soft θ θ.xlo

/-- Rich, with some extra spatial regularity at the Cauchy level. -/
def Loft (θ : Turf) (k : ℕ) : Gauge F :=
  (Rich θ k univ).both (Ground.Wave (mins θ k) univ)

/-- Working regularity of seed solutions, pad corrections, etc. -/
def High (θ : Turf) : Gauge F :=
  (Iso (θ.pct 72) univ).both (WS (θ.pct 70) (θ.xt + 1) univ)

structure Step (θ : Turf) (k : ℕ) : Prop where
  valid : θ.Valid
  level : Level θ k

lemma lo (h : θ.Valid) : Step θ θ.xlo := ⟨h, .inl rfl⟩
lemma hi (h : θ.Valid) : Step θ θ.xhi := ⟨h, .inr rfl⟩

variable {k : ℕ}

lemma loft_valid : (Loft θ k).Valid := WS_valid.both Wave_valid
lemma high_valid : (High θ).Valid := Iso_valid.both WS_valid

lemma rich_soft : Drop (Rich θ k univ) (Soft θ k) :=
  ⟨fun h => WS_of_le h (le_add_of_nonneg_right (by norm_num)) (Nat.le_succ _)⟩

lemma loft_rich : Drop (Loft θ k) (Rich θ k univ) := ⟨fun h => h.1⟩
lemma loft_soft : Drop (Loft θ k) (Soft θ k) := loft_rich.trans rich_soft
lemma loft_wave : Drop (Loft θ k) (Ground.Wave (mins θ k) univ) := ⟨fun h => h.2⟩
lemma high_iso : Drop (High θ) (Iso (θ.pct 72) univ) := ⟨fun h => h.1⟩

lemma ws_drop {s s' : ℝ} {j j' : ℕ} {T : Set ℝ} (hs : s' ≤ s) (hj : j' ≤ j) :
    Drop (WS s j T : Gauge F) (WS s' j' T) :=
  ⟨fun h => WS_of_le h hs hj⟩

scoped macro "rlevel " h:term:max : tactic =>
  `(tactic| (simp only [mins, Turf.xlo, Turf.xhi, Turf.pct, Turf.xt, Turf.cash]
             upar at ($h).tower))

namespace Step

variable (d : Step θ k)
include d

lemma kle : k ≤ θ.xhi := by
  rcases d.level with rfl | rfl
  · rlevel d.valid
  · exact le_rfl

lemma kge : θ.xlo ≤ k := by
  rcases d.level with rfl | rfl
  · exact le_rfl
  · rlevel d.valid

lemma limp : Drop (Soft θ k) (Limp θ) := ws_drop (by exact_mod_cast d.kge) le_rfl

lemma good_hi {T} : Drop (Good θ θ.xhi T) (Good θ k T) :=
  ws_drop (add_le_add_left (by exact_mod_cast d.kle) _) le_rfl

lemma plus_rich : Drop (Plus θ k univ) (Rich θ k univ) :=
  ws_drop (add_le_add_right (by rlevel d.valid) _) le_rfl

lemma loft_hi : Drop (Loft θ θ.xhi) (Loft θ k) := by
  have hk : (k : ℝ) ≤ θ.xhi := by exact_mod_cast d.kle
  exact ⟨fun h => ⟨WS_of_le h.1 (add_le_add_left hk _) le_rfl,
    Wave_of_le h.2 (add_le_add_left hk _)⟩⟩

end Step

section

variable [RegAPI] (hv : θ.Valid)
include hv

omit [RegAPI] in
lemma high_good : Drop (High θ) (Good θ θ.xhi univ) :=
  ⟨fun h => WS_of_le h.2 (by rlevel hv) ((Nat.sub_le ..).trans (Nat.le_succ _))⟩

lemma high_loft : Drop (High θ) (Loft θ θ.xhi) := by
  constructor
  intro u r h
  have hs := Iso_class (k := 1) (Iso_of_le h.1 (by rlevel hv)) isOpen_univ
  have hd := WS_dt h.2 hs Span.univ
  have hj : mins θ θ.xhi ≤ (θ.pct 70 : ℝ) := by rlevel hv
  exact ⟨WS_of_le h.2 (by rlevel hv) le_rfl, Wave_iff.mpr
    ⟨hs, WS_of_le h.2 hj (Nat.zero_le _),
      WS_of_le hd ((sub_le_self _ zero_le_one).trans hj) (Nat.zero_le _)⟩⟩

lemma high_soft : Drop (High θ) (Soft θ θ.xhi) := (high_loft hv).trans loft_soft

lemma high_limp : Drop (High θ) (Limp θ) := (high_soft hv).trans (hi hv).limp

lemma high_mem {m : ℕ} {u : F} (hp : u.Per univ)
    (h : (Iso m univ).mem u) (hm : θ.pct 72 ≤ m) : (High θ).mem u := by
  obtain ⟨_, _, rg⟩ := Rg_ws (E := Ten ℝ) (θ.pct 70)
  obtain ⟨_, hu⟩ := h
  have ws := rg (j := θ.xt + 1) (Iso_rg hu (le_trans (by rlevel hv) hm)) hp
  exact ⟨_, Iso_valid.mono (Iso_of_le hu hm) (le_max_left ..),
    WS_valid.mono ws (le_max_right ..)⟩

lemma limp_iso_bound (m : ℕ) (hm : m ≤ θ.xt) :
    ∃ C, ∀ {u r}, Limp θ u r → Iso m univ u (C * r) := by
  obtain ⟨D, _, ws⟩ := WS_rg (E := Ten ℝ) θ.xt
  refine ⟨2^θ.xt * D, fun h => ?_⟩
  rw [mul_assoc]
  exact Iso_of_le (Rg_iso (ws (WS_of_le h (by rlevel hv) le_rfl))) hm

lemma limp_iso {u} (h : (Limp θ).mem u) {m} (hm : m ≤ θ.xt) :
    (Iso m univ).mem u :=
  let ⟨_, h⟩ := h
  let ⟨_, g⟩ := limp_iso_bound hv m hm
  ⟨_, g h⟩

lemma limp_little {u : Hy F} (h : u ≺₀g[Limp θ] 1) {m} (hm : m ≤ θ.xt) :
    u ≺₀g[Iso m univ] 1 :=
  let ⟨C, g⟩ := limp_iso_bound hv m hm
  h.map_constant C (.of_forall (fun h => g h))

lemma limp_class {u} (h : (Limp θ).mem u) : u.Class 2 univ :=
  let ⟨_, g⟩ := limp_iso hv h (m := 2 + 1) (by rlevel hv)
  Iso_class g isOpen_univ

variable [Ha.PanelAPI]

lemma Filed.canon {u} (hf : Filed u) (h : (Limp θ).mem u) : Canon u :=
  let ⟨_, hu⟩ := h
  canon_of_cut Ha.PanelAPI.goodI.out
    (WS_of_le hu (by rlevel hv) (by rlevel hv)) hf

lemma Band.ok {P u} (h : Band (Limp θ) P u) : OK (Limp θ) P u :=
  ⟨h.filed.canon hv h.mem, h.periodic, h.mem⟩

lemma Band.ok_hi {P u} (h : Band (Soft θ θ.xhi) P u) : OK (Soft θ θ.xhi) P u :=
  ⟨h.filed.canon hv ((hi hv).limp.mem h.mem), h.periodic, h.mem⟩

lemma Chord.ok {P z v} (h : Chord (Limp θ) P z v) : WindOK (Limp θ) P z v :=
  ⟨fun w => (h.filed w).canon hv (mem_probe h.mem w), h.twist, h.mem⟩

end

lemma Filed.ext [Ha.PanelAPI] {s : ℝ} {j} {u v} (f : Filed u) (g : Filed v)
    (hu : (WS s j univ).mem u) (hv : (WS s j univ).mem v)
    (e : ∀ t, EqOn (u t) (v t) Ha.ki) : u = v := by
  funext t
  rw [← f t, ← g t]
  obtain ⟨_, hu⟩ := hu
  obtain ⟨_, hv⟩ := hv
  have a := WS_apply hu (mem_univ t)
  have b := WS_apply hv (mem_univ t)
  exact Ha.PanelAPI.projectsI.ext a.per a.continuous b.per b.continuous (e t)

/-! ## Tape columns and a uniform improvement estimate

The central linear estimate: modulo tape columns, a field of the
regularity at which we fit periods can be made small in rich regularity,
provided its residual is small in good regularity.
-/

/-- Allowed tapes (real). -/
abbrev Strip (θ : Turf) : Type := Page.builtSubmodule θ

/-- Complex tapes. -/
abbrev Sheet (θ : Turf) : Type := Cx.subspace (Page.builtSubmodule θ)

def singleSheet (x : Strip θ) : Sheet θ :=
  ⟨Cx.single x.val, fun w => by rw [Cx.single_apply]; exact Page.Built.smul x.property _⟩

lemma Sheet.built (x : Sheet θ) (w) : Page.Built θ (x.val w) := x.property w

lemma Sheet.allowed (x : Sheet θ) : CxAllowed x.val := by
  obtain ⟨R, hR, hr⟩ := (x.built 1).exists_in
  obtain ⟨S, hS, hi⟩ := (x.built (-Complex.I)).exists_in
  refine ⟨max R S, hR.trans_le (le_max_left ..), fun w => ?_⟩
  rw [Cx.formula]
  exact ((hr.mono hR (le_max_left ..)).smul _).sub
    ((hi.mono hS (le_max_right ..)).smul _)

def reel [Cusp.Engine] (p : Props) (τ : Take θ) (z : ℂ) :
    Sheet θ →ₗ[ℝ] Cx F :=
  (column p τ z ∘ₗ (Cx.subspace _).subtype).restrictScalars ℝ

def Fits (p : Props) (τ : Take θ) (v f : F) : Prop :=
  ∀ t, EqOn (τ.push p v t) (f t) Ha.ki

/-- The improvement conclusion, at fixed parameters. Note: no size bound
at all on the tapes. -/
def Rent [Cusp.Engine] (p : Props) (τ : Take θ) (k : ℕ) (ε fee : ℝ) : Prop :=
  ∀ ⦃z : ℂ⦄, ‖z‖ = 1 →
    ∀ ⦃b f : Cx F⦄, Chord (Loft θ k) τ.P z b →
      (∀ w, Fits p τ (b w) (f w)) → (Good θ k univ).cx f ε →
      ∃ x : Sheet θ, (Rich θ k univ).cx (b - reel p τ z x) fee

lemma Fits.sub {u v f g} (h : Fits p τ u f) (k : Fits p τ v g) : Fits p τ (u-v) (f-g) := by
  intro t
  rw [map_sub]
  exact fun _ hx => congrArg₂ (· - ·) (h t hx) (k t hx)

lemma Fits.smul {u f} (h : Fits p τ u f) (c : ℝ) : Fits p τ (c • u) (c • f) := by
  intro t x hx
  rw [map_smul]
  exact congrArg (c • ·) (h t hx)

section
variable [Cusp.Engine] {ε fee : ℝ}

lemma Rent.mono (h : Rent p τ k ε fee) {δ} (hle : δ ≤ ε) : Rent p τ k δ fee :=
  fun _ hz _ _ hb hf g => h hz hb hf (WS_valid.cx.mono g hle)

lemma Rent.real (h : Rent p τ k ε fee)
    {b f} (hb : Band (Loft θ k) τ.P b) (hf : Fits p τ b f) (g : Good θ k univ f ε) :
    ∃ x : Sheet θ, Rich θ k univ (b - reel p τ 1 x 1) fee := by
  have fit : ∀ w, Fits p τ (Cx.single b w) (Cx.single f w) := fun w => by
    rw [Cx.single_apply, Cx.single_apply]
    exact hf.smul _
  obtain ⟨x, hx⟩ := h norm_one (hb.single loft_valid) fit (WS_valid.cx_single.mpr g)
  have a := WS_valid.cx_unit_iff.mp hx 1 norm_one.le
  rw [Cx.sub_apply, Cx.single_apply, Complex.one_re, one_smul] at a
  exact ⟨x, a⟩

end

lemma Step.loft {u} (d : Step θ k) (h : (Plus θ k univ).mem u)
    (g : (Ground.Wave (mins θ k) univ).mem u) : (Loft θ k).mem u :=
  let ⟨_, h⟩ := d.plus_rich.mem h
  let ⟨_, g⟩ := g
  ⟨_, WS_valid.mono h (le_max_left ..), Wave_valid.mono g (le_max_right ..)⟩

variable [Cusp.Engine]

lemma reel_loft [ColumnAPI] (d : Step θ k) (h : Admits p τ)
    {z : ℂ} (hz : ‖z‖ = 1) (x : Sheet θ) :
    Chord (Loft θ k) τ.P z (reel p τ z x) := by
  have s := ColumnAPI.solution h hz x.allowed
  exact ⟨⟨s.twist, fun w => filed (s.lands w).canon⟩,
    mem_cx loft_valid (fun w => d.loft_hi.mem <|
      (hi d.valid).loft (s.lands w).plus (s.lands w).wave)⟩

lemma reel_fits [ColumnAPI] (h : Admits p τ)
    {z : ℂ} (hz : ‖z‖ = 1) (x : Sheet θ) (w : ℂ) :
    Fits p τ (reel p τ z x w) 0 :=
  ((ColumnAPI.solution h hz x.allowed).lands w).fit

variable [Gear.Climate]

/-- The hypotheses under which the improvement estimate holds. -/
structure Stock (r : Gear.Rack) (p : Props) (τ : Take θ) (η : Hy (Take θ)) : Prop where
  ref : Original p τ
  actual : Ev (Admits p η)
  variant : Variant p τ η
  home : τ.Home η
  anchor : τ.Mellow r
  mellow : Ev (η.Mellow r)

class RentAPI [Cusp.Engine] [Gear.Climate] : Prop where
  tiny {θ : Turf} {r : Gear.Rack} {p : Props} {τ : Take θ} {η : Hy (Take θ)}
      {k : ℕ} (d : Step θ k) (h : Stock r p τ η)
      {ε : Hy ℝ} (he : ε ≺₀ 1) {fee : ℝ} (hf : 0 < fee) :
    Ev (Rent p η k ε fee)

/-! ## Roots and their retakes -/

-- More instance shortcuts for rates and gauges on setting wires.

namespace Quick

@[reducible] scoped instance (priority := 1100) : NormedAddCommGroup Frame.Rates := inferInstance
@[reducible] scoped instance (priority := 1100) : NormedSpace ℝ Frame.Rates := inferInstance
@[reducible] scoped instance (priority := 1100) : AddCommGroup Frame.Rates := inferInstance
@[reducible] scoped instance (priority := 1100) : Module ℝ Frame.Rates := inferInstance
@[reducible] scoped instance (priority := 1100) : TopologicalSpace Frame.Rates := inferInstance
@[reducible] scoped instance (priority := 1100) : AddCommGroup Ha.Setup.Wire := inferInstance
@[reducible] scoped instance (priority := 1100) : Module ℝ Ha.Setup.Wire := inferInstance
end Quick
open scoped Quick

section
open scoped VacuumCollapse.Extensions.Matrix
omit [Cusp.Engine] [Gear.Climate]

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

lemma wire_drop {i j : ℕ} (h : j ≤ i) : Drop (Ha.Setup.iso i) (Ha.Setup.iso j) :=
  ⟨fun e => ⟨e.1, fun n => Iso_of_le (e.2 n) h⟩⟩

lemma wire_valid {i} : (Ha.Setup.iso i).Valid := Gauge.pi_valid fun _ => Iso_valid

end

variable {A B J : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup J] [NormedSpace ℝ J]

structure Desk (r : Gear.Rack) (p : Props) (C : ℝ) (τ : Take θ) (a : A)
    (D : Rows A B J) (σ : Hy (Cut A B J)) : Prop where
  seed : Seed r τ
  loaded : τ.Loaded r p C
  exposed : Exposed τ D
  upgrade : Upgrade r τ a σ
  edit : Edit τ a D σ

structure Root (τ : Take θ) (a : A) (σ : Hy (Cut A B J)) (y : Hy (F × A)) : Prop where
  near : NearPoint τ a y
  eqn : Ev (σ.output y = 0)
  adjust : Ev (τ.adjust y.1 = τ.rates)

def sketch (τ : Take θ) (σ : Cut A B J) (y : F × A) (g : Strip θ) : Take θ :=
  { τ with scene := σ.setup.shrink, u := y.1, tape := g }

def draw (τ : Take θ) (σ : Cut A B J) (y : F × A) (g : Strip θ) : Take θ :=
  (sketch τ σ y g).retake τ.red τ.norms

/-- Root playing back with some tape. -/
structure Hit (τ : Take θ) (a : A) (σ : Hy (Cut A B J))
    (y : Hy (F × A)) (g : Hy (Strip θ)) : Prop where
  root : Root τ a σ y
  on : Ev (draw τ σ y g).On

variable {σ : Hy (Cut A B J)} {a : A} {y : Hy (F × A)}
  {r : Gear.Rack} {D : Rows A B J} {C : ℝ}

lemma Seed.live' (h : Seed r τ) : τ.Live 500000 :=
  h.live.of_le (by exact_mod_cast (by rlevel h.live.valid : 500000 ≤ θ.pct 90))

namespace Desk

variable (h : Desk r p C τ a D σ)
include h

lemma valid : θ.Valid := h.seed.live.valid

lemma original : Original p τ :=
  ⟨h.seed.live, ⟨C, h.loaded.base⟩, h.seed.iso⟩

lemma pos : 0 < τ.P := h.seed.live.pos

variable [RegAPI]

lemma high : Band (High θ) τ.P τ.u :=
  ⟨filed h.seed.live.canon, h.seed.live.period,
    high_mem h.valid h.seed.live.per h.seed.iso (by rlevel h.valid)⟩

lemma trial : Trial p τ :=
  ⟨h.seed.live, h.original.check, (high_limp h.valid).mem h.high.mem⟩

lemma ok : OK (Soft θ θ.xhi) τ.P τ.u :=
  ⟨h.seed.live.canon, h.high.periodic, (high_soft h.valid).mem h.high.mem⟩

omit [RegAPI] in
lemma sketch_ord (hy : Root τ a σ y) (g : Hy (Strip θ)) :
    Take.Retake.Ordinary τ (sketch τ σ y g) τ.norms where
  period := .of_forall rfl
  damp := .of_forall rfl
  cut := .of_forall rfl
  shrink := .of_forall rfl
  per := hy.near.actual.mono OK.periodic
  canon := hy.near.actual.mono OK.canon
  setup := h.upgrade.approx
  right := h.upgrade.setup
  freq := .of_forall (.inl h.seed.mellow.off)
  u := (hi h.valid).limp.ultra hy.near.field
  norms := by simp [Little.zero]

variable [RetakeAPI]

omit [RegAPI] in
lemma draw_ok (hy : Root τ a σ y) (g : Hy (Strip θ)) :
    Take.Retake.OkOrd τ τ.norms (draw τ σ y g) :=
  RetakeAPI.ordinary h.seed.live le_rfl (h.sketch_ord hy g)

omit [RegAPI] in
lemma draw_basic (hy : Root τ a σ y) (g : Hy (Strip θ)) :
    Ev (draw τ σ y g).Basic :=
  (h.draw_ok hy g).live.mono fun hl => ⟨hl, Page.Built.exists_in g.property⟩

lemma draw_home (hy : Root τ a σ y) (g : Hy (Strip θ)) :
    τ.Home (draw τ σ y g) where
  ref := h.seed.live'
  actual := (h.draw_basic hy g).mono fun b => b.toLive.of_le le_top
  period := .of_forall rfl
  damp := .of_forall rfl
  keys := h.upgrade.approx.keys
  field := limp_little h.valid ((hi h.valid).limp.ultra hy.near.field) (by rlevel h.valid)
  wires := (wire_drop (by rlevel h.valid)).ultra h.upgrade.approx.wires

lemma draw_check (hy : Root τ a σ y) (g : Hy (Strip θ)) :
    Ev (CheckB p (draw τ σ y g) C) := by
  apply h.loaded.check (h.draw_home hy g) _ (.inl (.of_forall h.seed.mellow.off))
  refine (h.upgrade.detune hy.near hy.eqn).mono fun hd => ?_
  change r.Admit θ τ.P τ.k (Ha.met y.1)
  refine ⟨0, le_rfl, ?_, fun _ => rfl, fun n hn => by simp [hd n hn]⟩
  rw [zero_mul]
  exact div_nonneg (mul_nonneg (by upar at h.valid.tower) h.pos.le) (by positivity)

lemma draw_admits (hy : Root τ a σ y) (g : Hy (Strip θ)) :
    Ev (Admits p (draw τ σ y g)) := by
  filter_upwards [h.draw_basic hy g, h.draw_check hy g, hy.near.actual] with _ b c hy
  exact ⟨b, ⟨_, c⟩, (hi h.valid).limp.mem hy.mem⟩

lemma variant (hy : Root τ a σ y) (g : Hy (Strip θ)) :
    Variant p τ (draw τ σ y g) where
  live := (h.draw_basic hy g).mono fun b => b.toLive.of_le le_top
  check := ⟨_, h.draw_check hy g⟩
  fixed := .of_forall ⟨rfl, rfl, rfl, rfl⟩
  setup := h.upgrade.approx
  low := hy.near.field

variable [LoaderAPI]

lemma stock (hy : Root τ a σ y) (g : Hy (Strip θ)) :
    Stock r p τ (draw τ σ y g) where
  ref := h.original
  actual := h.draw_admits hy g
  variant := h.variant hy g
  home := h.draw_home hy g
  anchor := h.seed.mellow
  mellow := by
    refine LoaderAPI.mellow_actual (h.draw_home hy g) h.seed.mellow ?_ ?_
      (.of_forall h.seed.mellow.off) (h.upgrade.detune hy.near hy.eqn)
    · exact limp_little h.valid ((hi h.valid).limp.ultra hy.near.field) (by rlevel h.valid)
    · apply Budget.little_base.mp
      apply gbound_ofNorm_iff.mp
      refine (h.draw_ok hy g).slots.map (.of_forall (fun _ e => ?_))
      exact (norm_fst_le (((draw τ σ y g).slots - τ.slots) 0)).trans
        (Gauge.cube_apply e (mem_univ 0))

/-- Uniform over roots (needed before choosing a smoothing scale). -/
lemma rent [RentAPI] (d : Step θ k) {fee : ℝ} (hf : 0 < fee) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {y : Hy (F × A)}, Root τ a σ y →
      ∀ g : Hy (Strip θ), Ev (Rent p (draw τ σ y g) k ε fee) := by
  let P : Hy (ℝ → Prop) := fun ε => ∀ y : F × A, OK (Soft θ θ.xhi) τ.P y.1 →
    Soft θ θ.xhi (y.1 - τ.u) ε → ‖y.2 - a‖ ≤ ε →
    σ.output y = 0 → τ.adjust y.1 = τ.rates →
    ∀ g, Rent p (draw τ σ y g) k ε fee
  have tiny (ε : Hy ℝ) (he : Near (𝓝 0) ε) : Ev (P ε) := by
    have he' := little_one_iff.mpr (near_zero_iff.mp he)
    have he'' := Budget.little_base.mpr he'
    simp only [P, ev_forall, ev_imp]
    intro y ok field aux out adj g
    have near : NearPoint τ a y :=
      ⟨h.ok, ok, ⟨ε, field, he''⟩,
        Budget.little_base.mp (gbound_ofNorm_iff.mp ⟨ε, aux, he''⟩)⟩
    exact RentAPI.tiny d (h.stock ⟨near, out, adj⟩ g) he' hf
  obtain ⟨s, hs, hP⟩ := exists_set_of_near P tiny
  obtain ⟨ε, hε, es⟩ := Filter.nonempty_of_mem (inter_mem (self_mem_nhdsWithin (α := ℝ) (s := Ioi 0))
    (mem_nhdsWithin_of_mem_nhds hs))
  refine ⟨ε, hε, fun {y} hy g => ?_⟩
  have field := WS_valid.evValid.little_one.mp hy.near.field ε hε
  have aux := (near_zero_iff.mpr (little_one_iff.mp hy.near.aux)).ev
    (show ∀ᶠ x in 𝓝 (0 : ℝ), x ≤ ε from ge_mem_nhds hε)
  filter_upwards [hP, hy.near.actual, field, aux, hy.eqn, hy.adjust] with _ hp ok f a out adj
  exact hp ε es y ok f a out adj g

end Desk

/-! ## High preimages at the seed -/

/-- Group together periodic row tests and rate tests. -/
abbrev Swatch (B : Type) := B × Frame.Rates

def dye (τ : Take θ) (D : Rows A B J) : (F × A) →ₗ[ℝ] Swatch B :=
  D.periodic.prod (τ.signal ∘ₗ LinearMap.fst ..)

namespace Desk

variable [RegAPI] [TaylorAPI] (h : Desk r p C τ a D σ)
include h

lemma correct : Correct p τ := TaylorAPI.correct h.trial

omit [RegAPI] in
lemma echo_fee (d : Step θ k) :
    ∃ M > 0, ∀ ⦃u r⦄, Soft θ k u r → Good θ k univ (τ.echo p u) (M*r) := by
  obtain ⟨D, g⟩ := TaylorAPI.echo_good h.original d.level
  exact ⟨max D 1, zero_lt_one.trans_le (le_max_right ..), fun _ _ hu =>
    WS_valid.mono (g _ _ hu)
      (mul_le_mul_of_nonneg_right (le_max_left ..) (WS_valid.nonneg hu))⟩

variable [Ha.PanelAPI]

lemma field_lift {v f}
    (hv : Canon v) (vh : (Iso (θ.pct 74) univ).mem v)
    (hf : Filed f) (fg : (Good θ θ.xhi univ).mem f)
    (hw : LinearWave τ v f) :
    (High θ).mem v ∧ act p τ v = f := by
  have V := high_mem h.valid hv.1 vh (by rlevel h.valid)
  have vl := (high_limp h.valid).mem V
  have send := TaylorAPI.send_good h.trial hv.1 (high_iso.mem V)
  obtain ⟨_, vs⟩ := (high_soft h.valid).mem V
  obtain ⟨_, _, g⟩ := h.echo_fee (hi h.valid)
  have sf := filed (h.correct.send_canon vl)
  have ef := filed (h.correct.echo_canon vl)
  exact ⟨V, (sf.sub ef).ext hf (WS_valid.sub_mem send ⟨_, g vs⟩) fg
    ((linearWave_iff h.trial vl).mp hw)⟩

lemma color (e : Swatch B) :
    ∃ v : F × A, Band (High θ) τ.P v.1 ∧ act p τ v.1 = 0 ∧ dye τ D v = e := by
  obtain ⟨v, c, hv, hw, eb, er⟩ := h.exposed.periodic e.1 e.2
  obtain ⟨hi, e⟩ := h.field_lift hv.canon hv.mem
    (f := 0) (fun _ => map_zero _) WS_valid.zero_mem hw
  exact ⟨(v, c), ⟨hv.band.filed, hv.periodic, hi⟩, e, Prod.ext eb er⟩

lemma color_circle {z : ℂ} (hz : ‖z‖ = 1) (j : Cx J) :
    ∃ v c, Chord (High θ) τ.P z v ∧
      Cx.map (act p τ) v = 0 ∧ D.circle z (v, c) = j := by
  obtain ⟨v, c, hv, hw, e⟩ := h.exposed.circle hz j
  have lift w := h.field_lift (hv.canon w) (mem_probe hv.mem w)
    (f := 0) (fun _ => map_zero _) WS_valid.zero_mem (hw w)
  exact ⟨v, c, ⟨hv.chord.toKey, mem_cx high_valid fun w => (lift w).1⟩,
    Cx.ext (fun w => (lift w).2), e⟩

lemma source {z : ℂ} (hz : ‖z‖ = 1) {u}
    (hu : Chord (Limp θ) τ.P z u) (ui : (Iso (θ.pct 90) univ).cx.mem u) :
    ∃ v, Chord (High θ) τ.P z v ∧ Cx.map (act p τ) v = Cx.map (τ.echo p) u := by
  have hf : WindOK (Iso (θ.pct 88) univ) τ.P z (Cx.map (τ.echo p) u) := {
    canon w := h.correct.echo_canon (mem_probe hu.mem w)
    twist := (h.correct.twist hu.mem hu.twist).2
    mem := mem_cx Iso_valid fun w =>
      TaylorAPI.echo_iso h.original ((hu.ok h.valid).canon w).1 (mem_probe ui w)
  }
  obtain ⟨v, hv, hw⟩ := h.exposed.force hz hf
  have hi w := high_mem h.valid (hf.canon w).1 (mem_probe hf.mem w) (by rlevel h.valid)
  have lift w := h.field_lift (hv.canon w) (mem_probe hv.mem w) (hf.chord.filed w)
    ((high_good h.valid).mem (hi w)) (hw w)
  exact ⟨v, ⟨hv.chord.toKey, mem_cx high_valid fun w => (lift w).1⟩,
    Cx.ext (fun w => (lift w).2)⟩

lemma source_real {u} (hu : Band (Limp θ) τ.P u)
    (ui : (Iso (θ.pct 90) univ).mem u) :
    ∃ v, Band (High θ) τ.P v ∧ act p τ v = τ.echo p u := by
  obtain ⟨_, hui⟩ := ui
  obtain ⟨v, hv, e⟩ := h.source norm_one (hu.single WS_valid)
    ⟨_, Iso_valid.cx_single.mpr hui⟩
  refine ⟨_, hv.one 1, ?_⟩
  simpa only [Cx.map_apply, Cx.single_apply, Complex.one_re, one_smul] using
    congrArg (fun v : Cx F => v 1) e

end Desk

/-! ## Choosing a bounded correction of the low-frequency errors -/

section
omit [Cusp.Engine] [Gear.Climate]

variable {E W : Type} [NormedAddCommGroup E] [AddCommGroup W]

/-- Continuity into a gauge. -/
def Calm (q : Gauge W) (f : E → W) : Prop :=
  ∀ ⦃x : Hy E⦄ ⦃t : E⦄, Near (𝓝 t) x → f x - f t ≺₀g[q] 1

lemma Calm.finite [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Module ℝ W]
    {q : Gauge W} (hq : q.Valid) {f : E →ₗ[ℝ] W} (h : ∀ x, q.mem (f x)) :
    Calm q f := by
  let L : E →ₗ[ℝ] hq.Space := f.codRestrict hq.dom h
  intro x t hx
  have g := hx.map (L.continuous_of_finiteDimensional.tendsto t)
  exact hq.tendsto_uf_iff.mp (hq.tendsto_iff.mp g.tendsto)

end

abbrev house (τ : Take θ) : Focus θ := ⟨θ.xhi, τ.P⟩
abbrev panel (τ : Take θ) : Focus θ := ⟨θ.xlo, τ.P⟩

variable [Radio]

def room (τ : Take θ) : Set X := {x | (house τ).window x 1}

variable (A B) in
abbrev Form := (X × Swatch B) →ₗ[ℝ] F × A

/-- Linear correction for an echo and a row target change.
The wave mismatch needn't be zero, but is small for codec inputs in
the compact set `room`. The row response is exact. -/
structure Pad (p : Props) (τ : Take θ) (D : Rows A B J) (ε : ℝ)
    (L : Form A B) : Prop where
  band (z) : Band (High θ) τ.P (L z).1
  exact_row (z) : dye τ D (L z) = z.2
  calm : Calm (High θ) (fun z => (L z).1)
  continuous : Continuous (fun z => (L z).2)
  error (z : X × Swatch B) (hx : z.1 ∈ room τ) :
    Good θ θ.xhi univ
      (τ.send p (L z).1 - τ.echo p ((house τ).read z.1 + (L z).1)) ε

namespace Desk

variable [FocusAPI] (h : Desk r p C τ a D σ)
include h

lemma facts : (house τ).Facts := FocusAPI.facts ⟨h.valid, .inr rfl, h.pos⟩

lemma compact : IsCompact (room τ) := h.facts.compact _

lemma read (x : X) : Band (Soft θ θ.xhi) τ.P ((house τ).read x) :=
  let ⟨_, g⟩ := h.facts.bounds
  ⟨filed (h.facts.canon x), h.facts.periodic x, ⟨_, g.read x⟩⟩

lemma calm : Calm (Soft θ θ.xhi) (house τ).read := by
  obtain ⟨C, g⟩ := h.facts.bounds
  intro x t hx
  have g0 := ((hx.tendsto.sub_const t).norm).const_mul C
  rw [sub_self, norm_zero, mul_zero] at g0
  refine ⟨C * ‖x-t‖, .of_forall ?_, Budget.little_base.mpr
    (little_one_iff.mpr (near_zero_iff.mp g0))⟩
  intro
  simpa only [map_sub] using g.read (x-t)

variable [TaylorAPI]

/-- Project to finitely many modes to make a smooth source. -/
lemma quiet {ε : ℝ} (he : 0 < ε) : ∃ n, ∀ x ∈ room τ,
    Good θ θ.xhi univ (τ.echo p ((house τ).read (x - Codec.proj n x))) ε := by
  obtain ⟨C, g⟩ := h.facts.bounds
  obtain ⟨D, hD, G⟩ := h.echo_fee (hi h.valid)
  obtain ⟨M, mem⟩ := h.compact.isBounded.exists_norm_le
  have t : Tendsto (fun n => D * (C * M / Lens.saving n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds (x := C*M)).div_atTop Lens.saving_tendsto).const_mul D
  obtain ⟨n, hn⟩ := (t.eventually (ge_mem_nhds he)).exists
  refine ⟨n, fun x hx => WS_valid.mono (G (g.read_tail x n)) (le_trans ?_ hn)⟩
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mem x hx) g.pos.le)
      (Lens.saving_pos _).le) hD.le

variable [RegAPI] [Ha.PanelAPI]

lemma pad [FiniteDimensional ℝ B] {ε : ℝ} (he : 0 < ε) :
    ∃ L, Pad p τ D ε L := by
  obtain ⟨n, hn⟩ := h.quiet he
  let R (z : (Codec.proj n).range × Swatch B) (v : F × A) : Prop :=
    Band (High θ) τ.P v.1 ∧
    act p τ v.1 = τ.echo p ((house τ).read z.1.val) ∧ dye τ D v = z.2
  have all z : ∃ v, R z v := by
    have ui : (Iso (θ.pct 90) univ).mem ((house τ).read z.1.val) := by
      obtain ⟨x, hx⟩ := z.1.property
      rw [← hx]
      obtain ⟨_, _, _, g⟩ := h.facts.project (θ.pct 90)
      exact ⟨_, g n x⟩
    obtain ⟨v, hv, e⟩ := h.source_real ((h.read _).drop (hi h.valid).limp) ui
    obtain ⟨u, hu, a, b⟩ := h.color (z.2 - dye τ D (v, 0))
    exact ⟨(v,0) + u, hv.add high_valid hu,
      by change act p τ (v + u.1) = _; rw [map_add, e, a, add_zero],
      by rw [map_add, b, add_sub_cancel]⟩
  have ex : ∃ L : _ →ₗ[ℝ] _, ∀ z, R z (L z) := by
    refine (Micro.linear_choice (k := ℝ) R ?_ ?_ ?_).imp (fun _ hL z => hL (all z))
    · refine ⟨Band.zero high_valid, ?_, map_zero _⟩
      simp
    · rintro x y u v ⟨b, a, e⟩ ⟨b', a', e'⟩
      exact ⟨b.add high_valid b', by simp [a, a'], by rw [map_add, e, e']; rfl⟩
    · rintro c x u ⟨b, a, e⟩
      exact ⟨b.smul high_valid c, by simp [a], by rw [map_smul, e]; rfl⟩
  obtain ⟨L, hL⟩ := ex
  have := finite_proj n
  let T := (Codec.proj n).rangeRestrict.prodMap (ContinuousLinearMap.id ℝ (Swatch B))
  refine ⟨L ∘ₗ T.toLinearMap, fun _ => (hL _).1, fun _ => (hL _).2.2, ?_, ?_, ?_⟩
  · have c := Calm.finite high_valid (f := LinearMap.fst .. ∘ₗ L) (fun z => (hL z).1.mem)
    exact fun _ _ hx => c (hx.map (T.continuous.tendsto _))
  · exact (LinearMap.snd .. ∘ₗ L).continuous_of_finiteDimensional.comp T.continuous
  · intro z hz
    have e := (hL (T z)).2.1
    change τ.send p (L (T z)).1 - τ.echo p (L (T z)).1 =
      τ.echo p ((house τ).read (Codec.proj n z.1)) at e
    have g := WS_valid.neg (hn z.1 hz)
    rw [map_sub, map_sub, neg_sub, ← e, sub_sub, ← map_add, add_comm (L (T z)).1] at g
    exact g

end Desk

/-! ## First correction: hitting rows before playback

Use a small scale `δ` dominating the setting errors. Sweep over
`room` at that scale and adjust auxiliary variables so that
row outputs are zero and rates fixed, giving a continuous section
of trial roots over the room.
-/

def pass (τ : Take θ) (L : Form A B) : Form A B :=
  ((house τ).read ∘ₗ LinearMap.fst ..).prod 0 + L

def test (τ : Take θ) (a : A) (L : Form A B) (δ : ℝ) (z : X × Swatch B) : F × A :=
  (τ.u, a) + δ • pass τ L z

def score (τ : Take θ) (a : A) (σ : Cut A B J) (L : Form A B) (δ : ℝ) (z : X × Swatch B) :
    Swatch B :=
  let y := test τ a L δ z
  δ⁻¹ • (σ.output y, τ.adjust y.1 - τ.rates)

structure Booth (r : Gear.Rack) (p : Props) (C : ℝ) (τ : Take θ) (a : A)
    (D : Rows A B J) (σ : Hy (Cut A B J)) (ε : ℝ) (L : Form A B) (δ : Hy ℝ) : Prop where
  desk : Desk r p C τ a D σ
  pad : Pad p τ D ε L
  tiny : δ ≺₀ 1
  pos : Ev (0 < δ)
  wires : σ.setup.wires - τ.setup.wires ≺₀g[Ha.Setup.iso (θ.pct 90)] δ
  zero : Near (𝓝 0) (score τ a σ L δ 0)

section
omit [Cusp.Engine] [Gear.Climate] [Radio]

lemma drip (P : Hy (ℝ → Prop)) (h : ∀ t : ℝ, 0 < t → Ev (P t)) :
    ∃ t : Hy ℝ, Ev (0 < t) ∧ Near (𝓝 0) t ∧ Ev (P t) := by
  let f (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have pos n : 0 < f n := by unfold f; positivity
  obtain ⟨N, hN, g⟩ := overspill (fun n => P (f n)) (fun n => h _ (pos n))
  exact ⟨f N, .of_forall (pos N), hN.map tendsto_one_div_add_atTop_nhds_zero_nat, g⟩

lemma near_norm {E : Type} [NormedAddCommGroup E] {x : Hy E} {a : E} :
    Near (𝓝 a) x ↔ ‖x - a‖ ≺₀ 1 := by
  simp only [near_nhds_iff, dist_eq_norm_sub, little_one_iff]

end

variable {ε : ℝ} {L : Form A B}

lemma Desk.booth [SignalAPI] (h : Desk r p C τ a D σ) (hl : Pad p τ D ε L) :
    ∃ δ : Hy ℝ, Booth r p C τ a D σ ε L δ := by
  let P : Hy (ℝ → Prop) := fun t =>
    Ha.Setup.iso (θ.pct 90) (σ.setup.wires - τ.setup.wires) (t*t) ∧
    ‖score τ a σ L t 0‖ ≤ t
  have slim (t : ℝ) (ht : 0 < t) : Ev (P t) := by
    have near : Near (𝓝 0) (score τ a σ L t 0) := by
      simp only [score, test, map_zero, smul_zero, add_zero,
        SignalAPI.adjust_self h.seed.live, sub_self]
      have zero : Near (𝓝 0) (σ.output (τ.u, a)) := near_norm.mpr (by simpa using h.edit.zero)
      have c : ContinuousAt (fun b : B => t⁻¹ • (b, (0 : Frame.Rates))) 0 :=
        (continuousAt_id.prodMk_nhds (tendsto_const_nhds (x := (0 : Frame.Rates)))).const_smul _
      have m := zero.map c
      change Near (𝓝 (t⁻¹ • (0 : Swatch B))) _ at m
      rwa [smul_zero] at m
    apply ev_and.mpr
    refine ⟨wire_valid.evValid.little_one.mp h.upgrade.approx.wires _ (mul_pos ht ht), ?_⟩
    exact near.tendsto.norm.eventually (ge_mem_nhds (by simpa using ht))
  obtain ⟨δ, pos, n, both⟩ := drip P slim
  obtain ⟨w, s⟩ := ev_and.mp both
  have tiny := little_one_iff.mpr (near_zero_iff.mp n)
  exact ⟨δ, h, hl, tiny, pos, ⟨_, w, Budget.little_base.mpr
    (by simpa only [one_mul] using tiny.mul_bound (.refl δ))⟩, squeeze_zero_norm' s n⟩

namespace Booth

variable [FocusAPI] [RegAPI] {δ : Hy ℝ}
    (h : Booth r p C τ a D σ ε L δ)
include h

lemma band (z) : Band (Soft θ θ.xhi) τ.P (pass τ L z).1 :=
  (h.desk.read z.1).add WS_valid ((h.pad.band z).drop (high_soft h.desk.valid))

lemma calm : Calm (Soft θ θ.xhi) (fun z => (pass τ L z).1) := by
  intro z t hz
  exact (WS_valid.evValid.add
    (h.desk.calm (x := z.1) (hz.map (continuous_fst.tendsto t)))
    ((high_soft h.desk.valid).ultra (h.pad.calm hz))).congr
    (.of_forall (sub_add_sub_comm ..))

omit [FocusAPI] [RegAPI] in
lemma tendsto_aux {z : Hy (X × Swatch B)} {t} (hz : Near (𝓝 t) z) :
    Near (𝓝 (pass τ L t).2) (pass τ L z).2 := by
  change Near (𝓝 (0 + (L t).2)) (0 + (L z).2)
  simp only [zero_add]
  exact hz.map (h.pad.continuous.tendsto _)

lemma bound_pass {z : Hy (X × Swatch B)} {t} (hz : Near (𝓝 t) z) :
    (pass τ L z).1 ≲g[Soft θ θ.xhi] 1 :=
  (WS_valid.evValid.add (h.calm hz).bound (WS_valid.bound_const (h.band t).mem)).congr
    (.of_forall (sub_add_cancel ..))

lemma size {z : Hy (X × Swatch B)} {t} (hz : Near (𝓝 t) z) :
    (test τ a L δ z).1 - τ.u ≲g[Soft θ θ.xhi] δ := by
  change τ.u + δ • (pass τ L z).1 - τ.u ≲g[Soft θ θ.xhi] δ
  simpa only [mul_one, add_sub_cancel_left] using
    WS_valid.evValid.smul (.refl δ) (h.bound_pass hz)

variable [Ha.PanelAPI]

lemma test_near {z : Hy (X × Swatch B)} {t} (hz : Near (𝓝 t) z) :
    NearPoint τ a (test τ a L δ z) where
  seed := h.desk.ok
  actual := .of_forall <| (h.desk.ok.band.add WS_valid
    ((h.band z).smul WS_valid δ)).ok_hi h.desk.valid
  field :=
    let ⟨_, s, b⟩ := h.size hz
    ⟨_, s, Budget.little_base.mpr ((Budget.bound_base.mp b).trans_little h.tiny)⟩
  aux := by
    apply near_norm.mp
    have tiny := near_zero_iff.mpr (little_one_iff.mp h.tiny)
    have tn := (tiny.tendsto.smul (h.tendsto_aux hz).tendsto).const_add a
    rw [zero_smul, add_zero] at tn
    exact tn

lemma pass_near {z : Hy (X × Swatch B)} {t} (hz : Near (𝓝 t) z) :
    PairNear (Limp θ) τ.P (pass τ L t) (pass τ L z) :=
  have d := (hi h.desk.valid).limp
  ⟨((h.band t).drop d).ok h.desk.valid, .of_forall (((h.band z).drop d).ok h.desk.valid),
    d.ultra (h.calm hz), near_norm.mp (h.tendsto_aux hz)⟩

variable [SignalAPI]

lemma score_step {z z' : Hy (X × Swatch B)} {t t' v} {s : Hy ℝ}
    (hz : Near (𝓝 t) z) (hz' : Near (𝓝 t') z')
    (hs : Ev (0 < s)) (b : s ≲ 1)
    (hd : Near (𝓝 v) (s⁻¹ • (z - z'))) :
    Near (𝓝 (dye τ D (pass τ L v)))
      (s⁻¹ • (score τ a σ L δ z - score τ a σ L δ z')) := by
  have n := h.test_near hz
  have n' := h.test_near hz'
  have pp : Ev (0 < s * δ) := by
    filter_upwards [hs, h.pos] with _ hs hp using mul_pos hs hp
  have tiny := b.mul_little h.tiny
  simp only [mul_one] at tiny
  let y : Hy (F × A) := test τ a L δ z
  let y' : Hy (F × A) := test τ a L δ z'
  have step : PairNear (Limp θ) τ.P (pass τ L v) ((s * δ)⁻¹ • (y - y')) := by
    have e : Ev (pass τ L (s⁻¹ • (z - z')) = (s * δ)⁻¹ • (y - y')) := by
      filter_upwards [h.pos] with _ hp
      dsimp only [y, y', test]
      rw [map_smul, map_sub, add_sub_add_left_eq_sub, ← smul_sub, smul_smul, mul_inv,
        inv_mul_cancel_right₀ hp.ne']
    have p := h.pass_near hd
    refine ⟨p.seed, ?_, p.field.congr ?_, near_norm.mp
      ((near_norm.mpr p.aux).congr (e.mono fun g => congrArg Prod.snd g))⟩
    · filter_upwards [p.actual, e] with _ hp he using he ▸ hp
    · exact e.mono fun g => congrArg (fun p : F × A => p.1 - _) g
  have first := near_norm.mpr (h.desk.edit.secant n n' pp tiny step)
  have hv := h.desk.valid
  have le := Nat.div_le_self θ.xt 1000
  have second := near_norm.mpr <| SignalAPI.secant h.desk.seed.live
    ⟨step.seed.periodic, limp_iso hv step.seed.mem le⟩
    (n'.actual.mono OK.periodic) (n.actual.mono OK.periodic)
    pp tiny (limp_little hv ((hi hv).limp.ultra n'.field) le) (limp_little hv step.field le)
  apply Near.congr (first.tendsto.prodMk_nhds second.tendsto)
  refine .of_forall ?_
  intro
  dsimp only [score]
  rw [← smul_sub, smul_smul, ← mul_inv]
  refine Prod.ext rfl ?_
  rw [Prod.smul_snd, Prod.snd_sub, sub_sub_sub_cancel_right]

lemma limited {z : Hy (X × Swatch B)} {t} (hz : Near (𝓝 t) z) :
    ‖score τ a σ L δ z‖ ≲ 1 := by
  have hs := h.score_step hz (.const 0) (.of_forall zero_lt_one) (.refl 1) (v := t)
    (by simpa only [sub_zero, inv_one, one_smul] using hz)
  simp only [inv_one, one_smul] at hs
  have tend := (hs.tendsto.add h.zero.tendsto).norm
  simp only [sub_add_cancel, add_zero] at tend
  refine bound_one_iff.mpr ⟨‖dye τ D (pass τ L t)‖ + 1, ?_⟩
  simp only [abs_norm]
  exact tend.eventually (ge_mem_nhds (lt_add_one _))

end Booth

section
omit [Cusp.Engine] [Gear.Climate] [Radio]

lemma ball_bound {E : Type} [NormedAddCommGroup E]
    {x : Hy E} {R : ℝ} (h : Ev (‖x‖ ≤ R)) : ‖x‖ ≲ 1 :=
  bound_one_iff.mpr ⟨R, by simpa only [abs_norm]⟩

lemma shadow {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {x : Hy E} (h : ‖x‖ ≲ 1) : ∃ v, Near (𝓝 v) x := by
  obtain ⟨R, h⟩ := bound_one_iff.mp h
  exact (near_of_isCompact (isCompact_closedBall (0 : E) R)
    (by simpa [mem_closedBall_zero_iff] using h)).imp fun _ => And.right

end

structure Schedule (τ : Take θ) (a : A) (σ : Hy (Cut A B J))
    (L : Form A B) (δ : Hy ℝ) (e : Hy (X → Swatch B)) : Prop where
  continuous : Ev (ContinuousOn e (room τ))
  ready {x : Hy X} (hx : Ev (x ∈ room τ)) :
    (∃ z, z.1 ∈ room τ ∧ Near (𝓝 z) (x, e x)) ∧
      Root τ a σ (test τ a L δ (x, e x))

lemma Booth.schedule [FocusAPI] [RegAPI] [Ha.PanelAPI] [SignalAPI]
    [FiniteDimensional ℝ B] {δ : Hy ℝ}
    (h : Booth r p C τ a D σ ε L δ) : ∃ e, Schedule τ a σ L δ e := by
  have pair {x : Hy X} {v : Hy (Swatch B)} (hx : Ev (x ∈ room τ)) (hv : ‖v‖ ≲ 1) :
      ∃ z : X × Swatch B, z.1 ∈ room τ ∧ Near (𝓝 z) (x, v) := by
    obtain ⟨u, hu, hx⟩ := near_of_isCompact h.desk.compact hx
    obtain ⟨w, hv⟩ := shadow hv
    exact ⟨(u,w), hu, hx.tendsto.prodMk_nhds hv.tendsto⟩
  have ex : ∃ (e : Hy (X → Swatch B)) (R : ℝ), Ev (ContinuousOn e (room τ) ∧
      ∀ x ∈ room τ, ‖e x‖ ≤ R ∧ score τ a σ L δ (x, e x) = 0) := by
    apply secant_zero (Y := fun x v => score τ a σ L δ (x,v))
    · intro x hx
      obtain ⟨_, _, n⟩ := pair (v := 0) hx (.const _)
      exact h.limited n
    · intro x x' u u' v d hx hx' hu hu' pos b nx nu
      obtain ⟨_, _, n⟩ := pair hx hu
      obtain ⟨_, _, n'⟩ := pair hx' hu'
      have st := h.score_step n n' pos b (v := (0,v)) (nx.tendsto.prodMk_nhds nu.tendsto)
      have eq : pass τ L (0,v) = L (0,v) := by
        change ((house τ).read 0, (0 : A)) + L (0,v) = _
        rw [map_zero]; exact zero_add _
      rw [eq, h.pad.exact_row] at st
      exact st
  obtain ⟨e, R, he⟩ := ex
  refine ⟨e, he.mono And.left, ?_⟩
  intro x hx
  let y : Hy (F × A) := test τ a L δ (x, e x)
  have out : Ev (‖e x‖ ≤ R ∧ σ.output y = 0 ∧ τ.adjust y.1 = τ.rates) := by
    filter_upwards [he, hx, h.pos] with _ he hx pos
    obtain ⟨b, zero⟩ := he.2 x hx
    dsimp only [score] at zero
    have eq := (smul_eq_zero.mp zero).resolve_left (inv_ne_zero pos.ne')
    exact ⟨b, congrArg Prod.fst eq, sub_eq_zero.mp (congrArg Prod.snd eq)⟩
  obtain ⟨b, out⟩ := ev_and.mp out
  obtain ⟨eqn, adj⟩ := ev_and.mp out
  obtain ⟨z, hz, n⟩ := pair hx (ball_bound b)
  exact ⟨⟨z, hz, n⟩, h.test_near n, eqn, adj⟩

end

open SmoothBranching SmoothBranching.Stab

open Phi Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Codec Branching.Micro SmoothBranching.Micro Branching.Ultra SmoothBranching.Ultra Branching.Ground SmoothBranching.Ground Set Filter Topology
open scoped SmoothBranching.FastInstances SmoothBranching.Cx ENat Quick

local notation "F" => Ground (Ten ℝ)

variable {θ : Turf} {τ : Take θ} {p : Props} {r : Gear.Rack} {C : ℝ}

/-! ## Continuity over a family

For a family of roots over the room, with a fixed tape,
the retakes have slot differences bounded by field differences.
This is a one-edge use of cube control. We use it for continuity
over the schedule given by `Core`.
-/

abbrev Tick := Ioc (0 : ℝ) 1

def edge (t : Tick) : Box :=
  (Box.unit ∅).extend 0 t t.property.1 t.property.2

lemma edge_iff {W : Type} [AddCommGroup W] [Module ℝ W]
    {q : Gauge W} (h : q.Valid) {x : HC W} {t : Hy Tick} :
    x ≲g[q.box (edge t)] 1 ↔
      vertex ∅ x ≲g[q] 1 ∧ vertex {0} x - vertex ∅ x ≲g[q] t := by
  unfold edge
  rw [h.evValid.box_extend_iff (.of_forall (Finset.notMem_empty _)),
    h.evValid.box_empty (.of_forall rfl), h.evValid.box_empty (.of_forall rfl)]
  simp only [one_mul]
  rfl

abbrev Bell (θ : Turf) (k : ℕ) : Gauge (ℝ → Cusp.Slots θ) :=
  Gauge.ofNorm.cube k univ

lemma bell_valid {k} : (Bell θ k).Valid := Gauge.ofNorm_valid.cube ..

variable [Radio]

def Joined (τ : Take θ) (T : X → Take θ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ x ∈ room τ, ∀ x' ∈ room τ, ∀ t : Tick,
    Limp θ ((T x').u - (T x).u) t →
      Bell θ 2 ((T x').slots - (T x).slots) (M * t)

lemma joined_aux {T : Hy (X → Take θ)}
    (h : ∀ x x' : Hy X, Ev (x ∈ room τ) → Ev (x' ∈ room τ) → ∀ t : Hy Tick,
      Ev (Limp θ ((T x').u - (T x).u) t) →
      (T x').slots - (T x).slots ≲g[Bell θ 2] t) :
    Ev (Joined τ T) := by
  have : Nonempty Tick := ⟨⟨1, one_pos, le_rfl⟩⟩
  obtain ⟨M, _, pos, g⟩ := bell_valid.evValid.uniform
    (fun p : (X × X) × Tick => p.1.1 ∈ room τ ∧ p.1.2 ∈ room τ ∧
      Limp θ ((T p.1.2).u - (T p.1.1).u) p.2)
    (fun p => (T p.1.2).slots - (T p.1.1).slots) (fun p => p.2)
    (fun p hp => h _ _ (hp.mono And.left) (hp.mono fun a => a.2.1) _
      (hp.mono fun a => a.2.2))
  filter_upwards [pos, g] with _ pos g
  refine ⟨_, pos, fun x hx y hy t ht => ?_⟩
  simpa only [abs_of_pos t.property.1] using g ((x,y),t) ⟨hx, hy, ht⟩

variable {A B J : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup J] [NormedSpace ℝ J]

variable {σ : Hy (Cut A B J)} {a : A} {D : Rows A B J}

variable [Cusp.Engine]

structure Grid (p : Props) (C : ℝ) (τ : Take θ) (σ : Cut A B J) (Y : X → F × A) : Prop where
  joined (g : Strip θ) : Joined τ (fun x => draw τ σ (Y x) g)
  good (g : Strip θ) (x) (hx : x ∈ room τ) :
    Admits p (draw τ σ (Y x) g) ∧ CheckB p (draw τ σ (Y x) g) C ∧
      (draw τ σ (Y x) g).rates = τ.rates

namespace Desk

variable [Gear.Climate] (h : Desk r p C τ a D σ)
include h

omit [Radio] in
lemma wire_bound : σ.setup.wires ≲g[Ha.Setup.iso (θ.pct 90)] 1 :=
  (wire_valid.evValid.add h.upgrade.approx.wires.bound
    (wire_valid.bound_const h.seed.live.studio.setup.iso)).congr (.of_forall (sub_add_cancel ..))

omit [Radio] in
lemma root_bound {y : Hy (F × A)} (hy : Root τ a σ y) :
    y.1 ≲g[Limp θ] 1 :=
  (hi h.valid).limp.ultra
    ((WS_valid.evValid.add hy.near.field.bound
      (WS_valid.bound_const hy.near.seed.mem)).congr (.of_forall (sub_add_cancel ..)))

variable [RetakeAPI] {Y : Hy (X → F × A)}
  (ready : ∀ x : Hy X, Ev (x ∈ room τ) → Root τ a σ (Y x))
include ready

lemma joined (g : Hy (Strip θ)) :
    Ev (Joined τ (fun x => draw τ σ (Y x) g)) := by
  apply joined_aux
  intro x x' hx hx' t ht
  let z : HC X := if 0 ∈ bits then x' else x
  have hz (s : Hy (Finset ℕ)) : Ev (vertex s z ∈ room τ) := by
    filter_upwards [hx, hx'] with _ hx hx'
    change (if 0 ∈ s then x' else x) ∈ _
    split <;> assumption
  let v : HC (Take θ) := sketch τ σ (Y z) g
  have bound : Take.Retake.Bounds .base (edge t) τ (v.retake τ.red τ.norms) := by
    apply RetakeAPI.ordinary_cube h.seed.live le_rfl
    · exact .of_forall (by intro; change 1 ≤ 32; decide)
    · intro s _
      exact h.sketch_ord (ready _ (hz s)) g
    · exact (edge_iff WS_valid).mpr ⟨h.root_bound (ready x hx), _, ht, .refl _⟩
    · exact h.wire_bound.const_box wire_valid.evValid _
    · simp only [Box.N_const]
      exact .const _
  have e := ((edge_iff bell_valid).mp bound.slots).2
  exact e.map (.of_forall (fun _ h' => Gauge.cube_of_le h' (by rlevel h.valid)))

lemma grid [RegAPI] : Ev (Grid p C τ σ Y) := by
  have j : Ev (∀ g : Strip θ, Joined τ (fun x => draw τ σ (Y x) g)) :=
    ev_forall.mpr (h.joined ready)
  have gd : Ev (∀ g : Strip θ, ∀ x ∈ room τ,
      Admits p (draw τ σ (Y x) g) ∧ CheckB p (draw τ σ (Y x) g) C ∧
        (draw τ σ (Y x) g).rates = τ.rates) := by
    simp only [ev_forall, ev_imp, ev_and]
    intro g x hx
    have root := ready x hx
    exact ⟨h.draw_admits root g, h.draw_check root g, root.adjust⟩
  filter_upwards [j, gd] with _ j gd using ⟨j, gd⟩

end Desk

section

omit [Cusp.Engine] in
lemma Joined.close {T : X → Take θ} (h : Joined τ T)
    {x} (hx : x ∈ room τ) {x' : Hy X} (hx' : Ev (x' ∈ room τ))
    (hu : (T x').u - (T x).u ≺₀g[Limp θ] 1) :
    (T x').slots - (T x).slots ≺₀g[Bell θ 2] 1 := by
  obtain ⟨M, hm, h⟩ := h
  apply bell_valid.evValid.little_one.mpr
  intro ε he
  let t : Tick := ⟨min (ε/M) 1, lt_min (div_pos he hm) one_pos, min_le_right ..⟩
  have le : M * t ≤ ε := (le_div_iff₀' hm).mp (min_le_left ..)
  filter_upwards [hx', WS_valid.evValid.little_one.mp hu t t.property.1] with _ hx' e
  exact bell_valid.mono (h x hx x' hx' t e) le

variable {s : Cut A B J} {Y : X → F × A}

lemma Grid.close [PhiAPI] (h : Grid p C τ s Y)
    {x} (hx : x ∈ room τ) {x' : Hy X} (hx' : Ev (x' ∈ room τ))
    (hu : (Y x').1 - (Y x).1 ≺₀g[Limp θ] 1) (g : Strip θ) :
    phi p (draw τ s (Y x') g) 0 - phi p (draw τ s (Y x) g) 0 ≺₀g[Rich θ θ.xhi univ] 1 := by
  obtain ⟨ad, _, rt⟩ := h.good g x hx
  apply (hi ad.basic.valid).plus_rich.ultra
  apply PhiAPI.continuity ad _ (hx'.mono fun h' => (h.good g x' h').2.1) (.of_forall rfl)
  · change τ.k⁻¹ - τ.k⁻¹ ≺₀ 1
    simp [Little.zero]
  · exact {
      basic := hx'.mono fun h' => (h.good g x' h').1.basic
      fixed := .of_forall ⟨rfl,rfl,rfl⟩
      keys := .of_forall (Ha.Setup.Keys.refl s.setup)
      wires := wire_valid.evValid.zero.congr (.of_forall (sub_self _).symm)
      low := hu
      slots := (h.joined g).close hx hx' hu
      rates := near_norm.mp ((Near.const _).congr (hx'.mono fun h' =>
        rt.trans (h.good g x' h').2.2.symm))
    }

end

/-! ## Second fixed point (at ordinary parameters)

Over the room, to the trial fields we associate other fields
which we'll call targets. The trial at `x` differs from the
target by `δ • read x`. What matters now is:

* pointwise in `x`, some tape nearly recovers the target
  (error at most half `δ` in rich regularity).
* as a function of tape, the recovery map is affine.

Indeed, using continuity and convexity this means we can
take a fixed point and exactly recover the *trial* there.
-/

def track (t : Sheet θ) : Strip θ :=
  ⟨t.val 1, t.built 1⟩

abbrev Wide (θ : Turf) := Rich θ θ.xhi univ

/-- Scaled recovery error. -/
def slip (p : Props) (τ : Take θ) (s : Cut A B J) (δ : ℝ)
    (y : F × A) (v : F) (t : Sheet θ) : F :=
  δ⁻¹ • (phi p (draw τ s y (track t)) 0 - v)

section
omit [Radio]

variable {s : Cut A B J} {δ : ℝ} {y : F × A} {v : F}

omit [Cusp.Engine] in
lemma silent {P} : Charge θ P 0 :=
  ⟨fun _ => rfl, fun _ _ => TPer.zero, Iso_valid.zero_mem⟩

lemma phi_band [PhiAPI] (h : Admits p τ) :
    Band (Loft θ θ.xhi) τ.P (phi p τ 0) :=
  have v := PhiAPI.value h silent
  ⟨filed v.canon, v.periodic, (hi h.basic.valid).loft v.plus v.wave⟩

lemma phi_fits [PhiAPI] (h : Admits p τ) :
    Fits p τ (phi p τ 0) (τ.message p) := by
  simpa only [Fits, add_zero] using (PhiAPI.value h silent).fit

lemma slip_eq [ColumnAPI] (h : Admits p (draw τ s y 0)) (t : Sheet θ) :
    slip p τ s δ y v t =
      δ⁻¹ • (phi p (draw τ s y 0) 0 - v) + δ⁻¹ • reel p (draw τ s y 0) 1 t 1 := by
  let η := draw τ s y 0
  have a := ColumnAPI.affine h t.allowed 1
  rw [show η.tape + t.val 1 = t.val 1 from zero_add _] at a
  change phi p (draw τ s y (track t)) 0 = _ at a
  rw [slip, a, add_sub_right_comm, smul_add]
  rfl

lemma slip_affine [ColumnAPI] (h : Admits p (draw τ s y 0))
    (b c : ℝ) (he : b+c = 1) (t u : Sheet θ) :
    slip p τ s δ y v (b • t + c • u) =
      b • slip p τ s δ y v t + c • slip p τ s δ y v u := by
  rw [slip_eq h, slip_eq h, slip_eq h, map_add, map_smul, map_smul,
    Cx.add_apply, Cx.real_smul_apply, Cx.real_smul_apply, smul_add b, smul_add c]
  rw [add_add_add_comm (b • _) (b • _), ← add_smul, he, one_smul,
    smul_add, smul_comm δ⁻¹ b, smul_comm δ⁻¹ c]

end

/-- Continuity on a subset, into a gauge. -/
def Still (q : Gauge F) (K : Set X) (w : X → F) : Prop :=
  ∀ ⦃x⦄, x ∈ K → ∀ ⦃x' : Hy X⦄, Near (𝓝[K] x) x' →
    w x' - w x ≺₀g[q] 1

structure Fair (p : Props) (C : ℝ) (τ : Take θ) (s : Cut A B J) (δ : ℝ)
    (Y : X → F × A) (V : X → F) : Prop where
  valid : θ.Valid
  facts : (house τ).Facts
  pos : 0 < δ
  grid : Grid p C τ s Y
  band (x) : Band (Wide θ) τ.P (V x)
  target (x) : (Y x).1 = V x + δ • (house τ).read x
  field : Still (Limp θ) (room τ) (fun x => (Y x).1)
  aim : Still (Wide θ) (room τ) V
  almost (x) (hx : x ∈ room τ) : ∃ t, Wide θ (slip p τ s δ (Y x) (V x) t) (1/2)

namespace Fair

variable {s : Cut A B J} {δ : ℝ} {Y : X → F × A} {V : X → F} {x : X}
  (h : Fair p C τ s δ Y V)

include h

lemma nonempty : (room τ).Nonempty :=
  ⟨0, h.facts.valid.mono h.facts.valid.zero zero_le_one⟩

lemma convex : Convex ℝ (room τ) := by
  intro x hx y hy b c hb hc e
  have v := h.facts.valid
  have g := v.add (v.smul b hx) (v.smul c hy)
  rwa [abs_of_nonneg hb, abs_of_nonneg hc, mul_one, mul_one, e] at g

lemma graph_convex [ColumnAPI] (hx : x ∈ room τ) :
    Convex ℝ (range (fun t => (house τ).write (slip p τ s δ (Y x) (V x) t))) := by
  rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩ b c _ _ e
  refine ⟨b • t + c • u, ?_⟩
  beta_reduce
  rw [slip_affine (h.grid.good _ x hx).1 b c e, map_add, map_smul, map_smul]

variable [PhiAPI]

lemma slip_band (hx : x ∈ room τ) (t : Sheet θ) :
    Band (Wide θ) τ.P (slip p τ s δ (Y x) (V x) t) :=
  (((phi_band (h.grid.good (track t) x hx).1).drop loft_rich).sub WS_valid
    (h.band x)).smul WS_valid _

lemma still (t) : Still (Wide θ) (room τ) (fun x => slip p τ s δ (Y x) (V x) t) := by
  intro x hx x' hx'
  have f := h.grid.close hx (hx'.mem self_mem_nhdsWithin) (h.field hx hx') (track t)
  refine (WS_valid.evValid.sub f (h.aim hx hx')).map_constant |δ⁻¹| (.of_forall ?_)
  intro _ _ hs
  dsimp only [slip]
  rw [← smul_sub, sub_sub_sub_comm]
  exact WS_valid.smul δ⁻¹ hs

lemma continuous (t) :
    ContinuousOn (fun x => (house τ).write (slip p τ s δ (Y x) (V x) t)) (room τ) := by
  intro x hx
  obtain ⟨D, g⟩ := h.facts.bounds
  refine tendsto_iff_near.mpr (fun x' hx' => near_norm.mpr (Budget.little_base.mp
    (gbound_ofNorm_iff.mp ((h.still t hx hx').map_constant D ?_))))
  filter_upwards [hx'.mem self_mem_nhdsWithin] with _ hx' _ hs
  rw [← map_sub]
  exact g.write ((h.slip_band hx' t).periodic.sub (h.slip_band hx t).periodic) hs

variable [RegAPI] [Ha.PanelAPI]

lemma canon (hx : x ∈ room τ) (t) :
    Canon (slip p τ s δ (Y x) (V x) t) :=
  (((h.slip_band hx t).drop rich_soft).ok_hi h.valid).canon

lemma fixed [ColumnAPI] :
    ∃ x ∈ room τ, ∃ g, (draw τ s (Y x) g).On := by
  have ex : ∃ x ∈ room τ, x ∈ range (fun t => (house τ).write (slip p τ s δ (Y x) (V x) t)) := by
    refine local_section_fixed h.nonempty h.convex (h.facts.compact _)
      (fun _ => h.graph_convex) ?_
    intro x hx
    obtain ⟨t, ht⟩ := h.almost x hx
    refine ⟨_, h.continuous t, eventually_iff_near.mpr (fun x' hx' => ?_)⟩
    have small := WS_valid.evValid.little_one.mp (h.still t hx hx') (1/2) (by norm_num)
    filter_upwards [small, hx'.mem self_mem_nhdsWithin] with _ hs hx'
    have w := WS_valid.add hs ht
    rw [sub_add_cancel, add_halves] at w
    exact ⟨h.facts.window_write (h.slip_band hx' t).periodic w (h.canon hx' t), t, rfl⟩
  obtain ⟨x, hx, t, e⟩ := ex
  refine ⟨x, hx, track t, (PhiAPI.fixed (h.grid.good _ x hx).1 silent).mp ?_⟩
  have b := h.slip_band hx t
  have read := h.facts.read_write b.periodic b.mem (h.canon hx t)
  beta_reduce at e
  rw [e] at read
  change _ = (Y x).1
  rw [h.target, read, slip, smul_inv_smul₀ h.pos.ne', add_sub_cancel]

end Fair

/-! ## Paying for recovery

For near-recovery we want to bound the error (phi minus target)
in rich regularity, after division by `δ`, modulo the tape
columns. By the rent estimate, it's enough that the reset-equation
residual of the target (divided by `δ`) is small. We put this
residual, which we call the bill, in good regularity, thanks to
the smoothness of the correction in the target and Taylor
properties of the message. It is close to the error of the pad.
-/

def bill (p : Props) (τ : Take θ) (δ : ℝ) (v : F) : F :=
  δ⁻¹ • (τ.send p v - τ.message p)

omit [Radio] in
lemma afford [ColumnAPI] [PhiAPI] [TaylorAPI]
    {s : Cut A B J} {δ ε : ℝ} (hd : 0 < δ) {y : F × A} {v : F}
    (h : Admits p (draw τ s y 0)) (rent : Rent p (draw τ s y 0) θ.xhi ε (1/2))
    (hv : Band (Loft θ θ.xhi) τ.P v)
    (g : Good θ θ.xhi univ (bill p (draw τ s y 0) δ v) ε) :
    ∃ t, Wide θ (slip p τ s δ y v t) (1/2) := by
  have hv : Band (Loft θ θ.xhi) (draw τ s y 0).P v := hv
  have vl := (hi h.basic.valid).limp.mem (loft_soft.mem hv.mem)
  have fit : Fits p (draw τ s y 0) v ((draw τ s y 0).send p v) :=
    fun t => ((TaylorAPI.correct h.trial).send vl t).symm
  obtain ⟨x, hx⟩ := rent.real
    ((hv.sub loft_valid (phi_band h)).smul loft_valid δ⁻¹)
    ((fit.sub (phi_fits h)).smul δ⁻¹) g
  refine ⟨δ • x, ?_⟩
  rw [slip_eq h, map_smul, Cx.real_smul_apply, inv_smul_smul₀ hd.ne']
  have h := WS_valid.neg hx
  rw [neg_sub, sub_eq_add_neg, ← smul_neg, neg_sub, add_comm _ (δ⁻¹ • _)] at h
  exact h

def target (τ : Take θ) (L : Form A B) (δ : ℝ) (z : X × Swatch B) : F :=
  τ.u + δ • (L z).1

def slipFee (p : Props) (τ : Take θ) (L : Form A B) (z : X × Swatch B) : F :=
  τ.send p (L z).1 - τ.echo p (pass τ L z).1

omit [Cusp.Engine] in
lemma bill_sub (p : Props) (τ η : Take θ) (L : Form A B) {δ : ℝ} (hd : 0 < δ)
    (z w : X × Swatch B) (he : η.u - τ.u = δ • (pass τ L z).1) :
    bill p η δ (target τ L δ z) - slipFee p τ L w =
      η.send p (L z).1 - τ.send p (L w).1 -
        τ.echo p ((pass τ L z).1 - (pass τ L w).1) -
        δ⁻¹ • (η.message p - η.send p τ.u - τ.echo p (η.u - τ.u)) := by
  rw [bill, target, slipFee, he, map_add, map_smul, map_smul, map_sub]
  simp only [smul_add, smul_sub, inv_smul_smul₀ hd.ne']
  abel

variable [Gear.Climate] [RegAPI] [FocusAPI] {ε : ℝ} {L : Form A B} {δ : Hy ℝ}

namespace Booth

variable (h : Booth r p C τ a D σ ε L δ)
include h

omit [FocusAPI] in
lemma target_band (d : ℝ) (z) :
    Band (Loft θ θ.xhi) τ.P (target τ L d z) :=
  (h.desk.high.add high_valid ((h.pad.band z).smul high_valid d)).drop
    (high_loft h.desk.valid)

variable [RetakeAPI] [TaylorAPI] [Ha.PanelAPI] {z : Hy (X × Swatch B)} {w : X × Swatch B}

lemma cost (hz : Near (𝓝 w) z)
    (root : Root τ a σ (test τ a L δ z)) :
    bill p (draw τ σ (test τ a L δ z) 0) δ (target τ L δ z) - slipFee p τ L w
      ≺₀g[Good θ θ.xhi univ] 1 := by
  have var := h.desk.variant root 0
  have hv := h.desk.valid
  have t := TaylorAPI.taylor h.desk.original var h.desk.seed.eqn h.pos h.tiny h.wires (h.size hz)
  have e (w) : (L w).1.Per univ ∧ (Iso (θ.pct 72) univ).mem (L w).1 :=
    ⟨(((h.pad.band w).drop (high_limp hv)).ok hv).canon.1, high_iso.mem (h.pad.band w).mem⟩
  have send := TaylorAPI.near_send h.desk.original var (.inl rfl)
    (e w).1 (e w).2 (.of_forall (e z)) (high_iso.ultra (h.pad.calm hz))
  obtain ⟨D, _, ed⟩ := h.desk.echo_fee (hi hv)
  have echo : τ.echo p ((pass τ L z).1 - (pass τ L w).1) ≺₀g[Good θ θ.xhi univ] 1 :=
    (h.calm hz).map_constant D (.of_forall (fun x => ed x))
  have scale : δ⁻¹ * δ ≲[Budget.base] 1 :=
    Budget.bound_base.mpr ((Bound.refl 1).congr
      (h.pos.mono fun g => (inv_mul_cancel₀ g.ne').symm) (.of_forall rfl))
  have u := (WS_valid.evValid.smul (.refl δ⁻¹) t).trans scale
  exact (WS_valid.evValid.sub (WS_valid.evValid.sub send echo) u).congr
    (h.pos.mono fun g => (bill_sub _ _ _ _ g z w (add_sub_cancel_left ..)).symm)

variable [PhiAPI] [ColumnAPI]

lemma almost {e : Hy (X → Swatch B)} (s : Schedule τ a σ L δ e)
    {b} (hb : ε < b)
    (rent : ∀ {y : Hy (F × A)}, Root τ a σ y → Ev (Rent p (draw τ σ y 0) θ.xhi b (1/2))) :
    Ev (∀ x ∈ room τ, ∃ t, Wide θ
      (slip p τ σ δ (test τ a L δ (x,e x)) (target τ L δ (x,e x)) t) (1/2)) := by
  simp only [ev_forall, ev_imp]
  intro x hx
  obtain ⟨⟨w, hw, hz⟩, root⟩ := s.ready hx
  have fee : Good θ θ.xhi univ (slipFee p τ L w) ε := h.pad.error w hw
  have cost := WS_valid.evValid.little_one.mp (h.cost hz root) (b-ε) (sub_pos.mpr hb)
  filter_upwards [h.pos, cost, rent root, h.desk.draw_admits root 0] with _ pos cost r a
  refine afford pos a r (h.target_band δ (x,e x)) ?_
  simpa only [sub_add_cancel] using WS_valid.add cost fee

end Booth

omit [RegAPI] [Cusp.Engine] [Gear.Climate] [FocusAPI] [Radio] [NormedSpace ℝ B] in
lemma still_of_calm {q : Gauge F} (hq : q.Valid) {f : X × Swatch B → F} (hf : Calm q f)
    {K : Set X} {e : X → Swatch B} (he : ContinuousOn e K) (v : F) (d : ℝ) :
    Still q K (fun x => v + d • f (x, e x)) := by
  intro x hx x' hx'
  have n : Near (𝓝 (x, e x)) (x', e x') :=
    hx'.map (continuousWithinAt_id.prodMk_nhds (he x hx))
  refine (hf n).map_constant |d| (.of_forall ?_)
  intro _ _ hs
  rw [add_sub_add_left_eq_sub, ← smul_sub]
  exact hq.smul d hs

variable [RetakeAPI] [TaylorAPI] [Ha.PanelAPI] [PhiAPI] [ColumnAPI]

lemma Booth.fair (h : Booth r p C τ a D σ ε L δ)
    {e : Hy (X → Swatch B)} (s : Schedule τ a σ L δ e)
    {b} (hb : ε < b)
    (rent : ∀ {y : Hy (F × A)}, Root τ a σ y → Ev (Rent p (draw τ σ y 0) θ.xhi b (1/2))) :
    Ev (Fair p C τ σ δ (fun x => test τ a L δ (x,e x)) (fun x => target τ L δ (x,e x))) := by
  let Y : Hy (X → F × A) := fun x => test τ a L δ (x,e x)
  have grid := h.desk.grid (Y := Y) (fun _ hx => (s.ready hx).2)
  have hv := h.desk.valid
  filter_upwards [h.pos, grid, s.continuous, h.almost s hb rent] with _ pos grid he almost
  exact {
    valid := hv
    facts := h.desk.facts
    pos := pos
    grid := grid
    almost := almost
    band x := (h.target_band δ (x, e x)).drop loft_rich
    target x := by
      change τ.u + δ • ((house τ).read x + (L (x,e x)).1) = _
      rw [target, smul_add, add_assoc, add_comm (δ • _)]
    field _ hx _ hx' := (hi hv).limp.ultra (still_of_calm WS_valid h.calm he τ.u δ hx hx')
    aim _ hx _ hx' := ((high_loft hv).trans loft_rich).ultra
      (still_of_calm high_valid h.pad.calm he τ.u δ hx hx')
  }

theorem Desk.hit [LoaderAPI] [RentAPI] [SignalAPI] [FiniteDimensional ℝ B]
    (h : Desk r p C τ a D σ) : ∃ y g, Hit τ a σ y g := by
  obtain ⟨b, hb, rent⟩ := h.rent (hi h.valid) (fee := 1/2) (by norm_num)
  obtain ⟨L, pad⟩ := h.pad (half_pos hb)
  obtain ⟨δ, booth⟩ := h.booth pad
  obtain ⟨e, s⟩ := booth.schedule
  have fair := booth.fair s (half_lt_self hb) (fun hy => rent hy 0)
  have fx := fair.mono (fun h => h.fixed)
  simp only [ev_exists, ev_and] at fx
  obtain ⟨x, hx, g, hg⟩ := fx
  exact ⟨_, _, (s.ready hx).2, hg⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play
