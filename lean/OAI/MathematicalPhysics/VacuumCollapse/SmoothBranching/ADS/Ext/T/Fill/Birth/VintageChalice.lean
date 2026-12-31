module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Silver.FillVintageSplice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Facing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Birth.VintageCoffer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.PatchCabin

/-!
# Weathered venue for the private year

Interface to the sharp profile classes (`Patch.Cabin`). At a private
birth step (`Birth.Home`), `Birth.Chalice` bundles facts on the sleeves,
lamps and venue obtained from glider placement and the bridge frame.
These low geometric inputs can be used in the private geometry for the
C layer before invoking rescue.

We deduce profile properties required also of the nominal venue (which
has incorporated the quiet metric). Quiet repair takes place away from
the sharp core.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Birth

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc Ultra Stage Stage.Scenario
open Silo Glide Disk
open Patch
open scoped Matrix

variable [Request] [Design] [Forecast] [Block]

omit [Forecast] in
lemma stout_width : stout ≤ width := by eprice []

section
variable [Script] [Desk] [Desk.Compact] [Scenario]
variable [Aperture] [Vista]

def ground (R : KMat 2 2) : Mass := fun a => Ward.weatherMetric R venue (Lamp.hue a)
def nom (R : KMat 2 2) : Mass := fun a => Ward.weatherMetric R vault (Lamp.hue a)

section
variable [Ridge] [Loop]

def site (j : Center) (l : Lamp) : Patch.Site := ⟨l, field j, hall.mz⟩

def sleeve (j : Center) (l : Lamp) : Set (KV 4) := Ward.wall l (region j)

structure Chalice (j : Center) (l : Lamp) (R : KMat 2 2) : Prop where
  X (Z t z) : l.X Z t z = (beltOf j).send t z (Y j Z)
  ready : l.Ready (field j) stout
  good : (site j l).Good
  key : Ward.Key l R
  ground : l.Spectrum (field j) stout (Function.uncurry (ground R))
  tiny {Z} : Z ∈ field j → ∀ a a' t z, Price (2 * hVal + 2 * τVal) (Birth.ground R a (l.X Z t z) - Birth.ground R a' (l.X Z t z))
  bottom {Z} : Z ∈ region j → krad (Y j Z) ≤ 1.002
  depth {X} : X ∈ sleeve j l → -0.021 * ann.quiet ≤ ann.level X
  contains {X} : -0.02 * ann.quiet ≤ ann.level X → X ∈ sleeve j l

namespace Chalice
variable {j : Center} {l : Lamp} {R : KMat 2 2} (g : Chalice j l R)
include g

lemma region_field : region j ⊆ field j := fun _ hz =>
  ⟨2, by norm_num, (g.bottom hz).trans_lt (by rw [map_ofNat]; karith)⟩

variable [Bell] [AlmanacTables] [Loop.Layout] [Cap] [Echo]

lemma core (h : Home j) {Z : KV 2} (hZ : Price 0 Z) (t z) :
    ann.quiet ≤ ann.level (l.X Z t z) ∧ ¬ann.Quiet (ann.pitch (l.X Z t z)) := by
  rw [g.X]
  exact h.core hZ t z

end Chalice

end

/-! ## Metric bounds and periods -/

section

omit [Aperture] in
lemma nom_hue_zero (R : KMat 2 2) {a} (ha : Lamp.hue a = 0) : nom R a = vault := by
  rw [nom, ha, Ward.weather_zero]

omit [Aperture] in
lemma ground_hue_zero (R : KMat 2 2) {a} (ha : Lamp.hue a = 0) : ground R a = venue := by
  rw [ground, ha, Ward.weather_zero]

omit [Forecast] [Script] [Desk] [Desk.Compact] [Scenario] [Aperture] [Vista] in
lemma far [AxK.Theory] (X : KV 4) (h : ¬Price 0 (AxK.srad X)) : 4 ≤ Hall.radius X := by
  by_contra! k
  have : AxK.srad X < 4 := k
  exact h ((Price.ofNat 4).of_abs_le (by
    rw [abs_of_nonneg (AxK.srad_nonneg X)]
    exact this.le.trans (le_abs_self _)))

namespace Home
variable [Bell] [AlmanacTables] [Entry] {j : Center} (h : Home j) (R : KMat 2 2)
include h

lemma ground_period (a) : Ward.Runs hall.mz (ground R a) :=
  (Ward.Runs.mk (fun _ => h.upon.time) (fun _ => h.upon.axial)).weather _ _

lemma ground_symm (a X) : (ground R a X).IsSymm :=
  Ward.weather_symm h.upon.symm ..

lemma ground_healthy [Warden.LowTheory] (a X) : Healthy (ground R a X) := by
  refine Passport.healthy_rot (fun y => ?_) (h.healthy_venue _)
  rw [Ward.motion, Rotate.Iso.m_az, Rotate.Iso.azMat_mulVec]; rfl

variable [Warden.RepairTheory]

lemma nom_period (a) : Ward.Runs hall.mz (nom R a) :=
  (Ward.Runs.mk (fun _ => h.vault_time) (fun _ => h.vault_axial)).weather _ _

lemma nom_symm (a X) : (nom R a X).IsSymm :=
  Ward.weather_symm (fun _ => h.repair.symm _ (h.upon.symm _)) ..

lemma nom_healthy [Warden.LowTheory] (a X) : Healthy (nom R a X) := by
  refine Passport.healthy_rot (fun y => ?_) (h.healthy_vault _)
  rw [Ward.motion, Rotate.Iso.m_az, Rotate.Iso.azMat_mulVec]; rfl

variable [AxK.Theory]

lemma near_budget : Price budget (nom R - ground R) := by
  intro a X
  let i := Ward.motion R (Lamp.hue a)
  show Price _ (i.mᵀ * vault _ * i.m - i.mᵀ * venue _ * i.m)
  rw [← sub_mul, ← mul_sub]
  have p : Price 0 i.m := by unfold i Ward.motion; rw [Ward.az_m]; exact AxK.price_rotM _
  have q : Price 0 i.mᵀ := price_matrix_iff.mpr fun i j => p.entry j i
  simpa only [zero_add, add_zero] using (q.mul (h.gap (i.pos X))).mul p

lemma near : Price (D.Studio.hot today.year) (ground R - nom R) := by
  rw [← neg_sub]
  exact (h.near_budget R).neg.mono (by
    show today.x * today.page.v 220 ≤ _
    dsimp only [budget, Slip.f, Menu.K]
    eprice [today.pos])

variable [ArcTheory]

omit [AxK.Theory] [ArcTheory] [Warden.RepairTheory] in
lemma broad_venue : UniformZ stout venue :=
  ⟨h.upon.width.lifts, fun X => (h.upon.width.hol X).mono (disc_anti (by eprice []))⟩

lemma broad_vault (hp : Price 0 R) :
    UniformZ stout (Function.uncurry (Ward.weatherMetric R vault)) :=
  Ward.uniform_weather hp (by eprice []) h.vault_width fun X hx => h.vault_mink X (far X hx)

end Home

end

/-! ## Quiet repair -/

variable [Bell] [AlmanacTables] [Ridge] [Loop] [Cap] [Echo]

namespace Home
variable {j : Center} (h : Home j)
include h
omit [Aperture] [Vista]

lemma pitch_az (X t z) : ann.pitch ((Rotate.Iso.az t z).pos X) = ann.pitch X := by
  rw [Ward.az_pos, h.echoed.regular.pitch_rot, h.echoed.regular.pitch_time]

lemma level_az (X t z) : ann.level ((Rotate.Iso.az t z).pos X) = ann.level X :=
  congrArg ann.x (h.pitch_az ..)

lemma quiet {X} (hx : |ann.level X| ≤ ann.quiet / 3) : ann.Quiet (ann.pitch X) := by
  rw [h.level] at hx
  have g := h.echoed.regular
  change |_ - _| < _
  rw [abs_le] at hx
  have w := abs_le.mp g.pdag
  rw [abs_lt]
  constructor
  · karith [hx.1, w.1, g.quiet.pos]
  · karith [hx.2, w.2, g.quiet.pos]

lemma paint {X} (hx : ann.Quiet (ann.pitch X)) (t z) :
    ann.gCart ((Rotate.Iso.az t z).pos X) =
      AxK.rotM z * ann.gCart X * (AxK.rotM z)ᵀ := by
  have g := h.echoed.regular
  have r := g.near_wide (g.quiet_near hx)
  rw [Ward.az_pos, (g.toric ?_).axial, (g.toric r).time t]
  show ann.Wide _
  rwa [g.pitch_time]

lemma paint_eq {X} (hx : ann.Quiet (ann.pitch X)) (R φ) :
    Ward.weatherMetric R ann.gCart φ X = ann.gCart X := by
  simp only [Ward.weatherMetric, Ward.motion, h.paint hx, ← Ward.az_m (t :=
    ((R *ᵥ φ) 0)), ← mul_assoc, Rotate.Iso.orth, one_mul]
  rw [mul_assoc, Rotate.Iso.orth, mul_one]
end Home

namespace Home
variable {j : Center} (h : Home j) [Entry] [Warden.RepairTheory]
include h

lemma nom_quiet {X} (hx : |ann.level X| ≤ ann.quiet / 3) (R a) :
    nom R a X = ann.gCart X := by
  rw [← h.paint_eq (h.quiet hx) R (Lamp.hue a)]
  simp only [nom, Ward.weatherMetric, Ward.motion]
  rw [h.vault_quiet]
  rwa [h.level_az]

lemma outer {X} (hx : ¬ann.Quiet (ann.pitch X)) (R φ) :
    Ward.weatherMetric R vault φ X = Ward.weatherMetric R venue φ X := by
  simp only [Ward.weatherMetric, Ward.motion, vault]
  rw [h.repair.outer]
  rwa [h.pitch_az]

lemma nom_outer {X} (hx : ¬ann.Quiet (ann.pitch X)) (R a) : nom R a X = ground R a X :=
  h.outer hx R _

end Home

/-! ## Profiles with collar transitions

Pitch-only profiles, constant through a belt center. No slow
variation away from the core is demanded besides slow variation
along the fibers, and we pay width account separately.
-/

section

variable {A : Type} [AddCommGroup A] [Module K A] [Arcs A]
variable [AxK.Theory] [FourierTheory]

omit [Forecast] [Script] [Desk] [Desk.Compact] [Scenario] [Aperture] [Vista]
  [Bell] [AlmanacTables] [Ridge] [Loop] [Cap] [Echo]

lemma shines_collar {g : KV 4 → A} {l : Lamp} {D : Set (KV 2)}
    (tick : ∀ X t, g (AxK.shiftT t X) = g X)
    (yaw : ∀ X z, Hol (fun v => g (AxK.rot v X)) (disc 0 z))
    (c : A) (flat : ∀ Z, Price 0 Z → ∀ z, g (l.X Z 0 z) = c) :
    l.Shines D (fun p => g p.2) where
  still {Z} _ t z _ := by
    show g (l.X Z t z) = g (l.X Z 0 z)
    rw [← zero_add t, Lamp.X_tick, tick]
  slow {Z} _ z _ := (yaw (l.X Z 0 0) z).congr fun v _ => by
    beta_reduce; rw [← Lamp.X_yaw, zero_add]; rfl
  reg u := {
    trig := fun {Z} _ => .const (g (l.X Z 0 u))
    soft := fun _ _ _ => rfl
    arc := fun hz _ _ => (Arc.const c).congr fun _ ht =>
      (flat _ (hz.core_at ht).price u).symm
  }

end

variable [AxK.Theory]
variable [Loop.Layout] [FourierTheory]

namespace Chalice

variable {j : Center} (h : Home j) {l : Lamp} {R : KMat 2 2} (g : Chalice j l R)
include h g

lemma shines_pitch {f : K → K} (c : K)
    (k : ∀ X, ann.quiet ≤ ann.level X → ¬ann.Quiet (ann.pitch X) → f (ann.pitch X) = c) :
    l.Shines (field j) (fun p => f (ann.pitch p.2)) := by
  refine shines_collar (g := fun X => f (ann.pitch X)) ?_ ?_ c (fun Z hZ z => ?_)
  · exact fun X t => congrArg f (h.echoed.regular.pitch_time t X)
  · exact fun X _ => (Hol.const _).congr fun v _ => congrArg f (h.echoed.regular.pitch_rot v X).symm
  · exact k _ (g.core h hZ 0 z).1 (g.core h hZ 0 z).2

lemma level {f : K → K} {w : ℝ} (hf : UniformZ w (fun X => f (ann.level X)))
    (c : K) (k : ∀ v, ann.quiet ≤ v → f v = c) :
    l.Spectrum (field j) w (fun s => f (ann.level s.2)) where
  wide := ⟨hf.lifts.comp LiftsOn.id.snd (fun _ _ => trivial),
    fun p => (hf.hol p.2).comp Hol.id.snd (fun _ e => High.snd e)⟩
  tie := fun _ _ => rfl
  shines _ := g.shines_pitch h (f := f ∘ ann.x) c (fun _ hx _ => k _ hx)

end Chalice

open Classical in
private def lint (X : KV 4) : KMat 4 4 :=
  if ann.Quiet (ann.pitch X) then ann.gCart X else 0

open Classical in
private def yarn (p : K) : K :=
  if ann.Quiet p then K.smoothTransition (repairArg ((p - ann.p₀) / ann.quiet)) else 0

namespace Home

variable {j : Center} (h : Home j)
include h
omit [Loop.Layout] [FourierTheory] [AxK.Theory]

omit [Aperture] [Vista] in
private lemma lint_az (X t z) : lint ((Rotate.Iso.az t z).pos X) =
    AxK.rotM z * lint X * (AxK.rotM z)ᵀ := by
  rw [lint, h.pitch_az, lint]
  split
  · exact h.paint ‹_› ..
  · rw [mul_zero, zero_mul]

private lemma sewing [Entry] [Warden.RepairTheory] (R φ X) :
    Ward.weatherMetric R vault φ X = Ward.weatherMetric R venue φ X +
      yarn (ann.pitch X) • (lint X - Ward.weatherMetric R venue φ X) := by
  by_cases hx : ann.Quiet (ann.pitch X)
  · rw [yarn, ite_eq_left hx, lint, ite_eq_left hx, ← h.paint_eq hx R φ]
    simp only [Ward.weatherMetric, Ward.motion, vault, repairK, h.pitch_az,
      add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]
  · rw [yarn, ite_eq_right hx, zero_smul, add_zero, h.outer hx]

end Home

namespace Chalice

variable {j : Center} (h : Home j) {l : Lamp} {R : KMat 2 2} (g : Chalice j l R)
include h g

private lemma lint_shines : l.Shines (field j) (fun p => lint p.2) := by
  apply shines_collar _ _ 0
  · intro Z hZ z
    rw [lint, ite_eq_right (g.core h hZ 0 z).2]
  · intro X t
    simpa only [Ward.az_pos, AxK.rot_zero, AxK.rotM_zero, Matrix.transpose_one, one_mul, mul_one]
      using h.lint_az X t 0
  · intro X z
    have k := AxK.hol_rotM z
    refine ((k.matMulZ (Hol.const (lint X))).matMulZ k.transposeZ).congr (fun v _ => ?_)
    simpa only [Ward.az_pos, AxK.shiftT_zero] using (h.lint_az X 0 v).symm

variable [ArcTheory] [Entry] [Warden.RepairTheory]

lemma nominate : l.Spectrum (field j) stout (Function.uncurry (nom R)) where
  wide := Lamp.uniform_lower (h.broad_vault R g.key.price)
  tie {_ _} e X := congrArg (fun φ => Ward.weatherMetric R vault φ X) e
  shines t := by
    have b := g.ground.shines t
    have y := g.shines_pitch h (f := yarn) 0 fun _ _ k => by rw [yarn, ite_eq_right k]
    exact (b.add (y.smul (g.lint_shines h |>.sub b))).congr fun _ _ _ _ _ => (h.sewing ..).symm

lemma nom_regular : (site j l).Regular (nom R) :=
  ⟨h.nom_symm _, (g.nominate h).mono stout_width, h.nom_period _⟩

end Chalice

end

/-! ## Leasing sharp probes, and then narrowing to bands

We now carry out the splice criterion (`Splice`). The sharp probes are
the broad spectrum of width cost `s 477`. Along any of them, either
we stay deep throughout or the depth varies only microscopically on
the overlap scale. On that overlap, every axial probe already works
for sharp weather: the sharp core is far away, so we see the vanishing
of fast-phase dependence.
-/

open Silo.Tabs
open Disk.Silver hiding width

section

variable [Script] [Desk] [Desk.Compact] [Scenario] [Ridge] [Loop]
variable [Aperture] [Vista] [Bell] [AlmanacTables] [Cap] [Echo]

abbrev PA (j : Center) (l : Lamp) := l.spectrum (field j) brass

namespace Home

variable {j : Center} (h : Home j)
include h
omit [Aperture] [Vista]

lemma quiet_large (c : ℝ) : K.real c * Z < ann.quiet := by
  rw [h.quiet_eq]
  have p : High (s 475) (K.real c * Z) := by zprice []
  exact (abs_lt.mp p.abs_lt_mon).2

variable [AxK.Theory]

lemma level_X (l : Lamp) (Y t z) : ann.level (l.X Y t z) = ann.level (l.X Y 0 0) := by
  rw [← h.level_az (l.X Y 0 0) t z, Ward.az_pos, ← Lamp.X_tick, ← Lamp.X_yaw, zero_add, zero_add]

end Home

namespace Chalice

variable {j : Center} (h : Home j) {l : Lamp} {R : KMat 2 2} (g : Chalice j l R)
variable [AxK.Theory] [Loop.Layout] [Forecast.Ready]
include h g

lemma level_probe {p} (hp : p ∈ PA j l) :
    (∀ i ∈ p.scale.dom, ∀ k ∈ p.scale.dom, High zVal
      (ann.level (p.visit i).2 - ann.level (p.visit k).2)) ∨
    (∀ i ∈ p.scale.dom, ann.quiet ≤ ann.level (p.visit i).2) := by
  cases hp with
  | basic hx =>
      obtain ⟨u, ⟨_, m⟩, rfl⟩ := hx
      left
      exact fun i hi k hk => h.weight.level_brass
        ((mem_disc.mp (m hi)).sub_trans (mem_disc.mp (m hk)).sub_symm).snd
  | tie X =>
      left; intro _ _ _ _
      show High _ (ann.level X - ann.level X)
      rw [sub_self]; exact High.zero
  | chroma t hx =>
      have fixed (y a b c d) : High zVal (ann.level (l.X y a b) - ann.level (l.X y c d)) := by
        rw [h.level_X _ _ a b, h.level_X _ _ c d, sub_self]
        exact High.zero
      cases hx with
      | sharp _ _ hz =>
          exact Or.inr fun _ hi => (g.core h (hz.core_at hi).price _ _).1
      | _ => exact Or.inl fun _ _ _ _ => fixed _ _ _ _ _

lemma bank (p) (hp : p ∈ PA j l) (i) (hi : i ∈ p.scale.dom)
    (d : deep (ann.level (p.visit i).2)) :
    ∃ a : ℝ, 0.3 < a ∧ a ≤ 2 ∧
      ∀ k ∈ p.scale.dom, K.real a * Z ≤ ann.level (p.visit k).2 := by
  obtain ⟨s, hs, u⟩ := d
  obtain ⟨a, ha, k⟩ := exists_between (lt_min hs (show 0.3 < (2 : ℝ) by norm_num))
  obtain ⟨b, c⟩ := lt_min_iff.mp k
  refine ⟨a, ha, c.le, fun k hk => ?_⟩
  rcases g.level_probe h hp with z | z
  · exact (realMul_lt b Z_pos Z_exact.low u (z k hk i hi)).le
  · exact (h.quiet_large _).le.trans (z k hk)

omit [AxK.Theory] in
lemma shore_lamp {X} (hx : silver.shore (ann.level X)) :
    ∃ Y ∈ field j, ¬Luma.Ring Y ∧ ∃ t z, X = l.X Y t z := by
  have i : -0.02 * ann.quiet ≤ ann.level X := by
    karith [h.echoed.regular.quiet.pos, h.weight.pos hx]
  obtain ⟨Y, hy, t, z, rfl⟩ := g.contains i
  refine ⟨Y, g.region_field hy, fun r => ?_, t, z, rfl⟩
  exact (h.quiet_large 4).not_ge
    ((g.core h r.price t z).1.trans (hx.2 4 (by norm_num)))

variable [ArcTheory]

lemma hear {f} (hf : Cue (PA j l) f) : silver.Hear f := by
  have s := Lamp.cue_spectrum.mp hf
  apply h.weight.hear s.wide
  intro X hx t z hz d a
  obtain ⟨Y, y, n, v, w, rfl⟩ := g.shore_lamp h hx
  have b := s.shines 0
  refine (b.slow y (w + z 0) 0 ((Arc.const w).add hz) ?_).congr (fun u _ => ?_)
  · intro u hu
    rw [mem_disc, add_sub_add_left_eq_sub]
    exact d u hu
  · beta_reduce
    rw [← Lamp.X_yaw, ← Lamp.X_tick]
    let V := v + t u
    let W := w + z u
    let ψ := Lamp.hue (a u) + l.phase V W
    refine ((b.reg W).soft y n ψ).symm.trans ((b.still y V W ψ).symm.trans ?_)
    apply s.tie
    simp only [ψ, Lamp.state, add_sub_cancel_right, Lamp.hue_addSeat]

omit [ArcTheory] in
lemma brim_PA [ElemTheory] [FourierTheory] {a c : ℝ} (u : a < c) :
    Cue (PA j l) (fun s => (brim a c (ann.level s.2) : KC)) := by
  have y := g.shines_pitch h (f := fun p => brim a c (ann.x p)) 1
    fun _ hx _ => brim_one u ((h.quiet_large _).le.trans hx)
  apply Lamp.cue_spectrum.mpr
  exact {
    wide := h.weight.brim_uniform u
    tie := fun _ _ => rfl
    shines := fun _ => y.linear (Algebra.linearMap K KC) }

theorem steep [HullTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] :
    silver.Steep (PA j l) where
  valid := Lamp.spectrum_valid _ _ _
  stable := (Lamp.stable_spectrum g.good.lamp).congr fun _ =>
    ⟨fun k => Lamp.cue_spectrum.mpr (k ()), fun k _ => Lamp.cue_spectrum.mp k⟩
  translate := ⟨_, fun _ k _ d => Lamp.cue_spectrum.mpr
    ((Lamp.cue_spectrum.mp k).shift g.good.lamp ⟨_, lt_add_one brass, d⟩)⟩
  toWeight := h.weight
  bank := g.bank h
  cut _ u _ := ⟨_, g.brim_PA h u,
    fun _ hx => by dsimp [silver] at hx; rw [brim_zero u hx, KC.ofK_zero],
    fun _ hx => by dsimp [silver] at hx; rw [brim_one u hx, KC.ofK_one]⟩
  hear := g.hear h

end Chalice
end

/-! ## Three passes, solid weather

In each pass we distinguish `wx` (full geometry probes) and `spwx`
(use as sharp probes for the tape). The difference appears for the
last pass, where not all geometry probes are carried with the tape.
-/

inductive Pass
  | ca
  | ax
  | cb
  deriving DecidableEq

variable [Script] [Desk] [Desk.Compact] [Scenario] [Ridge] [Loop] [Bell] [AlmanacTables]

namespace Pass

abbrev wx (p : Pass) (j : Center) (l : Lamp) : Weather (Fin 3) :=
  match p with
  | .ca => PA j l
  | .ax => silver.PAx
  | .cb => silver.PF (PA j l)

abbrev spwx (p : Pass) (j : Center) (l : Lamp) : Weather (Fin 3) :=
  match p with
  | .ca => PA j l
  | .ax => silver.PAx
  | .cb => silver.PShore (PA j l)

variable (p : Pass) (j : Center) (l : Lamp)

omit [Ridge] in
lemma spwx_sub : p.spwx j l ⊆ p.wx j l := by
  cases p
  · exact Set.Subset.rfl
  · exact Set.Subset.rfl
  · exact Set.subset_union_right

omit [Forecast] [Script] [Desk] [Desk.Compact] [Scenario] [Ridge] [Loop] [Bell] [AlmanacTables] in
private lemma iso_sub {v w : ℝ} (h : v ≤ w) : iso w ⊆ (@iso _ (Fin 3) v) := by
  rintro _ ⟨u, ⟨a, m⟩, rfl⟩
  exact ⟨_, ⟨a, fun _ ht => disc_anti h (m ht)⟩, rfl⟩

lemma iso_wx [Cap] [Echo] [Forecast.Ready] (h : Home j) :
    iso (1000 * silver.width) ⊆ p.wx j l := by
  have i : silver.width ≤ 1000 * silver.width := by karith [silver.width_pos]
  cases p
  · exact (iso_sub (h.weight.brass_width.trans i)).trans (Lamp.iso_subset_spectrum ..)
  · exact (iso_sub i).trans Set.subset_union_left
  · exact Set.subset_union_left

omit [Ridge]
lemma valid [ArcTheory] [IntegrationTheory] [FourierTheory] :
    Weather.Valid (p.wx j l) := by
  cases p
  · exact Lamp.spectrum_valid _ _ _
  · exact valid_PAx _
  · exact valid_PF _ (Lamp.spectrum_valid _ _ _)

variable {j} {l}

/-- For yaw checks: all probes use either arcs, equalizers, or
phase-chords going through all hues at one fixed Cartesian point. -/
lemma probe {q} (hq : q ∈ p.wx j l) :
    (∃ a, q = ray a) ∨
    (∃ a, q = ⟨Lamp.equalizer, a⟩) ∨
    ∃ Z ∈ field j, ∃ u, ∃ a : KV 2 → KV 3, q = ⟨Lamp.chorus, fun i => (a i, l.X Z 0 u)⟩ := by
  have h : (∃ a, q = ray a) ∨ q ∈ PA j l := by
    cases p
    · exact .inr hq
    · left
      rcases hq with ⟨_, _, rfl⟩|⟨_, _, _, _, _, rfl⟩
      all_goals exact ⟨_, rfl⟩
    · rcases hq with ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨_, _, _, rfl⟩
      · exact .inl ⟨_, rfl⟩
      · exact .inr h
      · exact .inl ⟨_, rfl⟩
  rcases h with h | h
  · exact .inl h
  cases h with
  | basic b =>
    obtain ⟨_, _, rfl⟩ := b; exact .inl ⟨_, rfl⟩
  | tie => exact .inr (.inl ⟨_, rfl⟩)
  | chroma t b =>
    cases b with
    | yaw | sharp => exact .inl ⟨_, rfl⟩
    | still | soft => exact .inr (.inl ⟨_, rfl⟩)
    | @chord Z u hz =>
      exact .inr (.inr ⟨Z, hz, u, fun ψ => Lamp.addSeat t (ψ - l.phase 0 u), rfl⟩)

lemma block {q} (hq : q ∈ p.wx j l) : q.scale.block = ∅ := by
  rcases p.probe hq with ⟨_, rfl⟩|⟨_, rfl⟩|⟨_, _, _, _, rfl⟩ <;> rfl

lemma high [ArcTheory] {f : State (Fin 3) → K}
    (c : Cue (p.wx j l) (fun s => (f s : KC))) {w} (m : ∀ s, Price w (f s))
    (e : ∀ Z ∈ field j, ∀ u a b, High w (f (a, l.X Z 0 u) - f (b, l.X Z 0 u)))
    {q} (hq : q ∈ p.wx j l) {i} (hi : i ∈ q.scale.dom) :
    High w (f (q.visit i) - f (q.visit q.scale.o)) := by
  have k : q.scale.ok (fun i => f (q.visit i)) := by simpa only [KC.ofK_re] using (c.passes _ hq).1
  rcases p.probe hq with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨Z, hz, u, a, rfl⟩
  · change Arc (fun i => f (a i)) at k
    exact k.high_sub (fun _ _ => m _) hi zero_mem_delta
  · change f (a true) = f (a false) at k
    change High w (f (a i) - f (a false))
    cases i
    · rw [sub_self]; exact .zero
    · rw [k, sub_self]; exact .zero
  · exact e Z hz u _ _

end Pass

variable [Aperture] [Vista] [Cap] [Echo]

namespace Chalice
variable {j : Center} (h : Home j) {l : Lamp} {R : KMat 2 2} (g : Chalice j l R)
include h g

section
variable [AxK.Theory] [Loop.Layout] [ArcTheory] [Forecast.Ready]

lemma cue (p : Pass) {f} (hf : Cue (PA j l) f) : Cue (p.wx j l) f := by
  have t := Lamp.cue_spectrum.mp hf
  have u := t.mono h.weight.brass_width
  cases p with
  | ca => exact hf
  | ax =>
    apply cue_PAx.mpr
    refine ⟨u.wide, fun X _ φ ψ ζ => ?_⟩
    exact (Arc.const (f (![φ, ψ, 0], X))).congr (fun _ _ => by apply t.tie; rfl)
  | cb =>
    exact cue_PF.mpr ⟨(u.mono (by karith [silver.width_pos])).wide,
      cue_PShore.mpr ⟨hf.sub (fun _ k => k.1), g.hear h hf⟩⟩

variable [HullTheory]

lemma potent [IntegrationTheory] [ElemTheory] [FourierTheory] (m : silver.Fluid) (p : Pass) :
    Potent (p.spwx j l) := by
  cases p
  · exact (g.steep h).toPotent
  · exact h.weight.potent_PAx
  · exact (g.steep h).potent m
end

variable [Entry] [Warden.RepairTheory] [AxK.Theory] [Forecast.Ready]

omit [Cap] [Echo] in
lemma nom_tiny {Z} (hz : Z ∈ field j) (a a' t z) :
    Price (2 * hVal + 2 * τVal) (nom R a (l.X Z t z) - nom R a' (l.X Z t z)) := by
  have u : 2 * hVal + 2 * τVal ≤ budget := by
    dsimp only [budget, Slip.f, Menu.K]
    rw [h.x, h.page]
    eprice []
  exact (((h.near_budget R a _).mono u).sub_trans (g.tiny hz _ _ _ _)).sub_trans
    ((h.near_budget R a' _).mono u).sub_symm

variable [Loop.Layout] [ArcTheory] [FourierTheory]

lemma nom_entry (p : Pass) (i k) :
    Cue (p.wx j l) (fun s => (nom R s.1 s.2 i k : KC)) :=
  g.cue h p (Lamp.cue_spectrum.mpr (((g.nominate h).entry i k).ofK.mono stout_width))

variable [Warden.LowTheory]

lemma nom_high {p : Pass} {q} (hq : q ∈ p.wx j l) {i} (hi : i ∈ q.scale.dom) :
    High 0 (Function.uncurry (nom R) (q.visit i) -
      Function.uncurry (nom R) (q.visit q.scale.o)) := by
  rw [high_matrix_iff]
  intro a b
  refine p.high (g.nom_entry h p a b)
    (fun s => (h.nom_healthy R _ _).price.entry _ _) ?_ hq hi
  intro Z hz u c d
  exact ((g.nom_tiny h hz c d 0 u).entry _ _).high (by eprice [])

lemma solid {p : Pass} {q} (hq : q ∈ p.wx j l) :
    Tabs.Solid q.scale (fun i => Function.uncurry (nom R) (q.visit i)) where
  shape i k := by
    simpa only [Function.uncurry, KC.ofK_re] using ((g.nom_entry h p i k).passes q hq).1
  det := by
    let m := Function.uncurry (nom R) (q.visit q.scale.o)
    have s : Healthy m := h.nom_healthy R _ _
    have pr(Y : KMat 4 4)(hy : Y ∈ disc 0 m) : Price 0 Y.det := by
      have e := s.price.add (mem_disc.mp hy).price
      rw [add_sub_cancel] at e
      simpa only [mul_zero] using e.detZ
    refine ⟨0, ⟨pr m mem_disc_self, s.det_low⟩, ?_⟩
    rw [add_zero]
    refine ⟨?_, ?_⟩
    · exact fun _ hi => Hol.id.detZ.mapsTo_disc pr (g.nom_high h hq hi)
    · rw [p.block hq]
      exact fun _ ha => ha.elim

end Chalice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Birth
