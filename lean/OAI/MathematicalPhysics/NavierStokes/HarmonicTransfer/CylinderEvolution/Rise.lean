module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylinderEvolution.Dynamics
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pilot
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhaseMemoryOperations
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.Solve
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MajorantIntegralBudgets

/-!
# Propagators for dynamic coupling

Retarded integration and the vacuum jump solver (bounds in
the trial budget, and exact properties).

## Retarded integration

Free transport on layers; fixed-point time integration (fixed spatial
position) on the reference surface and vacuum jumps. We only integrate
corrections: history in the overlap is null, so the cutoff used by the
retarded operators costs us nothing.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.CylinderEvolution
open Analysis.AsymptoticField Memory FiberEquations
open scoped FastPack FastFlight

variable [Scale] [Params] [FarApart]

namespace Rise
open Set

theorem length : ‖win.hi - win.lo‖ = ‖duration‖ := by
  change ‖stop - start‖ = _
  rw [sub_eq_add_neg]
  have h : ‖stop‖ < ‖ - start‖ := by rw [norm_neg, norm_start, norm_stop]; exact duration_large
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le, norm_neg, norm_start]

theorem timeOK [EmissionCurve] [EmissionCurve.Props] : chart.TimeOK win :=
  ⟨fun _ => chart_good, fun _ ht => by rw [length, chart_S ht]; exact upper ht⟩

theorem small : win.Small := by
  change ‖ns (-2)‖ * ‖P‖ * ‖win.hi - win.lo‖ ≤ ‖K‖⁻¹
  rw [length]
  trop []

theorem ramp {x} (hx : x ∈ whole) (hl : overlap ≤ x.1) : page.ev x win.ramp = 1 := by
  have e : win.fade x.1 = 1 := by
    refine win.fade_one (le_trans ?_ hl)
    change start + (stop - start) / 50 ≤ overlap
    rw [start, overlap_eq]
    suffices ∀ d s : 𝓡, 0 < d → s < 0 → -(1.15 * d) + (s - -(1.15 * d)) / 50 ≤ -(0.9 * d) from
      this _ _ duration_pos stop_neg
    intro d s d₀ s₀
    linarith
  rw [Span.ramp, pkt_ev, Packet.ev_single]
  rw [win.rampFld_apply hx, e, map_one]
  rfl

theorem early {x} (hx : x ∈ overlapPatch) {t} (ht : t ∈ uIcc win.lo x.1) (v) :
    ray v x t ∈ overlapPatch :=
  ⟨Span.ray_mem v hx.1 ht, ht.2.trans_lt (max_lt start_lt_overlap hx.2)⟩

abbrev roof := win.roll 0

omit [Params] [FarApart] in
theorem admissible : ‖(0 : 𝓡)‖ ≤ 1 := by simp

theorem lower [PagesTheory] [Retarded] {f} (h : page.Base overlapPatch f 0) :
    page.dt (roof f) = f := by
  have e := win.free_roll admissible f
  rw [zero_smul, add_zero] at e
  refine e.trans (page.extB ?_)
  intro x hx
  rw [map_mul]
  rcases lt_or_ge x.1 overlap with ht | ht
  · rw [h x ⟨hx, ht⟩, map_zero, mul_zero]
  rw [ramp hx ht, one_mul]

private theorem intervalIntegral_void {f : 𝓡 → 𝓒} {t} (h : ∀ s ∈ uIcc win.lo t, f s = 0) :
    intervalIntegral win.lo t (fun s => win.fade s • f s) = 0 :=
  (intervalIntegral_congr (g := fun _ => 0) (fun s hs => by rw [h s hs, smul_zero])).trans (by simp)

theorem silent [Retarded] {f} (h : page.Base overlapPatch f 0) :
    page.Base overlapPatch (roof f) 0 := by
  intro x hx
  rw [map_zero]
  refine Pack.ext fun i => (win.roll_apply admissible _ i hx.1).trans
    (intervalIntegral_void (fun s hs => ?_))
  have e := h _ (early hx hs 0)
  rw [map_zero] at e
  exact congrArg (fun k => k i) e

variable [Layout] [LayoutBounds]

open ContinuousLinearMap

def each {E ι : Type} [NormedAddCommGroup E] [NormedSpace 𝓒 E] [Fintype ι]
    (f : ι → E →L[𝓒] E) : (ι → E) →L[𝓒] (ι → E) :=
  pi fun i => (f i).comp (proj i)

/-- Integrate along free lanes. -/
@[no_expose] def carry : Fleet →L[𝓒] Fleet :=
  each fun b => each fun i => win.rollQ (Itin.lab b i)

theorem carry_apply (f : Fleet) (b i) :
    carry f b i = win.rollQ (Itin.lab b i) (f b i) := by
  rfl

theorem silentL [Retarded] {f} (h : page.Layer overlapPatch f 0) :
    page.Layer overlapPatch (carry f) 0 := by
  intro x hx b i y hy q hq
  rw [map_zero, pkt_lev, carry_apply]
  refine Pack.ext fun l =>
    (win.rollQ_apply small _ _ l (x := ((x, y), q)) ⟨⟨hx.1, hy⟩, hq⟩).trans
      (intervalIntegral_void (fun s hs => ?_))
  have e := h _ (early hx hs ((Itin.lab b i).v q)) b i y hy q hq
  rw [map_zero, pkt_lev] at e
  exact congrArg (fun k => k l) e

variable [EmissionCurve]
theorem ramp_carry [Retarded] (f : Fleet) :
    reel.along page (carry f) = page.lift win.ramp * f := by
  funext b i
  have e := win.free_rollQ small (Itin.lab b i) (f b i)
  rw [along_apply]
  rw [← carry_apply, ← liftV_apply _ b i] at e
  exact e

theorem lowerL [PagesTheory] [Retarded] {f} (h : page.Layer overlapPatch f 0) :
    reel.along page (carry f) = f := by
  refine (ramp_carry f).trans (page.extL ?_)
  intro x hx b i y hy q hq
  rw [map_mul, page.lev_lift _ _ _ hx hy hq]
  rcases lt_or_ge x.1 overlap with ht | ht
  · rw [h x ⟨hx, ht⟩ b i y hy q hq, map_zero, mul_zero]
  rw [ramp hx ht, one_mul]

end Rise

/-!
## The retarded budget

For the decay profiles here, pay one power of time length at the current
scale, not the whole flight length. The angular premium is monotone
in valuation when integrating at fixed spatial position. In the layer,
the ink premium is constant along each integration ray.
-/

namespace Rise
open Set

private theorem anti {t} (ht : t ∈ win.tile.dom) {s} (hs : s ∈ uIcc win.lo t) :
    ‖t‖ ≤ ‖s‖ := by
  rcases mem_uIcc.mp hs with ⟨_, h⟩ | ⟨_, h⟩
  · simpa only [norm_neg] using norm_mono (neg_nonneg.mpr (win_bounds ht).1.le) (neg_le_neg h)
  have e := norm_mono
    (neg_nonneg.mpr (start_lt_overlap.trans (overlap_lt_covered.trans covered_neg)).le)
    (neg_le_neg h)
  rw [norm_neg, norm_neg, norm_start] at e
  exact (upper ht).trans e

private theorem power {p q : ℝ} (hp : p = 1 + q) (hq : 0 ≤ q) {t}
    (ht : t ∈ win.tile.dom) :
    Budget win.lo t (fun s => ‖s‖ ^ (-p)) (‖t‖ ^ (-q)) := by
  have pos : 0 < ‖t‖ := by trop [CylinderEvolution.lower ht]
  refine Budget.decay 0 _ pos (by positivity) (fun s hs => ?_)
  rw [sub_zero, max_eq_right (anti ht hs)]
  refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos pos (anti ht hs) (neg_nonpos.mpr hq))
  rw [show -q = 1 + -p by rw [hp]; ring, Real.rpow_add (pos.trans_le (anti ht hs)), Real.rpow_one]

variable [EmissionCurve] [EmissionCurve.Props] [Retarded]

theorem roof_fit {f a b} (h : Fit f a)
    (k : ∀ x ∈ whole, Budget win.lo x.1 (fun s => a (ray 0 x s)) (b x)) :
    Fit (fun z => roof (f z)) b := by
  refine h.clm roof ?_
  intro g (hg : Plain g a)
  exact show Plain _ _ from {
    real := (win.star_roll admissible _).trans (congrArg _ hg.real)
    periodic := hg.periodic.roll admissible
    pays := fun u => win.pays_roll admissible timeOK
      (fun _ hs => hg.pays (Span.ray_mem _ u hs)) (k _ u)
  }

theorem plain {p q : ℝ} (hp : p = 1 + q) (hq : 0 ≤ q) {f} (h : Fit f (decay p)) :
    Fit (fun z => roof (f z)) (decay q) :=
  roof_fit h (fun _ hx => power hp hq hx.1)

theorem premium {p q : ℝ} (hp : p = 1 + q) (hq : 0 ≤ q) {f : 𝓡 → Base}
    (h : Fit (fun z => Packet.da (f z)) (fun x => focus x * decay p x)) :
    Fit (fun z => Packet.da (roof (f z))) (fun x => focus x * decay q x) := by
  simp only [roof, Span.da_roll]
  refine roof_fit h (fun x hx => ?_)
  have nn : 0 ≤ focus x := by trop [limits_ok hx]
  refine ((power hp hq hx.1).const_mul nn).of_le (fun s hs => ?_)
  simp only [focus, rad, decay, ray, mul_zero, add_zero]
  exact mul_le_mul_of_nonneg_right (max_le_max le_rfl
    (inv_anti₀ (by trop [limits_ok hx]) (anti hx.1 hs))) (by positivity)

variable [Layout] [LayoutBounds]

private def site (p : Site) (t : 𝓡) : Site :=
  { p with pos := ray (p.atlas.v p.q) p.pos t }

omit [EmissionCurve] [EmissionCurve.Props] [Retarded] in
private theorem valid {p : Site} (hp : p.Valid) {t} (ht : t ∈ uIcc win.lo p.pos.1) :
    (site p t).Valid :=
  ⟨Span.ray_mem _ hp.1 ht, Span.rayQ_mem _ hp.2 ht⟩

omit [Retarded] in
private theorem invariant (p : Site) (t) : ink (site p t) = ink p := by
  have l : Localized (site p t) ↔ Localized p := by
    change _ ∧ ‖chart.bar (p.atlas.A (p.atlas.ray p.coord t))‖ ≤ _ ↔ _
    rw [Atlas.A_ray]
    rfl
  unfold ink
  by_cases h : Localized p
  · rw [ite_eq_left (l.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt l.mp h), ite_eq_right h]

private theorem carry_fit {f a b} (h : Fit f a)
    (k : ∀ p : Site, p.Valid → Budget win.lo p.pos.1 (fun s => a (site p s)) (b p)) :
    Fit (fun z => carry (f z)) b := by
  refine h.clm carry ?_
  intro g (hg : Aboard whole g a)
  exact show Aboard whole _ _ from {
    real := by
      funext b i
      change star (carry g b i) = _
      rw [carry_apply, win.star_rollQ small, hg.reality]
    periodic := fun b i => by
      rw [carry_apply]
      exact (hg.periodic b i).rollQ small _
    pays := fun u => by
      rw [carry_apply]
      exact win.pays_rollQ small timeOK (fun _ hs => hg.pays (valid u hs)) (k _ u)
  }

theorem layer {p q : ℝ} (hp : p = 1 + q) (hq : 0 ≤ q) {f} (h : Fit f (layers (decay p))) :
    Fit (fun z => carry (f z)) (layers (decay q)) :=
  carry_fit h (fun _ hx => power hp hq hx.1.1)

theorem stripe {p q : ℝ} (hp : p = 1 + q) (hq : 0 ≤ q) {f}
    (h : Fit f (concentrated (decay p))) :
    Fit (fun z => carry (f z)) (concentrated (decay q)) := by
  refine carry_fit h (fun x hx => ?_)
  simp only [concentrated, invariant]
  exact (power hp hq hx.1.1).const_mul (Real.exp_pos _).le

end Rise

section

variable [EmissionCurve] [EmissionCurve.Props] [Layout] [LayoutBounds] [Retarded]

/-- Retarded integration of state and potential drives;
flux jump pair passes right through. -/
def rise (t : Trial) : Trial :=
  (t.1.via Rise.roof Rise.carry, Rise.roof t.2.j, t.2.2)

theorem rise_strict {u} (h : Band u feed) :
    Band (fun z => rise (u z)) strict where
  state := {
    H := Rise.plain (by norm_num) (by norm_num) h.state.H
    angle := Rise.premium (by norm_num) (by norm_num) h.state.angle
    w := Rise.layer (by norm_num) (by norm_num) h.state.w
    ell := Rise.layer (by norm_num) (by norm_num) h.state.ell
    m := Rise.stripe (by norm_num) (by norm_num) h.state.m
    X := Rise.layer (by norm_num) (by norm_num) h.state.X
    A := Rise.layer (by norm_num) (by norm_num) h.state.A
  }
  change := ⟨Rise.plain (by norm_num) (by norm_num) h.change.j, h.change.d₀, h.change.d₁⟩

omit [EmissionCurve.Props] in
theorem integrate [PagesTheory] {t} (h : Dormant t) :
    Dormant (rise t) ∧ rate (snap (rise t)) = snap t :=
  ⟨⟨⟨Rise.silent h.1.H, Rise.silentL h.1.w, Rise.silentL h.1.ell,
     Rise.silentL h.1.m, Rise.silentL h.1.X, Rise.silentL h.1.A⟩,
    Rise.silent h.2.1, h.2.2⟩,
   Prod.ext (Spool.ext (Rise.lower h.1.H) (Rise.lowerL h.1.w)
     (Rise.lowerL h.1.ell) (Rise.lowerL h.1.m) (Rise.lowerL h.1.X) (Rise.lowerL h.1.A))
     (Prod.ext (Rise.lower h.2.1) rfl)⟩

end

/-!
## Jump solver on long-flight budgets

We require the column branch even over the full sky tile. For `sky_bound`
pay frequency by frequency: high labels have zero jets here. The large
factor `R` in the flux current is exactly allowed.
-/

variable [EmissionCurve]

namespace Change

open EmissionCurve.Shoal EmissionCurve.PktSolver

theorem silent [EmissionCurve.Props] {c : Change} (j : page.Base overlapPatch c.j 0)
    (d : page.Base overlapPatch c.flux 0) (b : Side) :
    column.AirEq overlapPatch (c.shore b) 0 := by
  have k (x) (hx : x ∈ overlapPatch) (h) (hh : ‖h‖ < Column.reach) (i) :
      (c.shore b).All (fun g => (column.ev x h g) i = 0) := by
    have z {f} (e : page.Base overlapPatch f 0) (y) : f i (x.1, y) = 0 := by
      have v := e (x.1, y) ⟨⟨hx.1.1, trivial⟩, hx.2⟩
      rw [map_zero] at v
      exact congrArg (fun a => a i) v
    exact vanish b c.edge hx.1.1 (z j) (z d) x.2 h hh
  have clear {g} (hg : ∀ x, ∀ hx : x ∈ overlapPatch, ∀ h, ‖h‖ < Column.reach →
      ∀ i, (column.ev x h g) i = 0) : column.Over overlapPatch g 0 := by
    intro x hx h hh
    rw [map_zero]
    exact Pack.ext (hg x hx h hh)
  exact ⟨clear fun x hx h hh i => (k x hx h hh i).φ,
    clear fun x hx h hh i => (k x hx h hh i).v.r,
    clear fun x hx h hh i => (k x hx h hh i).v.z,
    clear fun x hx h hh i => (k x hx h hh i).v.a⟩

theorem vacuum [EmissionCurve.Props] (c : Change) (b : Side) :
    column.Vacuum whole wall (c.shore b) :=
  EmissionCurve.PktSolver.vacuum b c.edge

abbrev V (x : TZ) := focus x * decay 1.87 x

variable [EmissionCurve.Props]

namespace Sheet
variable [Layout] [LayoutBounds] {c : Change} (k : Sheet c)
include k

theorem flux_periodic : Packet.ZPeriodic EmissionCurve.per c.flux :=
  k.2.1.periodic.add (k.F.periodic.pd _)

theorem edge_real : star c.edge = c.edge :=
  Prod.ext k.1.real
    (show star (c.d₀ + Packet.dz c.current) = _ from by
      rw [star_add, k.2.1.real, ← Packet.pd_star, k.F.real]
      rfl)

open Classical

theorem budget {p : TZ} (hp : p ∈ whole) (i) :
    PktBudget c.edge i (c.d₀ i) (c.current i)
      p.1 (ball p.1) (stretch p.1) (if i.low then M p else 0) := by
  have jet {f a} (h : Plain f a) (x) :
      JetBound (ball p.1 ×ˢ ball p.1) (f i) (p.1, x) (if i.low then a (p.1, x) else 0) := by
    have hx : (p.1, x) ∈ whole := ⟨hp.1, trivial⟩
    rw [show p.1 = (p.1, x).1 from rfl, ← chart_dir hx]
    exact (h.pays hx).cjet (chart.dir_zero _) i
  have zero : ‖(0 : 𝓡)‖ ≤ stretch p.1 := by trop [limits_ok hp]
  have small : base ≤ 1 := by trop []
  exact {
    widths := ⟨zero, small.trans (stretch_gt hp.1).le, (stretch_lt hp.1).le, small, le_rfl⟩
    jump := k.1.periodic i
    part0 := k.2.1.periodic i
    partX := k.F.periodic i
    eqn := rfl
    jet_jump := jet k.1
    jet0 := jet k.2.1
    jetX := fun x => by rw [mul_ite, mul_zero]; exact jet k.F x
  }

variable (b : Side)

private theorem pays (x) (hx : x ∈ win.slab.sky.dom) :
    Packet.Pays (.box (skyDir x.1) x) (c.shore b).φ (M x.1) ∧
    (c.shore b).v.All (fun g => Packet.Pays (.box (skyDir x.1) x) g (V x.1)) := by
  have e (i) := sky_bound b (k.budget hx.1 i) hx.1.1 x.1.2 x.2 hx.2
  let d := (ball x.1.1 ×ˢ ball x.1.1) ×ˢ EmissionCurve.Shoal.rad (E := 𝓡) base
  have sub : skyDir x.1 ⊆ d := by
    rw [skyDir, chart_dir hx.1]
    exact fun _ h => ⟨h.1, (lt_of_lt_of_le h.2 (show Column.reach ≤ base by trop [])).le⟩
  have paid {g : Sky} (hg : ∀ i, JetBound d (g i) x
      ((if i.low then M x.1 else 0) / min (stretch x.1.1) (CylinderEvolution.rad x.1))) :
      Packet.Pays (.box (skyDir x.1) x) g (V x.1) :=
    .box hx (fun i => ((hg i).mono_set sub).mono (by split <;> trop [limits_ok hx.1]))
  exact ⟨.box hx (fun i => (e i).φ.mono_set sub),
    paid (fun i => (e i).v.r), paid (fun i => (e i).v.z), paid (fun i => (e i).v.a)⟩

theorem aloft : Aloft (c.shore b) M V :=
  have r : star (c.shore b) = c.shore b :=
    (solve_star b c.edge).symm.trans (congrArg _ k.edge_real)
  have p := periodic b c.edge
  ⟨⟨congrArg Air.φ r, p.φ, fun hx => (k.pays b _ hx).1⟩,
   ⟨congrArg (fun a => a.v.r) r, p.v.r, fun hx => (k.pays b _ hx).2.r⟩,
   ⟨congrArg (fun a => a.v.z) r, p.v.z, fun hx => (k.pays b _ hx).2.z⟩,
   ⟨congrArg (fun a => a.v.a) r, p.v.a, fun hx => (k.pays b _ hx).2.a⟩⟩

theorem leaps :
    (column.tr (c.shore .outer).φ - column.tr (c.shore .inner).φ,
     column.N wall (c.shore .outer).v - column.N wall (c.shore .inner).v) = c.edge :=
  Prod.ext (potential_jump (f := c.edge) k.1.periodic)
    (flux_jump (f := c.edge) k.flux_periodic)

end Sheet
end Change

/-! ## Vacuum budgets on families -/

variable [EmissionCurve.Props]

namespace AirFit
variable {f : 𝓡 → Air Sky} {p v : TZ → ℝ}

theorem aloft (h : AirFit f p v) {z} (hz : ‖z‖ < 1) : Aloft (f z) p v :=
  ⟨h.φ.earn z hz, h.r.earn z hz, h.z.earn z hz, h.ang.earn z hz⟩

theorem of_aloft (d : Disc f) (h : ∀ z, ‖z‖ < 1 → Aloft (f z) p v) :
    AirFit f p v :=
  ⟨⟨d.fst, fun z hz => (h z hz).φ⟩, ⟨d.snd.fst, fun z hz => (h z hz).r⟩,
   ⟨d.snd.snd.fst, fun z hz => (h z hz).z⟩, ⟨d.snd.snd.snd, fun z hz => (h z hz).ang⟩⟩

theorem da (h : AirFit f p v) : AirFit (fun z => (f z).via column.da) p v :=
  ⟨h.φ.clm column.da High.da, h.r.clm column.da High.da,
   h.z.clm column.da High.da, h.ang.clm column.da High.da⟩

theorem pad (h : AirFit f p v) {p' v'} (hp : ∀ x, limits x → p x ≤ p' x)
    (hv : ∀ x, limits x → v x ≤ v' x) : AirFit f p' v' :=
  ⟨h.φ.padC hp, h.r.padC hv, h.z.padC hv, h.ang.padC hv⟩

theorem clear (h : AirFit f Change.M Change.V) : Clear f :=
  ⟨h.pad (by toll) (by toll), h.da⟩

theorem add {g : 𝓡 → Air Sky} (h : AirFit f p v)
    (k : AirFit g p v) : AirFit (fun z => f z + g z) p v :=
  ⟨h.φ.add' k.φ, h.r.add' k.r, h.z.add' k.z, h.ang.add' k.ang⟩

end AirFit

namespace Clear
variable {f g : 𝓡 → Air Sky}

theorem disc (h : Clear f) : Disc f :=
  h.size.φ.disc.prodMk (h.size.r.disc.prodMk (h.size.z.disc.prodMk h.size.ang.disc))

theorem add (h : Clear f) (k : Clear g) : Clear (fun z => f z + g z) where
  size := h.size.add k.size
  angle := by
    simp only [via_add]
    exact h.angle.add k.angle

end Clear

variable [Layout] [LayoutBounds]

theorem reply_clear {u}
    (h : Change.Bid u standard.pot standard.flux) (b) :
    Clear (fun z => (u z).shore b) :=
  have d : Disc (fun z => (u z).edge) :=
    h.j.disc.prodMk ((h.d₀.add (R_fit.mul h.d₁).dx).disc)
  AirFit.clear (.of_aloft (d.cmap (EmissionCurve.solvePkt b))
    (fun z hz => Change.Sheet.aloft
      ⟨h.j.earn z hz, h.d₀.earn z hz, h.d₁.earn z hz⟩ b))

end HarmonicTransfer.CylinderEvolution

end

end OAI.MathematicalPhysics.NavierStokes
