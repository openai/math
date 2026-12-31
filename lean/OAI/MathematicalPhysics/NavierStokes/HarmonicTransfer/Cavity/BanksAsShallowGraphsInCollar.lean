module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.RadialEquation

/-!
# Banks as shallow graphs in the collar

Parameterize an actual bank by a graph-height function.
Form the trace of the vacuum solution there; verify
estimates and identities for both potential and flux.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Cavity
open Analysis.AsymptoticField Set MovingLoop LayerPotential Gap
open scoped Matrix FastCol

section Geometry
variable [Scale]

/-- Graph-height as a function of meridian label. -/
abbrev Rail := 𝓡 → 𝓡
/-- Family of graph heights varying over batch parameters. -/
abbrev Heights := Tag → 𝓡
/-- Height at fixed parameters. -/
abbrev lane (H : Heights) (p : Sheet) (x : 𝓡) := H (p, x)

/-- Collar coordinates on graph `H`. -/
def pin (H : Rail) (θ x : 𝓡) := coord (x, θ) (H x)

/-- Velocity trace. -/
def flow (w : Site) (i : Side) (H : Rail) (θ x : 𝓡) := water w i (pin H θ x)

/-- Trace of the vacuum potential. -/
def Psi (w : Site) (i : Side) (H : Rail) (x : 𝓡) := (w.2 i (pin H 0 x)).1

variable [MovingLoop] [Wind]

/-- Bank's meridian curve. -/
def locus (t : 𝓡) (H : Rail) (x : 𝓡) := mer t (pin H 0 x)
/-- Surface of revolution of the bank. -/
def bar (t : 𝓡) (H : Rail) (θ x : 𝓡) := rev θ (locus t H x)

/-- Backbone scaled by the reference metric. -/
def spine (t : 𝓡) (H : Rail) (θ x : 𝓡) :=
  (g (t, x))⁻¹ • dirDerivWithin univ 1 (bar t H θ) x

/-- Its azimuthal tangent. -/
def rim (t : 𝓡) (H : Rail) (θ x : 𝓡) := (locus t H x).1 • az θ

/-- Trace of flux. -/
def Flux (t : 𝓡) (w : Site) (i : Side) (H : Rail) (x : 𝓡) :=
  flow w i H 0 x ⬝ᵥ rim t H 0 x ⨯₃ spine t H 0 x

omit [MovingLoop] [Wind] in
theorem regular_pin {H : Rail} (h : Regular H) (θ) : Regular (pin H θ) :=
  reg_coord (by fun_prop) h

variable [Params] [Room]

theorem regular_locus {H : Rail} (h : Regular H) (t) : Regular (locus t H) :=
  (regular_mer t).after (regular_pin h _)

theorem bar_dirDerivWithin {H : Rail} (h : Regular H) (t θ x) :
    dirDerivWithin univ 1 (bar t H θ) x = rev θ (dirDerivWithin univ 1 (locus t H) x) := by
  have e := cd_rev (HasRegularDerivAlongAt.const θ) (((regular_locus h t).atPoint (x := x)).cdat 1)
  unfold bar
  rw [e.eqn, mul_zero, zero_smul, add_zero]

theorem spine_rev {H : Rail} (h : Regular H) (t θ x) :
    spine t H θ x = rev θ ((g (t, x))⁻¹ • dirDerivWithin univ 1 (locus t H) x) := by
  rw [spine, bar_dirDerivWithin h, rev_smul]

theorem bar_derivatives {H : Rail} (h : Regular H) (t θ x) :
    let f := fun z : Coord => bar t H z.2 z.1
    (g (t, x))⁻¹ • dirDerivWithin univ (1, 0) f (x, θ) = spine t H θ x ∧
    dirDerivWithin univ (0, 1) f (x, θ) = rim t H θ x := by
  intro f
  have hf : Regular f := reg_rev (by fun_prop)
    ((regular_locus h _).after (f := Prod.fst) (by fun_prop))
  have k := hf.atPoint (x := (x, θ))
  rw [← k.dirDerivWithin_left, ← k.dirDerivWithin_right]
  exact ⟨rfl, (cd_revolve θ (locus t H x)).eqn⟩

omit [Params] [Room] in
theorem bar_zero (t) : (fun z : Coord => bar t 0 z.2 z.1) = surface t :=
  funext fun _ => world_zero ..

theorem spine_zero (t θ x) :
    spine t 0 θ x = along (t, x) θ := by
  rw [← (bar_derivatives (H := 0) (by exact RegularOn.const _) _ _ _).1, bar_zero,
    show ((1, 0) : Coord) = Xdir from rfl, surface_x]
  exact inv_smul_smul₀ (g_pos _).ne' _

theorem rim_zero (t θ x) : rim t 0 θ x = r (t, x) • az θ := by
  rw [← (bar_derivatives (H := 0) (by exact RegularOn.const _) _ _ _).2, bar_zero]
  exact surface_angle ..

theorem flux_zero (t w i x) :
    Flux t w i 0 x = r (t, x) * (water w i (coord (x, 0) 0) ⬝ᵥ face (t, x) 0) := by
  rw [Flux, rim_zero, spine_zero, map_smul, LinearMap.smul_apply, dotProduct_smul]; rfl

/-- Shallow graph over batch. -/
structure Ramp (b : Batch) (H : Heights) : Prop extends
    Spool b H (fun q => ‖r q‖) where
  size {u} : u.1 ∈ b.base → ‖H u‖ ≤ ‖r (tx u)‖ * shift

namespace Ramp
variable {b : Batch} {H : Heights} (h : Ramp b H) {p} (hp : p ∈ b.base)
include h hp

theorem wide (θ x) : Wide p.1 (pin (lane H p) θ x) := of_shift (h.size (u := (p, x)) hp)

omit [Wind] [Params] [Room] in
theorem slice_regular : Regular (lane H p) :=
  h.reg.comp (f := fun x => (p, x)) (by fun_prop) fun _ _ => ⟨hp, trivial⟩

omit h hp [Wind] [Params] [Room] in
theorem zero (b : Batch) : Ramp b 0 :=
  ⟨⟨RegularOn.const 0, fun _ _ => rfl, fun _ => (JetBound.const (0 : 𝓡)).mono (by simp)⟩,
    fun _ => by simpa using mul_nonneg (norm_nonneg _) shift_pos.le⟩

end Ramp

namespace Batch
omit [Wind] [Params] [Room]

/-- Domain of graph heights. -/
abbrev line (b : Batch) := b.base ×ˢ (@univ 𝓡)

omit [MovingLoop] in
theorem open_line (b : Batch) : IsOpen b.line := b.isOpen.prod isOpen_univ

variable {b : Batch} {u : Tag} (hu : u.1 ∈ b.base)
include hu

theorem tx_jet : PositiveOrderJetBound (b.cap u) tx u (MovingLoop.cap (tx u)) :=
  affJet tx (by intro _ _; unfold tx; jets; rfl) (.inl (cap_zero hu))
    fun d hd => ⟨time hu (d := d.1) hd.1, hd.2⟩

end Batch

/-- Evaluation in batch chart coordinates. -/
def post (H : Heights) (θ : 𝓡) (u : Tag) : Spot := (u.1, pin (lane H u.1) θ u.2)

namespace Ramp
variable {b : Batch} {H : Heights} (h : Ramp b H)
include h

omit [Wind] [Params] [Room] in
theorem post_reg (θ) : RegularOn (post H θ) b.line := by
  exact RegularOn.prod (by fun_prop) (reg_coord (by fun_prop) h.reg)

theorem maps (θ) : MapsTo (post H θ) b.line (Gap.wide b.base) :=
  fun _ hx => ⟨hx.1, h.wide hx.1 θ _⟩

omit [Wind] [Params] [Room] in
theorem post_jet (θ) {u} (hu : u.1 ∈ b.base) :
    PositiveOrderJetBound (b.cap u) (post H θ) u (b.tube (post H θ u)) := by
  let q (θ : 𝓡) (v : Tag × 𝓡) : Spot := (v.1.1, coord (v.1.2, θ) v.2)
  have hj : PositiveOrderJetBound (b.cap u ×ˢ {d | ‖d‖ ≤ ‖r (tx u)‖}) (q θ) (u, H u)
      (b.tube (post H θ u)) := by
    refine affJet (q 0) ?_ (.inr (Batch.tube_zero hu)) fun d hd =>
      ⟨hd.1.1, hd.1.2, show ‖(0 : 𝓡)‖ ≤ 1 by simp, hd.2⟩
    exact fun _ _ => HasRegularDerivAlongAt.id.fst.fst.prod
      (cd_coord (HasRegularDerivAlongAt.id.fst.snd.prod (.const θ)) HasRegularDerivAlongAt.id.snd)
  exact hj.comp (f := fun u => (u, H u))
    ((PositiveOrderJetBound.id (Batch.cap_zero hu) (Subset.refl _)).prod (h.jet hu).map)
    (by
      rintro a ⟨⟨ha, hb⟩, hc, hd, he⟩ b ⟨⟨ha', hb'⟩, hc', hd', he'⟩
      exact ⟨⟨um_add ha ha', um_add hb hb'⟩, um_add hc hc', um_add hd hd', um_add he he'⟩)

end Ramp

section
omit [Wind] [Params] [Room]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y]

/-- Derivative along reference arclength. -/
def step (t : 𝓡) (f : 𝓡 → Y) (x : 𝓡) :=
  (g (t, x))⁻¹ • dirDerivWithin univ 1 f x

/-- Derivative along reference arclength in families. -/
def up (f : Tag → Y) (u : Tag) := step u.1.1 (fun x => f (u.1, x)) u.2

variable {b : Batch} {f : Tag → Y}

theorem up_eq {u} (hf : RegularAt f u) :
    up f u = (g (tx u))⁻¹ • dirDerivWithin univ (0, 1) f u := by
  rw [up, step, (hf.dirDerivWithin_right 1 : dirDerivWithin univ 1 (fun x => f (u.1, x)) u.2 = _)]

variable [ModelVectorSpace Y Y₀]

theorem up_reg (hf : RegularOn f b.line) : RegularOn (up f) b.line := by
  have hg := regular_inv_g.after (S := b.line) (f := tx) (by unfold tx; fun_prop)
  exact (hg.smul (hf.dir (.const (0, 1)) b.open_line)).congr fun u hu =>
    up_eq (hf.regAt (b.open_line.mem_nhds hu))

/-- Arclength differentiation preserves jet bounds. -/
theorem up_jet {u A} (hu : u.1 ∈ b.base) (hf : JetBound (b.cap u) f u A) :
    JetBound (b.cap u) (up f) u A := by
  have hg := (g_pos (tx u)).ne'
  have hd : (g (tx u))⁻¹ • ((0, 1) : Tag) ∈ b.cap u := by
    constructor
    · simpa using Batch.zero hu
    · simp
  exact ((((jet_inv_g _).comp (Batch.tx_jet hu)).smul
    (hf.dirDerivWithin_of_smul_mem (inv_ne_zero hg) hd)).mono
      (by trop [one_le_g (tx u), hf.norm])).congr (hf.reg.eventually.mono fun _ => up_eq)

/-- Interpolate from local value bounds. -/
theorem up_bound (hr : RegularOn f b.line) {p x A B}
    (hp : p ∈ b.base) (hj : ∀ y, JetBound (b.cap (p, y)) f (p, y) B)
    (h : ∀ y, ‖y - x‖ < ‖g (p.1, x)‖⁻¹ → ‖f (p, y)‖ ≤ A) :
    ‖up f (p, x)‖ ≤ A := by
  let r := ‖g (p.1, x)‖⁻¹
  have hs : Regular (fun y => f (p, y)) :=
    hr.comp ((RegularOn.const _).prod .id) fun _ _ => ⟨hp, trivial⟩
  have hnear {y} (hy : y ∈ Metric.ball x r) : ‖y - x‖ < r := by rwa [← dist_eq_norm]
  have hb (y) (hy : y ∈ Metric.ball x r) : JetBound {d | ‖d‖ ≤ r} (fun y => f (p, y)) y B := by
    refine (hj y).right fun d hd => ⟨Batch.zero hp, ?_⟩
    rw [MovingLoop.norm_g_eq (p := (p.1, x)) (by simp) (hnear hy)]
    exact hd
  have hr : 0 < r := inv_pos.mpr (g_norm_pos _)
  have hn := hs.interp isOpen_univ (subset_univ _) (JetThick.ball x r).step hb
    (fun y hy => h y (hnear hy)) x (Metric.mem_ball_self hr)
  rw [up, step, ← dirDerivWithin_smul_dir]
  exact (hn.cd (by simp [r])).norm
end

end Geometry

/-!
## Traces in a batch
-/

variable [Scale] [MovingLoop] [Wind]

namespace Roll
variable (w : Sheet → Site) (i : Side) (H : Heights) (θ : 𝓡) (u : Tag)
-- Traces with batch parameters: bank, rim, potential, velocity, flux.
def rod := bar u.1.1 (lane H u.1) θ u.2
def loop := rim u.1.1 (lane H u.1) θ u.2
def phi := Psi (w u.1) i (lane H u.1) u.2
def velo := flow (w u.1) i (lane H u.1) θ u.2
def vol := Flux u.1.1 (w u.1) i (lane H u.1) u.2
end Roll
open Roll

variable [Params] [Room] {b : Batch} {H : Heights}

namespace Ramp
variable (h : Ramp b H) (θ : 𝓡)

include h

theorem locus_reg : RegularOn (fun u => MovingLoop.chart (tx u, H u)) b.line :=
  MovingLoop.regular_chart.after ((show RegularOn tx b.line by unfold tx; fun_prop).prod h.reg)

theorem locus_period {p} (hp : p ∈ b.base) (x) :
    locus p.1 (lane H p) (x + 1) = locus p.1 (lane H p) x := by
  change MovingLoop.Y (p.1, x + 1) + H (p, x + 1) • nu (p.1, x + 1) = _
  rw [show (p.1, x + 1) = (p.1, x) + (0, 1) by simp, period_Y, Room.period_nu, h.period hp]
  rfl

theorem rod_reg : RegularOn (rod H θ) b.line :=
  reg_rev (θ := fun _ => θ) (by fun_prop) h.locus_reg

theorem loop_reg : RegularOn (loop H θ) b.line :=
  h.locus_reg.fst.smul (.const _)

theorem rod_jet {u} (hu : u.1 ∈ b.base) :
    JetBound (b.cap u) (rod H θ) u 1 :=
  (Batch.world_jet (s := post H θ u) (h.maps θ ⟨hu, trivial⟩)).comp (h.post_jet θ hu)

theorem loop_jet {u} (hu : u.1 ∈ b.base) :
    JetBound (b.cap u) (loop H θ) u ‖r (tx u)‖ :=
  (((Batch.r_jet (s := post H θ u) (h.maps θ ⟨hu, trivial⟩)).comp
    (h.post_jet θ hu)).smul (.const (az θ))).mono
    (mul_le_of_le_one_right (norm_nonneg _) (az_norm θ))

theorem spine_period {p} (hp : p ∈ b.base) (x) :
    spine p.1 (lane H p) θ (x + 1) = spine p.1 (lane H p) θ x := by
  have e : (fun y => bar p.1 (lane H p) θ (y + 1)) = bar p.1 (lane H p) θ :=
    funext fun y => congrArg (rev θ) (h.locus_period hp y)
  rw [spine, spine, show (p.1, x + 1) = (p.1, x) +
    (0, 1) by simp, period_g, ← dirDerivWithin_comp_add_right, e]

theorem spine_bound {p} (hp : p ∈ b.base) (x) :
    ‖spine p.1 (lane H p) θ x‖ ≤ 1 :=
  (up_jet (u := (p, x)) hp (h.rod_jet θ hp)).norm

end Ramp

namespace Raw
variable {σ} {w} (h : Raw b σ w) (hh : Ramp b H) (i : Side)
include h hh

theorem velo_reg (θ) : RegularOn (velo w i H θ) b.line :=
  ((h.brine.branch i).reg.comp (hh.post_reg θ) (hh.maps θ)).snd

theorem velo_jet (θ) {u} (hu : u.1 ∈ b.base) :
    JetBound (b.cap u) (velo w i H θ) u (fee / ‖r (tx u)‖) :=
  (h.vel i (hh.maps θ (show u ∈ _ from ⟨hu, trivial⟩))).comp (hh.post_jet θ hu)

theorem flow_period {p} (hp : p ∈ b.base) (θ x) :
    (w p).2 i (pin (lane H p) θ (x + 1)) = (w p).2 i (pin (lane H p) θ x) := by
  refine h.brine.per i hp (hh.wide hp θ (x + 1)) (hh.wide hp θ x) ?_ (hh.period hp x)
  change Like 1 (x + 1, θ) (x, θ)
  simp [Like]

theorem psi_spool : Spool b (Roll.phi w i H) (fun q => phiCost q.1) where
  reg := ((h.brine.branch i).reg.comp (hh.post_reg 0) (hh.maps 0)).fst
  period hp x := congrArg Prod.fst (h.flow_period hh i hp 0 x)
  jet {u} hu := (h.phi i (hh.maps 0 (show u ∈ _ from ⟨hu, trivial⟩))).comp (hh.post_jet 0 hu)

theorem vol_spool : Spool b (vol w i H) (fun _ => fee) where
  reg := (h.velo_reg hh i 0).dot ((hh.loop_reg 0).cross (up_reg (hh.rod_reg 0)))
  period {p} hp x := by
    simp [vol, Flux, flow, water, h.flow_period hh i hp, rim, hh.locus_period hp,
      hh.spine_period 0 hp]
  jet {u} hu :=
    ((h.velo_jet hh i 0 (u := u) hu).dot
      ((hh.loop_jet 0 hu).cross (up_jet hu (hh.rod_jet 0 hu)))).mono
        (by trop [r_norm_pos (tx u), fee_pos])

variable {p} (hp : p ∈ b.base)
include hp

theorem phi_any (θ x) :
    ((w p).2 i (pin (lane H p) θ x)).1 = Psi (w p) i (lane H p) x := by
  obtain ⟨φ, y, k⟩ := h.spins hp i x _ (hh.wide hp 0 x)
  exact (congrArg Prod.fst (k θ)).trans (congrArg Prod.fst (k 0)).symm

theorem az_any (θ x) :
    flow (w p) i (lane H p) θ x ⬝ᵥ rim p.1 (lane H p) θ x = 0 := by
  rw [rim, dotProduct_smul, flow]
  have e : water (w p) i (pin (lane H p) θ x) ⬝ᵥ az θ = 0 :=
    h.water_az hp i (hh.wide hp θ x)
  rw [e, smul_zero]

/-- Flux density per reference arclength and azimuth; angle-independent. -/
theorem flux_any (θ x) :
    flow (w p) i (lane H p) θ x ⬝ᵥ rim p.1 (lane H p) θ x ⨯₃ spine p.1 (lane H p) θ x =
      Flux p.1 (w p) i (lane H p) x := by
  obtain ⟨φ, y, k⟩ := h.spins hp i x _ (hh.wide hp 0 x)
  have e α : flow (w p) i (lane H p) α x = rev α y := congrArg Prod.snd (k α)
  simp only [Flux, rim, e, map_smul, LinearMap.smul_apply, dotProduct_smul,
    spine_rev (hh.slice_regular hp), az_cross_rev, rev_dot]

theorem tangent_any (θ x) :
    flow (w p) i (lane H p) θ x ⬝ᵥ spine p.1 (lane H p) θ x =
      step p.1 (Psi (w p) i (lane H p)) x := by
  have e : (fun x => ((w p).2 i (pin (lane H p) θ x)).1) = Psi (w p) i (lane H p) :=
    funext (h.phi_any hh i hp θ)
  have d := ((regular_pin (hh.slice_regular hp) θ).atPoint (x := x)).cdat 1
  have hw := hh.wide hp θ x
  have c : RegularAt ((w p).2 i) _ := h.brine.reg b.isOpen hp i hw
  have cy := (c.fst.cdat _).comp d
  have cx := ((regular_world p.1).atPoint.cdat _).comp d
  change HasRegularDerivAlongAt x 1 (bar p.1 (lane H p) θ) _ at cx
  rw [spine, dotProduct_smul, step, ← e, cy.eqn, cx.eqn]
  exact congrArg _ ((h.brine.harm hp i hw).grad _).symm

/-- Uniform tangential bound, using potential estimate in neck
and velocity estimate in disk. -/
theorem tang_bound (x) :
    ‖step p.1 (Psi (w p) i (lane H p)) x‖ ≤ fee := by
  rcases lt_or_ge p.1 ChargingGeometry.join with hd | hn
  · have hz := (h.velo_jet hh i 0 (u := (p, x)) hp).norm
    rw [Room.r_disk (p := tx (p, x)) hd.le, div_one] at hz
    rw [← h.tangent_any hh i hp 0]
    exact (norm_dotProduct_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (hh.spine_bound 0 hp x)).trans hz)
  · have hz := (up_jet hp ((h.psi_spool hh i).jet (u := (p, x)) hp)).norm
    rwa [show phiCost (tx (p, x)).1 = fee from ite_eq_left hn] at hz

end Raw
end HarmonicTransfer.Cavity

end

end OAI.MathematicalPhysics.NavierStokes
