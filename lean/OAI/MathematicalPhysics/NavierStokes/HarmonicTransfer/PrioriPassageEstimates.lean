module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.IdealElasticResponse
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HamiltonJacobi.WideInvRay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Analysis.AsymptoticField HarmonicTransfer.Packet Set
open scoped HarmonicTransfer.FastPack Pointwise
open Real (exp)

namespace HarmonicTransfer.ElasticDrive.Pad.Sharp

/-!
## Input

`Admissible` demands macro regularity, very crude initial estimates on
the Duo finite differences, and good control of the dry narrow field, of
the geometry and of the forces.
-/

section
variable [Scale]

/-- Cost of sweeping through an axial zone. -/
def span (z : 𝓡) := max ‖B‖ (min (‖emissionTimescale‖ * ‖P‖) ‖z‖)

/-- Weighted amplitude cost on the patch around axial coordinate `z`. -/
abbrev Local (f : Qpkt) (z : 𝓡) (k : ℝ) :=
  WOver f tWeight (ZPatch z) (.const k)

abbrev Bound (f : Qpkt) (k : ℝ) :=
  WOver f tWeight univ (.const k)

/-- Axial momentum residual. -/
def axial (Y : Qpkt) (r : Run) :=
  r.along r.u + r.rr Y * dz Y

/-- Angular momentum residual. -/
def angular (Y : Qpkt) (r : Run) :=
  r.along (2 * Y * r.v) + r.rr Y * da Y

/-- Continuity residual. -/
def cont (r : Run) :=
  P⁻¹ • dt r.m + dz (r.m * r.u) + da (r.m * r.v)

/-- Dry-side data. In particular angular velocity vanishes in the wake. -/
structure Narrow (Y : Qpkt) (r : Run) : Prop where
  base : Bnd .narrow univ (2 * Y - 1) (exp (-0.38))
  u : Bnd .narrow univ r.u 1
  v : Bnd .narrow univ r.v (exp (-0.45))
  m : Bnd .narrow univ r.m 1
  silent : Silent r.v
  outside : ∀ x ∈ qSlab.dom, ‖B‖ < ‖Frame.z x‖ → ev x r.v = 0

/-- Near-free speed and basis for sweeps; only needed in the nontrivial challenge. -/
structure Fast (r : Run) : Prop where
  speed : Bound (r.u - Q) (Real.exp (-0.45))
  chart : HamiltonJacobi.Charted (P • r.u, P • r.v)

variable [Challenge]

abbrev ur (r : Duo Run) := fun w => (r w).u
abbrev vr (r : Duo Run) := fun w => (r w).v
abbrev mr (r : Duo Run) := fun w => (r w).m

abbrev crude : ℝ := exp 1e30

/-- Mismatch starts silently, and has a (very crude) initial bound. -/
structure Rough (f : Duo Qpkt) : Prop where
  diff : Bnd .wide univ (duoDiff f) crude
  silent : Silent (duoDiff f)

/-- Local force price (on mismatch only). -/
structure Forced (z : 𝓡) (Y : Duo Qpkt) (r : Duo Run) (c : ℝ) : Prop where
  axial : Local (duoDiff (fun w => axial (Y w) (r w))) z c
  angular : Local (duoDiff (fun w => angular (Y w) (r w))) z c

abbrev Forces (Y : Duo Qpkt) (r : Duo Run) (cost : ℝ) :=
  ∀ z, Forced z Y r (cost / span z ^ 2)

structure Admissible (Y : Duo Qpkt) (r : Duo Run) : Prop where
  dry : Narrow (Y .dry) (r .dry)
  fast : World.dry ≠ .wet → Fast (r .dry)
  Y_diff : Bnd .wide univ (duoDiff Y) (exp 5)
  u : Rough (ur r)
  v : Rough (vr r)
  m : Rough (mr r)
  cont : cont (r .wet) = cont (r .dry)
  forces : Forces Y r (exp 13)

/-!
## Output
-/

/-- Normalized pressure load (before population factor); cf. `Run.load` in `ElasticDrive.IdealElasticResponse`. -/
def load (Y : Duo Qpkt) (r : Duo Run) : Duo Qpkt :=
  fun w => (r w).m * (r w).rr (Y w)

/-- Main results: despite potentially large angular-divergence effect on the
mass in a long wake, mean axial flux stays bounded and the pressure load decays. -/
structure Summary (Y : Duo Qpkt) (r : Duo Run) : Prop where
  m (z) : DWOver (mr r) tWeight (ZPatch z) (.const (exp 50 * span z))
  flux : DWOver (fun w => mean ((r w).m * (r w).u)) tWeight univ (.const (Real.exp 60))
  load (z) : DWOver (load Y r) tWeight (ZPatch z) (.const (Real.exp 60 / span z))

def face (s : Set 𝓡) : Set HamiltonJacobi.StripPoint :=
  {x | x.1.2 ∈ s}

/-- Small-signal region (near face of ideal pad). -/
def Quiet (s : Set 𝓡) (Y : Duo Qpkt) : Prop :=
  ∃ Y₀ : Qpkt, Macro .narrow Y₀ ∧ dt Y₀ = 0 ∧ dz Y₀ = 0 ∧ da Y₀ = 0 ∧
    DWOver (fun w => Y w - Y₀) tWeight (face s) (.const (Real.exp (-0.007 * Ex.H)))

end

/-!
## Finer control with small slopes

When geometry is even flatter (the case of the cap), we want a
finer-grained result for velocities and mass.
-/

variable [Scale]

/-- Slope profile. -/
def shape (p q : ℝ) (z : 𝓡) := min (p / span z) q

/-- Default slope allowance. -/
def slope (z : 𝓡) := exp (-0.08) / span z

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] [Frame X] {b : Tile X} in
/-- Normalized time derivative. -/
abbrev ds (f : Packet b) := P⁻¹ • dt f

variable [Challenge]

/-- Price on the slopes of `Y`. We ask that angular velocity and force mismatch
be appropriately small too. The tiny floor on the price means we don't try to resolve
features as small as `duoGap`. -/
structure Shallow (Y : Duo Qpkt) (r : Duo Run) (z : 𝓡) (s : ℝ) : Prop where
  slopeZ : Local (dz (Y .dry)) z s
  slopeA : Local (da (Y .dry)) z s
  slopeT : Local (ds (Y .dry)) z s
  swirl : Local (r .dry).v z s
  forced : Forced z Y r (exp 14 * s / span z)
  slow : s ≤ slope z
  floor : exp (-4 * Ex.P) ≤ s

/-- Output when `Shallow` holds at price `shape p q`. -/
structure Accuracy (Y : Duo Qpkt) (r : Duo Run) (p q : ℝ) : Prop where
  u : DBnd univ (ur r) 1 (Real.exp 25 * q)
  v : DBnd univ (vr r) 1 (Real.exp 25 * q)
  m (z) : DBnd (ZPatch z) (mr r) 1 (Real.exp 40 * max p (q * span z))
  rr (z) : DBnd (ZPatch z) (fun w => (r w).rr (Y w))
    (Real.exp 2 * shape p q z / span z) (Real.exp 28 / span z)

theorem Forced.le {Y r z c d} (h : Forced z Y r c) (e : c ≤ d) : Forced z Y r d :=
  ⟨h.axial.le e, h.angular.le e⟩

end

/-!
## Patch rates in terms of the sweep span

How much differentiation costs a macro packet locally.
-/

theorem span_low (z) : ‖B‖ ≤ span z := le_max_left ..

theorem span_pos (z) : 0 < span z := Zone.bp'.trans_le (span_low z)

abbrev dryRate (z : 𝓡) := Real.exp 0.281 / span z

def broadRate (z : 𝓡) := min ‖K‖ (Real.exp 2 / span z)

private theorem zRate_dry (z : 𝓡) : zRate .narrow z ≤ dryRate z := by
  cost_le

private theorem zRate_wet (z : 𝓡) : zRate .wide z ≤ Real.exp 2 / span z := by
  rw [zRate, Width.zNum]
  split <;> cost_le

end HarmonicTransfer.ElasticDrive.Pad.Sharp

namespace HarmonicTransfer.Packet

open Analysis.AsymptoticField Set ElasticDrive.Pad.Sharp
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X]
  [NormedSpace 𝓡 X] [Frame X] {b : Tile X}
  {f : Packet b} {w : Width} {R : Set X} {c d : ℝ} {z : 𝓡}

namespace Bnd

theorem copy (hf : Bnd w R f c) {g : Packet b} (hm : Macro w g)
    (h : ∀ x ∈ b.dom, x ∈ R → ev x g = ev x f) : Bnd w R g c :=
  ⟨hm, fun x hx hr i => by
    rw [← ev_apply, h x hx hr]
    exact hf.bound x hx hr i⟩

theorem of_zero (hm : Macro w f)
    (h : ∀ x ∈ b.dom, x ∈ R → ev x f = 0) : Bnd w R f 0 :=
  zero.copy hm fun x hx hr => by rw [h x hx hr, map_zero]

variable [Panel b]

theorem nonneg_patch (hf : Bnd w (ZPatch z) f c) : 0 ≤ c := by
  obtain ⟨x, hx⟩ := b.nonempty
  have hr : Frame.setZ x z ∈ ZPatch z := by simp [ZPatch]
  exact (hf.bound _ (Panel.setZ_dom hx) hr).nonneg.1

theorem da_dry (hf : Bnd .narrow (ZPatch z) f c) :
    Bnd .narrow (ZPatch z) (Packet.da f) (dryRate z * c) := by
  rcases lt_or_ge ‖B‖ ‖z‖ with hz | hz
  · have h := of_zero (R := ZPatch z) hf.macro.da fun _ hx hr =>
      hf.macro.core.da_far hx (far_lt hr hz)
    exact h.le (by cost_le [hf.nonneg_patch])
  · exact hf.da.le (by cost_le [hf.nonneg_patch, hz])

theorem dz_dry (hf : Bnd .narrow (ZPatch z) f c) :
    Bnd .narrow (ZPatch z) (Packet.dz f) (dryRate z * c) := by
  rcases lt_or_ge ‖B‖ ‖z‖ with hz | hz
  · exact ⟨hf.macro.dz, hf.bound.dz_rate_far hf.macro hz (zRate_dry _)⟩
  · exact hf.dz.le (by cost_le [hf.nonneg_patch, hz])

theorem ds_dry (hf : Bnd .narrow (ZPatch z) f c) :
    Bnd .narrow (ZPatch z) (ds f) (dryRate z * c) := by
  rcases lt_or_ge ‖B‖ ‖z‖ with hz | hz
  · have h : Bnd .narrow (ZPatch z) (Packet.dt f) (Width.narrow.tRate * c) :=
      ⟨hf.macro.dt, hf.bound.dt_far hf.macro hz⟩
    exact (h.smul P⁻¹).le (by cost_le [hf.nonneg_patch])
  · exact (hf.dt.smul P⁻¹).le (by cost_le [hf.nonneg_patch, hz])

theorem ds_patch (hf : Bnd w (ZPatch z) f c) :
    Bnd w (ZPatch z) (ds f) (broadRate z * c) :=
  (hf.dt.smul P⁻¹).le (by cost_le [hf.nonneg_patch])

theorem dz_patch (hf : Bnd w (ZPatch z) f c) :
    Bnd w (ZPatch z) (Packet.dz f) (broadRate z * c) := by
  suffices h : Bnd w (ZPatch z) (Packet.dz f) ((Real.exp 2 / span z) * c) from
    (hf.dz.min h).le (by cost_le [hf.nonneg_patch])
  rcases lt_or_ge ‖B‖ ‖z‖ with hz | hz
  · exact ⟨hf.macro.dz, hf.bound.dz_rate_far hf.macro hz
      ((zRate_le_wide w z).trans (zRate_wet _))⟩
  · exact hf.dz.le (by cost_le [hf.nonneg_patch, hz])

end Bnd

variable [Challenge]

section
variable {f : Duo (Packet b)} {u : X → Wt} {A : Cost}

omit [Frame X] in
theorem DWOver.cover (h : ∀ x ∈ R, ∃ T, x ∈ T ∧ DWOver f u T A) :
    DWOver f u R A := by
  constructor
  · intro w x hx hr
    obtain ⟨_, ht, hh⟩ := h x hr
    exact hh.all w x hx ht
  · intro x hx hr
    obtain ⟨_, ht, hh⟩ := h x hr
    exact hh.diff x hx ht

theorem DWOver.gather (h : ∀ x ∈ R, DWOver f u (ZPatch (Frame.z x)) A) :
    DWOver f u R A :=
  cover fun x hx => ⟨_, mem_zPatch_self x, h x hx⟩

end

theorem duoDiff_ds (f : Duo (Packet b)) :
    duoDiff (fun w => ds (f w)) = ds (duoDiff f) :=
  (duoDiff_smul P⁻¹ (fun w => dt (f w))).trans (by rw [duoDiff_mapC])

variable [Panel b]

theorem DBnd.ds_patch {f : Duo (Packet b)} (hf : DBnd (ZPatch z) f c d) :
    DBnd (ZPatch z) (fun w => ds (f w)) (broadRate z * c) (broadRate z * d) :=
  ⟨hf.dry.ds_patch, hf.wet.ds_patch, (duoDiff_ds f).symm ▸ hf.diff.ds_patch⟩

theorem DBnd.dz_patch {f : Duo (Packet b)} (hf : DBnd (ZPatch z) f c d) :
    DBnd (ZPatch z) (fun w => Packet.dz (f w)) (broadRate z * c) (broadRate z * d) :=
  ⟨hf.dry.dz_patch, hf.wet.dz_patch, (duoDiff_mapC Packet.dz f).symm ▸ hf.diff.dz_patch⟩

end HarmonicTransfer.Packet

/-!
## Basic bounds available on the lane

Including the uniform slope price and velocity gradients.
-/

namespace HarmonicTransfer.ElasticDrive.Pad.Sharp

variable [Scale]

/-- Cost of spatial gradients of velocity. -/
def shear (z : 𝓡) := exp (-0.16) / span z

theorem free : Bnd .narrow univ Q 1 :=
  (profile_Q.base.toBase.pale Q_norm).bnd

namespace Narrow

variable {Y : Qpkt} {r : Run}

theorem y (h : Narrow Y r) : Bnd .narrow univ Y 1 :=
  Bnd.of_twice <| sub_add_cancel (2 * Y) 1 ▸ (h.base.add .one).le (by tfast)

theorem no_swirl (h : Narrow Y r) {z} (hz : ‖B‖ < ‖z‖) :
    Bnd .narrow (ZPatch z) r.v 0 :=
  .of_zero h.v.macro fun x hx hr => h.outside x hx (far_lt hr hz)

theorem v_decay (h : Narrow Y r) (z) : Bnd .narrow (ZPatch z) r.v (slope z) := by
  rcases lt_or_ge ‖B‖ ‖z‖ with hz | hz
  · exact (h.no_swirl hz).le (by cost_le)
  · exact (h.v.loc _).le (by cost_le [hz])

/-- The stronger bound on dry speed correction available with `Fast`. -/
theorem fast (h : Narrow Y r) (hf : Fast r) :
    Bnd .narrow univ (r.u - Q) (exp (-0.45)) :=
  ⟨h.u.macro.sub free.macro, hf.speed⟩

end Narrow

variable [Challenge] {Y : Duo Qpkt} {r : Duo Run}

/-- Normalized specific angular momentum. -/
abbrev ang (Y : Duo Qpkt) (r : Duo Run) :=
  fun w => 2 * Y w * (r w).v

structure Gradient (z : 𝓡) (f : Duo Qpkt) : Prop where
  dz (w : World) : Local (dz (f w)) z (shear z)
  da (w : World) : Local (da (f w)) z (shear z)

private theorem gradient {f} (h : DBnd univ f (exp (-0.45)) crude) (z) :
    Gradient z f := by
  have h := h.loc (ZPatch z)
  have he : dryRate z * exp (-0.45) ≤ shear z := by cost_le
  constructor
  · exact fun w => ((h.dz.sharpen (h.dry.dz_dry.le he) (by cost_le)).all w).bound
  · exact fun w => ((h.da.sharpen (h.dry.da_dry.le he) (by cost_le)).all w).bound

namespace Admissible

theorem crude_u (h : Admissible Y r) : DBnd univ (ur r) 1 crude :=
  DBnd.of_diff h.dry.u h.u.diff (by tfast)

theorem crude_v (h : Admissible Y r) : DBnd univ (vr r) (exp (-0.45)) crude :=
  DBnd.of_diff h.dry.v h.v.diff (by tfast)

theorem crude_m (h : Admissible Y r) : DBnd univ (mr r) 1 crude :=
  DBnd.of_diff h.dry.m h.m.diff (by tfast)

theorem area (h : Admissible Y r) : DBnd univ Y 1 (exp 5) :=
  DBnd.of_diff h.dry.y h.Y_diff (by tfast)

theorem near (h : Admissible Y r) (w) : ‖2 * Y w - 1‖ < 1 :=
  let h' := (h.area.twice.sub .one).sharpen h.dry.base (by tfast)
  (h'.all w).norm.trans_lt (by tfast)

theorem recip (h : Admissible Y r) :
    DBnd univ (fun w => Ring.inverse (2 * Y w)) 1 (exp 5) :=
  h.area.twice.inverse h.near

theorem crude_ang (h : Admissible Y r) : DBnd univ (ang Y r) (exp (-0.45)) crude :=
  (h.area.twice.mul h.crude_v).le (by tfast) (by tfast)

theorem grad_v (h : Admissible Y r) (z) : Gradient z (vr r) :=
  gradient h.crude_v z

theorem grad_ang (h : Admissible Y r) (z) : Gradient z (ang Y r) :=
  gradient h.crude_ang z

theorem grad_u (h : Admissible Y r) (hf : Fast (r .dry)) (z) : Gradient z (ur r) := by
  have hu : DBnd univ (fun w => ur r w - Q) (exp (-0.45)) crude :=
    ((h.crude_u.sub (.const free)).le (c' := 1) (by tfast) (by tfast)).sharpen
      (h.dry.fast hf) (by tfast)
  have h' := gradient hu z
  constructor
  · intro w
    simpa only [map_sub, profile_Q.dz, sub_zero] using h'.dz w
  · intro w
    simpa only [map_sub, profile_Q.sole.da_eq, sub_zero] using h'.da w

/-- Even the basic hypotheses place us in a shallow regime. -/
theorem defaultShape (h : Admissible Y r) (z) :
    Shallow Y r z (shape (exp (-0.08)) 1 z) := by
  rw [shape, min_eq_left (by cost_le)]
  -- Differentiate the sharper-price packet 2Y-1.
  have h₀ := h.dry.base.loc (ZPatch z)
  have ht := h₀.ds_dry
  have hz := h₀.dz_dry
  have ha := h₀.da_dry
  rw [ds, dt, map_sub, pd_one, sub_zero, two_mul, map_add, smul_add, ← two_mul] at ht
  rw [dz, map_sub, pd_one, sub_zero, two_mul, map_add, ← two_mul] at hz
  rw [map_sub, da_one, sub_zero, two_mul, map_add, ← two_mul] at ha
  have he : dryRate z * exp (-0.38) ≤ slope z := by cost_le
  exact ⟨(hz.of_twice.le he).bound, (ha.of_twice.le he).bound, (ht.of_twice.le he).bound,
    (h.dry.v_decay z).bound, (h.forces z).le (by cost_le), le_rfl, by cost_le⟩

end Admissible

/-!
## Pointwise heating estimate

This is the local part of the velocity boot. Suppose a bound on the
horizontal velocity difference; estimate the feedback into the
radial acceleration (load), then improve the bound strictly at the
level of the momentum source for the sweep.
-/

structure Speed (r : Duo Run) (z : 𝓡) (b : ℝ) : Prop where
  u : Local (duoDiff (ur r)) z b
  v : Local (duoDiff (vr r)) z b

/-- Situation at the patch: price `s` for the slope, price `b` for
the velocity difference. -/
structure Heating (Y : Duo Qpkt) (r : Duo Run) (z : 𝓡) (s b : ℝ) : Prop
    extends Admissible Y r, Shallow Y r z s where
  paid : exp 25 * s ≤ b
  speed : Speed r z b

abbrev path (r : Duo Run) (f : Duo Qpkt) := fun w => (r w).along (f w)

abbrev rr (Y : Duo Qpkt) (r : Duo Run) := fun w => (r w).rr (Y w)

variable {z : 𝓡} {s b : ℝ}

namespace Heating
variable (h : Heating Y r z s b)
include h

theorem uVel : DBnd (ZPatch z) (ur r) 1 b :=
  let hu := h.toAdmissible.crude_u.loc (ZPatch z)
  ⟨hu.dry, hu.wet, hu.diff.macro, h.speed.u⟩

theorem nns : 0 ≤ s := (Real.exp_pos _).le.trans h.floor

theorem nonneg : 0 ≤ b := h.uVel.diff.nonneg_patch

theorem vVel : DBnd (ZPatch z) (vr r) s b :=
  let hv := h.toAdmissible.crude_v.loc (ZPatch z)
  let hv' := hv.sharpen ⟨hv.dry.macro, h.swirl⟩ (by cost_le [h.floor])
  ⟨hv'.dry, hv'.wet, hv'.diff.macro, h.speed.v⟩

theorem areaZ :
    DBnd (ZPatch z) (fun w => dz (Y w)) s (broadRate z * exp 5) :=
  let hy := (h.toAdmissible.area.loc (ZPatch z)).dz_patch
  hy.sharpen ⟨hy.dry.macro, h.slopeZ⟩ (by cost_le [h.floor])

theorem areaT :
    DBnd (ZPatch z) (fun w => ds (Y w)) s (broadRate z * exp 5) :=
  let hy := (h.toAdmissible.area.loc (ZPatch z)).ds_patch
  hy.sharpen ⟨hy.dry.macro, h.slopeT⟩ (by cost_le [h.floor])

theorem areaA :
    DBnd (ZPatch z) (fun w => da (Y w)) s (exp 5) :=
  let hy := (h.toAdmissible.area.loc (ZPatch z)).da
  hy.sharpen ⟨hy.dry.macro, h.slopeA⟩ (by cost_le [h.floor])

theorem first :
    DBnd (ZPatch z) (path r Y) s (max (exp 7 / span z) (b * s)) :=
  ((h.areaT.add (h.uVel.mul h.areaZ)).add (h.vVel.mul h.areaA)).le
    (by cost_le (atoms := [span z]) [span_low z, h.nns, h.slow])
    (by cost_le (atoms := [span z]) [span_low z, h.nns, h.slow, h.nonneg])

theorem second :
    DBnd (ZPatch z) (path r (path r Y))
      (exp 2 * s / span z)
      (max (exp 8) (exp 0.06 * b) / span z) :=
  let hp := h.first
  ((hp.ds_patch.add (h.uVel.mul hp.dz_patch)).add (h.vVel.mul hp.da)).le
    (by cost_le (atoms := [span z]) [span_low z, h.nns, h.slow])
    (by cost_le (atoms := [span z]) [span_low z, h.nns, h.slow, h.nonneg])

theorem radial :
    DBnd (ZPatch z) (rr Y r)
      (exp 2 * s / span z)
      (max (exp 8) (exp 0.06 * b) / span z) :=
  let hi := h.toAdmissible.recip.loc (ZPatch z)
  (((h.second.mul hi).sub (h.first.mul hi).square).sub h.vVel.square).le
    (by cost_le (atoms := [span z]) [span_low z, h.nns, h.slow])
    (by cost_le (atoms := [span z]) [span_low z, h.nns, h.slow, h.nonneg])

end Heating

private theorem flip_diff {X : Type*} [CommRing X] [Algebra 𝓡 X] (f g : Duo X) :
    duoDiff (f * g) = f .dry * duoDiff g + duoDiff f * g .wet := by
  rw [mul_comm, duoDiff_mul, mul_comm (f .dry), mul_comm (g .wet)]

private theorem path_diff (r : Duo Run) (f : Duo Qpkt) :
    duoDiff (path r f) = (r .dry).along (duoDiff f) +
      (duoDiff (ur r) * dz (f .wet) + duoDiff (vr r) * da (f .wet)) := by
  change duoDiff ((fun w => ds (f w)) + ur r * (fun w => dz (f w)) +
    vr r * (fun w => da (f w))) = _
  rw [duoDiff_add, duoDiff_add, duoDiff_ds, flip_diff, flip_diff,
      duoDiff_mapC, duoDiff_mapC, ← add_assoc (ds _), add_add_add_comm]
  rfl

/-- Strict factor for improving the boot. -/
abbrev gain : ℝ := exp (-0.04)

namespace Heating
variable (h : Heating Y r z s b)
include h

/-- A component of `∇Y` times radial acceleration. -/
private theorem pressure {f : Duo Qpkt}
    (hf : DBnd (ZPatch z) f s (exp 6)) :
    Local (duoDiff (rr Y r * f)) z (gain * b / span z) :=
  ((h.radial.mul hf).diff.le
    (by cost_le (atoms := [span z]) [span_low z, h.nns, h.slow, h.nonneg, h.paid])).bound

private theorem response {f p : Duo Qpkt}
    (hf : Gradient z f) (hp : DBnd (ZPatch z) p s (exp 6))
    (he : Local (duoDiff (path r f + rr Y r * p)) z (gain * b / span z)) :
    Local ((r .dry).along (duoDiff f)) z (gain * b / span z) := by
  rw [duoDiff_add, path_diff] at he
  have ht := he.sub_same (h.pressure hp)
  rw [add_sub_cancel_right] at ht
  have hc : Cost.const b * .const (shear z) ≤ .const (gain * b / span z) := by
    cost_le (atoms := [span z]) [span_low z, h.nonneg]
  have ha := ht.sub_same (((h.speed.u.mul (hf.dz .wet)).mono hc).add_same
      ((h.speed.v.mul (hf.da .wet)).mono hc))
  rwa [add_sub_cancel_right] at ha

/-- Improved price at the level of sources for the sweep. -/
theorem improve (hf : Fast (r .dry)) :
    Local ((r .dry).along (duoDiff (ur r))) z (gain * b / span z) ∧
    Local ((r .dry).along (duoDiff (ang Y r))) z (gain * b / span z) :=
  let he := h.forced.le (d := gain * b / span z)
    (by cost_le (atoms := [span z]) [span_low z, h.nns, h.nonneg, h.paid])
  ⟨h.response (h.toAdmissible.grad_u hf z)
    (h.areaZ.le le_rfl (by cost_le)) he.axial,
   h.response (h.toAdmissible.grad_ang z)
    (h.areaA.le le_rfl (by tfast)) he.angular⟩

end Heating

theorem Admissible.recover (h : Admissible Y r) (w) :
    Ring.inverse (2 * Y w) * ang Y r w = vr r w := by
  rw [ang, ← mul_assoc, Ring.inverse_mul_cancel _ (near_unit (h.near w)), one_mul]

theorem Heating.recover (h : Heating Y r z s b)
    (ha : Local (duoDiff (ang Y r)) z (gain * b)) :
    Local (duoDiff (vr r)) z (gain * b) := by
  have hy := (h.toAdmissible.area.twice.loc _).mul h.vVel
  have hy' : DBnd (ZPatch z) (ang Y r) (1 * s) (gain * b) :=
    ⟨hy.dry, hy.wet, hy.diff.macro, ha⟩
  rw [← show _ = vr r from funext h.toAdmissible.recover]
  exact (((h.toAdmissible.recip.loc _).mul hy').diff.le
    (by cost_le [h.nonneg, h.nns, h.paid])).bound

end HarmonicTransfer.ElasticDrive.Pad.Sharp

end

end OAI.MathematicalPhysics.NavierStokes
