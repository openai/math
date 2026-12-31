module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DampingInCompactSpeedTransport
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketFieldsAndMoments
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPlay
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.FastRig


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Ride

/-- Input for a compact speed lane, as three triples.

* Old reduced axial velocity `b₀ = u₀−q`, angular `v₀`, density `m₀`
  (speed drift w₀ is taken zero).
* Old `Y₀, Z₀`, and area perturbation `dY` added to both.
* Forcing `fz, fa, fm` in the **difference** equations, axial, angular,
  continuity; fz, fa include negative pressure-change gradients.

Old density can include a feed grating oscillating upstream all
the way back. -/
abbrev Kit (R : Type) := (R × R × R) × (R × R × R) × (R × R × R)

/-- Output: changes in axial velocity, angular velocity, density.
The choice of drift w is automatic. -/
abbrev Run (R : Type) := R × R × R

variable {R : Type}

namespace Kit

abbrev b₀ (x : Kit R) := x.1.1
abbrev v₀ (x : Kit R) := x.1.2.1
abbrev m₀ (x : Kit R) := x.1.2.2

abbrev Y₀ (x : Kit R) := x.2.1.1
abbrev Z₀ (x : Kit R) := x.2.1.2.1
abbrev dY (x : Kit R) := x.2.1.2.2

abbrev fz (x : Kit R) := x.2.2.1
abbrev fa (x : Kit R) := x.2.2.2.1
abbrev fm (x : Kit R) := x.2.2.2.2

end Kit

namespace Run

abbrev du (r : Run R) := r.1
abbrev dv (r : Run R) := r.2.1
abbrev dm (r : Run R) := r.2.2

end Run

/-- Agreement criterion between two horizontal problems,
potentially weaker for the density than for the motion. -/
structure Kit.Rel (motion density : R → R → Prop) (x x' : Kit R) : Prop where
  b₀ : motion x.b₀ x'.b₀
  v₀ : motion x.v₀ x'.v₀
  m₀ : density x.m₀ x'.m₀
  Y₀ : motion x.Y₀ x'.Y₀
  Z₀ : motion x.Z₀ x'.Z₀
  dY : motion x.dY x'.dY
  fz : motion x.fz x'.fz
  fa : motion x.fa x'.fa
  fm : density x.fm x'.fm

@[mk_iff]
structure Run.Rel (motion density : R → R → Prop) (r r' : Run R) : Prop where
  du : motion r.du r'.du
  dv : motion r.dv r'.dv
  dm : density r.dm r'.dm

/-- Unary property on all fields. Same structure as relations. -/
abbrev Kit.All (P : R → Prop) (x : Kit R) :=
  Kit.Rel (fun f _ => P f) (fun f _ => P f) x x

abbrev Run.All (P : R → Prop) (r : Run R) :=
  Run.Rel (fun f _ => P f) (fun f _ => P f) r r

end HarmonicTransfer.Ride

/-!
## The riding equations
-/

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

namespace FastPack

variable [Scale]

fast_stage (Ride.Run Qpkt)
fast_stage (Ride.Kit Qpkt)
fast_stage (Ride.Run PhysQ)
fast_stage (Ride.Kit PhysQ)

end FastPack

namespace Ride

/-- The same riding equations will be used on packets and on physical fields. -/
class Grid (R : Type) [Zero R] where
  dt : R → R
  dz : R → R
  da : R → R
  dq : R → R
  speed : R
  pitch : R
  damp : R
  dt_zero : dt 0 = 0
  dz_zero : dz 0 = 0
  da_zero : da 0 = 0
  dq_zero : dq 0 = 0

namespace Grid

variable [Scale]

@[reducible] instance : Grid Qpkt where
  dt := Packet.dt
  dz := Packet.dz
  da := Packet.da
  dq := HarmonicTransfer.dq
  speed := Compact.speed
  pitch := Compact.pitch
  damp := Compact.damp
  dt_zero := map_zero _
  dz_zero := map_zero _
  da_zero := map_zero _
  dq_zero := map_zero _

@[simp] theorem dt_Qpkt : dt (R := Qpkt) = ⇑Packet.dt := rfl
@[simp] theorem dz_Qpkt : dz (R := Qpkt) = ⇑Packet.dz := rfl
@[simp] theorem da_Qpkt : da (R := Qpkt) = ⇑Packet.da := rfl
@[simp] theorem dq_Qpkt : dq (R := Qpkt) = ⇑HarmonicTransfer.dq := rfl
@[simp] theorem speed_Qpkt : speed (R := Qpkt) = Compact.speed := rfl
@[simp] theorem pitch_Qpkt : pitch (R := Qpkt) = Compact.pitch := rfl
@[simp] theorem damp_Qpkt : damp (R := Qpkt) = Compact.damp := rfl

@[reducible] instance : Grid PhysQ where
  dt := TrigonometricField.dt
  dz := TrigonometricField.dz
  da := PhysQ.da
  dq := PhysQ.dq
  speed := Packet.playQ Compact.speed
  pitch := Packet.playQ Compact.pitch
  damp := Packet.playQ Compact.damp
  dt_zero := map_zero _
  dz_zero := map_zero _
  da_zero := map_zero _
  dq_zero := map_zero _

@[simp] theorem dt_PhysQ : dt (R := PhysQ) = ⇑TrigonometricField.dt := rfl
@[simp] theorem dz_PhysQ : dz (R := PhysQ) = ⇑TrigonometricField.dz := rfl
@[simp] theorem da_PhysQ : da (R := PhysQ) = ⇑PhysQ.da := rfl
@[simp] theorem dq_PhysQ : dq (R := PhysQ) = ⇑PhysQ.dq := rfl
@[simp] theorem speed_PhysQ : speed (R := PhysQ) = Packet.playQ Compact.speed := rfl
@[simp] theorem pitch_PhysQ : pitch (R := PhysQ) = Packet.playQ Compact.pitch := rfl
@[simp] theorem damp_PhysQ : damp (R := PhysQ) = Packet.playQ Compact.damp := rfl

end Grid

namespace Kit

variable {R : Type} [CommRing R] [Grid R]
  (x : Kit R) (r : Run R)

def u₀ := Grid.speed (R := R) + x.b₀

def Y := x.Y₀ + x.dY
def Z := x.Z₀ + x.dY

def u := x.u₀ + r.du
def v := x.v₀ + r.dv
def m := x.m₀ + r.dm

/-- Our choice of speed drift. -/
def w (_x : Kit R) (r : Run R) :=
  Grid.damp (R := R) * (r.du + Grid.speed (R := R) * Grid.pitch (R := R) * r.dv)

def s₀ := 2 * x.Y₀ * x.v₀
/-- Angular momentum. -/
def s := 2 * x.Y * x.v r

/-- Old material derivative. -/
def D₀ (f : R) := Grid.dt f + x.u₀ * Grid.dz f + x.v₀ * Grid.da f

/-- Material derivative. -/
def D (f : R) := Grid.dt f + x.u r * Grid.dz f + x.v r * Grid.da f + x.w r * Grid.dq f

def H₀ := x.D₀ x.Z₀
def H := x.D r x.Z

def rr₀ :=
  Ring.inverse (2 * x.Y₀) * x.D₀ x.H₀ - (Ring.inverse (2 * x.Y₀) * x.H₀)^2 - x.v₀^2
/-- Radial coefficient: acceleration divided by radius in unmodified geometry. -/
def rr :=
  Ring.inverse (2 * x.Y) * x.D r (x.H r) - (Ring.inverse (2 * x.Y) * x.H r)^2 - (x.v r)^2

def cont₀ := Grid.dt x.m₀ + Grid.dz (x.m₀ * x.u₀) + Grid.da (x.m₀ * x.v₀)
def cont :=
  Grid.dt (x.m r) + Grid.dz (x.m r * x.u r) + Grid.da (x.m r * x.v r) + Grid.dq (x.m r * x.w r)

/-- Residual in horizontal momentum and continuity. -/
def residual : Run R :=
  (x.D r (x.u r) + x.rr r * Grid.dz x.Z - (x.D₀ x.u₀ + x.rr₀ * Grid.dz x.Z₀) - x.fz,
   x.D r (x.s r) + x.rr r * Grid.da x.Z - (x.D₀ x.s₀ + x.rr₀ * Grid.da x.Z₀) - x.fa,
   x.cont r - x.cont₀ - x.fm)

/-- No area change or sources. -/
def clear {R : Type} [Zero R] (x : Kit R) : Kit R := (x.1, (x.Y₀, x.Z₀, 0), 0)

omit [Grid R] in
theorem clear_Y : x.clear.Y = x.Y₀ := add_zero _

/-- Keeping the old solution gives zero residual. -/
theorem idle : x.clear.residual 0 = 0 ∧ x.clear.rr 0 = x.rr₀ := by
  suffices ∀ y : Kit R, y.dY = 0 → y.fz = 0 → y.fa = 0 → y.fm = 0 →
      y.residual 0 = 0 ∧ y.rr 0 = y.rr₀ from this _ rfl rfl rfl rfl
  intro y hy hz ha hm
  simp [residual, D, D₀, H, H₀, u, v, m, w, Y, Z, s, s₀, rr, rr₀, cont, cont₀,
    Run.du, Run.dv, Run.dm, hy, hz, ha, hm, Grid.dq_zero]

end Kit

/-! ### Free initial motion -/

/-- Horizontal derivative simplifications for speed. -/
class Grid.Straight (R : Type) [Zero R] [One R] [Grid R] : Prop where
  time : Grid.dt (Grid.speed (R := R)) = 0
  axis : Grid.dz (Grid.speed (R := R)) = 0
  angle : Grid.da (Grid.speed (R := R)) = 0
  slope : Grid.dq (Grid.speed (R := R)) = 1

/-- In the direct solver we start at free velocity and offset Z₀ = 0. -/
structure Free {R : Type} [Zero R] (x : Kit R) : Prop where
  rest : x.b₀ = 0
  still : x.v₀ = 0
  center : x.Z₀ = 0
  mass : x.fm = 0

namespace Free

open Kit Grid

variable {R : Type} [CommRing R] {x : Kit R} (h : Free x) (r : Run R)
include h

theorem v_eq : x.v r = r.dv := by rw [v, h.still, zero_add]
theorem Z_eq : x.Z = x.dY := by rw [Z, h.center, zero_add]

variable [Grid R]

theorem u₀_eq : x.u₀ = speed := by rw [u₀, h.rest, add_zero]
theorem u_eq : x.u r = speed + r.du := by rw [u, h.u₀_eq]

theorem rr₀_zero : x.rr₀ = 0 := by
  simp [Kit.rr₀, H₀, D₀, h.still, h.center, dt_zero, dz_zero, da_zero]

theorem angular :
    (x.residual r).dv = x.D r (x.s r) + x.rr r * da x.Z - x.fa := by
  simp [Run.dv, Kit.residual, D₀, s₀, h.still, h.center, dt_zero, dz_zero, da_zero]

theorem axial [Straight R] :
    (x.residual r).du = x.D r (x.u r) + x.rr r * dz x.Z - x.fz := by
  simp [Run.du, Kit.residual, D₀, h.u₀_eq, h.still, h.center, dz_zero,
    Straight.time, Straight.axis]

variable {r}

theorem azimuthal (he : x.residual r = 0) :
    x.D r (x.s r) + x.rr r * da x.Z = x.fa :=
  sub_eq_zero.mp ((h.angular r).symm.trans (congrArg Run.dv he))

theorem horizontal [Straight R] (he : x.residual r = 0) :
    x.D r (x.u r) + x.rr r * dz x.Z = x.fz :=
  sub_eq_zero.mp ((h.axial r).symm.trans (congrArg Run.du he))

theorem cont_eq (he : x.residual r = 0) : x.cont r = x.cont₀ := by
  have hm : x.cont r - x.cont₀ - x.fm = 0 := congrArg Run.dm he
  rwa [h.mass, sub_zero, sub_eq_zero] at hm

end Free

end Ride
end HarmonicTransfer

/-!
## Playing the riding equations

Play takes compact particles to physical fields and intertwines all
the dynamics. For `rr` this uses invertibility of twice the area.
-/

namespace HarmonicTransfer.Ride

open Analysis.AsymptoticField Packet
open scoped FastPack

variable [Scale]

def Run.play : Run Qpkt →L[𝓒] Run PhysQ :=
  (playQ.prodMap (playQ.prodMap playQ)).copy
    (fun r : Run Qpkt => (playQ r.du, playQ r.dv, playQ r.dm)) rfl

def Kit.play : Kit Qpkt →L[𝓒] Kit PhysQ :=
  (Run.play.prodMap (Run.play.prodMap Run.play)).copy
    (fun x : Kit Qpkt =>
      ((playQ x.b₀, playQ x.v₀, playQ x.m₀),
       (playQ x.Y₀, playQ x.Z₀, playQ x.dY),
       (playQ x.fz, playQ x.fa, playQ x.fm))) rfl

theorem Run.play_mk (du dv dm : Qpkt) :
    Run.play (du, dv, dm) = (playQ du, playQ dv, playQ dm) := rfl

namespace Kit

variable (x : Kit Qpkt) (r : Run Qpkt)

theorem play_Grid_dt (f : Qpkt) : playQ (Grid.dt f) = Grid.dt (playQ f) := playQ_dt f
theorem play_Grid_dz (f : Qpkt) : playQ (Grid.dz f) = Grid.dz (playQ f) := playQ_dz f
theorem play_Grid_da (f : Qpkt) : playQ (Grid.da f) = Grid.da (playQ f) := playQ_da f
theorem play_Grid_dq (f : Qpkt) : playQ (Grid.dq f) = Grid.dq (playQ f) :=
  deckQ.play_pd (v := (0, 1)) rfl rfl rfl f

theorem playQ_two : playQ 2 = 2 :=
  map_ofNat deckQ.playAlg 2

theorem playQ_add (f g : Qpkt) :
    playQ (f + g) = playQ f + playQ g := playQ.map_add _ _

theorem playQ_sub (f g : Qpkt) :
    playQ (f - g) = playQ f - playQ g := playQ.map_sub _ _

theorem play_u₀ : playQ x.u₀ = (play x).u₀ :=
  playQ_add _ _

theorem play_Y : playQ x.Y = (play x).Y :=
  playQ_add _ _

theorem play_Z : playQ x.Z = (play x).Z :=
  playQ_add _ _

theorem play_u : playQ (x.u r) = (play x).u (Run.play r) := by
  exact (playQ_add x.u₀ r.du).trans (congrArg (· + _) (play_u₀ x))

theorem play_v : playQ (x.v r) = (play x).v (Run.play r) :=
  playQ_add _ _

theorem play_m : playQ (x.m r) = (play x).m (Run.play r) :=
  playQ_add _ _

theorem playQ_mul (f g : Qpkt) :
    playQ (f * g) = playQ f * playQ g := deckQ.play_mul _ _

theorem play_w : playQ (x.w r) = (play x).w (Run.play r) := by
  simp only [w, playQ_mul, playQ_add]
  rfl

theorem play_s₀ : playQ x.s₀ = (play x).s₀ := by
  simp only [s₀, playQ_mul, playQ_two]
  rfl

theorem play_s : playQ (x.s r) = (play x).s (Run.play r) := by
  simp only [s, playQ_mul, playQ_two, play_Y, play_v]

theorem play_D₀ (f : Qpkt) :
    playQ (x.D₀ f) = (play x).D₀ (playQ f) := by
  simp only [D₀, playQ_add, playQ_mul, play_u₀, play_Grid_dt, play_Grid_dz, play_Grid_da]
  rfl

theorem play_D (f : Qpkt) :
    playQ (x.D r f) = (play x).D (Run.play r) (playQ f) := by
  simp only [D, playQ_add, playQ_mul, play_u, play_v, play_w,
    play_Grid_dt, play_Grid_dz, play_Grid_da, play_Grid_dq]

theorem play_H₀ : playQ x.H₀ = (play x).H₀ :=
  play_D₀ x _

theorem play_H : playQ (x.H r) = (play x).H (Run.play r) := by
  simp only [H, play_D, play_Z]

theorem playQ_sq (f : Qpkt) :
    playQ (f ^ 2) = playQ f ^ 2 := deckQ.play_pow _ _

theorem playQ_inv {f : Qpkt} (h : IsUnit f) :
    playQ (Ring.inverse f) = Ring.inverse (playQ f) :=
  deckQ.play_inverse h

theorem play_rr₀ (h₀ : IsUnit (2 * x.Y₀)) :
    playQ x.rr₀ = (play x).rr₀ := by
  simp only [rr₀, playQ_sub, playQ_mul, playQ_sq, playQ_inv h₀, playQ_two,
    play_D₀, play_H₀]
  rfl

theorem play_rr (h : IsUnit (2 * x.Y)) :
    playQ (x.rr r) = (play x).rr (Run.play r) := by
  simp only [rr, playQ_sub, playQ_mul, playQ_sq, playQ_inv h, playQ_two,
    play_D, play_H, play_Y, play_v]

theorem play_cont₀ : playQ x.cont₀ = (play x).cont₀ := by
  simp only [cont₀, playQ_add, play_Grid_dt, play_Grid_dz, play_Grid_da, playQ_mul, play_u₀]
  rfl

theorem play_cont : playQ (x.cont r) = (play x).cont (Run.play r) := by
  simp only [cont, playQ_add, play_Grid_dt, play_Grid_dz, play_Grid_da, play_Grid_dq,
    playQ_mul, play_u, play_v, play_w, play_m]

theorem play_residual (h₀ : IsUnit (2 * x.Y₀)) (h : IsUnit (2 * x.Y)) :
    Run.play (x.residual r) = (play x).residual (Run.play r) := by
  simp only [residual, Run.play_mk, playQ_sub, playQ_add, playQ_mul,
    play_rr₀ x h₀, play_rr x r h, play_D₀, play_D, play_cont₀, play_cont,
    play_u, play_u₀, play_s, play_s₀, play_Grid_dz, play_Grid_da, play_Z]
  rfl

end Kit

theorem Free.play {x : Kit Qpkt} (h : Free x) : Free (Kit.play x) :=
  let van {f} (hf : f = 0) : playQ f = 0 := by rw [hf, map_zero]
  ⟨van h.rest, van h.still, van h.center, van h.mass⟩

instance : Grid.Straight Qpkt :=
  ⟨Compact.dt_speed, Compact.dz_speed, Compact.da_speed, Compact.dq_speed⟩

instance : Grid.Straight PhysQ where
  angle := by
    rw [Grid.speed_PhysQ, ← Kit.play_Grid_da, Grid.da_Qpkt, Compact.da_speed, map_zero]
  slope := by
    rw [Grid.speed_PhysQ, ← Kit.play_Grid_dq, Grid.dq_Qpkt, Compact.dq_speed]
    exact deckQ.play_one
  time := by
    rw [Grid.speed_PhysQ, ← Kit.play_Grid_dt, Grid.dt_Qpkt, Compact.dt_speed, map_zero]
  axis := by
    rw [Grid.speed_PhysQ, ← Kit.play_Grid_dz, Grid.dz_Qpkt, Compact.dz_speed, map_zero]

end HarmonicTransfer.Ride

/-!
## Rigid analyticity of the riding expressions

Operating either on packets or on physical fields.
-/

namespace HarmonicTransfer.Ride

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

class RigGrid (R : Type) [NormedAddCommGroup R] [Grid R]
    [NormedSpace 𝓡 R] : Prop where
  dt {s : Set R} : RigOn Grid.dt s
  dz {s : Set R} : RigOn Grid.dz s
  da {s : Set R} : RigOn Grid.da s
  dq {s : Set R} : RigOn Grid.dq s

instance : RigGrid Qpkt where
  dt {_} := Asymptotic.RigOn.pmap RigOn.id _
  dz {_} := Asymptotic.RigOn.pmap RigOn.id _
  da {_} := Asymptotic.RigOn.pmap RigOn.id _
  dq {_} := Asymptotic.RigOn.pmap RigOn.id _

instance : RigGrid PhysQ where
  dt {_} := rigOn_cclm _
  dz {_} := rigOn_cclm _
  da {_} := rigOn_cclm _
  dq {_} := rigOn_cclm _

namespace Kit

variable {R : Type} [NormedCommRing R] [NormedAlgebra 𝓡 R]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {s : Set E} {x : E → Kit R} {r : E → Run R} {f : E → R}

theorem rig_Y (hx : RigOn x s) : RigOn (fun t => (x t).Y) s :=
  hx.snd.fst.fst.add hx.snd.fst.snd.snd

theorem rig_Z (hx : RigOn x s) : RigOn (fun t => (x t).Z) s :=
  hx.snd.fst.snd.fst.add hx.snd.fst.snd.snd

theorem rig_v (hx : RigOn x s) (hr : RigOn r s) :
    RigOn (fun t => (x t).v (r t)) s :=
  hx.fst.snd.fst.add hr.snd.fst

theorem rig_m (hx : RigOn x s) (hr : RigOn r s) :
    RigOn (fun t => (x t).m (r t)) s :=
  hx.fst.snd.snd.add hr.snd.snd

variable [Grid R]

theorem rig_u₀ (hx : RigOn x s) : RigOn (fun t => (x t).u₀) s :=
  (RigOn.const _).add hx.fst.fst

theorem rig_u (hx : RigOn x s) (hr : RigOn r s) :
    RigOn (fun t => (x t).u (r t)) s :=
  (rig_u₀ hx).add hr.fst

theorem rig_w (_hx : RigOn x s) (hr : RigOn r s) :
    RigOn (fun t => (x t).w (r t)) s :=
  (RigOn.const _).mul (hr.fst.add ((RigOn.const _).mul hr.snd.fst))

variable [RigGrid R]

theorem rig_D₀ (hx : RigOn x s) (hf : RigOn f s) :
    RigOn (fun t => (x t).D₀ (f t)) s :=
  ((RigGrid.dt.comp_image hf).add ((rig_u₀ hx).mul (RigGrid.dz.comp_image hf))).add
    (hx.fst.snd.fst.mul (RigGrid.da.comp_image hf))

theorem rig_H₀ (hx : RigOn x s) :
    RigOn (fun t => (x t).H₀) s :=
  rig_D₀ hx hx.snd.fst.snd.fst

theorem rig_D (hx : RigOn x s) (hr : RigOn r s) (hf : RigOn f s) :
    RigOn (fun t => (x t).D (r t) (f t)) s :=
  (((RigGrid.dt.comp_image hf).add ((rig_u hx hr).mul (RigGrid.dz.comp_image hf))).add
    ((rig_v hx hr).mul (RigGrid.da.comp_image hf))).add
    ((rig_w hx hr).mul (RigGrid.dq.comp_image hf))

theorem rig_H (hx : RigOn x s) (hr : RigOn r s) :
    RigOn (fun t => (x t).H (r t)) s :=
  rig_D hx hr (rig_Z hx)

variable [IsUltrametricDist R] [CompleteSpace R]

theorem rig_rr₀ (hx : RigOn x s)
    (hy : ∀ t ∈ s, ‖2 * (x t).Y₀ - 1‖ < 1) :
    RigOn (fun t => (x t).rr₀) s := by
  have h := ((RigOn.const 2).mul hx.snd.fst.fst).inverse hy
  exact ((h.mul (rig_D₀ hx (rig_H₀ hx))).sub
    ((h.mul (rig_H₀ hx)).pow 2)).sub (hx.fst.snd.fst.pow 2)

theorem rig_rr (hx : RigOn x s) (hr : RigOn r s)
    (hy : ∀ t ∈ s, ‖2 * (x t).Y - 1‖ < 1) :
    RigOn (fun t => (x t).rr (r t)) s := by
  have h := ((RigOn.const 2).mul (rig_Y hx)).inverse hy
  exact ((h.mul (rig_D hx hr (rig_H hx hr))).sub
    ((h.mul (rig_H hx hr)).pow 2)).sub ((rig_v hx hr).pow 2)

end Kit
end HarmonicTransfer.Ride

end

end OAI.MathematicalPhysics.NavierStokes
