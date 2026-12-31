module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingleStressBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Safety
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingleStress.ConstructionOfChargedPrelude
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Forge
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.Local
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Arithmetic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Incident.IncidentProfiles
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.CalculusInLayerCoordinates


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.SingleStress

open Analysis.AsymptoticField LayerCharging FiberEquations Set Filter
open scoped FastPack Fast Topology Matrix

/-!
## Vorticity in a display of the charging reel

A display allows us to read the determinant, tangent to the deformed
sheet, total velocity and physical vorticity from the packets. All
we need (besides regularity) is that it gets the point values right,
with germ agreement in a virtual cell. Only the spatial germ is
needed; this avoids hypotheses on regularity with respect to the
stress parameter for samples.

For the vorticity transfer (`CurlLaw`, Paper II A6) we first express
the spatial derivatives via formal derivatives of the meridian packets.
This reduces the curl component formula to the previously established
covariant velocity identities. The other assertions follow more directly
from our sector analysis.
-/

section
variable [Scale] [Params] [FarApart]

open ChamberSolution (Spot)
open MovingLoop (rev)

/-! ### Reading spots in a virtual cell -/

/-- The point in a virtual cell selected by a pin. -/
structure Seat where
  p : StripGridPoint
  s : Spot
  ok : seat p s ∈ mike.dom

namespace Seat

variable (a : Seat)
abbrev test : Test := ⟨a.p.block, a.p.strip, 0, _, a.ok⟩
abbrev val := a.test.val
abbrev θ := a.s.2 1

abbrev pitch := InteriorSeam.pitch a.p.strip
abbrev along (x : AsymptoticVector3) : Spot := (a.s.1, x)
abbrev path (x : AsymptoticVector3) := seat a.p (a.along x)
abbrev wavePair (u v : Volume) (x) := (a.test.fn u x, a.test.fn v x)

lemma cd_path (d) :
    HasRegularDerivAlongAt a.s.2 d a.path (((0, d 0), 0), a.pitch⁻¹ * d 2) :=
  (((HasRegularDerivAlongAt.const a.s.1.1).prod
    (HasRegularDerivAlongAt.id.apply 0)).prod (.const a.p.y)).prod
    ((ChamberSolution.cd_localQ a.p _ _).comp (HasRegularDerivAlongAt.id.apply 2))

lemma path_ok : ∀ᶠ x in 𝓝 a.s.2, a.path x ∈ mike.dom :=
  (a.cd_path 0).reg.diff.continuousAt (mike.isOpen.mem_nhds a.ok)

abbrev move (x) (ok : a.path x ∈ mike.dom) : Seat := ⟨a.p, a.along x, ok⟩
lemma wave_move (x ok u v) :
    a.wavePair u v (a.path x) = ((a.move x ok).val u, (a.move x ok).val v) := rfl

/-- The spatial germ of the physical field at the seat
as read off from two cylindrical components. -/
def Replays (F : Spot → AsymptoticVector3) (u v : Volume) : Prop :=
  RegularAt F a.s ∧ ∀ᶠ x in 𝓝 a.s.2,
    F (a.along x) = rev (x 1) (a.wavePair u v (a.path x))

namespace Replays

variable {a} {F : Spot → AsymptoticVector3} {u v} (h : a.Replays F u v)
include h

lemma value : F a.s = rev a.θ (a.val u, a.val v) := h.2.self_of_nhds

lemma direction {d w} (p : HasRegularDerivAlongAt a.s.2 d a.path w) {q}
    (j : HasRegularDerivAlongAt a.test.x w (a.wavePair u v) q) :
    dirDerivWithin univ (0, d) F a.s =
      rev a.θ q + (a.val u * d 1) • Cavity.az a.θ := by
  have k : HasRegularDerivAlongAt a.s.2 d a.along (0, d) :=
    (HasRegularDerivAlongAt.const _).prod HasRegularDerivAlongAt.id
  exact (k.after F h.1).eqn.symm.trans ((dirDerivWithin_congr_near h.2 d).trans
    (Cavity.cd_rev (HasRegularDerivAlongAt.id.apply 1)
      (HasRegularDerivAlongAt.comp (f := a.path) j p)).eqn)

lemma dirDerivWithin_x :
    dirDerivWithin univ (PhysicalLayer.ax 0) F a.s = rev a.θ (a.val (dx u), a.val (dx v)) := by
  have p : HasRegularDerivAlongAt a.s.2 (asymptoticUnitVec 0) a.path Frame.ez :=
    (a.cd_path _).of_eq (by simp [asymptoticUnitVec]; rfl)
  simpa [PhysicalLayer.ax, asymptoticUnitVec] using h.direction p
    ((a.test.cd _ u).prod (a.test.cd _ v))

lemma dirDerivWithin_a :
    dirDerivWithin univ (PhysicalLayer.ax 1) F a.s = a.val u • Cavity.az a.θ := by
  have p : HasRegularDerivAlongAt a.s.2 (asymptoticUnitVec 1) a.path 0 :=
    (a.cd_path _).of_eq (by simp [asymptoticUnitVec])
  have j : HasRegularDerivAlongAt a.test.x 0 (a.wavePair u v) 0 :=
    ⟨((a.test.cd 0 u).prod (a.test.cd _ v)).reg, dirDerivWithin_zero_dir ..⟩
  simpa [Cavity.rev_zero, PhysicalLayer.ax, asymptoticUnitVec] using h.direction p j

lemma dirDerivWithin_q :
    dirDerivWithin univ (PhysicalLayer.ax 2) F a.s =
      a.pitch⁻¹ • rev a.θ (a.val (dq u), a.val (dq v)) := by
  have p : HasRegularDerivAlongAt a.s.2
    (asymptoticUnitVec 2) a.path (a.pitch⁻¹ • ((0, 1) : PlainPt)) :=
    (a.cd_path _).of_eq (by simp [asymptoticUnitVec])
  have r := (a.test.cd (0, 1) u).prod (a.test.cd (0, 1) v)
  have j : HasRegularDerivAlongAt a.test.x (a.pitch⁻¹ • ((0, 1) : PlainPt)) (a.wavePair u v)
      (a.pitch⁻¹ • (a.val (dq u), a.val (dq v))) :=
    ⟨r.reg, by rw [dirDerivWithin_smul_dir]; exact congrArg _ r.eqn⟩
  rw [PhysicalLayer.ax, h.direction p j, Cavity.rev_smul]
  simp [asymptoticUnitVec]

end Replays

/-! #### Reading vorticity

If we thus replay velocity F and position G, we can read
the vorticity two-form. In seat coordinates we call this
the wedge, and in chamber coordinates its one relevant
component is the curl.
-/

def wedge (F G : Spot → AsymptoticVector3) (i j : Fin 3) :=
  dirDerivWithin univ (PhysicalLayer.ax i) F a.s ⬝ᵥ dirDerivWithin univ (PhysicalLayer.ax j) G a.s -
    dirDerivWithin univ (PhysicalLayer.ax j) F a.s ⬝ᵥ dirDerivWithin univ (PhysicalLayer.ax i) G a.s

lemma longitudinal {F G u v f g} (h : a.Replays F u v) (k : a.Replays G f g) (i j) :
    a.wedge F G i j = a.wedge F G 2 0 * lon i j := by
  have e₁ : a.wedge F G 1 0 = 0 := by
    rw [wedge, h.dirDerivWithin_a, k.dirDerivWithin_x,
      h.dirDerivWithin_x, k.dirDerivWithin_a, dotProduct_comm]
    simp [dotProduct_smul, Cavity.rev_dot_az]
  have e₂ : a.wedge F G 1 2 = 0 := by
    rw [wedge, h.dirDerivWithin_a, k.dirDerivWithin_q,
      h.dirDerivWithin_q, k.dirDerivWithin_a, dotProduct_comm]
    simp [smul_dotProduct, dotProduct_smul, Cavity.rev_dot_az]
  have diag i : a.wedge F G i i = 0 := sub_self _
  have flip i j : a.wedge F G i j = -a.wedge F G j i := (neg_sub ..).symm
  fin_cases i <;> fin_cases j <;> simp [lon, diag, e₁, e₂]
  · rw [flip, e₁, neg_zero]
  · exact flip _ _
  · rw [flip, e₂, neg_zero]

def curl (u v f g : Volume) :=
  dq u * dx f + dq v * dx g - (dx u * dq f + dx v * dq g)

lemma wedge_read {F G u v f g} (h : a.Replays F u v) (k : a.Replays G f g)
    (ru : star u = u) (rv : star v = v) (rf : star f = f) (rg : star g = g) :
    a.wedge F G 2 0 = a.pitch⁻¹ * a.val (curl u v f g) := by
  have read {x} (e : star x = x) (d) := a.test.reads (real_pd d e)
  rw [wedge, h.dirDerivWithin_q, k.dirDerivWithin_x, h.dirDerivWithin_x,
    k.dirDerivWithin_q, smul_dotProduct, dotProduct_smul,
    Cavity.rev_dot, Cavity.rev_dot, smul_eq_mul, smul_eq_mul, ← mul_sub]
  exact congrArg (a.pitch⁻¹ * ·)
    ((((read ru _).mul (read rf _)).add ((read rv _).mul (read rg _))).sub
      (((read ru _).mul (read rf _)).add ((read rv _).mul (read rg _)))).val.symm

end Seat

/-! ### A seat and its fields in the chamber -/

-- We fix one solver context here.
wvariable FarApart MovingLoop.Room EngineLaw EngineSpec LayerCharging.Finale
  BankGood SkylineLaw ProtocolLaw PlayPrice MalletLaw
  MeterLaw Cavity.RefGood

omit [MovingLoop.Room] [EngineLaw] [Play] [Riff] [EngineSpec] [Layout] [Skyline]
  [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood]
  [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.RefGood] in
lemma cell_tie (l) (b i s) : ((pic l).cell b i s).w i = asymptoticUnitVec 1 := by
  change ChamberSolution.stretch i ![value b i s 0, value b i s 1, value b i s 0] = _
  rw [value_zero, value_one]
  ext j
  fin_cases j <;> simp [ChamberSolution.stretch, InteriorSeam.stretch, asymptoticUnitVec]

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
  [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma Seat.level_val (a : Seat) (f) :
    level a.p a.s (f a.p.block a.p.strip) = a.val f :=
  congrArg cre (eval_zero _ _)

/-- The trial displays our picture at the seat. -/
structure Shown (a : Seat) (f : ChamberSolution.Reel)
    (l : Load) (T : PhysicalLayer.Trial) : Prop where
  pin : f.AtPin ChamberSolution.charge T a.p a.s
  slide : f a.s.1.2 = pic l

namespace Shown
variable {a : Seat} {f : ChamberSolution.Reel} {l : Load}
  {T : PhysicalLayer.Trial} (h : Shown a f l T)
include h

section

omit [MovingLoop.Room] [EngineLaw] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.RefGood]

lemma patch : f.patch a.p a.s = (SingleStress.patch l).via a.val := by
  rw [ChamberSolution.Reel.patch, h.slide]
  change (SingleStress.patch l).via _ = _
  exact congrArg _ (funext a.level_val)

lemma velocity : T.V a.s = rev a.θ (a.val (V l).r, a.val (V l).z) := by
  apply ChamberSolution.cyl_inj (ChamberSolution.node a.s).a
  rw [h.pin.V, h.patch, show (ChamberSolution.node a.s).a = a.θ from rfl, Trip.cyl_rev]
  change (V l).via a.val = _
  exact Prod.ext rfl (Prod.ext rfl ((congrArg a.val (V_a l)).trans Test.Reads.zero.val))

lemma angular : T.w a.s = asymptoticUnitVec 1 := by
  rw [h.pin.w, ChamberSolution.Reel.patch, h.slide]
  exact cell_tie ..

end

end Shown

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Protocol] [BankJump]
  [EngineLaw] [Meter] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma Seat.read (a : Seat) (l) (o) :
    (site l a.p a.s).read (o (site l a.p a.s).reel) = a.val (SingleStress.read l o) :=
  a.level_val (SingleStress.read l o)

omit [MovingLoop.Room] [Protocol] [BankJump] [EngineLaw] [Meter] [Play] [Riff] [EngineSpec]
  [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood]
  [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma Seat.line (a : Seat) (l) :
    (site l a.p a.s).vector = a.test.line l := by
  rw [FreeFlightSignal.Site.vector, a.read l Reel.y, a.read l Reel.z]
  rfl

namespace Take

variable {slow red : Bool} {l : Load} (t : Take slow red l)
include t

omit [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [Cavity.RefGood] in
lemma position {a : Seat} {T f} (e : Shown a f l T) :
    T.Y a.s = rev a.θ (a.val (r l), a.val (z l)) := by
  rw [e.pin.Y, ChamberSolution.Reel.place, e.patch]
  change ChamberSolution.charge.place _ (a.val (h l)) = _
  rw [Seat.val, (t.height _).val, (t.pos_r _).val, (t.pos_z _).val]
  rfl

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw]
  [PlayPrice] [MalletLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma pos_vec (a : Seat) :
    (a.val (r l), a.val (z l)) =
      MovingLoop.chartY (foot a.s, level a.p a.s (hear l a.p (·.y))) := by
  rw [Seat.val, (t.pos_r _).val, (t.pos_z _).val]
  change _ = MovingLoop.chartY (_, level _ _ (area l a.p.block a.p.strip))
  rw [a.level_val]
  rfl

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
  [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma tangent_vec (a : Seat) :
    (a.val (dx (r l)), a.val (dx (z l))) = (SingleStress.site l a.p a.s).tangent := by
  rw [Seat.val, (t.dx_position _).1.val, (t.dx_position _).2.val,
    FreeFlightSignal.Site.tangent, a.line]
  rfl

omit [ProtocolLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma velocity_vec (a : Seat) (h : 13 / 20 ≤ a.s.1.1) :
    (a.val (V l).r, a.val (V l).z) = (SingleStress.site l a.p a.s).vel := by
  have e : ChargingGeometry.calm - ChargingGeometry.budget < a.test.base.1 :=
    ChargingGeometry.after_calm
      ((show ChargingGeometry.calm ≤ 13/20 by norm_num [ChargingGeometry.calm]).trans h)
  have pause : MovingLoop.Paused _ _ := Or.inr (Or.inr ⟨e, e⟩)
  have v : MovingLoop.vstar (a.test.arg l) = 0 := MovingLoop.pause_vstar pause _ _
  rw [Seat.val, (t.velocity _).1.val, (t.velocity _).2.val,
    Prod.mk.eta, Test.imposed, pause.rest.u, zero_add,
    Test.induced, (t.reads_slide _).val, v, sub_zero,
    FreeFlightSignal.Site.vel, a.line, a.read l Reel.v, a.read l Reel.g, a.read l Reel.y]
  rfl

omit [ProtocolLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma curl_slot (a : Seat) :
    a.pitch⁻¹ * a.val (Seat.curl (V l).r (V l).z (r l) (z l)) =
      MovingLoop.g (foot a.s) * slope l a.p a.s := by
  rw [Seat.curl, t.curl,
    show SingleStress.momentum l = ink metric * shear l from rfl, density_dq]
  rw [Seat.val, (a.test.metric.mul (t.reads_d _ rec_shear _)).val,
    ← Seat.val, ← a.level_val, pd_apply]
  rw [mul_left_comm, slope, div_eq_inv_mul]
  rfl

/-! ### Vorticity in a display -/

omit [ProtocolLaw] [Cavity.RefGood] in
lemma formula_of {a : Seat} {T f} (e : Shown a f l T)
    (Y : a.Replays T.Y (r l) (z l)) (vel : a.Replays T.V (V l).r (V l).z) :
    Formula l T a.p a.s where
  Y := by rw [Y.value, t.pos_vec]
  J := by
    rw [e.pin.J, e.patch]
    change -a.val (m l) = -(_ * level _ _ (width l a.p.block a.p.strip))
    rw [a.level_val]
    exact congrArg Neg.neg (a.test.metric.mul (t.reads _ rec_width)).val
  dY := by rw [Y.dirDerivWithin_x, t.tangent_vec]
  vel h := by rw [vel.value, t.velocity_vec a h]
  spin := by rw [Y.dirDerivWithin_a, Y.value, swivel_rev]
  angular := e.angular
  curl i j := by
    change a.wedge T.V T.Y i j = _
    rw [a.longitudinal vel Y i j,
      a.wedge_read vel Y (rec_Vr.lift t).real (rec_Vz.lift t).real
        (rec_r.lift t).real (rec_z.lift t).real, t.curl_slot]

omit [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [Cavity.RefGood] in
lemma replays {T : PhysicalLayer.Trial} {a : Seat} {f : ChamberSolution.Reel}
    (h : PhysicalLayer.Interior T) (hs : a.s ∈ T.full)
    (ep : ∀ᶠ s in 𝓝 a.s, f.AtPin ChamberSolution.charge T a.p s) (ef : f a.s.1.2 = pic l) :
    a.Replays T.Y (r l) (z l) ∧ a.Replays T.V (V l).r (V l).z := by
  have lim : Tendsto a.along (𝓝 a.s.2) (𝓝 a.s) := tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨⟨h.reg hs, ?_⟩, ⟨h.VAt hs, ?_⟩⟩
  all_goals
    filter_upwards [lim.eventually ep, a.path_ok] with x pin ok
    let b : Seat := a.move x ok
    have pin : Shown b f l T := ⟨pin, ef⟩
    rw [a.wave_move x ok]
  · exact t.position pin
  · exact pin.velocity

end Take

omit [ProtocolLaw] [Cavity.RefGood] in
theorem curlLaw : CurlLaw where
  formula v h d hs ef c :=
    let t : Take _ _ _ := perform_lit v
    let r := t.replays (a := ⟨_, _, to_mike (seat_ok d hs c)⟩) h hs (d.pin hs c) ef
    t.formula_of ⟨(d.pin hs c).self_of_nhds, ef⟩ r.1 r.2

end

public theorem charge :
    WStep (FarApart MovingLoop.Room EngineLaw EngineSpec LayerCharging.Finale
      BankGood SkylineLaw ProtocolLaw PlayPrice MalletLaw
      MeterLaw Cavity.RefGood)
      (EulerLaw : CurlLaw) := by
  apply Eventually.of_forall
  intros
  exact ⟨law, curlLaw⟩

/-!
## Rolling out the prelude

We give the input for generic unrolling (`ChamberSolution.Yarn.Good`). Besides
the prelude and its reel already established, we need:

* axisymmetry and agreement near seams (here throughout charging);
* geometry of the moved reference frame: fitting the new width
  compares cell height with inner bank in the disk phase, and in
  the neck uses a small fraction of the local radius;
* the restored vacuum.

Next: project a physical trial. While the output of the unrolling
already gives most verification (equations and estimates), we
still need:

1. agreement with the banks (re-reading total velocity),
2. the irrotational collars at faces. In fact we check irrotationality
   at all “night” points using our curl identity and vanishing of
   the through-derivative of the momentum.

We also enter some elementary symmetries in the record.
-/

section

variable [Scale] [par : Params] [FarApart]

open ChamberSolution (first sites loose Node Site Spot base)
open ChamberSolution (node probe Yarn Morning swivel Night)
open PhysicalLayer (Trial)
open Cavity ThroughLayer

/-! ### Frame and incident -/

section
variable [MovingLoop] [MovingLoop.Wind]

omit [FarApart] in
lemma charge_regular [MovingLoop.Room] : Regular ChamberSolution.charge.wall :=
  MovingLoop.regular_Y.prod MovingLoop.Room.regular_nu

omit [FarApart] in
lemma charge_jac [MovingLoop.Room] {n : Node} {h}
    (m : (n.1, h) ∈ MovingLoop.heightTube) : 0 < ChamberSolution.charge.jac n h := by
  have p := MovingLoop.pos_dirDerivWithin_areaY m
  rw [MovingLoop.dirDerivWithin_areaY] at p
  exact (div_pos_iff_of_pos_right (MovingLoop.g_pos _)).mp p

variable [MovingLoop.Room]

lemma charge_jet (x) :
    JetBound {d | ‖d‖ ≤ Real.exp (-par.B 240)}
      ChamberSolution.charge.wall x ChamberSolution.fare := by
  refine (((MovingLoop.Room.jet_Y x).prod (MovingLoop.Room.jet_nu x)).mono_set ?_).mono (by trop [])
  intro d hd
  change ‖d‖ ≤ _ at hd
  constructor
  · exact (norm_fst_le d).trans (hd.trans (by trop []))
  · exact (norm_snd_le d).trans
      (hd.trans (by trop [MovingLoop.Room.g_upper x, MovingLoop.one_le_g x]))

def sky : Gap.Water := fun s =>
  (MovingLoop.potential (s.1.1, s.2), cgrad univ (fun y => MovingLoop.potential (s.1.1, y)) s.2)

omit [FarApart] in
lemma fluid (S) : Gap.Fluid Prod.snd S sky where
  reg := by
    have g := MovingLoop.Room.regular_potential.mono (subset_univ (univ ×ˢ univ))
    have v := Incident.regularOn_vel (φ := Function.curry MovingLoop.potential) g
    exact (g.prod v).comp (RegularOn.id.fst.fst.prod RegularOn.id.snd) (fun _ _ => ⟨trivial, trivial⟩)
  harm {p x} _ := by
    have g : RegularAt (fun y => MovingLoop.potential (p.1, y)) x :=
      (MovingLoop.Room.regular_potential.regAt univ_mem).comp ((RegularAt.const _).prod RegularAt.id)
    exact Incident.PairAt.harmonic ⟨g, rfl, g.cdiv_cgrad.trans (MovingLoop.Room.lap_potential _ _)⟩

end

open InteriorSeam (setQ)

section

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] {H : Gap.Offset} {V : Gap.Vacuum}
variable (d : Gap.Drift (base first) V H)
include d

/-- Fitting some height into the moved tube. Use two estimates:
the shift relative to local radius (for the neck only), and the
thickness bound giving the height above the inner bank. -/
lemma fits {p} (hp : p ∈ base first) (z h)
    (small : ‖H (p, z.1)‖ ≤ ‖MovingLoop.r (p.1, z.1)‖ * scalePowerNorm (-0.84))
    (thin : ‖MovingLoop.r (p.1, z.1)‖ * ‖h - H (p, z.1)‖ ≤
      MovingLoop.weight (p.1, z.1) * LayerCharging.thin) :
    |h - Gap.tie H (p, z)| < Gap.width (p.1, z.1) := by
  have w := Gap.width_pos (p.1, z.1)
  apply col_abs_lt w.le
  have wp := norm_pos_iff.mpr w.ne'
  rw [Gap.norm_width] at wp ⊢
  have l : ‖Slot.rStar‖ ≤ ‖MovingLoop.r (p.1, z.1)‖ := MovingLoop.Room.r_lower _
  rcases le_total p.1 ChargingGeometry.join with e|e
  · rw [Gap.tie_disk e]
    trop [l, thin, wp]
  · rw [Gap.tie_neck first_window d hp e, sub_zero]
    trop [l, thin, small, MovingLoop.neck_weight (p := (p.1, z.1)) e, wp]

end

/-! ### Input to generic unrolling -/

-- We fix one solver context here.
wvariable FarApart MovingLoop.Room EngineLaw EngineSpec LayerCharging.Finale
  BankGood SkylineLaw ProtocolLaw PlayPrice MalletLaw
  MeterLaw RefGood Choir.Law
  PagesTheory DriftLaw
  HarpOK TuneOK PedalLaw

attribute [local instance] prelude

def yarn (g : Prompt) : Yarn where
  I := first
  run := ⟨ChamberSolution.open_first.isOpen, ChamberSolution.ord_first⟩
  start := ChargingGeometry.entry
  start_mem := ChamberSolution.entry_first
  f := record g
  F := ChamberSolution.charge
  C := Gap.moved (base first) (record g).offset
  ext := restored g
  R := 1
  k := id
  K := first
  cost := ChamberSolution.fare

namespace Session
variable {g : Prompt} (e : Session g)
include e

lemma narrow {s} (m : s ∈ (yarn g).C.tube) : ‖s.2 2‖ < ‖MovingLoop.r (node s).1‖ :=
  Gap.wide_lt (Gap.moved_sub first_window e.drift m)

lemma jac {s : Spot} {h} (m : setQ s h ∈ (yarn g).C.tube) :
    0 < ChamberSolution.charge.jac (node s) h :=
  charge_jac (e.narrow m)

lemma tube (k) {s} (m : s ∈ (yarn g).room k) :
    setQ s ((record g).patch k s).h ∈ (yarn g).C.tube := by
  have hp : s.1 ∈ base first := m.1
  have c := e.take (ChamberSolution.disk_loose hp.2)
  have hs : probe k s ∈ sites hours.dom := ⟨first_dom hp.1, k.y_mem, m.2⟩
  let T := balcony k.block k.strip hs
  have off : (record g).offset (s.1, s.2 0) =
      Cavity.rise (perform (load g s.1.2)).offer .inner T.base :=
    c.exact.rim_height .inner (n := (T.base, 0)) hs.1
  refine ⟨hp, fits e.drift hp (Gap.label s.2) ((record g).patch k s).h ?_ ?_⟩
  · change ‖(record g).offset (s.1, s.2 0)‖ ≤ _
    rw [off]
    exact (RefGood.match_bank c.offer_valid T.skin.1 .inner (s.2 0, 0)).1
  · have r := c.thickness_cost T
    have v := T.reads_ink (c.exact.rise_at .inner T.skin)
    rw [((T.reads c.exact.lift_h.real).sub v).norm] at r
    change _ * ‖value k.block k.strip (probe k s) (h _) - (record g).offset (s.1, s.2 0)‖ ≤ _
    rw [balcony_val _ _ hs, off]
    exact r

lemma clear : (record g).Clear (yarn g).C (restored g) :=
  ⟨(fluid _).reg, fluid _, e.calf.good, Safe.decay (e.safe first_window first_dom) e.calf⟩

omit [Choir.Law] [PagesTheory] [DriftLaw] in
lemma dense {σ} (hσ : σ ∈ loose) : (record g σ).Dense first ChamberSolution.fare :=
  ((e.take hσ).dense (e.actual hσ)).mono first_dom le_rfl

omit [ProtocolLaw] [RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma stitched {p q : StripGridPoint} {s} (a : p.Adj q) (h : s.1 ∈ base first)
    (u : ‖s.2 2 - q.offset‖ ≤ wide.margin) :
    (record g).patch p s = (record g).patch q s := by
  have z : Seams (fun p y => (record g s.1.2).cell p.block p.strip ((node s, p.y), y))
      qBand.margin := by
    intro k k' b x hx
    exact (e.take (ChamberSolution.disk_loose h.2)).seams ⟨k.face true, x, k.y_mem, hx⟩
      ⟨k'.face false, x, k'.y_mem, hx⟩ b.kiss rfl (n := node s) (first_dom h.1)
  exact z.at_adj a u

omit [ProtocolLaw] [RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma roll : (record g).Roll first where
  tie _ _ _ := cell_tie ..
  angle _ _ _ := cell_swirl ..
  seams a h u := congrArg _ (e.stitched a h u)
  spin p s b _ := by
    unfold ChamberSolution.Reel.patch
    rw [show (s + b • PhysicalLayer.ax 1).1.2 = s.1.2 by simp [PhysicalLayer.ax]]
    congr 1
    apply cell_eq
    simp [probe, target, node, Node.ofVec, Site.node,
      Site.y, Site.q, PhysicalLayer.ax, asymptoticUnitVec]

theorem good : (yarn g).Good where
  print := e.prints
  cost := show ChamberSolution.fare ≤ _ from by trop []
  regular_k := RegularOn.id
  zero := rfl
  dense _ h := (e.dense (ChamberSolution.disk_loose h)).mono Subset.rfl (by trop [])
  bounded t h := (ChamberSolution.hours_norm (ChamberSolution.first_hours h)).trans (by trop [])
  sub := Subset.rfl
  start := ChamberSolution.entry_first
  roll := e.roll
  valid := e.calf.valid
  base := rfl
  period := rfl
  reg := charge_regular
  wall := charge_jet
  place _ _ := rfl
  jac := e.jac
  tube := e.tube
  clear := e.clear

end Session

/-! ### Output: completion for a single reel -/

omit [FarApart] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump] [EngineLaw]
  [Meter] [Play] [Riff] [EngineSpec] [Mallet] [ChargingGeometry.Ray] [Finale] [BankGood]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Reference] [RefGood] [PagesTheory]
  [DriftLaw] [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
lemma past {b i q σ} (hq : q ∈ qBand.dom) (n : Night b i q σ) :
    q ∉ (dial b i).ang := by
  intro a
  have d := (SkylineLaw.gate_day (ang_gate a)).trans_ne one_ne_zero
  rcases n with e|e
  · exact zero_ne_one (e.symm.trans (SkylineLaw.day_thread hq d))
  · exact e.2.1 (SkylineLaw.day_night hq d)

/-- Result of the generic archive proof, for the charging yarn. -/
structure Screening (g : Prompt) (T : Trial) : Prop where
  session : Session g
  outcome : (yarn g).Outcome T

namespace Screening
variable {g : Prompt} {T : Trial} (h : Screening g T)
include h

omit [MovingLoop.Room] [EngineLaw] [Play] [Riff] [EngineSpec] [Layout] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood]
  [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [RefGood]
  [Choir.Law] [PagesTheory] [DriftLaw] [HarpOK] [TuneOK] [Score] [PedalLaw] in
lemma display : (record g).Displays ChamberSolution.charge first id T :=
  h.outcome.toDisplays

variable {s : Spot}

omit [MovingLoop.Room] [EngineLaw] [Play] [Riff] [EngineSpec] [Layout] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood]
  [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [RefGood]
  [Choir.Law] [PagesTheory] [DriftLaw] [HarpOK] [TuneOK] [Score] [PedalLaw] in
lemma time (m : s ∈ T.full) : s.1 ∈ base first :=
  h.display.base ▸ m.1

omit [MovingLoop.Room] [Play] [Riff] [EngineSpec] [Layout] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice]
  [MalletLaw] [MeterLaw] [RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma save (m : s ∈ T.full) : Take false false (load g s.1.2) :=
  h.session.take (ChamberSolution.disk_loose (h.time m).2)

omit [BankGood] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [RefGood] [PagesTheory] [DriftLaw] in
lemma dark (m : s ∈ T.full) {p : StripGridPoint} (c : p.Covers (s.2 2))
    (n : Night p.block p.strip (probe p s).q s.1.2) :
    slope (load g s.1.2) p s = 0 := by
  have hx := seat_ok h.display m c
  have f := h.save m
  have a := past hx.2 n
  have r := f.report p.block p.strip
  have e : Packet.ev (seat p s) (dqS (hear (load g s.1.2) p (·.note.u))) = 0 := by
    rcases n with z|⟨z, y, t⟩
    · exact r.dq_vacuum hx a z
    · exact (f.through _ _).dq_night r (f.work _ _).ticket.draft.voice
        z hx a y t.eq_of_nhds
  rw [slope, level, ← band_ev, e]
  simp

omit [PagesTheory] [DriftLaw] [ProtocolLaw] [RefGood] in
lemma morning (m : s ∈ T.full) : Morning T s := by
  let := curlLaw
  have view {p : StripGridPoint} :=
    CurlLaw.formula (p := p) (h.save m).valid h.outcome.scene.toInterior h.display m rfl
  refine ⟨(view (readPin_covers _)).spin, ?_⟩
  intro p c n i j
  rw [← sub_eq_zero, (view c).curl, h.dark m c n, mul_zero, zero_mul]

omit [PagesTheory] [DriftLaw] [ProtocolLaw] [RefGood] in
lemma collar (m : s ∈ T.faces) : ∀ᶠ z in 𝓝 s, z ∈ T.inside → T.ClosedAt z := by
  -- Near the bank the thread weight vanishes, so the previous lemma applies.
  have a := h.outcome.scene
  have lim : Tendsto (fun z : Spot => z.2 2) (𝓝 s) (𝓝 (s.2 2)) := by
    exact (show Continuous _ from by fun_prop).continuousAt
  filter_upwards [lim.eventually (a.edge _ m.2)] with z e mz
  have f := a.insideFull mz
  have t : T.a (z.2 2) = 0 := by
    by_contra n
    exact zero_ne_one (e.symm.trans (a.buffer _ f.2 n))
  rw [h.display.a] at t
  exact (h.morning f).closed (readPin_covers _) (Or.inl t)

omit [ProtocolLaw] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma bank (i) (m : s ∈ T.faces) (e : s.2 2 = Gap.faceLevel T.toSlab i) :
    T.V s = ((record g s.1.2).total ChamberSolution.charge i (node s)).2 := by
  have f := h.outcome.scene.facesFull m
  have z : s.2 2 = ChamberSolution.lip i := by cases i; exact e; exact e.trans h.display.top
  apply ChamberSolution.cyl_inj (node s).a
  rw [(h.display.pin f (z.symm ▸ ChamberSolution.edge_covers i)).self_of_nhds.V,
    ChamberSolution.Reel.rim _ i z]
  exact ((h.save f).velocity_trace i (first_dom (h.time f).1)).2

omit [PagesTheory] [DriftLaw] [ProtocolLaw] in
lemma direct : PhysicalLayer.Direct T where
  toScene := h.outcome.scene
  agrees s m := by
    obtain ⟨i, e⟩ := Gap.face_some m
    exact (h.bank i m e).trans (h.outcome.trace s i m e).symm
  closed _ := h.collar
  angular s m :=
    let f := h.outcome.scene.filmFull m
    (h.outcome.symmetry s f (h.time f).1).1
  symmetric s m :=
    let f := h.outcome.scene.filmFull m
    (h.outcome.symmetry s f (h.time f).1).2

omit [PagesTheory] [DriftLaw] [ProtocolLaw] in
lemma matinee [VJet.ColPotential] : ChamberSolution.Preview g T where
  firstEra := h.outcome.toReach
  direct := h.direct
  morning _ := h.morning
  air s hs := by
    have m : s.1 ∈ base first := h.display.base ▸ hs.1
    rw [h.display.incident hs, ChamberSolution.input,
      Incident.earlyVel h.session.trial (mem_Iio.mp m.1.2).le, add_zero]
    rfl
  bank i m e := h.bank i m e

end Screening

theorem depot [VJet.ColPotential] : ChamberSolution.FirstLaw where
  prints := Session.prints
  narrow := Session.narrow
  dense hp _ m := Session.dense hp m
  roll := Session.roll
  idle := letI := bottle; PreludeLaw.idle
  play hp := by
    obtain ⟨T, o⟩ := (Session.good hp).realize
    exact ⟨_, Screening.matinee ⟨hp, o⟩⟩

end

open ChamberSolution ThroughLayer Cavity

public theorem deposit [HarmColAlgebra]
    [PagesTheory] :
    WStep (FarApart MovingLoop.Room EngineLaw EngineSpec LayerCharging.Finale
      BankGood SkylineLaw ProtocolLaw PlayPrice MalletLaw
      MeterLaw RefGood Choir.Law
      DriftLaw HarpOK TuneOK PedalLaw)
      (Prelude PreludeLaw PreludeSafety : FirstLaw) := by
  apply Eventually.of_forall
  intros
  let := prelude
  exact ⟨prelude, bottle, safety, depot⟩

end HarmonicTransfer.SingleStress

end

end OAI.MathematicalPhysics.NavierStokes
