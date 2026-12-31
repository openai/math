module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingleStress.SingleStressGeometry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChordNormsInAxialCoordinates

/-!
# Verification in the charging chamber

Pressure, interior laws and boundary conditions. Paper II A4 + A6.

The key calculation is exterior differentiation of the velocity
one-form (with Bernoulli term included). This is all in the sampled
algebra, and gives the two nontrivial pressure equations, as well as
a vorticity formula used also at entry.

With the strands angular, these plus the axisymmetric structure
give all the page equations for the interior dynamics. We also derive
Bernoulli and kinematic conditions at the rims (with trace data yet
to be identified with vacuum traces).

Then:

* Match the physical traces. Use sector tests at each bank: the
  area coordinate there is already a skin quantity. This identifies
  chart positions and hence graph differential. Now the reference
  vacuum solver supplies the trace from covariant tangential velocity
  and normal flux, both known from `Geometry`.
* Verify cell values (making use of axisymmetry here too).
* Check thinness: area difference from the bank is small in every
  sector. Convert to height difference.
* This gives the `EulerLaw` including analytic dependence.
-/

open OAI.Analysis
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.SingleStress

open AsymptoticField LayerCharging FiberEquations Set
open scoped FastPack Fast
open ContinuousLinearMap renaming map_add → cl_add, map_sub → cl_sub, map_zero → cl_zero

/-! ## Differential identities

We have just identified the spatial meridian velocity
one-form dP + K dx. We show it gives both the axial
and vertical pressure equation. For `x` and `q` derivatives,
respectively, the key `cancel` in `pressure_identity` uses
the Hamiltonian balance for K and flux identity for F.
-/

section
variable [Scale] {A : Type} [NormedCommRing A] [NormedAlgebra 𝓒 A]
variable (t x q d : A →L[𝓒] A) {R Z U W P F K a p : A}

def Leib (d : A →L[𝓒] A) := ∀ f g, d (f*g) = d f * g + f * d g

lemma curl_identity (hx : Leib x) (hq : Leib q) (c : ∀ f, q (x f) = x (q f))
    (mx : U * x R + W * x Z = x P + K) (mq : U * q R + W * q Z = q P) :
    q U * x R + q W * x Z - (x U * q R + x W * q Z) = q K := by
  have m := congrArg q mx
  have n := congrArg x mq
  simp only [cl_add, hq _ _, c] at m
  simp only [cl_add, hx _ _] at n
  linear_combination m - n

lemma kinetic_identity (h : Leib d) (u v : A) :
    d ((2⁻¹ : 𝓒) • (u^2 + v^2)) = d u * u + d v * v := by
  have k : d (u^2 + v^2) = (2 : 𝓒) • (d u * u + d v * v) := by
    simp only [cl_add, pow_two, h _ _, two_smul 𝓒]
    ring
  rw [map_smul, k, inv_smul_smul₀ (by norm_num : (2:𝓒) ≠ 0)]

lemma pressure_identity {v w} (ht : Leib t) (hd : Leib d)
    (c : ∀ f, d (t f) = t (d f))
    (m : U * d R + W * d Z = d P + K)
    (hr : U = t R + v * x R + w * q R)
    (hz : W = t Z + v * x Z + w * q Z)
    (press : p = (U * t R + W * t Z - (2⁻¹ : 𝓒) • (U^2 + W^2)) - t P + F - a * R)
    (cancel :
      t K + d F - R * d a +
      v * (x U * d R + x W * d Z - (d U * x R + d W * x Z)) +
      w * (q U * d R + q W * d Z - (d U * q R + d W * q Z)) = 0) :
    d p + d R * (t U + v * x U + w * q U + a) +
      d Z * (t W + v * x W + w * q W) = 0 := by
  have j := congrArg t m
  simp only [cl_add, ht _ _] at j
  simp only [press, cl_sub, cl_add, kinetic_identity d hd, hd _ _, c]
  linear_combination j + cancel - d U * hr - d W * hz

lemma both_pressures {v w} (ht : Leib t) (hx : Leib x) (hq : Leib q)
    (cx : ∀ f, x (t f) = t (x f)) (cq : ∀ f, q (t f) = t (q f)) (c : ∀ f, q (x f) = x (q f))
    (mx : U * x R + W * x Z = x P + K)
    (mq : U * q R + W * q Z = q P)
    (D : A → A) (eqn : D = fun f => t f + v * x f + w * q f)
    (hr : U = D R) (hz : W = D Z)
    (press : p = (U * t R + W * t Z - (2⁻¹ : 𝓒) • (U^2 + W^2)) - t P + F - a * R)
    (xa : x a = 0) (balance : t K + x F + w * q K = 0) (flux : q F = v * q K + R * q a) :
    let acc := D U + a
    let vert := D W
    (x p + x R * acc + x Z * vert = 0) ∧ (q p + q R * acc + q Z * vert = 0) := by
  subst D
  have curl := curl_identity x q hx hq c mx mq
  constructor
  · refine pressure_identity t x q x ht hx cx mx hr hz press ?_
    simp only [xa, mul_zero, sub_zero, sub_self, add_zero, curl, balance]
  · refine pressure_identity t x q q ht hq cq (mq.trans (add_zero _).symm) hr hz press ?_
    rw [cl_zero, zero_add, sub_self, mul_zero, add_zero, ← neg_sub (_ + _) (_ + _), curl, flux]
    ring
end

/-! ## Axisymmetric form of the page equations -/

section
variable [Scale] {X B L E : Type} [NormedCommRing B] [NormedAlgebra 𝓒 B]
  [NormedCommRing L] [NormedAlgebra 𝓒 L] [NormedCommRing E]
variable (p : Page X B L E) (T : Wall B)

lemma as_layer {u v} (e : u = v) : p.Layer p.dom u v := by
  intro _ _ _ _ _ _ _ _
  rw [e]

lemma Leib.one {d : L →L[𝓒] L} (h : Leib d) : d 1 = 0 :=
  add_left_cancel (by simpa only [mul_one, one_mul, add_zero] using (h 1 1).symm)

lemma axis_string (ht : Leib p.dtL) (hx : Leib p.dxL) (hq : Leib p.dq) (ha : Leib p.daL)
    (f : Film L) (k s : L) (v : f.v = 0)
    (uu : p.daL f.u = 0) (ww : p.daL f.w = 0)
    (rr : p.daL (p.r T f.h) = 0) (zz : p.daL (p.z T f.h) = 0)
    (n : p.r T f.h * k = 1) :
    p.Strung p.dom T f (.mk 0 1 0 k) ∧ p.tension T s f.h (.mk 0 1 0 k) = .mk (-s) 0 0 := by
  have along (g : L) : p.along (.mk 0 1 0 k) g = p.daL g := by
    change 0 * _ + 1 * p.daL g + 0 * _ = _
    simp
  have tg : p.tangent T f.h (.mk 0 1 0 k) = .mk 0 0 (p.r T f.h) := by
    rw [Page.tangent, along, along, rr, zz]
    exact Prod.ext rfl (Prod.ext rfl (mul_one _))
  constructor
  · have d0 : p.D f 0 = 0 := by simp [Page.D]
    have d1 : p.D f 1 = 0 := by simp [Page.D, ht.one, hx.one, ha.one, hq.one]
    constructor
    · exact as_layer p (d0.trans ((along _).trans uu).symm)
    · rw [v]; exact as_layer p (d1.trans ((along 0).trans (cl_zero _)).symm)
    · exact as_layer p (d0.trans ((along _).trans ww).symm)
    · rw [tg]
      apply as_layer
      change ((0 : L)^2 + 0^2 + (p.r T f.h)^2) * k^2 = _
      simp [← mul_pow, n]
  · have dir : p.direction T f.h (.mk 0 1 0 k) = .mk 0 0 1 := by
      rw [Page.direction, tg]
      exact Prod.ext (mul_zero _) (Prod.ext (mul_zero _) ((mul_comm _ _).trans n))
    simp only [Page.tension, dir, along]
    change Trip.mk (s * (p.daL 0 - 1 * 1)) (s * p.daL 0) (s * (p.daL 1 + 0 * 1)) = _
    simp [ha.one]

lemma axis_pressure (f : Film L) (t : Thread L) (s : L) (V : Trip L) (D : L → L)
    (de : D = fun g => p.dtL g + f.u * p.dxL g + f.w * p.dq g)
    (v : f.v = 0) (vel : V = p.velocity T f)
    (ten : p.tension T s f.h t = .mk (-s) 0 0)
    (ap : p.daL f.p = 0) (ar : p.daL (p.r T f.h) = 0) (az : p.daL (p.z T f.h) = 0)
    (X : p.dxL f.p + p.dxL (p.r T f.h) * (D V.r + s) + p.dxL (p.z T f.h) * D V.z = 0)
    (Q : p.dq f.p + p.dq (p.r T f.h) * (D V.r + s) + p.dq (p.z T f.h) * D V.z = 0) :
    p.Pressure p.dom T f.h (p.accel T f - p.tension T s f.h t) f.p := by
  have a : V.a = 0 := vel ▸ by change _ * f.v = 0; rw [v, mul_zero]
  have rem : p.accel T f - p.tension T s f.h t = .mk (D V.r + s) (D V.z) 0 := by
    simp [Page.accel, ← vel, a, v, Page.D, ten, Trip.mk, de]
  rw [rem]
  refine ⟨as_layer p X, as_layer p ?_, as_layer p Q⟩
  simp [ap, ar, az, Trip.a, Trip.mk]

end

lemma wall_flow {A : Type} [CommRing A] (w : Wall A) (x a : A → A)
    (add : ∀ f g, x (f + g) = x f + x g)
    (mul : ∀ f g, x (f*g) = x f * g + f * x g)
    (h : A) (v : Trip A) (R Z u : A)
    (r : v.r = R + u * x (w.r h)) (z : v.z = Z + u * x (w.z h)) (e : v.a = 0) :
    w.flux x a h v = w.flux x a h (R, Z, 0) := by
  have f : x (w.r h) = w.er x h + x h * w.nr := by
    rw [Wall.r, add, mul, Wall.er]; abel
  have g : x (w.z h) = w.ez x h + x h * w.nz := by
    rw [Wall.z, add, mul, Wall.ez]; abel
  unfold Wall.flux Wall.fluxH Wall.fluxX Wall.fluxA
  rw [r, z, e, f, g]
  simp only [Trip.r, Trip.z, Trip.a]
  ring

/-! ## Continuity and momentum in the chamber -/

-- We fix one solver context here.
wvariable FarApart MovingLoop.Room EngineLaw EngineSpec LayerCharging.Finale
  BankGood SkylineLaw ProtocolLaw PlayPrice MalletLaw
  MeterLaw

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol]
  [BankJump] [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout]
  [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
  [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] in
lemma leib_pd (d) : Leib (pd d) := pd_mul d

omit [Engine] [Protocol] [BankJump] [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec]
  [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] in
lemma density_dt (f) : dt (ink metric * f) = ink metric * (dt f + ink strain * f) := by
  rw [pd_mul, dt_ink, dt_metric, ink_mul, mul_add, mul_comm (ink strain), mul_assoc, add_comm]

omit [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
  [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline]
  [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
  [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] in
lemma density_dq (f) : dq (ink metric * f) = ink metric * dq f := by
  rw [pd_mul, dq_ink, zero_mul, zero_add]

omit [Protocol] [BankJump] [EngineLaw] [Meter] [Play] [Riff] [EngineSpec] [Layout]
  [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
  [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] in
lemma g_u (l) : ink metric * u l = speed l := by
  change ink metric * (ink invG * speed l) = _
  rw [← mul_assoc, g_inv, one_mul]

namespace Take

variable {slow red : Bool} {l : Load} (t : Take slow red l)
include t

omit [BankJump] [EngineLaw] [Meter] [Play] [Riff] [EngineSpec] [BankGood]
  [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] in
lemma mass :
    dt (m l) + dx (m l * u l) + dq (m l * w l) = 0 := by
  rw [show m l = ink metric * width l from rfl, density_dt, mul_right_comm _ _ (u l),
    g_u, mul_assoc, density_dq, mul_comm (width l),
    ← ds_g, ← mul_add, ← mul_add, t.continuity, mul_zero]

omit [BankJump] [EngineLaw] [Meter] [Play] [Riff] [EngineSpec] [BankGood]
  [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] in
lemma balance : dt (momentum l) + dx (flux l) + w l * dq (momentum l) = 0 := by
  rw [show momentum l = ink metric * shear l from rfl, density_dt, density_dq,
    ← ds_g, ← mul_add, mul_left_comm (w l), ← mul_add, t.shear_eq, mul_zero]

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] in
lemma Fq :
    dq (flux l) = u l * dq (momentum l) + r l * dq (weight l) := by
  rw [t.dq_flux, t.rr, show momentum l = ink metric * shear l from rfl, density_dq,
    ← mul_assoc, mul_comm (u l), g_u]

omit [ProtocolLaw] in
lemma curl :
    dq (V l).r * dx (r l) + dq (V l).z * dx (z l) -
      (dx (V l).r * dq (r l) + dx (V l).z * dq (z l)) = dq (momentum l) :=
  curl_identity dx dq (leib_pd _) (leib_pd _) (pd_comm _ _) t.horiz t.vertical

end Take

/-! ## The chamber satisfies the page equations -/

omit [MovingLoop.Room] [Engine] [Protocol] [BankJump] [EngineLaw] [Meter] [Choir] [Play] [Riff]
  [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] in
lemma round : page.Round page.dom wall :=
  ⟨fun _ _ => congrArg _ (da_simple backdrop.R), fun _ _ => congrArg _ (da_simple backdrop.Z),
   fun _ _ => congrArg _ (da_simple backdrop.nr), fun _ _ => congrArg _ (da_simple backdrop.nz)⟩

namespace Take

variable {slow red : Bool} {l : Load} (t : Take slow red l)
include t

lemma laws : page.Laws page.dom wall (weight l) (story l) := by
  obtain ⟨X, Q⟩ := both_pressures dt dx dq (leib_pd _) (leib_pd _) (leib_pd _)
    (pd_comm _ _) (pd_comm _ _) (pd_comm _ _) t.horiz t.vertical
    (material l) rfl (V_r l) (V_z l) (pressure_eq l) (dx_weight l) t.balance t.Fq
  have ar := (rec_r.lift t).axis
  have az := (rec_z.lift t).axis
  obtain ⟨str, ten⟩ := axis_string page wall (leib_pd _) (leib_pd _) (leib_pd _) da_mul
    (story l).film (k l) (weight l) rfl (rec_u.lift t).axis (rec_w.lift t).axis ar az t.radius_k
  refine ⟨⟨round, (rec_h.hem t).joins, (rec_pressure.hem t).joins,
    as_layer page t.jac, as_layer page ?_, ?_⟩, str⟩
  · simp only [Page.continuity, show (story l).film.v = 0 from rfl, mul_zero, cl_zero, add_zero]
    exact t.mass
  exact axis_pressure page wall _ (story l).thread _ _ (material l) rfl rfl
    (V_eq l) ten (rec_pressure.lift t).axis ar az X Q

end Take

/-! ## Meeting conditions -/

section
variable (l : Load) (i : Side)

section

omit [MovingLoop.Room] [EngineLaw] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw]

lemma story_lip_h : ((story l).rim i).h = (endpt i).lip (h l) := by
  rw [rim_story]
  rfl

lemma lip_r : (endpt i).lip (r l) = wall.r ((story l).rim i).h := by
  rw [r_def, cl_add, Mouth.lip_mul, Mouth.lip_ink, Mouth.lip_ink, story_lip_h]
  rfl

lemma lip_z : (endpt i).lip (z l) = wall.z ((story l).rim i).h := by
  rw [z_def, cl_add, Mouth.lip_mul, Mouth.lip_ink, Mouth.lip_ink, story_lip_h]
  rfl

end

section

omit [MovingLoop.Room] [Protocol] [BankJump] [EngineLaw] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw]

lemma tr_r : (traceV l i).r = (endpt i).lip (V l).r := rfl
lemma tr_z : (traceV l i).z = (endpt i).lip (V l).z := rfl
lemma tr_a : (traceV l i).a = (endpt i).lip (V l).a := rfl

lemma tr_sq : (traceV l i).square = (endpt i).lip (V l).square := by
  simp only [Trip.square, tr_r, tr_z, tr_a, pow_two, cl_add, Mouth.lip_mul]

end

end

namespace Take

variable {slow red : Bool} {l : Load} (t : Take slow red l)
include t

variable (i : Side)

omit [MovingLoop.Wind] [MovingLoop.Room] [BankJump] [EngineLaw] [Meter] [Play]
  [Riff] [EngineSpec] [BankGood] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] in
lemma lip_material (f) :
    (endpt i).lip (material l f) = page.dt ((endpt i).lip f)
      + (endpt i).lip (u l) * page.dx ((endpt i).lip f) := by
  simp only [material, cl_add, Mouth.lip_mul, t.mute (endpt i), zero_mul, add_zero,
    Mouth.lip_dt, Mouth.lip_dx]

omit [MovingLoop.Room] [EngineLaw] [Play] [Riff] [EngineSpec]
  [BankGood] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] in
lemma kin : page.kin wall ((story l).rim i).h (traceV l i) = 0 := by
  apply sub_eq_zero.mpr
  apply wall_flow _ page.dx _ (cl_add _) (Packet.pd_mul _) _ _ _ _ ((endpt i).lip (u l))
  · rw [tr_r, V_r, t.lip_material, lip_r]
  · rw [tr_z, V_z, t.lip_material, lip_z]
  · rw [tr_a, V_a, cl_zero]

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] in
lemma bern : ((story l).rim i).p =
    page.bern wall ((story l).rim i).h (simple (traceφ l i)) (traceV l i) := by
  have h : ((story l).rim i).p = (endpt i).lip (pressure l) := by
    rw [rim_story]
    rfl
  have p : pressure l =
      (V l).r * dt (r l) + (V l).z * dt (z l) - (2⁻¹ : 𝓒) • (V l).square -
        dt (primitive l) + flux l - weight l * r l := rfl
  simp only [Page.bern, tr_r, tr_z, tr_sq, h, p, cl_sub, cl_add,
    map_smul, map_neg, Mouth.lip_mul, Mouth.lip_dt, lip_r, lip_z,
    lip_weight, zero_mul, sub_zero, t.lip_primitive,
    dt_simple (gauge l i), t.lip_flux]
  abel

omit [BankGood] [ProtocolLaw] [MalletLaw] in
lemma meets : page.Meets page.dom wall ((story l).rim i) (simple (traceφ l i)) (traceV l i) where
  pressure _ _ := congrArg _ (t.bern i)
  kin _ _ := congrArg _ (t.kin i)

end Take

/-! ## Vacuum traces

At each bank use sector tests (even the trivial sector suffices).
By matching the area quantity, we match positions—and so
tangential displacements too—between chamber and vacuum.

Then identify velocity of the vacuum there by its covariant
tangential components and normal flux, and include the potential
calculation as well.
-/

wvariable Cavity.RefGood

open ChamberSolution (Node nodes)
open MovingLoop (rev)
open Cavity (psiTrace cTrace gTrace az bankX)
open scoped Matrix

/-- A bank and one node to test there. -/
structure Shore where
  i : Side
  n : Node
  hn : n ∈ nodes hours.dom

namespace Shore
variable (s : Shore)

abbrev endpt := SingleStress.endpt s.i
omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
  [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma skin : s.n.1 ∈ skin.dom := ⟨s.hn, trivial⟩
abbrev label : Gap.Label := (s.n.x, s.n.a)
abbrev foot (z : Gap.Label) := s.endpt.pt (s.n.t, z.1)
abbrev moveTo (z : Gap.Label) : Shore := { s with n := ((s.n.t, z.1), z.2), hn := s.hn }

def test : Test where
  b := s.endpt.F.block
  i := s.endpt.F.strip
  χ := 0
  x := s.foot s.label
  dom := s.endpt.maps.mapsTo (to_ear s.skin)

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
  [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma ev (f) :
    Pack.sector 0 (Packet.ev s.n.1 (s.endpt.lip f)) = s.test.eval f := by
  rw [s.endpt.ev (to_ear s.skin), ← Packet.sector_apply]; rfl

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
  [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma eval {f g} (e : s.endpt.lip f = simple g) : s.test.eval f = g s.n.1 := by
  rw [← s.ev, e, simple_eval _ s.skin]
  change Pack.sector _ (Pack.single 0 _) = _
  rw [Pack.sector_single, map_zero, wave_zero, one_smul]

omit [BankJump] [EngineLaw] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw]
  [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma sees (s : Shore) {f n slow red l x} (t : Take slow red l)
    (sc : Scroll f n) (h : s.test.Reads (f l) x) :
    Packet.ev s.n.1 (s.endpt.lip (f l)) = Pack.embed (x : 𝓒) := by
  obtain ⟨g, -, e⟩ := sc.lip t s.endpt
  rw [e, simple_eval _ s.skin, ← s.eval e, h]

end Shore

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
  [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma Shore.path (s : Shore) (d : Gap.Label) :
    HasRegularDerivAlongAt s.label d s.foot (((0, d.1), 0), 0) :=
  (((HasRegularDerivAlongAt.const _).prod HasRegularDerivAlongAt.id.fst).prod
    (.const _)).prod (.const _)

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
  [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma eval_zero (f : Sound) (x) :
    Packet.eval x 0 f = Pack.sector 0 f x := by
  simp only [← Packet.angle_apply, Packet.angle_zero, Pack.sector_zero]

omit [MovingLoop.Room] [EngineLaw] [Play] [Riff] [EngineSpec] [Layout] [Skyline]
  [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood]
  [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.RefGood] in
lemma rim_pic (l) (i) {n : Node} (hn : n ∈ nodes hours.dom) :
    (pic l).rim i n = (patch l).via (Shore.test ⟨i, n, hn⟩).val := by
  let j := endpt i
  have e (P : ChamberSolution.Pic) :
      P.rim i n = P.cell j.F.block j.F.strip ((n, j.F.y), j.F.atQ j.e) := by
    rw [endpt_e, Face.atQ_zero]
    cases i <;> rfl
  refine (e (pic l)).trans ?_
  change (patch l).via (value _ _ _) = _
  exact congrArg ((patch l).via) (funext fun f => congrArg cre (eval_zero _ _))

omit [SeparatedParameters.Params] [Scale] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
  [Engine] [Protocol] [BankJump] [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout]
  [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood]
  [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
private lemma cross_ext {K : Type} [Field K] {v w a b : Fin 3 → K} (n : (a ⨯₃ b) ⬝ᵥ a ⨯₃ b ≠ 0)
    (ha : v ⬝ᵥ a = w ⬝ᵥ a) (hb : v ⬝ᵥ b = w ⬝ᵥ b)
    (hc : v ⬝ᵥ a ⨯₃ b = w ⬝ᵥ a ⨯₃ b) :
    v = w := by
  have e : (v-w) ⨯₃ (a ⨯₃ b) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', sub_dotProduct, hb, dotProduct_comm a,
      sub_dotProduct, ha]
    simp
  have f := cross_cross_eq_smul_sub_smul' (a ⨯₃ b) (v-w) (a ⨯₃ b)
  rw [e, map_zero, sub_dotProduct, hc, sub_self, zero_smul, sub_zero] at f
  exact sub_eq_zero.mp ((smul_eq_zero.mp f.symm).resolve_left n)

omit [SeparatedParameters.Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
  [Engine] [Protocol] [BankJump] [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout]
  [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood]
  [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
private lemma rev_unique {a R : 𝓡} {L B : 𝓡 × 𝓡} {v : AsymptoticVector3}
    (r : R ≠ 0) (l : Meridian.dot L L ≠ 0)
    (ha : v ⬝ᵥ R • az a = 0)
    (hb : v ⬝ᵥ rev a L = Meridian.dot B L)
    (hc : v ⬝ᵥ (R • az a) ⨯₃ rev a L = R * Meridian.wedge B L) :
    v = rev a B := by
  refine cross_ext (a := R • az a) (b := rev a L) ?_ ?_ (hb.trans (Cavity.rev_dot ..).symm) ?_
  · simp [cross_dot_cross, smul_dotProduct, dotProduct_smul, Cavity.rev_dot_az, Cavity.az_dot,
      Cavity.rev_dot, r, l]
  · rw [ha, dotProduct_smul, Cavity.rev_dot_az, smul_zero]
  · rw [hc, map_smul, LinearMap.smul_apply, Cavity.az_cross_rev, dotProduct_smul,
      Cavity.rev_dot, Meridian.dot, Meridian.wedge, smul_eq_mul]
    ring

/-- Induced potential and velocity from the vacuum. -/
def water (l) (s : Shore) :=
  (Cavity.site (bidOf l) s.n.t).2 s.i
    (Gap.coord s.label (Cavity.rise (bidOf l) s.i s.n.1))

namespace Take

variable {slow red : Bool} {l : Load} (t : Take slow red l)
include t

variable (s : Shore)

/-! ### Area trace identifies position, height, graph tangents -/

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
  [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma bank_arg :
    s.test.arg l = (s.n.1, cre (bankY l s.i s.n.1)) :=
  Prod.ext rfl (congrArg cre (s.eval (t.lip_area s.i)))

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
  [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma bankX :
    bankX (bidOf l) s.i s.n.t s.label = rev s.n.a (s.test.pos l) := by
  rw [Test.pos, t.bank_arg]; rfl

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
  [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma bank_h : s.test.Reads (h l) (Cavity.rise (bidOf l) s.i s.n.1) :=
  (t.height s.test).of_eq (by rw [t.bank_arg]; rfl)

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale]
  [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma rise_at (i) {x} (hx : x ∈ skin.dom) :
    rise l i x = ↑(Cavity.rise (bidOf l) i x) :=
  let s : Shore := ⟨i, (x, 0), hx.1⟩
  (s.eval (t.lip_h i)).symm.trans (t.bank_h s)

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [Cavity.RefGood] in
lemma rim_height (i) {n : Node} (hn : n ∈ nodes hours.dom) :
    ((pic l).rim i n).h = Cavity.rise (bidOf l) i n.1 := by
  rw [rim_pic _ _ hn]
  exact (t.bank_h ⟨i, n, hn⟩).val

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [Cavity.RefGood] in
lemma pic_bank :
    (pic l).bank ChamberSolution.charge s.i s.n = rev s.n.a (s.test.pos l) := by
  rw [ChamberSolution.Pic.bank, t.rim_height _ s.hn, Test.pos, t.bank_arg]
  rfl

section

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [Cavity.Reference] [Cavity.RefGood]

private lemma dirDerivWithin_bank (d : Gap.Label) :
    dirDerivWithin univ d (Cavity.bankX (bidOf l) s.i s.n.t) s.label =
      rev s.n.a (s.test.displacement l (((0, d.1), 0), 0)) +
      ((s.test.pos l).1 * d.2) • az s.n.a := by
  have fun_eq : Cavity.bankX (bidOf l) s.i s.n.t =
      (fun z => rev z.2 (MovingLoop.chartY (s.test.argFn l (s.foot z)))) :=
    funext fun z => t.bankX (s.moveTo z)
  rw [fun_eq]
  exact (Cavity.cd_rev HasRegularDerivAlongAt.id.snd
    (HasRegularDerivAlongAt.comp (f := s.foot) (t.position_cd s.test _) (s.path d))).eqn

private lemma dirDerivWithin_bank_x :
    (MovingLoop.g s.n.1)⁻¹ • dirDerivWithin univ (1, 0) (Cavity.bankX (bidOf l) s.i s.n.t) s.label =
      rev s.n.a (s.test.line l) := by
  rw [t.dirDerivWithin_bank, mul_zero, zero_smul, add_zero, ← Cavity.rev_smul, t.line_def]
  rfl

private lemma dirDerivWithin_bank_a :
    dirDerivWithin univ (0, 1) (Cavity.bankX (bidOf l) s.i s.n.t) s.label =
      (s.test.pos l).1 • az s.n.a := by
  have e : s.test.displacement l (((0, 0), 0), 0) = 0 :=
    (t.position_cd s.test 0).eqn.symm.trans (dirDerivWithin_zero_dir ..)
  rw [t.dirDerivWithin_bank, mul_one, e, Cavity.rev_zero, zero_add]

end

/-! ### Identifying velocity and potential -/

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [Cavity.RefGood] in
lemma total :
    (pic l).total ChamberSolution.charge s.i s.n =
      water l s +
      (MovingLoop.potential (s.n.t, rev 0 (s.test.pos l)), rev s.n.a (s.test.imposed l)) := by
  rw [ChamberSolution.Pic.total, t.rim_height _ s.hn, t.pic_bank]
  rw [← potential_rev _ s.n.a, ← MovingLoop.Room.grad_potential]
  rfl

omit [MovingLoop.Wind] [MovingLoop.Room] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout]
  [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [SkylineLaw]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma psi_clean (i) : Clean slow (psiTrace (bidOf l) i) := by
  cases i
  · exact t.reply.psi
  · exact t.reply.psi.add t.offer_valid.psi

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [SkylineLaw] [ProtocolLaw] [MalletLaw] in
lemma water_match :
    ↑(water l s).1 = psiTrace (bidOf l) s.i s.n.1 ∧
    (water l s).2 = rev s.n.a (s.test.induced l) := by
  have e := Cavity.RefGood.match_bank t.offer_valid s.hn s.i s.label
  dsimp only at e
  rw [t.dirDerivWithin_bank_a s, t.dirDerivWithin_bank_x s] at e
  obtain ⟨_, pot, a, b, c⟩ := e
  constructor
  · refine (congrArg _ pot).trans ?_
    exact ofReal_cre (by rw [← TrigonometricField.star_apply, (t.psi_clean _).real])
  apply rev_unique (L := s.test.line l) _ _ a
  · refine b.trans ?_
    exact (congrArg cre (s.eval (t.lip_momentum _))).symm.trans (t.induced_line _).val
  · refine c.trans ?_
    refine (congrArg cre (s.eval (t.lip_normal _))).symm.trans ?_
    rw [Test.induced, Meridian.wedge_add_left, Meridian.wedge_smul_left,
      Meridian.wedge_self, mul_zero, zero_add, Meridian.wedge_smul_left,
      mul_left_comm, t.wedge_line, mul_one]
    rfl
  · exact (MovingLoop.pos_chart (MovingLoop.height_mem (t.arg_ok s.test))).ne'
  · exact norm_ne_zero_iff.mp ((MovingLoop.norm_dot_lHat (t.mark_mem s.test)).trans_ne one_ne_zero)

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [SkylineLaw] [ProtocolLaw] [MalletLaw] in
lemma potential_trace :
    traceφ l s.i s.n.1 = ↑((pic l).total ChamberSolution.charge s.i s.n).1 := by
  change (index l s.i MovingLoop.phiHat + psiTrace (bidOf l) s.i) s.n.1 = _
  rw [TrigonometricField.add_apply, t.total, Prod.fst_add, map_add, (t.water_match s).1, add_comm,
    ← s.eval (t.lip_radial _ MovingLoop.symbol_phiHat)]
  exact congrArg₂ _ rfl (t.reads_phi _)

omit [ProtocolLaw] in
lemma velocity_trace (i) {n} (hn : n ∈ nodes hours.dom) :
    let v := Trip.cyl n.a ((pic l).total ChamberSolution.charge i n).2
    (traceV l i).via (Packet.ev n.1) = v.via (fun x => Pack.embed (x : 𝓒)) ∧
      ((pic l).rim i n).vel = v := by
  let s : Shore := ⟨i, n, hn⟩
  rw [rim_pic _ _ hn]
  rw [t.total s, Prod.snd_add, (t.water_match s).2, add_comm, ← Gap.spin_add, Trip.cyl_rev]
  obtain ⟨r, z⟩ := t.velocity s.test
  have a : s.test.Reads (V l).a 0 := by rw [V_a]; exact .zero
  constructor
  · have e := congrArg₂ Prod.mk (s.sees t rec_Vr r)
      (congrArg₂ Prod.mk (s.sees t rec_Vz z) (s.sees t rec_Va a))
    exact e
  · have e := congrArg₂ Prod.mk r.val (congrArg₂ Prod.mk z.val a.val)
    exact e

end Take

/-! ## Cell values -/

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
  [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma axis_eval {f : Sound} (e : Packet.da f = 0) (x a) :
    Packet.eval x a f = Packet.eval x 0 f := by
  refine (Packet.hasSum_eval x a f).unique ?_
  have terms (i : Label) :
      wave (Label.m i * a) * f i x = wave (Label.m i * 0) * f i x := by
    have c : Label.im i • f i = 0 := congrArg (fun f : Sound => f i) e
    rcases smul_eq_zero.mp c with h|h
    · have n : AsymptoticField.cI ≠ 0 := norm_pos_iff.mp (by simp)
      have m : Label.m i = 0 := by simpa [Label.im_eq, n] using h
      simp [m]
    · simp [h]
  simp_rw [terms]
  exact Packet.hasSum_eval ..

omit [MovingLoop.Wind] [MovingLoop.Room] [Protocol] [BankJump] [EngineLaw] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw]
  [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma Lift.cell {l f} (h : Lift l f) (b i s a) :
    Packet.eval ((s.node.1, s.y), s.q) a (f b i) = ↑(value b i s f) := by
  have d : Packet.da (f b i) = 0 := by rw [← da_apply, h.axis]; rfl
  have r : star (f b i) = f b i := congrArg (fun f : Volume => f b i) h.real
  rw [axis_eval d]
  exact (ofReal_cre (by rw [← Packet.eval_star, r])).symm

/-! ## Thinness and conclusion -/

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
  [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma Test.norm_le {f : Volume} {M : ℝ} (h : ∀ s : Test, ‖s.eval f‖ ≤ M) : ‖f‖ ≤ M :=
  norm_le_of_strip fun b i =>
    Packet.norm_le_sector fun χ => TrigonometricField.norm_le fun x hx => h ⟨b, i, χ, x, hx⟩

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
  [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma Test.Reads.norm {s : Test} {f x} (e : s.Reads f x) : ‖s.eval f‖ = ‖x‖ :=
  (congrArg _ e).trans (norm_algebraMap' ..)

omit [FarApart] [Engine] [Protocol] [BankJump] [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec]
  [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood]
  [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Cavity.Reference] [Cavity.RefGood] in
lemma norm_height {x y z} (m : (x, y) ∈ MovingLoop.areaTube) (n : (x, z) ∈ MovingLoop.areaTube) :
    ‖MovingLoop.r x‖ * ‖MovingLoop.height (x, y) - MovingLoop.height (x, z)‖ = ‖y-z‖ := by
  have h := MovingLoop.height_mem n
  have d := MovingLoop.norm_areaY_sub (MovingLoop.height_mem m) h
  rw [MovingLoop.areaY_height m] at d
  change ‖y - MovingLoop.areaY ((x, z).1, _)‖ = _ at d
  rw [MovingLoop.areaY_height n] at d
  exact d.symm

namespace Take

variable {slow red : Bool} {l : Load} (t : Take slow red l)
include t

section

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [Cavity.Reference] [Cavity.RefGood]

/-- Weighted thickness estimate, comparing across the layer.
We pay one inverse radius to convert area increment to height
increment. The weight matters particularly in fitting the whole
layer into a collar of the inner bank. -/
lemma thickness_cost (s : Test) :
    ‖MovingLoop.r s.base‖ * ‖s.eval (h l - ink (rise l .inner))‖ ≤
      MovingLoop.weight s.base * thin := by
  let p : Shore := ⟨.inner, (s.base, 0), s.skin.1⟩
  have read {f g x} (lip : p.endpt.lip f = simple g) (e : p.test.Reads f x) :
      s.Reads (ink g) x :=
    s.reads_ink ((p.eval lip).symm.trans e)
  have rh := (t.height s).sub (read (t.lip_h .inner) (t.height p.test))
  have ry := (t.reads s rec_area).sub (read (t.lip_area .inner) (t.reads p.test rec_area))
  have c : ‖s.eval (area l - ink (bankY l .inner))‖ ≤ MovingLoop.weight s.base * thin := by
    rw [area, ← t.read_sing, ← read_sub, t.eval_read, Packet.sector_apply]
    have d := (((t.work s.b s.i).costs _ s.ok).y_inc.at_small sticker_small).ev (s.place l).2
    exact (Pack.norm_sector_le ..).trans d
  rw [ry.norm, ← norm_height (t.arg_ok s) (t.arg_ok p.test)] at c
  rw [rh.norm]; exact c

lemma thickness :
    ‖h l - page.lift (story l).inner.h‖ ≤ scalePowerNorm (-1.1) := by
  have e := (story_lip_h l .inner).trans (t.lip_h _)
  change (story l).inner.h = _ at e
  rw [e]
  change ‖h l - ink (rise l .inner)‖ ≤ _
  refine Test.norm_le fun s => ?_
  trop [r_cost_lower s.base, t.thickness_cost s, MovingLoop.weight_le s.base]

lemma rise_clean (i) : Clean false (rise l i) := by
  obtain ⟨z, c, e⟩ := rec_h.lip t (endpt i)
  rw [t.lip_h] at e
  rw [simple_inj e]
  exact c

end

lemma exact : Exact l where
  laws := t.laws
  meets i := t.meets i
  radius := t.radius_k
  quiet := t.quiet
  late := t.late
  rise i := (story_lip_h l i).trans (t.lip_h i)
  rim_height := t.rim_height
  rise_clean := t.rise_clean
  rise_at := t.rise_at
  rim_p i := by
    rw [rim_story]
    exact rec_pressure.lip t (endpt i)
  thin := t.thickness
  cell b i s a := patch_congr
    (f := fun f => Packet.eval ((s.node.1, s.y), s.q) a (f b i)) (g := fun f => ↑(value b i s f))
    fun sc => (sc.lift t).cell b i s a
  traceφ i n h := t.potential_trace ⟨i, n, h⟩
  traceV i n h := (t.velocity_trace i h).1
  lift_u := rec_u.lift t
  lift_w := rec_w.lift t
  lift_h := rec_h.lift t
  lift_k := rec_k.lift t
  lift_m := rec_m.lift t
  lift_p := rec_pressure.lift t

end Take

theorem law : EulerLaw where
  backdrop_eval := backdrop_eval
  exact v := Take.exact (perform_lit v)
  disc d v s := Arc.story ⟨d, fun z h => perform_lit (v z h), s⟩

end HarmonicTransfer.SingleStress

end

end OAI.MathematicalPhysics.NavierStokes
