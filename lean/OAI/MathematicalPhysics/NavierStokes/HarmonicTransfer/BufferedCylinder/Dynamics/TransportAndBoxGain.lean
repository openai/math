module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.VelocityEstimatesFromWeakControl
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.RegularityOfEquations
public import OAI.Analysis.AsymptoticField.Material
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.ColAdjoint


open OAI.Analysis AsymptoticField.PlanarIsometry
open AsymptoticField.SeparatedParameters
open AsymptoticField.SpatialIntegral PotentialTheory.BiotSavart
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Dynamics
open AsymptoticField Set Voxel Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

variable [Scale]

/-!
## Small transverse drift by a curl trick
-/

section

variable [Params] {T : Tube} {x y : AsymptoticVector3}

omit [Params] in
lemma Peer.ann (p : Peer T x y) (a : x ∈ T.annulus) : y ∈ T.annulus :=
  ⟨p.mem, p.hor.trans (a.2.trans p.radius.symm)⟩

/-- Bounds on all the peers needed to harvest directional estimates
from tameness. -/
def Around {Y : Type} (f : Frame) (x : AsymptoticVector3) (Q : Frame → AsymptoticVector3 → Y)
    (P : Y → Prop) : Prop :=
  ∀ δ ∈ phases, ∀ y, Peer f.tube x y → P (Q (rephase f δ) y)

/-- Covector paying for transverse coefficient of curl. -/
def Priced (T : Tube) (x : AsymptoticVector3) (A : ℝ) (v : AsymptoticVector3) : Prop :=
  ‖hor v‖ ≤ T.radius x * A / T.depth x ∧ ‖v 2‖ ≤ T.radius x ^ 2 * A

/-- Bound for high part of the registered velocity. -/
abbrev highCost (T : Tube) (x : AsymptoticVector3) :=
  T.radius x * dn (-0.89) / T.depth x ^ 3

variable [FarApart]

/-- Estimates on the residual transport velocity. -/
structure Calm (f : Frame) (x : AsymptoticVector3) : Prop where
  size : ‖f.u x‖ ≤ max (lowCost f.tube x) (highCost f.tube x)
  hor : ‖hor (f.u x)‖ ≤ ‖hor x‖ * dn (-0.88)
  vert : ‖f.u x 2‖ ≤ dn (-0.66) / f.tube.depth x
  normal : ‖normal f.tube x (f.u x)‖ ≤ dn (-1.08)

omit [Params] [FarApart] in
lemma split_u (f : Frame) (c : 𝓡) : f.u = (Ulo c f - centerV f) + Uhi c f := by
  change f.U - centerV f = _
  rw [split_U c f, add_sub_right_comm]

namespace FG
variable {f : Frame} {s} (h : FG f s)

include h

lemma keen {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] {Q : Frame → AsymptoticVector3 → Y} (a : Strong f Q)
    (hx : x ∈ f.tube.space) {B : ℝ}
    (b : Around f x Q (‖·‖ ≤ B)) :
    Sharp f.tube x (fun v => dirDerivWithin univ v (Q f) x) B :=
  sharp h.r a.reg a.tame h.phase hx b

lemma keen_vert {Q : Frame → AsymptoticVector3 → AsymptoticVector3} (a : Strong f Q)
    (hx : x ∈ f.tube.space) {B : ℝ}
    (b : Around f x Q (‖· 2‖ ≤ B)) :
    Sharp f.tube x (fun v => dirDerivWithin univ v (Q f) x 2) B :=
  sharp_map h.r a.reg a.tame h.phase hx vert b

lemma keen_hor {Q : Frame → AsymptoticVector3 → AsymptoticVector3} (a : Strong f Q)
    (hx : x ∈ f.tube.space) {B : ℝ}
    (b : Around f x Q (‖hor ·‖ ≤ B)) :
    Sharp f.tube x (fun v => hor (dirDerivWithin univ v (Q f) x)) B :=
  sharp_map h.r a.reg a.tame h.phase hx hor b

/-- Crucial curl trick on annulus: the normal component uses
only derivatives along tilt and spin (tangential). And only
the horizontal components of the potential need a tilt derivative. -/
lemma trans_curl {Q} (a : Strong f Q)
    (ax : x ∈ f.tube.annulus) {A : ℝ} (p : 0 ≤ A)
    (b : Around f x Q (Priced f.tube x A)) :
    ‖normal f.tube x (ccurl univ (Q f) x)‖ ≤ dn 1e-8 * A := by
  have v := (h.keen_vert a ax.1 fun _ hd _ e => (b _ hd _ e).2).spin
  have j := h.keen_hor a ax.1 fun _ hd _ e => (b _ hd _ e).1
  rw [normal_ccurl h.r ax.1, dotProduct_hor (f.tube.tilt x), dotProduct_hor (O2.spin x),
    tilt_vert h.r ax.1, show O2.spin x 2 = 0 from rfl, one_mul, zero_mul, add_zero]
  trop [ax.2, v, j.spin, j.tilt, h.r.tilt_le ax.1, p, levels h.r ax.1]

variable [NearlyInternal.ColKernelTheory] {c : 𝓡}

lemma uhi (hx : x ∈ f.tube.space) (k : Cut f.tube x c) :
    ‖Uhi c f x‖ ≤ highCost f.tube x := by
  unfold Uhi
  trop [h.norm_high hx k, (h.inv_jet hx).norm, h.stats hx, h.r.radius_pos hx]

lemma uhi_zero (hx : x ∈ f.tube.space) (k : Cut f.tube x c)
    (n : x ∉ f.tube.annulus) :
    Uhi c f x = 0 := by rw [Uhi, h.high_zero hx k n, Matrix.mulVec_zero]

lemma uhi_radial (hx : x ∈ f.tube.space) (k : Cut f.tube x c) :
    ‖Uhi c f x‖ ≤ ‖hor x‖ * dn (-0.89) := by
  by_cases n : x ∈ f.tube.annulus
  · exact (h.uhi hx k).trans (by trop [n.2, h.r.charge_lb hx.1])
  rw [h.uhi_zero hx k n, norm_zero]
  exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

lemma pot_price (hx : x ∈ f.tube.space) (k : Cut f.tube x c) :
    Priced f.tube x (dn (-1.10)) (pullPot c f x) := by
  have l := levels h.r hx
  have u : ‖pullPot c f x‖ ≤ f.tube.radius x ^ 2 * dn (-1.10) / f.tube.depth x := by
    refine (norm_mulVec_le ..).trans ?_
    rw [Matrix.norm_transpose]
    trop [l, (h.J_jet hx).norm, h.stats hx, h.norm_potential hx k]
  exact ⟨(norm_hor_le _).trans (u.trans (by trop [l])),
    (norm_le_pi_norm ..).trans (u.trans (by trop [l]))⟩

lemma trans_hi (hx : x ∈ f.tube.space) (k : Cut f.tube x c) :
    ‖normal f.tube x (Uhi c f x)‖ ≤ dn (-1.09) := by
  by_cases n : x ∈ f.tube.annulus
  · rw [← h.curl_pullPot k.pos hx]
    refine (h.trans_curl (h.strong_pot k.pos) n (show 0 ≤ dn (-1.10) from (Real.exp_pos _).le)
      ?_).trans (by trop [])
    intro δ hd y e
    unfold Priced
    rw [← e.radius, ← e.depth]
    exact (h.vary hd).pot_price e.mem (k.peer e)
  rw [h.uhi_zero hx k n, normal_zero, norm_zero]
  exact (Real.exp_pos _).le

lemma axis_eq (hx : x ∈ f.tube.space) (k : Cut f.tube x c) :
    axisU f x = Ulo c f (foot x) := by
  have m : foot x ∈ f.tube.space := Tube.axis_mem hx
  have n : foot x ∉ f.tube.annulus := fun a =>
    (h.r.radius_pos m).ne' (a.2.symm.trans (by simp [foot_apply]))
  rw [axisU, split_U c f, Pi.add_apply, h.uhi_zero m (k.flat rfl) n, add_zero]

lemma drift_size (hx : x ∈ f.tube.space) :
    ‖f.drift x‖ ≤ lowCost f.tube x := by
  obtain ⟨c, k⟩ := h.cut hx
  apply (norm_hor_le (axisU f x)).trans
  rw [h.axis_eq hx k]
  exact h.ulo (Tube.axis_mem hx) (k.flat rfl)

lemma center_size (hx : x ∈ f.tube.space) :
    ‖centerV f x‖ ≤ lowCost f.tube x := (norm_inj2 _).trans_le (h.drift_size hx)

/-- Transport velocity bounds at a fixed time.
Cancellation in low horizontal after centering; high vanish off
annulus; normal price by curl trick on high. -/
lemma calm (hx : x ∈ f.tube.space) :
    Calm f x := by
  obtain ⟨c, k⟩ := h.cut hx
  let l := Ulo c f x - centerV f x
  have e : f.u x = l + Uhi c f x := congrFun (split_u f c) x
  have d := levels h.r hx
  have v : ‖l 2‖ ≤ dn (-1.74) := by simpa [l, centerV] using h.ulo_vert hx k
  have m : ‖hor l‖ ≤ ‖hor x‖ * dn (-1.10) := by
    dsimp only [l, centerV]
    rw [map_sub, hor_inj2, show f.drift x = hor (axisU f x) from rfl, h.axis_eq hx k, ← map_sub]
    exact (norm_hor_le _).trans (h.diff_ulo hx k)
  have g := h.uhi hx k
  constructor
  · rw [e]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le_max (um_sub (h.ulo hx k) (h.center_size hx)) g)
  · rw [e, map_add]
    trop [m, h.uhi_radial hx k]
  · rw [e, Pi.add_apply]
    trop [v, g, norm_le_pi_norm (Uhi c f x) 2, d]
  · rw [e, normal_add]
    trop [h.trans_hi hx k, normal_le f.tube x l, along_le h.r hx l, v, m]

end FG

end

/-!
## Advection and stretching estimates
-/

section

variable [Params]

/-- Target thin-vector bounds for RHS. -/
structure Slim (T : Tube) (x v : AsymptoticVector3) : Prop where
  size : ‖v‖ ≤ T.radius x * dn (-0.05)
  vert : ‖v 2‖ ≤ T.radius x * dn (-0.05) / T.depthCost x

variable {T : Tube} {x v w : AsymptoticVector3}

lemma Slim.add (s : Slim T x v) (t : Slim T x w) : Slim T x (v+w) :=
  ⟨um_add s.size t.size, um_add s.vert t.vert⟩

lemma Slim.neg (s : Slim T x v) : Slim T x (-v) :=
  ⟨(norm_neg _).trans_le s.size, (norm_neg _).trans_le s.vert⟩

lemma slim (r : T.Ready) (hx : x ∈ T.space)
    (s : ‖v‖ ≤ T.radius x * dn (-0.05) / T.depthCost x) : Slim T x v :=
  ⟨s.trans (by trop [r.radius_pos hx, r.charge_lb hx.1]), (norm_le_pi_norm ..).trans s⟩

/-- Common input bound for either vorticity or tangent. -/
abbrev Thread (T : Tube) (x v : AsymptoticVector3) := Strip T x v (dn 1e-22)

variable [FarApart] [NearlyInternal.ColKernelTheory]

namespace FG
variable {f : Frame} {s} (h : FG f s)
include h

/-- Costing the velocity in the conormal frame. -/
private lemma carry (hx : x ∈ f.tube.space)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [IsUltrametricDist Y]
    (D : AsymptoticVector3 →L[𝓡] Y) {B : ℝ} (a : Sharp f.tube x D B) :
    ‖D (f.u x)‖ ≤ B * dn (-0.07) := by
  have g := h.calm hx
  have b := (norm_nonneg _).trans a.spin
  have t := h.r.charge_lb hx.1
  have z (e : hor x = 0) : hor (f.u x) = 0 :=
    norm_le_zero_iff.mp (g.hor.trans (by rw [e, norm_zero, zero_mul]))
  have m : ‖az f.tube x (f.u x)‖ ≤ dn (-0.60) :=
    (az_le ..).trans (by trop [along_le h.r hx (f.u x), g.hor, g.vert, t])
  rw [← decomp h.r hx z, map_add, map_add, map_smul, map_smul, map_smul]
  trop [a.spin, a.dil, a.tilt, g.normal, m, g.vert, t, b]

lemma advect (hx : x ∈ f.tube.space)
    {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [ModelVectorSpace Y Y₀] [IsUltrametricDist Y]
      {Q : Frame → AsymptoticVector3 → Y} (a : Strong f Q) {B}
    (b : Around f x Q (‖·‖ ≤ B)) :
    ‖dirDerivWithin univ (f.u x) (Q f) x‖ ≤ B * dn (-0.07) :=
  h.carry hx _ (h.keen a hx b)

lemma advect_thread (hx : x ∈ f.tube.space) {Q} (a : Strong f Q)
    (b : ∀ δ ∈ phases, ∀ y ∈ f.tube.space, Thread f.tube y (Q (rephase f δ) y)) :
    Slim f.tube x (dirDerivWithin univ (f.u x) (Q f) x) := by
  have l := levels h.r hx
  have s : Around f x Q (‖·‖ ≤ f.tube.radius x * dn 1e-22) := by
    intro δ hd y e
    rw [← e.radius]
    exact (b _ hd _ e.mem).size
  have z : Around f x Q (‖· 2‖ ≤ f.tube.radius x * dn (-0.04) / f.tube.depthCost x) := by
    intro δ hd y e
    rw [cost_eq, ← e.radius, ← e.depth]
    exact (b _ hd _ e.mem).vert
  exact ⟨(h.advect hx a s).trans (by trop [l]),
    (h.carry hx (vert.comp (fderivWithin 𝓡 (Q f) univ x))
      (h.keen_vert a hx z)).trans (by trop [l])⟩

/-! ### Stretching

Write T for vorticity or material tangent. Split stretching
`∂_T u` into:
* ∂_tilt u times vertical component of T.
  Cheap from tameness/L∞ of u and T thin.
* Remainder: a horizontal derivative of u, further split.
  - Centering makes zero contribution here.
  - On low velocity: small by the horizontal derivative bounds.
  - On high velocity: polar derivatives, using small normal
    component of T, and high velocity smallness plus tameness.
-/

private lemma tilt_u (hx : x ∈ f.tube.space) :
    ‖dirDerivWithin univ (f.tube.tilt x) f.u x‖ ≤ dn (-0.15) := by
  have b : Around f x Frame.u (‖·‖ ≤ dn (-0.16) / f.tube.depth x) := by
    intro δ hd y e
    rw [← e.depth]
    exact ((h.vary hd).calm e.mem).size.trans (by trop [levels h.r e.mem])
  exact (h.keen (sound_u.strong h) hx b).tilt.trans (by trop [h.r.charge_lb hx.1])

private lemma sharp_hi (hx : x ∈ f.tube.space) {c} (k : Cut f.tube x c) :
    Sharp f.tube x (fun v => dirDerivWithin univ v (Uhi c f) x)
      (highCost f.tube x) := by
  apply h.keen (h.strong_hi k.pos) hx
  intro δ hd y e
  rw [highCost, ← e.radius, ← e.depth]
  exact (h.vary hd).uhi e.mem (k.peer e)

private lemma split_horiz (hx : x ∈ f.tube.space) {c} (k : Cut f.tube x c) (e : v 2 = 0) :
    dirDerivWithin univ v f.u x = dirDerivWithin univ v
      (Ulo c f) x + dirDerivWithin univ v (Uhi c f) x := by
  have z : dirDerivWithin univ v (centerV f) x = 0 := by
    have a := h.plane_center.dirDerivWithin_factor h.phase hx v
      (asymptoticUnitVec 2) (by simp [asymptoticUnitVec])
    rw [e, zero_smul] at a
    exact a
  have a := ((h.reg_Ulo k.pos).regAt (f.tube.isOpen_space.mem_nhds hx)).cdat v
  have b := ((sound_center.strong h).here hx).cdat v
  have d := ((h.strong_hi k.pos).here hx).cdat v
  rw [split_u f c]
  exact ((a.sub b).add d).eqn.trans (by rw [z, sub_zero])

omit [NearlyInternal.ColKernelTheory] in
private lemma slim_low (hx : x ∈ f.tube.space) {c} (k : Cut f.tube x c) (e : v 2 = 0)
    (t : ‖v‖ ≤ f.tube.radius x * dn 0.01) :
    Slim f.tube x (dirDerivWithin univ v (Ulo c f) x) := by
  have l := levels h.r hx
  exact ⟨(h.dirDerivWithin_ulo hx k e).trans (by trop [t, l]),
    (h.dirDerivWithin_ulo_vert hx k e).trans (by trop [t, l])⟩

private lemma slim_hi (hx : x ∈ f.tube.space) {c} (k : Cut f.tube x c) {a b : 𝓡}
    (na : ‖a‖ ≤ dn (-0.4)) (nb : ‖b‖ ≤ dn 0.01) :
    Slim f.tube x (dirDerivWithin univ (a • dil x + b • O2.spin x) (Uhi c f) x) := by
  have q := h.sharp_hi hx k
  unfold dirDerivWithin at q ⊢
  rw [map_add, map_smul, map_smul]
  apply slim h.r hx
  trop [na, nb, levels h.r hx, q.spin, q.dil]

lemma stretching (ax : x ∈ f.tube.annulus) (t : Thread f.tube x v) :
    Slim f.tube x (dirDerivWithin univ v f.u x) := by
  let w := normal f.tube x v • dil x + az f.tube x v • O2.spin x
  have z : hor x ≠ 0 := norm_pos_iff.mp ((h.r.radius_pos ax.1).trans_eq ax.2.symm)
  have e : dirDerivWithin univ v f.u x =
      dirDerivWithin univ w f.u x + v 2 • dirDerivWithin univ (f.tube.tilt x) f.u x := by
    unfold dirDerivWithin
    rw [← map_smul, ← map_add, show w + _ = v from decomp h.r ax.1 (fun j => (z j).elim)]
  have l := levels h.r ax.1
  have b : ‖az f.tube x v‖ ≤ dn 0.01 :=
    (az_le ..).trans (by trop [along_le h.r ax.1 v, t.size, t.vert, ax.2, l])
  have m : ‖w‖ ≤ f.tube.radius x * dn 0.01 := by
    unfold w
    trop [b, t.normal, ax.2]
  obtain ⟨_, k⟩ := h.cut ax.1
  have hz : w 2 = 0 := by simp [w, dil_apply]
  rw [e, h.split_horiz ax.1 k hz]
  exact ((h.slim_low ax.1 k hz m).add (h.slim_hi ax.1 k t.normal b)).add
    (slim h.r ax.1 (by trop [t.vert, l, h.tilt_u ax.1]))

end FG

end

/-!
## Thin-vector estimates on vorticity and tangent RHSs
-/

section

variable [Params]

/-- RHS bounds including the normal component. -/
structure Sleek (T : Tube) (x v : AsymptoticVector3) : Prop extends Slim T x v where
  normal : ‖normal T x v‖ ≤ dn (-0.5)

variable {T : Tube} {x v w : AsymptoticVector3}

lemma Sleek.add (s : Sleek T x v) (t : Sleek T x w) : Sleek T x (v+w) := by
  refine ⟨s.toSlim.add t.toSlim, ?_⟩
  rw [normal_add]
  exact um_add s.normal t.normal

variable [FarApart]

omit [FarApart] in
lemma sleek_zero (r : T.Ready) (hx : x ∈ T.space) : Sleek T x 0 := by
  refine ⟨slim r hx ?_, ?_⟩
  · trop [levels r hx]
  rw [normal_zero, norm_zero]
  exact (Real.exp_pos _).le

lemma Sleek.coe_narrow (s : Sleek T x v) (r : T.Ready) (hx : x ∈ T.space) :
    Narrow T x (dscale 0.002 • v) := by
  have l := levels r hx
  constructor
  · trop [s.size, l]
  · rw [Pi.smul_apply]
    trop [s.vert, l]
  rw [normal_smul]
  trop [s.normal]

omit [Params] [FarApart] in
lemma cross_parts (v w : AsymptoticVector3) :
    hor (v ⨯₃ w) = v 2 • O2.spin2 (hor w) - w 2 • O2.spin2 (hor v) ∧
    (v ⨯₃ w) 2 = O2.spin2 (hor v) ⬝ᵥ hor w := by
  constructor
  · ext i
    fin_cases i <;> simp [cross_apply] <;> ring
  simp [cross_apply, dotProduct, Fin.sum_univ_two]
  ring

namespace FG
variable {f : Frame} {s} (h : FG f s)
include h

lemma thread_m (hx : x ∈ f.tube.space) : Thread f.tube x (f.m x) :=
  ⟨(h.strip_m hx).size.trans (by trop [h.r.radius_pos hx]),
    (h.strip_m hx).vert, (h.strip_m hx).normal⟩

lemma sleek_tension (ax : x ∈ f.tube.annulus) :
    Sleek f.tube x (ccurl univ (tension f) x) := by
  let z := ccurl univ (tension f) x
  have a : ‖z‖ ≤ dn (-80000) := (sound_tension.curl.bound h ax.1).trans (by trop [])
  have l := levels h.r ax.1
  have b : ‖along f.tube x z‖ ≤ dn (-79000) :=
    (along_le h.r ax.1 z).trans (by trop [a, norm_le_pi_norm z 2, ax.2, l])
  exact ⟨slim h.r ax.1 (a.trans (by trop [l])),
    (normal_le f.tube x z).trans (by trop [b, ax.2, l])⟩

variable [NearlyInternal.ColKernelTheory]

lemma price_cross (ax : x ∈ f.tube.annulus) (t : Thread f.tube x v) :
    Priced f.tube x (dn (-0.60)) (f.u x ⨯₃ v) := by
  have g := h.calm ax.1
  have l := levels h.r ax.1
  constructor
  · rw [(cross_parts ..).1]
    trop [t.size, t.vert, g.vert, g.hor, ax.2, l]
  rw [(cross_parts ..).2]
  trop [t.size, g.hor, ax.2, l]

/-- Transport part in each vector RHS. For the normal
coefficient use the curl trick again, on the cross product. -/
lemma transport (ax : x ∈ f.tube.annulus) {Q B} (a : Sound Q B)
    (b : ∀ δ ∈ phases, ∀ y ∈ f.tube.space, Thread f.tube y (Q (rephase f δ) y))
    (d : cdiv univ (Q f) x = 0) :
    Sleek f.tube x (ccurl univ (fun y => f.u y ⨯₃ Q f y) x) := by
  have q := a.strong h
  constructor
  · rw [Material.curl_cross ((sound_u.strong h).here ax.1) (q.here ax.1),
      h.div_u ax.1, d, zero_smul, zero_smul, sub_zero, sub_zero, sub_eq_add_neg]
    exact (h.stretching ax (b _ h.phase _ ax.1)).add (h.advect_thread ax.1 q b).neg
  refine (h.trans_curl ((sound_u.cross a).strong h) ax
    (show 0 ≤ dn (-0.60) from (Real.exp_pos _).le) ?_).trans (by trop [])
  intro δ hd y e
  unfold Priced
  rw [← e.radius, ← e.depth]
  exact (h.vary hd).price_cross (e.ann ax) (b _ hd _ e.mem)

lemma sleek_flux (ax : x ∈ f.tube.annulus) :
    Sleek f.tube x (ccurl univ (flux f) x) := by
  unfold flux
  rw [(((sound_u.cross sound_w).strong h).here ax.1).ccurl_add
    ((sound_tension.strong h).here ax.1)]
  exact (h.transport ax sound_w (fun _ hd _ hy => (h.vary hd).strip_w hy)
    (h.w_div ax.1)).add (h.sleek_tension ax)

lemma sleek_rhs_w (hx : x ∈ f.tube.space) : Sleek f.tube x (vort (f.rhs x)) := by
  by_cases e : x ∈ f.tube.marked
  · exact h.sleek_flux e.2
  rw [((null_iff _).mp (h.rhs_support hx e)).1]
  exact sleek_zero h.r hx

lemma sleek_rhs_m (hx : x ∈ f.tube.space) : Sleek f.tube x (tangent (f.rhs x)) := by
  by_cases e : x ∈ f.tube.marked
  · exact h.transport e.2 sound_m (fun _ hd _ hy => (h.vary hd).thread_m hy) (h.m_div hx)
  rw [((null_iff _).mp (h.rhs_support hx e)).2.1]
  exact sleek_zero h.r hx

lemma size_rhs_disp (hx : x ∈ f.tube.space) :
    ‖disp (f.rhs x)‖ ≤ dn (-0.05) :=
  (norm_neg _).trans_le ((h.advect hx h.field_label
    (fun _ hd _ e => (h.vary hd).label_le e.mem)).trans (by trop []))

lemma size_rhs_weight (hx : x ∈ f.tube.space) :
    ‖weight (f.rhs x)‖ ≤ dn (-0.05) :=
  (norm_neg _).trans_le ((h.advect hx h.field_a
    (fun _ hd _ e => (h.vary hd).a_le e.mem)).trans (by trop []))

lemma size_rhs_shift (hx : x ∈ f.tube.space) :
    ‖shift (f.rhs x)‖ ≤ lowCost f.tube x := h.drift_size hx

end FG

end

/-!
## Quadratic velocity structure of vorticity RHS, modulo divergence
-/

section

variable {x : AsymptoticVector3}

abbrev testCurl (φ : AsymptoticVector3 → AsymptoticVector3) := ccurl univ φ

abbrev fieldPush (f : Frame) (ψ : AsymptoticVector3 → AsymptoticVector3)
    (y : AsymptoticVector3) := f.J y *ᵥ ψ y

abbrev centerPush (f : Frame) := fieldPush f (centerV f)

/-- Current absorbing divergence terms. When φ is a localized test,
this too is supported in that window, so divergence drops out. -/
def current (f : Frame) (φ : AsymptoticVector3 → AsymptoticVector3) (y : AsymptoticVector3) :=
  (flux f y ⨯₃ φ y) +
    (2⁻¹ * (V f y ⬝ᵥ V f y) - V f y ⬝ᵥ centerPush f y) • testCurl φ y -
    (V f y ⬝ᵥ fieldPush f (testCurl φ) y) • f.u y

private lemma div_calc {u φ G V ψ C P : AsymptoticVector3 → AsymptoticVector3} {T : AsymptoticVector3}
    (hu : RegularAt u x) (hφ : RegularAt φ x) (hg : RegularAt G x)
    (hv : RegularAt V x) (hψ : RegularAt ψ x) (hc : RegularAt C x) (hp : RegularAt P x)
    (du : cdiv univ u x = 0) (dψ : cdiv univ ψ x = 0)
    (fl : G x ⬝ᵥ ccurl univ φ x =
      (V x - C x) ⬝ᵥ dirDerivWithin univ (ψ x) V x -
        P x ⬝ᵥ dirDerivWithin univ (u x) V x + T ⬝ᵥ ψ x) :
    φ x ⬝ᵥ ccurl univ G x -
      cdiv univ (fun y => (G y ⨯₃ φ y) +
        (2⁻¹ * (V y ⬝ᵥ V y) - V y ⬝ᵥ C y) • ψ y - (V y ⬝ᵥ P y) • u y) x =
      T ⬝ᵥ ψ x + V x ⬝ᵥ dirDerivWithin univ (ψ x) C x + V x ⬝ᵥ dirDerivWithin univ (u x) P x := by
  have two := RegularAt.const (p := x) (2 : 𝓡)⁻¹
  have a := two.mul (hv.dot hv)
  have e := a.sub (hv.dot hc)
  have f := hg.cross hφ
  have p := hv.dot hp
  rw [(f.add (e.smul hψ)).cdiv_sub (p.smul hu), f.cdiv_add (e.smul hψ),
    NearlyInternal.RegAt.cdiv_cross hg hφ, dotProduct_comm (ccurl univ G x), fl, sub_dotProduct,
    e.cdiv_smul hψ, p.cdiv_smul hu, du, dψ,
    a.cdr.dirDerivWithin_sub (hv.dot hc).cdr,
      two.cdr.dirDerivWithin_mul (hv.dot hv).cdr, dirDerivWithin_const,
    hv.dirDerivWithin_dotProduct hv, hv.dirDerivWithin_dotProduct hc, hv.dirDerivWithin_dotProduct hp,
    dotProduct_comm (dirDerivWithin _ _ V _) (V x), dotProduct_comm (P x), dotProduct_comm (C x)]
  ring

namespace FG
variable [Params] [FarApart] [NearlyInternal.ColKernelTheory]
  {f : Frame} {s} (h : FG f s)

include h

lemma regV : RegularOn (V f) f.tube.space := (sound_V.strong h).slice
lemma reg_flux : RegularOn (flux f) f.tube.space := (sound_flux.strong h).slice

omit [NearlyInternal.ColKernelTheory] in
lemma push_u (hx : x ∈ f.tube.space) : f.J x *ᵥ f.u x = V f x - centerPush f x := by
  rw [Frame.u, Frame.U, Matrix.mulVec_sub, mulVec_inv _ (h.unit hx)]
  rfl

lemma w_axial (hx : x ∈ f.tube.space) :
    f.w x = AsymptoticField.axial ((f.J x)ᵀ * jacobianWithin univ (V f) x) := by
  have a := h.curl_pull hx h.regular_b
  rw [h.curl_b, h.raw_ω hx] at a
  exact ((inv_mulVec _ (h.unit hx) (f.w x)).symm.trans a.symm).trans
    (ccurl_jacobianWithin_transpose (h.at_S hx) ((sound_V.strong h).here hx))

lemma flux_dot (hx : x ∈ f.tube.space) (v) :
    flux f x ⬝ᵥ v =
      (V f x - centerPush f x) ⬝ᵥ dirDerivWithin univ v (V f) x -
      (f.J x *ᵥ v) ⬝ᵥ dirDerivWithin univ (f.u x) (V f) x + tension f x ⬝ᵥ v := by
  rw [flux, add_dotProduct, dotProduct_comm _ v, ← triple_product_permutation,
    dotProduct_comm (f.w x), h.w_axial hx, dot_cross_axial,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, jacobianWithin_mulVec, jacobianWithin_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, h.push_u hx,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma regCenter : RegularOn (centerPush f) f.tube.space :=
  h.reg_J.mulVec (sound_center.strong h).slice

/-- Stress-divergence trick here. In weak form (integrating after
dotting against a localized test φ), the cost of the vorticity
RHS reduces to terms with two velocity factors or with tension,
and no derivatives falling on V (though we do differentiate the
centering velocity). -/
lemma identity {φ} (hx : x ∈ f.tube.space) (r : Regular φ) :
    φ x ⬝ᵥ vort (f.rhs x) - cdiv univ (current f φ) x =
      tension f x ⬝ᵥ testCurl φ x +
      V f x ⬝ᵥ dirDerivWithin univ (testCurl φ x) (centerPush f) x +
      V f x ⬝ᵥ dirDerivWithin univ (f.u x) (fieldPush f (testCurl φ)) x := by
  have n := f.tube.isOpen_space.mem_nhds hx
  have t := r.regAt (x := x) univ_mem
  exact div_calc (h.reg_u.regAt n) t (h.reg_flux.regAt n)
    (h.regV.regAt n) t.ccurl (h.regCenter.regAt n)
    (P := fieldPush f (testCurl φ)) ((h.reg_J.regAt n).mulVec t.ccurl)
    (h.div_u hx) t.cdiv_ccurl (h.flux_dot hx _)

lemma regular_current {φ} (r : Regular φ) : RegularOn (current f φ) f.tube.space := by
  have t := (r.ccurl_univ isOpen_univ).mono (subset_univ f.tube.space)
  have v := h.regV
  have e := ((RegularOn.const (2 : 𝓡)⁻¹).mul (v.dot v)).sub (v.dot h.regCenter)
  exact ((h.reg_flux.cross (r.mono (subset_univ _))).add (e.smul t)).sub
    ((v.dot (h.reg_J.mulVec t)).smul h.reg_u)

end FG

end

/-!
## Propagation of the weak estimate for vorticity
-/

section

open Metric

variable [Params]

private abbrev scale (r : ℝ) := r * dn (-1e-5)

namespace Atom
variable {T : Tube} {x r φ} (a : Atom T x r φ)
include a

private lemma pos_scale : 0 < scale r := mul_pos a.pos (Real.exp_pos _)

private lemma test_jet (y) :
    JetBound (closedBall 0 (scale r)) (testCurl φ) y (scale r)⁻¹ := by
  refine JetBound.pi (inv_pos.mpr a.pos_scale).le fun i => ?_
  simp only [testCurl, ccurl_apply]
  have c j k := ((a.jet y).dirDerivWithin_ball a.pos_scale (asymptoticUnitVec j)).apply k
  simp only [norm_asymptoticUnitVec, one_div, one_mul] at c
  exact (c _ _).sub_same (c _ _)

private lemma supp_current (f : Frame) :
    Function.support (current f φ) ⊆ closedBall x r := by
  intro y hy
  by_contra e
  have n : φ =ᶠ[𝓝 y] fun _ => 0 :=
    Eventually.mono (isClosed_closedBall.isOpen_compl.mem_nhds e)
      fun _ hz => not_ne_iff.mp fun g => hz (a.supp g)
  apply hy
  simp [current, n.self_of_nhds, fieldPush, testCurl, ccurl_congr n]

private lemma div_save [FarApart] {g : AsymptoticVector3 → AsymptoticVector3}
    (reg : RegularOn g T.space) (sup : Function.support g ⊆ closedBall x r)
    {w} (n : NearlyInternalOn w T.space) {A}
    (b : ∀ y ∈ closedBall x r, ‖φ y ⬝ᵥ w y - cdiv univ g y‖ ≤ A) :
    ‖spaceIntegral (fun y => φ y ⬝ᵥ w y)‖ ≤ A * r ^ 3 := by
  have rg := local_regular a.center a.tiny reg sup
  have sg := local_space a.center a.tiny reg.ni sup
  have sd : Function.support (cdiv univ g) ⊆ closedBall x r :=
    subset_closure.trans ((tsupport_cdiv_subset ..).trans (closure_minimal sup isClosed_closedBall))
  have q : Spaceable (cdiv univ g) := ⟨(rg.cdiv uniqueDiffOn_univ).ni, sg.2.cdiv _⟩
  have p := a.dot_space n
  rw [← sub_zero (spaceIntegral _), ← NearlyInternal.spaceIntegral_cdiv_bounded rg sg.2,
    ← spaceIntegral_sub p q]
  exact ball_integral a.pos (p.sub q).ni
    ((Function.support_sub ..).trans (union_subset (a.dot_supp w) sd)) b

end Atom

namespace FG
variable [FarApart] [NearlyInternal.ColKernelTheory]
  {f : Frame} {s} (h : FG f s) {x y : AsymptoticVector3}

include h

/-- In the bulk the axis correction is very light,
with all jets at a near-unity scale (via axial tameness). -/
private lemma center_jet (b : Bulk f.tube x) :
    JetBound (closedBall 0 (dn (-1e-7))) (centerPush f) x (dn (-1.73)) := by
  have d := b.charge h.r
  have c := h.plane_center.jet h.r h.phase b.mem fun _ hd _ hy e =>
    ((h.vary hd).center_size hy).trans
      (show lowCost f.tube _ ≤ dn (-1.739) by trop [e, d])
  refine ((h.bulk_J b).mulVec (c.mono_set ?_)).mono (by trop [])
  intro v hv
  exact (norm_le_pi_norm v 2).trans
    ((mem_closedBall_zero_iff.mp hv).trans (by trop [d]))

private lemma bulk_u (b : Bulk f.tube x) :
    ‖f.u x‖ ≤ weakRadius f.tube x * dn (-0.889) :=
  (h.calm b.mem).size.trans (by trop [b.charge h.r, levels h.r b.mem])

variable {r : ℝ} {φ}

private lemma pointwise (a : Atom f.tube x r φ) (b : Bulk f.tube y) :
    ‖φ y ⬝ᵥ vort (f.rhs y) - cdiv univ (current f φ) y‖ ≤
      weakLoss f.tube y r * dn (-1.76) := by
  rw [h.identity b.mem a.reg]
  have sub := closedBall_subset_closedBall (x := (0 : AsymptoticVector3))
    (show scale r ≤ dn (-1e-7) by trop [a.pos, a.small])
  have j := a.test_jet y -- one inverse radius price
  have c := (h.center_jet b).mono_set sub
  have p : JetBound (closedBall 0 (scale r)) (fieldPush f (testCurl φ)) y
      (dn 1e-9 * (scale r)⁻¹) :=
    ((h.bulk_J b).mono_set sub).mulVec j
  have m := (c.dirDerivWithin_ball a.pos_scale (testCurl φ y)).norm
  have n := (p.dirDerivWithin_ball a.pos_scale (f.u y)).norm
  trop [m, n, j.norm, h.bulk_u b, h.norm_V b.mem, sound_tension.bound h b.mem,
    h.r.radius_pos b.mem, a.pos, a.small]

lemma ni_rate : NearlyInternalOn (fun y => vort (f.rhs y)) f.tube.space :=
  (((sound_rhs.strong h).slice).clm vort).ni

private lemma atom_rate (a : Atom f.tube x r φ) :
    ‖spaceIntegral (fun y => φ y ⬝ᵥ vort (f.rhs y))‖ ≤
      weakLoss f.tube x r * dn (-1.76) * r ^ 3 := by
  by_cases e : dn (-30) < f.tube.radius x
  · refine a.div_save (h.regular_current a.reg) (a.supp_current f) h.ni_rate ?_
    intro y hy
    have er := a.radius h.r hy
    simpa only [weakLoss, weakRadius, er] using h.pointwise a
      ⟨a.subspace hy, e.trans_eq er.symm⟩
  refine ball_integral a.pos (a.dot_space h.ni_rate).ni (a.dot_supp _) ?_
  intro y hy
  trop [(a.jet y).norm, (h.sleek_rhs_w (a.subspace hy)).size,
    a.radius h.r hy, le_of_not_gt e, h.r.radius_pos a.center, a.pos]

lemma weak_rhs :
    Weak f.tube (dn (-1.75)) (fun x => dscale 0.002 • vort (f.rhs x)) := by
  intro x hx r p q φ t b j
  have a : Atom f.tube x r φ := ⟨hx, p, q, t, b, j⟩
  simp only [dotProduct_smul]
  rw [spaceIntegral_smul (a.dot_space h.ni_rate)]
  trop [h.atom_rate a, h.r.radius_pos hx, p]

end FG

end

/-!
## Instantaneous estimates: Picard RHS and physical bounds
-/

section

variable [Params] [FarApart] [NearlyInternal.ColKernelTheory]
variable {f : Frame} {s : Straight}

lemma FG.snapshot (h : FG f s) : f.Bounds where
  bij_shiftX := h.bij_shiftX
  reg_S := h.reg_S
  inj_S := h.inj_S
  norm_S := h.norm_S
  det := h.det
  norm_J := h.norm_J
  norm_inv := h.norm_inv
  raw_S := h.raw_S
  window := h.window
  support := h.support
  norm_ω := h.norm_ω
  norm_W := h.norm_W
  norm_W_eq := h.norm_W_eq
  div_W := h.div_W
  reg_u := h.reg_u
  div_u := h.div_u
  force_eq := h.force_eq
  norm_b := h.norm_b
  norm_u hx := (h.calm hx).size.trans (by trop [levels h.r hx])
  tiny hx b := h.cold_small (h.cold hx fun n => b.not_gt n.big)
  exterior e := h.cold_small (FG.cold_ext e)

lemma FG.small_rhs (h : FG f s) :
    Box f.tube s (dscale 0.002 • joint f Frame.rhs) where
  toAdmissible := admissible_smul h.rhs_admissible _
  weak hd := by
    simp only [Pi.smul_apply, ContinuousLinearMap.map_smul]
    exact (h.vary hd).weak_rhs
  vort hx := by
    rw [Pi.smul_apply, ContinuousLinearMap.map_smul]
    exact ((h.vary hx.1).sleek_rhs_w hx.2).coe_narrow h.r hx.2
  tangent hx := by
    rw [Pi.smul_apply, ContinuousLinearMap.map_smul]
    exact ((h.vary hx.1).sleek_rhs_m hx.2).coe_narrow h.r hx.2
  shift hx := by
    rw [Pi.smul_apply, ContinuousLinearMap.map_smul, joint]
    trop [(h.vary hx.1).size_rhs_shift hx.2]
  disp hx := by
    rw [Pi.smul_apply, ContinuousLinearMap.map_smul, joint]
    trop [(h.vary hx.1).size_rhs_disp hx.2]
  weight hx := by
    rw [Pi.smul_apply, ContinuousLinearMap.map_smul, joint]
    trop [(h.vary hx.1).size_rhs_weight hx.2]

lemma small_rhs_aux {T s X σ} (h : State.Good T s X) (a : σ.Good T) :
    Box T s (dscale 0.002 • rhs T σ X) := by
  exact FG.small_rhs (show FG ⟨T, σ, X, 0⟩ s from ⟨h, a, zero_phase⟩)

end

end HarmonicTransfer.BufferedCylinder.Dynamics

end

end OAI.MathematicalPhysics.NavierStokes
