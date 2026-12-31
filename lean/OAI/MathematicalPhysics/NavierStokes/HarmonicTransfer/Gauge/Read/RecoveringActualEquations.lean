module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gauge.Read.Height
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StateSync


open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Gauge.Read

open Analysis.AsymptoticField Set ThroughLayer FiberEquations ExteriorPotential
open ContinuationToEmission
open scoped FastPack FastEnds
variable [Scale]

variable {s : Segment} {c : State s.tile} {a : Base s.tile} {q : Side → TracePair s.tile}
  {times : Set 𝓡} {r : Set (𝓡 × 𝓡)}

local macro "P" : term => `(page s)
local macro "W" : term => `(surface s)
local macro "F" : term => `(Story.film (story s c a q))
local macro "L" : term => `(Page.Layer (page s) (over s r))
local macro "B" : term => `(Page.Base (page s) (over s r))

public lemma sync_play {s' : Segment} {f : Sheet s.tile}
    {g : Sheet s'.tile} (h : Packet.Sync times f g) :
    TrigonometricField.Sync times (play s f) (play s' g) := by
  intro x hx hx' ht
  simp only [play_apply s _ hx, play_apply s' _ hx']
  exact h.playS _ ⟨hx, trivial⟩ ⟨hx', trivial⟩ ht

section
variable [Vacuum] (bg : Background s c a q times r)
include bg

lemma plays {f g : Sheet s.tile} (h : Packet.Sync times f g) :
    B (play s f) (play s g) := by
  intro x hx
  simp only [ev]
  exact sync_play h _ hx.1 hx.1 (bg.times_mem hx)

local macro "rim₀" : term => `(rim s c a q)

lemma jump :
    B ((rim₀ .inner).p + play s c.wall.G - (rim₀ .outer).p) (play s c.wall.R) :=
  (plays bg bg.complete.pressure).left (by simp only [rim, Rim.p, map_sub, map_add])

lemma pressure_close :
    B ((rim₀ .inner).p + play s c.wall.G) (rim₀ .outer).p ↔ Invisible r c.wall.R := by
  rw [invisible, ← Page.Base.sub_zero]
  exact ⟨(jump bg).symm.trans, (jump bg).trans⟩

lemma reduced (e) :
    Packet.Sync times (Packet.red (c.wall.raw a e (q e).pot)) (c.wall.pressure a e) :=
  Wall.red_raw _ _ bg.openTimes (bg.complete.pot e)

lemma dx_pressure [PagesTheory]
    (h : Invisible r (Packet.gz (c.wall.iPress - c.wall.pressure a .inner))) :
    L ((P).dxL (pressure s c a q)) (trim s c.pz) := by
  simp only [invisible, map_sub, Page.Base.sub_zero] at h
  unfold State.pz
  simp only [pressure, rim, Rim.p, map_add, Page.dxL_lift, dx_play,
    trim_add', trim_dz, trim_lift]
  rw [← Packet.gz_red]
  exact (((plays bg (reduced bg _).gz).trans h.symm).lift (subset_dom ..)).add .refl

lemma da_pressure [PagesTheory]
    (h : Invisible r (Packet.da (c.wall.iPress - c.wall.pressure a .inner))) :
    L ((P).daL (pressure s c a q)) (trim s c.pa) := by
  simp only [invisible, map_sub, Page.Base.sub_zero] at h
  unfold State.pa
  simp only [pressure, rim, Rim.p, map_add, Page.daL_lift, da_play,
    trim_add', trim_da, trim_lift]
  rw [← Packet.da_red]
  exact (((plays bg (reduced bg _).da).trans h.symm).lift (subset_dom ..)).add .refl

/-! ## Vacuum traces -/

lemma vel_match (e d) :
    B (play s ((q e).vel (c.wall.y a e) d)) (play s (c.wall.vel a e d)) := by
  apply plays bg
  have v := bg.valid.wall e
  rw [Wall.vel, fullVel, vel_eq_incVel, ← incVel_add v]
  exact Packet.Sync.incVel .refl (bg.complete.pot e) (bg.complete.flux e) v v d

lemma pot_match (e) :
    B (onto s c a q e).φ (play s ((q e).pot + c.wall.rise a e)) := by
  apply plays bg
  have v := bg.valid.wall e
  rw [Wall.rise, intVel_eq_incInt, ← incInt_add v]
  exact Packet.Sync.add .refl
    (Packet.Sync.incInt .refl (bg.complete.pot e) (bg.complete.flux e) v v .w)

variable (e : Side)

abbrev speed (c : State s.tile) (a e d) := play s (c.wall.vel a e d)

local macro "R" : term => `(play s (rad s c a e))
local macro "Y" : term => `(play s (ContinuationToEmission.Wall.y (State.wall c) a e))
local macro "u" : term => `(speed c a e)
local macro "v" : term => `(Trip.mk (R * u ExteriorPotential.Dir.w)
  (u ExteriorPotential.Dir.z) (R * u ExteriorPotential.Dir.a))

lemma traces :
    (P).TripBEq (over s r) (onto s c a q e).v v where
  r := (Page.Base.refl.mul (vel_match bg e .w)).left (play_mul s _ _).symm
  z := vel_match bg e .z
  a := (Page.Base.refl.mul (vel_match bg e .a)).left (play_mul s _ _).symm

lemma rsq : R ^ 2 = 2 * Y := by simp only [← play_sq, rad_sq bg.valid, play_two_mul]

lemma energy :
    (2⁻¹ : 𝓒) • (v).square =
      play s half * (u .z) ^ 2 + Y * ((u .a) ^ 2 + (u .w) ^ 2) := by
  have e₁ : (v).square = (u .z) ^ 2 + R ^ 2 * ((u .a) ^ 2 + (u .w) ^ 2) := by
    change (_ * _) ^ 2 + _ + (_ * _) ^ 2 = _
    ring
  rw [e₁, rsq bg e, mul_assoc, half, map_smul, play_one, smul_add, smul_mul_assoc, one_mul,
    two_mul, ← two_smul 𝓒, inv_smul_smul₀ (by norm_num)]

variable [PagesTheory]

lemma bern_term :
    play s (c.wall.bern a e) =
      (v).r * (P).dt R - (2⁻¹ : 𝓒) • (v).square := by
  simp only [energy bg, sub_add_eq_sub_sub,
    Wall.bern, fullBern, bernTerm, algebraMap_smul]
  simp only [map_sub, play_mul, play_sq]
  rw [← dt_play, area_derivative (rsq bg e) _ (P).dt_mul, ← mul_assoc, mul_comm _ R,
    map_add, play_sq, play_sq]
  rfl

lemma bernoulli :
    B (rim₀ e).p ((P).bern W (rim₀ e).h (onto s c a q e).φ (onto s c a q e).v) := by
  refine Page.Base.symm ((Page.bern_congr (patch bg) .refl .refl
    (pot_match bg e) (traces bg e)).trans ?_)
  change B _ (play s (c.wall.raw a e (q e).pot))
  unfold Page.bern Wall.raw
  dsimp only
  simp only [map_add (play s) _ (c.wall.bern _ _), map_neg,
    bern_term bg, ← dt_play, base_r, rim_r, base_z]
  exact ((Page.Base.refl.add (Page.Base.refl.mul (straight bg).dt)).sub .refl).right
    (by simp only [mul_zero, add_zero, add_sub_assoc])

/-! ## Kinematic condition -/

lemma flux (j : Trip s.Ground) :
    B ((W).flux (P).dx (P).da (rim₀ e).h j)
      (R * j.r - R * j.z * (P).dx R - j.a * (P).da R) := by
  have k : (rim₀ e).h = R - 1 := by
    rw [← rim_r s c a q e, add_sub_cancel_left]
  open FiberEquations.Wall in
  simp only [Wall.flux, fluxH, fluxX, fluxA, g, er, ez, base_r, surface_R, surface_nr,
    surface_nz, zero_mul, mul_zero, one_mul, sub_zero, add_zero, map_zero, Page.dx_one]
  rw [rim_r]
  simp only [k, map_sub, Page.dx_one, Page.da_one, sub_zero]
  have h := (straight bg).dx
  exact ((Page.Base.refl.mul ((h.mul .refl).right (one_mul _))).sub .refl).sub
    (((h.mul .refl).right (one_mul _)).mul .refl)

lemma follows :
    B ((W).flux (P).dx (P).da (rim₀ e).h
        ((P).dt ((W).r (rim₀ e).h), (P).dt ((W).z (rim₀ e).h), 0))
      ((P).dt Y) := by
  simp only [base_r, rim_r, base_z]
  refine (flux bg _ _).trans ?_
  simp only [area_derivative (rsq bg e) _ (P).dt_mul]
  exact (((Page.Base.refl.sub ((Page.Base.refl.mul (straight bg).dt).mul .refl))).sub
    (Page.Base.of_eq (zero_mul _))).right (by simp only [mul_zero, zero_mul, sub_zero])

lemma vac_flux :
    B ((W).flux (P).dx (P).da (rim₀ e).h v)
      (2 * Y * u .w - (P).dx Y * u .z - (P).da Y * u .a) := by
  refine (flux bg _ _).right ?_
  rw [area_derivative (rsq bg e) _ (P).dx_mul, area_derivative (rsq bg e) _ (P).da_mul,
    ← rsq bg e]
  simp only [Trip.r, Trip.z, Trip.a]
  ring

variable [Global]

lemma kin_packet :
    B ((P).kin W (rim₀ e).h v)
      (play s (Packet.red (c.wall.f a e) +
        (a.W e - Packet.red (incCorr (c.wall.y a e) (a.p e) (a.W e))) -
        (Packet.dt (c.wall.y a e) + U • Packet.dz (c.wall.y a e)))) := by
  refine ((vac_flux bg e).sub (follows bg e)).right ?_
  simp only [← ExteriorPotential.full_flux e (bg.valid.wall e), dt_play, dx_play, da_play]
  simp only [map_sub, play_mul, two_mul, map_add]
  rfl

/-- Correction in the flux for the inner height. -/
def correction (c : State s.tile) : Sheet s.tile :=
  Packet.red (current c.wall.N c.wall.J) + (Packet.dt c.wall.N + U • Packet.dz c.wall.N)

lemma kinematic :
    B ((P).kin W (rim₀ e).h (onto s c a q e).v)
      (play s (-a.kin e + if e = .inner then correction c else 0)) := by
  refine ((Page.kin_congr (patch bg) .refl .refl (traces bg e)).trans (kin_packet bg e)).right ?_
  apply congrArg (play s)
  unfold Wall.f Base.kin
  rw [map_add, add_assoc, add_sub_cancel]
  cases e <;>
    simp only [Wall.y, correction,
      ite_true, reduceCtorEq, ite_false, Packet.dt, Packet.dz,
      map_add, map_sub, map_zero, Packet.red.map_smul_of_tower, Packet.pd_red, smul_add, smul_sub] <;>
    abel

lemma meet (corr : B (play s (correction c)) 0) :
    (P).Meets (over s r) W (rim₀ e) (onto s c a q e).φ (onto s c a q e).v ↔
      Invisible r (a.kin e) := by
  have h := kinematic bg e
  simp only [map_add, map_neg] at h
  have k : B (play s (if e = .inner then correction c else 0)) 0 := by
    split
    · exact corr
    · exact .of_eq (map_zero _)
  have j := h.trans ((Page.Base.refl.add k).right (add_zero _))
  rw [invisible]
  constructor
  · intro t
    have u₀ := (j.symm.trans t.kin).neg
    rwa [neg_neg, neg_zero] at u₀
  · intro t
    exact ⟨bernoulli bg e, j.trans (t.neg.right neg_zero)⟩

end

/-!
## Continuity removes the flux correction

After applying red, the remaining correction represents an angular
mean. We must get rid of it using continuity *in the physical domain*.
After playing it both has angular derivative zero and is the angular
derivative of a bounded field (we use this with the angle fully extended
so boundedness alone is enough).
-/

section

open Label Packet

lemma angle_flat (g : s.Ground) (h : B ((P).da ((P).da g)) 0) : B ((P).da g) 0 := by
  intro x hx
  rw [map_zero, ev]
  let v := Face.ea
  have all (t : 𝓡) : x + t • v ∈ over s r := by
    have e : (x + t • v).1 = x.1 := by simp [v, Face.ea]
    exact ⟨s.flimsy_mem.mpr (by rw [e]; exact hx.1.1.1), by rw [e]; exact hx.2⟩
  have z2 (t : 𝓡) : cds univ (List.replicate 2 v) g (x + t • v) = 0 := by
    rw [← TrigonometricField.pds_apply _ _ (all t).1, TrigonometricField.pds_replicate]
    exact ((ev ..).symm.trans (h _ (all t))).trans (map_zero _)
  change TrigonometricField.pd v g x = 0
  by_contra ng
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm 𝓡 (‖g‖ / ‖TrigonometricField.pd v g x‖)
  have d := g.reg.quadratic_open s.flimsy.isOpen
    (t := t) (fun _ _ => (all _).1) (A := 0)
    (fun _ _ => norm_le_zero_iff.mpr (z2 _))
  rw [mul_zero, norm_le_zero_iff, sub_eq_zero, ← TrigonometricField.pd_apply _ _ hx.1] at d
  rw [div_lt_iff₀ (norm_pos_iff.mpr ng), ← norm_smul, ← d] at ht
  exact ht.not_ge (um_sub (g.norm_apply_le _) (g.norm_apply_le _))

variable [PagesTheory]

lemma mean_zero (hs : (P).Patch (over s r))
    (f : Sheet s.tile) (g) (h : B (play s f + (P).da g) 0) :
    B (play s (mean f)) 0 := by
  obtain ⟨k, hk⟩ := exists_da f
  have e : B ((P).da (-(g + play s k))) (play s (mean f)) := by
    simp only [map_neg, map_add, da_play, hk]
    have t := (Page.Base.refl (f := play s (mean f))).sub h
    rw [sub_zero] at t
    refine t.left ?_
    nth_rw 2 [← mean_add_pane f]
    rw [map_add]
    abel
  refine e.symm.trans (angle_flat _ ?_)
  exact (e.da hs).right (by simp only [da_play, da_mean, map_zero])

variable [Vacuum] (bg : Background s c a q times r)
include bg

omit bg [PagesTheory] in
lemma lab_j : (F).m * (F).u = trim s c.j - U • trim s c.m := by
  change trim s _ * (trim s _ - U • 1) = _
  simp only [mul_sub, mul_smul_comm, mul_one, ← trim_mul]; rfl

omit [PagesTheory] in
lemma flux_j : (P).total ((F).m * (F).u) =
    play s (c.wall.J - U • c.wall.N) := by
  simp only [lab_j, map_sub, ← algebraMap_smul 𝓒 U, map_smul, J bg, N bg]

lemma correction_zero (mass : L ((P).continuity F) 0)
    (w : ∀ b i, Quiet r (c.motion b i).w) : B (play s (correction c)) 0 := by
  have h : (P).Quiet (over s r) (F).w := by
    intro x hx b i y hy z hz d
    change (P).lev x b i y z (trim s _) = _
    rw [lev, trim_apply s _ b i (x := ((x, y), z)) ⟨⟨hx.1, hy⟩, hz⟩]
    exact w b i _ hx.1.1 hx.2 _ _ hy _ hz d
  have t := Page.mass_total (subset_dom ..) mass h
  have n : (P).total (F).m = play s c.wall.N := (N bg).symm
  simp only [n, flux_j bg, dt_play, dx_play, ← map_add] at t
  simp only [correction, red_current_lab]
  exact mean_zero (patch bg) _ _ t

end

/-!
## Acceleration and tension in area coordinates

Rewrite cylinder forces etc. in the page algebra. The equations
are local (the wall is cylindrical only locally), but the more
involved calculations, for radial and angular components, are global.
-/

variable [Vacuum]
local macro "T₀" : term => `(Story.thread (story s c a q))
local macro "R" : term => `(Page.r P W (Film.h F))
local macro "Y₀" : term => `(trim s (State.Y c))
local macro "D" : term => `(Page.D P F)
local macro "A" : term => `(Page.along P T₀)

variable (c a q)

/-- Particle derivative already has the boost correction. -/
lemma trim_D (f) :
    trim s (fun b i => (c.motion b i).D (f b i)) = D (trim s f) := by
  simp only [Motion.D, trim_add', trim_mul', trim_dt, trim_dz, trim_da, trim_dq]
  rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_mul]
  rfl

lemma trim_along (f) :
    trim s (fun b i => along (c.thread b i) (f b i)) = A (trim s f) := by
  simp only [along, trim_add', trim_mul', trim_dz, trim_da, trim_dq]
  rfl

abbrev inv : s.Bulk := trim s (fun b i => Ring.inverse (2 * c.Y b i))

abbrev force (b i) := ContinuationToEmission.force (c.thread b i) (c.Y b i) (c.weight b i)

abbrev tensile := (P).tension W (weight s c) (F).h T₀
abbrev load := (P).accel W F - tensile c a q
abbrev net (b i) := ContinuationToEmission.net (c.motion b i) (c.thread b i) (c.Y b i) (c.weight b i)

variable [PagesTheory] {c a q} (bg : Background s c a q times r)
include bg

lemma R_sq : R ^ 2 = 2 * Y₀ := by
  rw [layer_r]
  exact square bg.valid

lemma rinv : R ^ 2 * inv c = 1 := by
  rw [R_sq bg, inv, ← trim_two_mul, ← trim_mul, ← trim_one s]
  exact congrArg _ (funext fun b => funext fun i => Ring.mul_inverse_cancel _ (bg.valid.unit b i))

lemma dY (d : s.Bulk →L[𝓒] s.Bulk) (h : Leibniz d) : d Y₀ = R * d R :=
  area_derivative (R_sq bg) d h

lemma DY : D Y₀ = R * D R :=
  dY bg ((P).Dop F) ((P).D_mul F)

lemma AY : A Y₀ = R * A R :=
  dY bg ((P).alongOp T₀) ((P).along_mul T₀)

omit bg [Scale] [PagesTheory] [Vacuum] in
lemma rr_aux {S : Type} [CommRing S] (r i v w z : S) (e : r ^ 2 * i = 1) :
    z - r * v * v = r * ((w * w + r * z) * i - (r * w * i) ^ 2 - v ^ 2) := by
  linear_combination (-z + r * w ^ 2 * i) * e

lemma accel_r :
    ((P).accel W F).r = R * trim s (fun b i => (c.motion b i).rr (c.Y b i)) := by
  simp only [Motion.rr, trim_sub', trim_mul', trim_sq', trim_D c a q]
  rw [DY bg, Page.D_mul]
  exact rr_aux _ _ _ _ _ (rinv bg)

lemma accel_a :
    R * ((P).accel W F).a =
      trim s (fun b i => (c.motion b i).D (2 * c.Y b i * (c.motion b i).v)) := by
  simp only [trim_D c a q, trim_mul', trim_two']
  change R * (D (R * (F).v) + D R * (F).v) = D (2 * Y₀ * (F).v)
  rw [← R_sq bg, sq, mul_assoc, Page.D_mul (P) F R (R * _)]
  rw [mul_add, mul_left_comm R (D R), add_comm]

/-! Torque and radial component of the string force. -/

lemma force_a : R * (tensile c a q).a = trim s (fun b i => (force c b i).a) := by
  change R * (weight s c * (A ((T₀).k * (R * (T₀).wa)) + (T₀).k * A R * (T₀).wa)) =
    trim s (fun b i => c.weight b i * along (c.thread b i)
      (2 * c.Y b i * (c.thread b i).k * (c.thread b i).wa))
  simp only [trim_mul', trim_along c a q, trim_two']
  have arg : 2 * Y₀ * (T₀).k * (T₀).wa = R * ((T₀).k * (R * (T₀).wa)) := by
    rw [← R_sq bg]; ring
  change _ = weight s c * A (2 * Y₀ * (T₀).k * (T₀).wa)
  rw [arg, Page.along_mul (P) T₀ R]
  ring

lemma force_r : (tensile c a q).r = R * trim s (fun b i => (force c b i).r) := by
  simp only [force, ContinuationToEmission.force, Trip.r,
    trim_mul', trim_add', trim_sub', trim_sq', trim_along c a q]
  let u := A Y₀ * inv c
  have aR : A R = R * u := by
    unfold u
    rw [AY bg]
    symm
    calc
      _ = A R * (R ^ 2 * inv c) := by ring
      _ = _ := by rw [rinv bg, mul_one]
  change weight s c * (A ((T₀).k * A R) - (T₀).k * (R * (T₀).wa) * (T₀).wa) =
    R * (weight s c * (A ((T₀).k * u) + (T₀).k * u ^ 2 - (T₀).k * (T₀).wa ^ 2))
  rw [aR, mul_left_comm (T₀).k R u, Page.along_mul, aR]
  ring

lemma load_r : (load c a q).r = R * trim s (net c) := by
  change ((P).accel W F).r - (tensile c a q).r = _
  rw [accel_r bg, force_r bg, ← mul_sub, ← trim_sub]
  rfl

lemma load_a : R * (load c a q).a = trim s (fun b i =>
    (c.motion b i).D (2 * c.Y b i * (c.motion b i).v) - (force c b i).a) := by
  change R * (((P).accel W F).a - (tensile c a q).a) = _
  simp only [mul_sub, accel_a bg, force_a bg, trim_sub']

/-! Axial components. -/

lemma velocity_z : L ((P).velocity W F).z (F).u := by
  have e := straight bg
  change L (D _) _
  unfold Page.D
  simp only [zq, mul_zero, add_zero]
  exact ((e.zt _ |>.add (Page.Layer.refl.mul (e.zx _))).add
    (Page.Layer.refl.mul (e.za _))).right (by simp only [mul_zero, mul_one, add_zero, zero_add])

lemma tangent_z : L ((P).tangent W (F).h T₀).z (T₀).wx := by
  have e := straight bg
  change L (A _) _
  unfold Page.along
  simp only [zq, mul_zero, add_zero]
  exact ((Page.Layer.refl.mul (e.zx _)).add
    (Page.Layer.refl.mul (e.za _))).right (by simp only [mul_zero, mul_one, add_zero])

omit bg [PagesTheory] in
lemma boost_d (d : s.Bulk →L[𝓒] s.Bulk) (h : Leibniz d) :
    d (F).u = d (trim s (fun b i => (c.motion b i).u)) := by
  change d (_ - U • 1) = _
  simp only [map_sub, ← algebraMap_smul 𝓒 U, map_smul, h.one, smul_zero, sub_zero]

lemma accel_z :
    L ((P).accel W F).z (trim s (fun b i => (c.motion b i).D (c.motion b i).u)) := by
  change L (D ((P).velocity W F).z) _
  rw [trim_D c a q]
  refine (Page.D_congr (l := F) (patch bg) .refl .refl .refl (velocity_z bg)).right ?_
  exact boost_d ((P).Dop F) ((P).D_mul F)

lemma force_z :
    L (tensile c a q).z (trim s (fun b i => (force c b i).z)) := by
  simp only [force, ContinuationToEmission.force, Trip.z, trim_mul', trim_along c a q]
  exact Page.Layer.refl.mul
    (Page.along_congr (patch bg) .refl .refl .refl (Page.Layer.refl.mul (tangent_z bg)))

lemma load_z :
    L (load c a q).z (trim s (fun b i =>
      (c.motion b i).D (c.motion b i).u - (force c b i).z)) := by
  rw [trim_sub']
  exact (accel_z bg).sub (force_z bg)

lemma tangent_sq :
    L ((P).tangent W (F).h T₀).square
      (trim s (fun b i => ContinuationToEmission.square (c.thread b i) (c.Y b i))) := by
  simp only [ContinuationToEmission.square, trim_mul',
    trim_add', trim_sq', trim_two', trim_along c a q]
  simp only [AY bg, ← R_sq bg]
  have e : (R * A R) ^ 2 * inv c = (A R) ^ 2 := by
    rw [mul_pow, mul_comm _ ((A R) ^ 2), mul_assoc, rinv bg, mul_one]
  change L ((A R) ^ 2 + _ + (R * (T₀).wa) ^ 2) ((R * A R) ^ 2 * inv c + _ + _)
  rw [e, mul_pow]
  exact (Page.Layer.refl.add ((tangent_z bg).pow 2)).add .refl

/-!
## Pressure and residuals
-/

omit bg [PagesTheory] in
lemma pressure_formula :
    (F).p = (P).lift (rim s c a q .inner).p + (P).mount (trim s c.g) := by
  rw [← trim_mount]; rfl

/-- Work of the radial load in area coordinates. -/
lemma work (d : s.Bulk →L[𝓒] s.Bulk) (h : Leibniz d) :
    d R * (load c a q).r = trim s (net c) * d Y₀ := by
  simp only [dY bg d h, load_r bg]
  rw [mul_comm R, mul_left_comm, mul_comm _ R]

lemma strip :
    (P).dq (F).p + (P).dq R * (load c a q).r +
      (P).dq ((P).z W (F).h) * (load c a q).z = 0 := by
  have g : trim s c.g = -(trim s c.m * trim s (net c)) := by
    rw [← trim_mul, ← trim_neg]; rfl
  simp only [zq, zero_mul, add_zero]
  rw [work bg _ (P).dq_mul]
  simp only [pressure_formula, Page.dq_primitive, g, mul_neg]
  rw [← mul_assoc, ← dq_Y bg, mul_comm, neg_add_cancel]

lemma joins_pressure :
    (P).Joins (over s r) (rim s c a q .inner).p (F).p
      ((rim s c a q .inner).p + play s c.wall.G) := by
  simp only [G bg, pressure_formula]
  exact Page.joins_primitive (subset_dom ..) _ _

omit bg [Scale] [PagesTheory] [Vacuum] in
lemma rotate {S : Type} [AddCommGroup S] (a b c d : S) :
    a + b + (c - d) = c + a + b - d := by
  rw [← add_sub_assoc, add_comm _ c, ← add_assoc]

lemma axial_res (grad : L ((P).dxL (F).p) (trim s c.pz)) :
    L ((P).dxL (F).p + (P).dxL R * (load c a q).r +
        (P).dxL ((P).z W (F).h) * (load c a q).z)
      (trim s (fun b i => (c.res b i).1)) := by
  rw [work bg _ (P).dxL_mul]
  refine ((grad.add .refl).add (((straight bg).zx _).mul (load_z bg))).right ?_
  simp only [one_mul, ← trim_dz, ← trim_mul, ← trim_add]
  apply congrArg (trim s)
  funext b i
  exact rotate ..

lemma angular_res (grad : L ((P).daL (F).p) (trim s c.pa)) :
    L ((P).daL (F).p + (P).daL R * (load c a q).r +
        (P).daL ((P).z W (F).h) * (load c a q).z + R * (load c a q).a)
      (trim s (fun b i => (c.res b i).2.1)) := by
  simp only [work bg _ (P).daL_mul, load_a bg]
  refine (((grad.add .refl).add (((straight bg).za _).mul .refl)).add .refl).right ?_
  simp only [zero_mul, add_zero, ← trim_da, ← trim_mul, ← trim_add]
  apply congrArg (trim s)
  funext b i
  exact rotate ..

omit bg [PagesTheory] [Vacuum] in
lemma strip_zero {x f} (h : L x (trim s f)) :
    L x 0 ↔ ∀ b i, Hidden r (f b i) := by
  rw [hidden]
  exact ⟨fun k => h.symm.trans k, fun k => h.trans k⟩

lemma momentum (gz : L ((P).dxL (F).p) (trim s c.pz)) (ga : L ((P).daL (F).p) (trim s c.pa)) :
    (P).Pressure (over s r) W (F).h (load c a q) (F).p ↔
      (∀ b i, Hidden r (c.res b i).1) ∧ (∀ b i, Hidden r (c.res b i).2.1) := by
  have x := strip_zero (axial_res bg gz)
  have y := strip_zero (angular_res bg ga)
  exact ⟨fun h => ⟨x.mp h.axial, y.mp h.angular⟩,
    fun ⟨h, k⟩ => ⟨x.mpr h, y.mpr k, .of_eq (strip bg)⟩⟩

omit bg [PagesTheory] in
lemma continuity :
    (P).continuity F = trim s (fun b i => (c.res b i).2.2) := by
  simp only [Page.continuity, State.res, ContinuationToEmission.residual,
    trim_add', trim_dt, trim_dz, trim_da,
    trim_dq, trim_mul', lab_j, smul_mul_assoc, one_mul, map_sub, ← algebraMap_smul 𝓒 U, map_smul]
  rw [sub_add_eq_add_sub, add_sub_assoc]; rfl

omit bg [PagesTheory] [Vacuum] in
lemma strip_eq {x y f} (h : L (x - y) (trim s f)) :
    L x y ↔ ∀ b i, Hidden r (f b i) := by
  rw [← strip_zero h, Page.Layer.sub_zero]

omit bg [PagesTheory] in
lemma transport (f g) :
    L (D (trim s f)) (A (trim s g)) ↔ ∀ b i, Hidden r
      ((c.motion b i).D (f b i) - along (c.thread b i) (g b i)) :=
  strip_eq (.of_eq (by simp only [trim_sub', trim_D c a q, trim_along c a q]))

omit bg in
lemma wx : L (D (T₀).wx) (A (F).u) ↔ ∀ b i, Hidden r (c.stressRes b i).wx := by
  have e : A (F).u = A _ := boost_d ((P).alongOp T₀) ((P).along_mul T₀)
  rw [e]; exact transport ..

omit bg [PagesTheory] in
lemma wa : L (D (T₀).wa) (A (F).v) ↔ ∀ b i, Hidden r (c.stressRes b i).wa :=
  transport ..

omit bg [PagesTheory] in
lemma wq : L (D (T₀).wq) (A (F).w) ↔ ∀ b i, Hidden r (c.stressRes b i).wq :=
  transport ..

lemma normalized :
    L (((P).tangent W (F).h T₀).square * (T₀).k ^ 2) 1 ↔
      ∀ b i, Hidden r (c.stressRes b i).k := by
  apply strip_eq
  refine (((tangent_sq bg).mul .refl).sub .refl).right ?_
  change _ = trim s (fun b i => _ * (c.thread b i).k ^ 2 - 1)
  simp only [trim_sub', trim_mul', trim_sq', trim_one']
  rfl

/-!
## Recovering a story

Under the reverse hypotheses, we have seen the height and
velocity fields agree. Now the inverse tangent length agrees,
so if the rim pressures agree the whole story agrees (uniqueness
of the upstream primitive).
-/

variable {S : s.Tale} (kn : Known s c a q r S)
include kn

lemma same_k : L S.thread.k (T₀).k := by
  have t := (Page.tangent_congr (u := S.thread) (u' := T₀) (w := W)
    (patch bg) .refl (same_height bg kn) kn.wx kn.wa kn.wq).square
  have n := (t.symm.mul .refl).trans kn.laws.strung.norm
  have m := (normalized bg).mpr (fun b i => by rw [kn.unit]; unfold Hidden; intros; rfl)
  intro x hx b i y hy z hz
  specialize n x hx b i y hy z hz
  specialize m x hx b i y hy z hz
  simp only [RingHom.map_mul, RingHom.map_pow, RingHom.map_one] at n m
  refine Cub.unit_inj n m ?_ ?_
  · rw [lev]; exact (kn.branch hx b i y hy z hz).2
  · have hj : ((x, y), z) ∈ s.flimsy.qSlab.dom := ⟨⟨hx.1, hy⟩, hz⟩
    rw [lev]
    change 0 < cre (trim s _ _ _ _)
    rw [trim_apply _ _ _ _ hj]
    exact bg.layer.positive b i _ ((plainQ_maps s).mapsTo hj)

lemma same_thread : (P).ThreadEq (over s r) S.thread T₀ :=
  ⟨kn.wx, kn.wa, kn.wq, same_k bg kn⟩

lemma same_dp : L ((P).dq S.film.p) ((P).dq (F).p) := by
  have g := patch bg
  have h : (P).Pressure (over s r) W (F).h (load c a q) S.film.p :=
    kn.laws.mech.momentum.congr g .refl (same_height bg kn)
      ((Page.accel_congr (l' := F) g .refl kn.u (same_v bg kn) kn.w (same_height bg kn)).sub
        (Page.tension_congr g .refl .refl (same_height bg kn) (same_thread bg kn))) .refl
  intro x hx b i y hy z hz
  have e := (h.strip.right (strip bg).symm) x hx b i y hy z hz
  simp only [RingHom.map_add] at e
  exact add_right_cancel (add_right_cancel e)

lemma same_story (hp : ∀ e, B (S.rim e).p (rim s c a q e).p) :
    (P).StoryEq (over s r) S (story s c a q) :=
  ⟨⟨kn.u, same_v bg kn, kn.w, kn.m, same_height bg kn,
    ((kn.laws.mech.pressure.congr (hp .inner) .refl .refl).unique (subset_dom ..)
      (joins_pressure bg) (same_dp bg kn)).1⟩, same_thread bg kn,
    ⟨same_rim bg kn .inner, hp .inner⟩, ⟨same_rim bg kn .outer, hp .outer⟩⟩

omit kn

/-!
## Equivalence and end of verification
-/

variable [Global]

omit bg [Global] [PagesTheory] in
lemma mass : L ((P).continuity F) 0 ↔ ∀ b i, Hidden r (c.res b i).2.2 := by
  rw [continuity, hidden]

public lemma forward (h : Holds s c a r) : Solved s c a q r (story s c a q) := by
  have l := h.layer
  have hm : L ((P).continuity F) 0 := mass.mpr l.mass
  refine ⟨⟨⟨(straight bg).round, joins bg,
    (joins_pressure bg).congr .refl .refl ((pressure_close bg).mpr l.R),
    volume bg, hm, ?_⟩,
    ⟨wx.mpr l.wx, wa.mpr l.wa, wq.mpr l.wq, (normalized bg).mpr l.unit⟩⟩, fun e => ?_⟩
  · exact (momentum bg (dx_pressure bg l.pz) (da_pressure bg l.pa)).mpr ⟨l.axial, l.angular⟩
  · rw [story_rim]
    exact (meet bg e (correction_zero bg hm l.quiet)).mpr (h.kin e)

lemma holds (g : Solved s c a q r (story s c a q))
    (quiet : ∀ b i, Quiet r (c.motion b i).w)
    (pz : Invisible r (Packet.gz (c.wall.iPress - c.wall.pressure a .inner)))
    (pa : Invisible r (Packet.da (c.wall.iPress - c.wall.pressure a .inner))) :
    Holds s c a r := by
  have l := g.laws.mech
  have t := g.laws.strung
  have m := (momentum bg (dx_pressure bg pz) (da_pressure bg pa)).mp l.momentum
  refine ⟨⟨(pressure_close bg).mp ((joins_pressure bg).outer l.pressure),
    pz, pa, m.1, m.2, mass.mp l.mass, wx.mp t.wx, wa.mp t.wa, wq.mp t.wq,
    (normalized bg).mp t.norm, quiet⟩, fun e => ?_⟩
  apply (meet bg e (correction_zero bg l.mass quiet)).mp
  rw [← story_rim]
  exact g.meets e

include kn

public lemma converse : Holds s c a r ∧ (P).StoryEq (over s r) S (story s c a q) := by
  have t := kn.touch (same_rim bg kn)
  have e := same_story bg kn fun i => (t i).pressure.trans
    ((Page.bern_congr (patch bg) .refl (same_rim bg kn i) .refl .refl).trans (bernoulli bg i).symm)
  have g : Solved s c a q r (story s c a q) :=
    ⟨kn.laws.congr (patch bg) .refl .refl e,
      fun i => (t i).congr (patch bg) .refl (e.rim i) .refl .refl⟩
  refine ⟨holds bg g kn.quiet ?_ ?_, e⟩
  all_goals
    rw [kn.pressure, sub_self, map_zero, invisible, map_zero]
    exact .refl

end HarmonicTransfer.Gauge.Read

end

end OAI.MathematicalPhysics.NavierStokes
