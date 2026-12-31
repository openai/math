module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Cruise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Lens.Coordinates

/-!
# Calibrating the caps

We calibrate an untiled cap by arranging different expansions in
different transverse directions. Compare ADS rgeo, dann; bchirp for
the underlying chirp construction. The launch curvature H is large.
This means that

* we need just a simple comparison between the rates of the two
  squared lengths. We compute in pocket variables, normalizing away
  a scalar unit: there, one rate is much smaller than H, while one
  has leading term -2H.
* We can therefore arrange torque at order-one scale just using
  *diagonal* gauges in the lens.

We verify the criterion of `Lens.Shot.Center`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open scoped KSize KSolve
open DSL Ultra ZoomCalc ZoomCalc.Cart ZoomCalc.BigZ Geod T.Glide
open scoped Matrix Short

variable [Zoom]

/-! ## The axes -/

namespace Axis
variable (i : Fin 2)

/-- Pure transverse slot (indices 1 or 2). -/
def basis : K4 := Pi.single i.succ.castSucc 1

/-- Add a T component. -/
@[expose] def lift (t : K) : Launch K :=
  Pi.single i.succ 1 + Pi.single 0 t

theorem pack_lift (t) : pack (lift i t) 0 = basis i + Pi.single 0 t := by
  funext a
  fin_cases i <;> fin_cases a <;> simp [lift, pack, basis, Fin.snoc] <;> rfl

theorem tail (t) : (fun j => lift i t j.succ) = Pi.single i 1 := by
  funext j
  simp [lift, Pi.single_apply]

theorem opt (e : K) (k : K4) (h : k 0 = 1) :
    pack (e • nip k) 0 ⬝ᵥ pack (lift i (- k i.succ.castSucc)) 0 = 0 := by
  rw [pack_lift, dotProduct_add, basis, dotProduct_single, dotProduct_single]
  rw [pack, Fin.snoc_castSucc]
  simp [nip, h]

theorem dot (t) (w : K4) :
    pack (lift i t) 0 ⬝ᵥ w = w i.succ.castSucc + t * w 0 := by
  rw [pack_lift, basis, add_dotProduct, single_dotProduct, single_dotProduct, one_mul]

open D.Geo D.Geo.Meridian

theorem flat (j) (s t) :
    Geod.bil mink (pack (lift i s) 0) (pack (lift j t) 0) =
      (if i = j then 1 else 0) - s*t := by
  rw [Geod.bil, dot, pack_lift, basis, Aim.mink_eq]
  simp [Matrix.mulVec_diagonal, Pi.single_apply, sub_eq_add_neg]
  fin_cases i <;> rfl

variable [GenericTheory]

theorem size_le {t} (h : |t| ≤ 0.1) : size (lift i t) ≤ 1.1 := by
  unfold lift
  ksize [h]

/-- Rough stability of the Gram entry. -/
private theorem bil_stability {g : Mat4 K} {x y a b : K4} (h : Aim.Mild g)
    (hx : size (x-a) ≤ 0.0001) (hy : size (y-b) ≤ 0.0001)
    (ha : size a ≤ 1.1) (hb : size b ≤ 1.1) :
    |Geod.bil g x y - Geod.bil mink a b| ≤ 0.02 := by
  have yf : size y ≤ 1.101 := by ksize [hy, hb]
  have gy : size (g *ᵥ y) ≤ 5 := by ksize [yf, h.val]
  have d : size (g *ᵥ y - mink *ᵥ b) ≤ 0.002 := by ksize [yf, hy, h.flat, Aim.mink_size]
  unfold Geod.bil
  ksize [d, gy, ha, hx]

theorem gram {j} {s t} {x y : K4} {g : Mat4 K} (h : Aim.Mild g)
    (hx : size (x - pack (lift i s) 0) ≤ 0.0001)
    (hy : size (y - pack (lift j t) 0) ≤ 0.0001)
    (hs : |s| ≤ 0.1) (ht : |t| ≤ 0.1) :
    |Geod.bil g x y - if i = j then 1 else 0| ≤ 0.03 := by
  have f := bil_stability h hx hy
    (by rw [Launch.pack_size]; exact size_le _ hs)
    (by rw [Launch.pack_size]; exact size_le _ ht)
  rw [flat] at f
  ksolve [f, hs, ht]

end Axis

section
variable [Request] [Design] [Block] {p : Park}

/-- Normalized screen and diagonal rates. -/
structure Balanced (p : Park) (G : Mat2 K) (d : Fin 2 → K) : Prop where
  entry (i j) : |G i j - if i = j then 1 else 0| ≤ 0.03
  slow : |d 0| ≤ 0.02*p.H
  fast : |d 1 + 2*p.H| ≤ 0.02*p.H

variable {i : Seat}

namespace Ride
variable (r : Ride p i)

@[expose] section
def tip (l : Launch K) (j : Fin 2) := - (r.f.notch l).h j.succ.castSucc

def axis (l : Launch K) (j : Fin 2) : Coord K :=
  (Axis.lift j (r.tip l j), 0)

/-- Normalized screen. -/
def gram (a : Coord K) : Mat2 K :=
  Matrix.of fun i j => r.f.bar (r.axis a.1 i) (r.axis a.1 j) a

/-- Diagonal rates of that screen. -/
def changeDiag (a : Coord K) (j : Fin 2) :=
  difZ (r.f.bar (r.axis a.1 j) (r.axis a.1 j)) a (0, 1)

end

namespace Sails
variable [GenericTheory] [D.Geo.MeridianTheory] {r} (s : r.Sails)
include s

theorem tip_bound {l} (hl : p.Label l) (j : Fin 2) : |r.tip l j| ≤ 0.1 := by
  have h := s.setup.solution
  unfold tip
  rw [abs_neg, s.setup.hint, Pi.add_apply]
  fin_cases j
  · change |r.h 1 + 0| ≤ _
    ks p [h.2, s.setup.pitch, s.setup.mild.scale]
  · change |r.h 2 + p.H * l 2| ≤ _
    unfold Park.Label at hl
    ks p [hl, h.1.x]

variable [ArcTheory] [IntegrationTheory] {a} (ha : p.Box a)
include ha

theorem gram (j k : Fin 2) :
    |r.gram a j k - if j = k then 1 else 0| ≤ 0.03 := by
  have c (j) : size (difZ r.f.pos a (r.axis a.1 j) - pack (r.axis a.1 j).1 0) ≤ 0.0001 := by
    apply (s.jac ha (Axis.lift j (r.tip a.1 j))).trans
    ks p [Axis.size_le j (s.tip_bound ha.label j)]
  exact Axis.gram _ (s.jet_well ha.label ha.time).toMild (c j) (c k)
    (s.tip_bound ha.label j) (s.tip_bound ha.label k)

section
variable (v : Launch K) (hv : size v ≤ 1.1)
include hv

private theorem jac_size : size (difZ r.f.pos a (v, 0)) ≤ 2 := by
  apply (size_le_size_sub_add ..).trans
    ((add_le_add (s.jac ha v) (Launch.pack_size v).le).trans _)
  ks p [hv]

omit [Request] [Design] [Block] [GenericTheory] [ArcTheory] [D.Geo.MeridianTheory]
    [IntegrationTheory] hv ha s in
private theorem pack_dot (x : K4) : pack v 0 ⬝ᵥ x = v ⬝ᵥ nip x := by
  simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_four]
  rw [show pack v 0 3 = 0 by rfl, zero_mul, add_zero]
  rfl

private theorem main_term :
    |(difZ r.f.pos a (v, 0) ⬝ᵥ difZ r.f.mom a (v, 0)) - v 2 * (p.H * v 2)| ≤ 1 := by
  let x := difZ r.f.pos a (v, 0)
  let w := difZ r.f.mom a (v, 0)
  apply (abs_sub_le (x ⬝ᵥ w) (pack v 0 ⬝ᵥ w) _).trans
  rw [← sub_dotProduct, pack_dot, ← dotProduct_single, ← dotProduct_sub]
  unfold x w
  kv p [s.jac ha v, s.jac_mom ha v, s.jac_nip ha v, hv]

omit hv [D.Geo.MeridianTheory] [ArcTheory] [IntegrationTheory] in
private theorem remainder (x y z : K4)
    (hx : size x ≤ 2) (hy : size y ≤ 2) (hz : size z ≤ 2) :
    |Geod.bil (difZ r.f.metric (r.f.pos a) x) y z| ≤ 200*p.M 601 := by
  have sx : size (difZ r.f.metric (r.f.pos a) x) ≤ 2*p.M 601 := by
    apply ((s.jet_well ha.label ha.time).grad _).trans
    ks p [hx]
  unfold Geod.bil
  ksize [hy, hz, sx]

private theorem rate :
    |difZ (r.f.bar (v, 0) (v, 0)) a (0, 1) + 2 * (v 2 * (p.H * v 2))| ≤ 0.02*p.H := by
  have x := s.jac_size ha v hv
  have y : size (r.f.vel a) ≤ 2 :=
    (s.vel_bound ha.label ha.time).trans (by norm_num)
  rw [(s.at_box ha).rate]
  ks p [s.main_term ha v hv, s.remainder ha _ _ _ y x x, s.remainder ha _ _ _ x x y]

end

theorem balance : Balanced p (r.gram a) (r.changeDiag a) := by
  have h (j) := s.rate ha _ (Axis.size_le j (s.tip_bound ha.label j))
  refine ⟨s.gram ha, ?_, ?_⟩
  · have v := h 0
    rw [show Axis.lift 0 _ 2 = 0 by simp [Axis.lift], zero_mul, mul_zero, add_zero] at v
    exact v
  · have v := h 1
    rw [show Axis.lift 1 _ 2 = 1 by simp [Axis.lift], mul_one, one_mul] at v
    exact v

end Sails

namespace Sails
variable [GenericTheory] [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory]
variable {r} (s : r.Sails) {a} (ha : p.Box a)
include s ha

/-- Pocket Jacobian has bounded inverse. -/
theorem jac_inverse (v : Launch K) (t : K) :
    size (pack v t) ≤ 4 * size (difZ r.f.pos a (v, t)) := by
  have f := s.at_box ha
  let w := difZ r.f.pos a (v, t)
  let u := r.f.vel a
  have near : size (w - t • u - pack v 0) ≤ p.ε 609 * size v := by
    unfold w u
    rw [show (v, t) = (v, 0) + t • ((0, 1) : Coord K) by simp [Prod.smul_mk],
      f.hol_pos.difZ_dir_add, f.hol_pos.difZ_dir_smul, f.speed, add_sub_cancel_right]
    exact s.jac ha v
  have ut : 0.98 ≤ u 3 := by
    have g : |u 3 - p.vy i| ≤ _ := s.vy ha.label ha.time
    ks p [g, s.pilot.vy i]
  have vt : size v ≤ p.ε 609 * size v + size w + |t| * 1.02 := by
    have vel : size u ≤ 1.02 := s.vel_bound ha.label ha.time
    have h := size_le_size_sub_add (pack v 0) (w-t • u)
    rw [Launch.pack_size, size_sub_rev] at h
    ksize [h, near, vel]
  have tk : |t| ≤ 1.1 * (size w + p.ε 609 * size v) := by
    have d := size_vector_le_iff.mp near 3
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      show pack v 0 3 = 0 by rfl] at d
    ksize [d, ut]
  have h : size (pack v t) ≤ max (size v) |t| :=
    size_vector_le_iff.mpr (Fin.lastCases (by
      rw [pack, Fin.snoc_last]; exact le_max_right ..) fun j => by
      rw [pack, Fin.snoc_castSucc]; exact le_max_of_le_left (abs_apply_le_size ..))
  change _ ≤ 4*size w
  apply h.trans
  have vt' : size v ≤ 0.01 * size v + size w + |t| * 1.02 := by ks p [vt, size_nonneg v]
  have tk' : |t| ≤ 1.1 * (size w + 0.01 * size v) := by ks p [tk, size_nonneg v]
  ksolve [vt', tk', size_nonneg w]

end Sails
end Ride

/-! ## Scalar calibration algebra -/

namespace Balanced
variable {G : Mat2 K} {d : Fin 2 → K} (b : Balanced p G d)
include b

theorem diag (i) : |G i i - 1| ≤ 0.03 := by simpa using b.entry i i

theorem lower (i) : 0 < G i i := by ksolve [b.diag i]

theorem det : |G.det - 1| ≤ 0.1 := by
  have a := b.entry 0 1
  have c := b.entry 1 0
  simp at a c
  rw [Matrix.det_fin_two]
  ksolve [b.diag 0, b.diag 1, a, c]

theorem pos : 0 < G.det := by ksolve [b.det]

theorem size_le [GenericTheory] : size G ≤ 1.1 :=
  size_matrixK_le_iff.mpr fun i j => by
    have e := b.entry i j
    split at e <;> ksolve [e]

theorem inv [GenericTheory] : size G⁻¹ ≤ 1.5 := by
  rw [Matrix.inv_def]
  have h : size (Matrix.adjugate G) ≤ 1.1 := by
    apply size_matrixK_le_iff.mpr
    rw [Matrix.adjugate_fin_two]
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;>
      exact size_matrixK_le_iff.mp b.size_le _ _
  rw [size_smul, Ring.inverse_eq_inv]
  ksolve [h, b.det]

theorem charge : |(G⁻¹) 0 0 / 2 - 0.5| ≤ 0.2 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  simp
  ksolve [b.det, b.diag 1]

theorem tilt : |(p.ε 606) * (G 0 0 / G 1 1)| ≤ 1 := by
  ks p [b.diag 0, b.diag 1]

theorem rate :
    |(p.ε 606) * ((d 0 * G 1 1 - G 0 0 * d 1) / G 1 1 ^ 2) - 2| ≤ 0.5 := by
  rw [← mul_div_assoc, mul_sub, ← mul_assoc, mul_left_comm _ (G 0 0)]
  have u : |p.ε 606*d 0| ≤ 0.02 := by ks p [b.slow]
  have v : |p.ε 606*d 1 + 2| ≤ 0.02 := by ks p [b.fast]
  ksolve [b.diag 0, b.diag 1, u, v]

theorem spin :
    ((G⁻¹) 1 1 * p.ε 606) / (G⁻¹) 0 0 = p.ε 606 * (G 0 0 / G 1 1) := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  change ((G.det)⁻¹ * G 0 0 * p.ε 606) / ((G.det)⁻¹ * G 1 1) = _
  rw [mul_assoc, mul_div_mul_left _ _ (inv_ne_zero b.pos.ne'), mul_comm (G 0 0), mul_div_assoc]

end Balanced

end

/-! ## Center verification -/

variable [Request] [Design] [Block]

/-- Pocket normalization scalar (unit squared). -/
@[expose] def Park.U (p : Park) := p.b.pocketUnit^2

variable {p : Park} {i : Seat}

namespace Ride
open Matrix
open Lens (Shot)
open Stave

/-! ### Guide Jacobian -/

omit [Request] [Design] [Block] in
theorem guide_jac (d : Guide K) (a) :
    d.jac a = Matrix.of (fun i j => difZ d.Z a (Wing.unit j) i) := by
  ext i j
  simp only [Guide.jac, basis4, of_apply]
  induction j using Fin.lastCases with
  | last => rw [show Fin.last 3 = 3 by rfl, Lens.unit_last]; rfl
  | cast j =>
    rw [pack, Fin.snoc_castSucc,
      show Wing.unit j.castSucc = (Pi.single j 1, 0) from Prod.ext
        (funext fun k => by simp [Wing.unit, Pi.single_apply]) (ite_eq_right j.castSucc_ne_last.symm)]

namespace Sails

variable [ArcTheory] {r : Ride p i} {a} (h : r.Sails) (ha : p.Box a)
include h ha

theorem hol_Z : HolAt r.f.Z a :=
  let k := h.at_box ha
  (k.map.comp k.hol_pos).congr (k.around.mono fun _ hx => hx.chart)

theorem jac_guide (u : Coord K) : r.f.train.jac a *ᵥ Lens.pack u = difZ r.f.Z a u := by
  rw [guide_jac]
  have q := Lens.apply_unpack_vec (h.hol_Z ha).difZLinear (Lens.pack u)
  rw [Lens.unpack_pack] at q
  exact q.symm

variable [GenericTheory] [IntegrationTheory] [D.Geo.MeridianTheory]

/-- Pocket chart inverse conditioning feeds Cartesian inverse conditioning. -/
theorem abs_jac_guide {M : K}
    (hJ : size (r.f.J (r.f.pos a))⁻¹ ≤ M) (x : K4) :
    size x ≤ 16*M * size (r.f.train.jac a *ᵥ x) := by
  rw [← Lens.pack_unpack x, h.jac_guide ha]
  generalize Lens.unpack x = u
  have eq : difZ r.f.pos a u =
      (r.f.J (r.f.pos a))⁻¹ *ᵥ difZ r.f.Z a u := by
    rw [← (h.at_box ha).dchart, mulVec_mulVec, nonsing_inv_mul _ (h.at_box ha).det.isUnit, one_mulVec]
  have j := h.jac_inverse ha u.1 u.2
  rw [Prod.mk.eta, eq] at j
  apply j.trans
  ksize [hJ]

theorem jac_guide_unit : IsUnit (r.f.train.jac a).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y e
  have d := h.abs_jac_guide ha le_rfl (x-y)
  rw [mulVec_sub, e, sub_self, size_zero, mul_zero] at d
  exact sub_eq_zero.mp (size_eq_zero.mp (le_antisymm d (size_nonneg _)))

theorem inv_jac_guide {M : K} (hJ : size (r.f.J (r.f.pos a))⁻¹ ≤ M) :
    size (r.f.train.jac a)⁻¹ ≤ 16*M := by
  apply size_matrixK_le_iff.mpr
  intro i j
  have d := h.abs_jac_guide ha hJ ((r.f.train.jac a)⁻¹ *ᵥ Pi.single j 1)
  rw [mulVec_mulVec, mul_nonsing_inv _ (h.jac_guide_unit ha), one_mulVec,
    size_single, mulVec_single_one] at d
  apply (abs_apply_le_size ((r.f.train.jac a)⁻¹.col j) i).trans
  ksize [d]

theorem jac_guide_low {s : ℝ} (hJ : Price (-s/4) (r.f.J (r.f.pos a))⁻¹) : Low s (r.f.train.jac a).det := by
  have p : Price (-s/4) (r.f.train.jac a)⁻¹ := by
    apply price_size.mp
    have q := (Price.ofNat 16).mul (price_size.mpr hJ)
    rw [zero_add] at q
    apply q.of_abs_le
    rw [abs_of_nonneg (size_nonneg _)]
    exact (h.inv_jac_guide ha le_rfl).trans (le_abs_self _)
  have q := p.detZ
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Fintype.card_fin,
    show ((4 : ℕ):ℝ) * (-s / 4) = -s by push_cast; ring] at q
  simpa using q.inv (inv_ne_zero (h.jac_guide_unit ha).ne_zero)

end Sails

/-! ### The lens centers -/

/-- Inputs for verifying a center. -/
structure Tension (r : Ride p i) (f : Shot K) (a : Coord K) : Prop where
  sails : r.Sails
  tile : f.tile = 0
  box : p.Box a
  token : ∀ᶠ b in nhdsZ a, ∃ t m, Geod.Token t f r.f.train m b
  q : f.q a.1 = !![p.U, 0;0, 0]
  p : f.p a.1 = !![0, 0;0, p.U / p.H]
  port : f.port ≤ 0.000001

namespace Tension
variable {r : Ride p i} {f : Shot K} {a : Coord K} (h : r.Tension f a)
include h

theorem law : r.f.Cruising a := h.sails.at_box h.box

theorem U_pos : 0 < p.U := by
  have w : (p.U)⁻¹ ≠ 0 := h.law.weight
  unfold Park.U at *
  ksolve [w]

theorem metric : f.g = r.f.g := by
  obtain ⟨_, _, t⟩ := of_eventually_nhdsZ h.token
  exact t.g

theorem pos : f.chart.pos =ᶠ[nhdsZ a] r.f.Z := by
  obtain ⟨_, _, t⟩ := of_eventually_nhdsZ h.token
  exact t.pos

variable [Geod.LensTheory]

theorem hit : f.hit 0 =ᶠ[nhdsZ a] f.chart.pos :=
  h.token.mono fun _ hb => let ⟨_, _, t⟩ := hb; t.facts.zero

theorem zero : f.hit 0 a = r.f.Z a :=
  eq_of_eventuallyEq_nhdsZ (h.hit.trans h.pos)

theorem jac : f.jac 0 a = f.core a := by
  ext m n
  rw [Shot.jac, of_apply, Shot.leaf, h.tile]
  rw [show (0 : Launch K → K) = (fun _ => 0) from rfl,
    difZ_const, Lens.difZ_right]
  exact congrFun (difZ_congr h.hit (Wing.unit n)) _

theorem opt : f.opt 0 a = pack (p.U • nip (r.f.notch a.1).h) 0 := by
  obtain ⟨_, _, t⟩ := of_eventually_nhdsZ h.token
  exact t.facts.opt

theorem leading : f.opt 0 a 0 = p.U := by
  rw [h.opt]
  exact mul_one p.U

omit [LensTheory] in
theorem core_eq : f.core a = r.f.train.jac a := by
  rw [guide_jac]
  ext m n
  exact congrFun (difZ_congr h.pos (Wing.unit n)) _

variable [ArcTheory]

omit [LensTheory] in
theorem core (u : Coord K) : f.core a *ᵥ Lens.pack u = difZ r.f.Z a u := by
  rw [h.core_eq]
  exact h.sails.jac_guide h.box u

theorem screen : f.screen 0 a = p.U • r.gram a := by
  have nz : f.opt 0 a 0 ≠ 0 := h.leading.symm ▸ h.U_pos.ne'
  have o (j) : f.opt 0 a ⬝ᵥ Lens.pack (Axis.lift j (r.tip a.1 j), 0) = 0 := by
    rw [h.opt]
    exact Axis.opt j p.U _ rfl
  ext j k
  have e := Shot.screen_action nz (o j) (o k)
  rw [Axis.tail, Axis.tail, single_dotProduct, one_mul, mulVec_single_one,
    h.jac, h.core, h.core, h.zero, h.metric] at e
  rw [Matrix.smul_apply, gram, of_apply, h.law.bar_eq, smul_eq_mul,
    show r.f.weight = (p.U)⁻¹ from rfl, mul_inv_cancel_left₀ h.U_pos.ne']
  exact e

variable [GenericTheory] [IntegrationTheory] [D.Geo.MeridianTheory]

omit [LensTheory] in
theorem balance : Balanced p (r.gram a) (r.changeDiag a) := h.sails.balance h.box

theorem inv : (f.screen 0 a)⁻¹ = (p.U)⁻¹ • (r.gram a)⁻¹ := by
  let := invertibleOfNonzero h.U_pos.ne'
  rw [h.screen, inv_smul _ _ h.balance.pos.ne'.isUnit, invOf_eq_inv]

theorem pair_q : Wing.pair (f.screen 0 a)⁻¹ (f.q a.1) = (r.gram a)⁻¹ 0 0 := by
  rw [h.inv, h.q]
  simp [Wing.pair, Fin.sum_univ_two]
  rw [mul_right_comm, inv_mul_cancel₀ h.U_pos.ne', one_mul]

theorem pair_p :
    Wing.pair (f.screen 0 a)⁻¹ (f.p a.1) = (r.gram a)⁻¹ 1 1 * p.ε 606 := by
  rw [h.inv, h.p]
  simp [Wing.pair, Fin.sum_univ_two, Park.H, Park.M]
  rw [← mul_assoc, mul_right_comm _ _ p.U, inv_mul_cancel₀ h.U_pos.ne', one_mul]

theorem charge : |f.charge a - 0.5| ≤ 0.2 := by
  rw [Shot.charge, h.pair_q]
  exact h.balance.charge

theorem tilt_eq : f.tilt a = p.ε 606 * (r.gram a 0 0 / r.gram a 1 1) := by
  rw [Shot.tilt, h.pair_p, h.pair_q]
  exact h.balance.spin

theorem tilt : |f.tilt a| ≤ 1 := h.tilt_eq.symm ▸ h.balance.tilt

omit [LensTheory] [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory] in
theorem line : ∀ᶠ t : K in nhdsZ 0, r.Tension f (a + t • (0, 1)) := by
  have hs := (limZ_line a (0, 1)).tendsto
  filter_upwards [hs.eventually h.box.near,
    hs.eventually (eventually_eventually_nhdsZ h.token)] with t hx ht
  exact ⟨h.sails, h.tile, hx, ht, by simpa using h.q, by simpa using h.p, h.port⟩

omit [LensTheory] [GenericTheory] [IntegrationTheory] [D.Geo.MeridianTheory] in
theorem rate_gram (j : Fin 2) :
    HasDifZ (fun b => r.gram b j j) a (0, 1) (r.changeDiag a j) := by
  apply ((h.law.hol_bar ..).hasDifZ _).congr_line
  exact Filter.Eventually.of_forall fun t => by simp [gram]

theorem rate : |f.rate a - 2| ≤ 0.5 := by
  have hd := ((h.rate_gram 0).div (h.rate_gram 1)
    (h.balance.lower 1).ne').const_smul (p.ε 606)
  have eq := (hd.congr_line
    (g := f.tilt) (x := a) (v := (0, 1)) (h.line.mono fun _ hb => hb.tilt_eq.symm)).difZ
  rw [Shot.rate, eq]
  exact h.balance.rate

theorem gain : 0.1 ≤ f.gain a ∧ f.gain a ≤ 0.5 := by
  unfold Shot.gain
  ksolve [h.rate, h.charge]

/-! ## Determinant and prices -/

section
omit [LensTheory]

theorem core_unit : IsUnit (f.core a).det := by
  rw [h.core_eq]
  exact h.sails.jac_guide_unit h.box

theorem core_low {s : ℝ} (hJ : Price (-s/4) (r.f.J (r.f.pos a))⁻¹) : Low s (f.core a).det := by
  rw [h.core_eq]
  exact h.sails.jac_guide_low h.box hJ

end

theorem ratio : f.ratio a = 1 := by rw [Shot.ratio, h.jac, div_self h.core_unit.ne_zero]

theorem screen_price {s : ℝ} (hu : Price (-s) p.U) : Price (-s) (f.screen 0 a) := by
  have g : Price 0 (r.gram a) := price_size.mp <|
    (Price.ofNat 2).of_abs_le (by change _ ≤ |(2:K)|; ksize [h.balance.size_le])
  rw [h.screen]
  simpa only [add_zero] using hu.smul g

theorem inverse_price {s : ℝ} (hu : Low s p.U) : Price (-s) (f.screen 0 a)⁻¹ := by
  have g : Price 0 (r.gram a)⁻¹ := price_size.mp <|
    (Price.ofNat 2).of_abs_le (by change _ ≤ |(2:K)|; ksize [h.balance.inv])
  rw [h.inv]
  simpa only [add_zero] using hu.inv.smul g

omit [Request] [Design] [Block] [GenericTheory] [LensTheory] [ArcTheory]
  [D.Geo.MeridianTheory] [IntegrationTheory] h in
private theorem cheap {s : ℝ} {x : K} (hs : 0 ≤ s) (hx : 0.1 ≤ x) : Low s x := by
  have e : Price 0 (10:K) := .ofNat 10
  have k := e.inv (by norm_num)
  rw [neg_zero] at k
  apply (k.of_abs_le ?_).mono hs
  ksolve [hx]

/-- Calibration at the lens fee. -/
theorem center (s : ℝ) (g : Gear) (hs : 0 ≤ s) (cost : 0 ≤ g.cost)
    (hJ : Price (-s/4) (r.f.J (r.f.pos a))⁻¹)
    (u : Price (-min g.η s) p.U) (low : Low (min g.η s) p.U) :
    f.Center s g a := by
  have uq : Price (-s) p.U := u.mono (neg_le_neg (min_le_right ..))
  have up : Price (-s) (p.U / p.H) := uq.of_abs_le (by ks p [])
  exact {
    zero := eq_of_eventuallyEq_nhdsZ h.hit
    core_low := h.core_low hJ
    opt_low := h.leading.symm ▸ low.mono (min_le_right ..)
    ratio_lower := by rw [h.ratio]; ksolve [h.port]
    ratio_upper := by rw [h.ratio]; ksolve [h.port]
    det_pos := by
      rw [h.screen, Matrix.det_smul]
      exact mul_pos (pow_pos h.U_pos _) h.balance.pos
    diagonal := by
      rw [h.screen]; exact mul_pos h.U_pos (h.balance.lower 0)
    screen := h.screen_price u
    screen_inv := h.inverse_price low
    q := by
      rw [h.q]
      apply price_matrix_iff.mpr
      intro i j
      fin_cases i <;> fin_cases j <;> first | exact uq | exact Price.zero
    p := by
      rw [h.p]
      apply price_matrix_iff.mpr
      intro i j
      fin_cases i <;> fin_cases j <;> first | exact up | exact Price.zero
    q_symm := by rw [h.q]; ext i j; fin_cases i <;> fin_cases j <;> rfl
    p_symm := by rw [h.p]; ext i j; fin_cases i <;> fin_cases j <;> rfl
    charge_pos := by ksolve [h.charge]
    charge_low := cheap hs (by ksolve [h.charge])
    tilt := fun _ => abs_le.mp h.tilt
    rate_pos := by ksolve [h.rate]
    rate_low := cheap hs (by ksolve [h.rate])
    gain := Price.one.of_abs_le (by ksolve [h.gain])
    gain_low := cheap cost h.gain.1 }

end Tension
end Ride

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
