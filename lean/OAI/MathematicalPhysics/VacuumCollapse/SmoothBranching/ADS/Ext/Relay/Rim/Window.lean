module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Cruise

/-!
# The aperture window, in pocket coordinates

We show that through the working box, the shot parameters recover
from the pocket positions, and that we cover a certain region.

Most importantly this yields a reading of normalized launch depth
throughout that region. For cap scoring (ADS rgeo) we seek a simple
parabola law and a secant estimate on this reading.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open DSL Ultra ZoomCalc ZoomCalc.BigZ Geod T.Glide Set
open ZoomCalc.Cart hiding uIcc
open scoped Matrix Short

variable [Zoom] [Request] [Design] [Block]

namespace Park
variable (p : Park)

@[expose] section

def M₀ (a : Coord K) := a.1 2 / p.L^2
def σ (a : Coord K) := a.2 / p.L
def v (x : K4) := x 2 / p.L^2
def z (i : Seat) (x : K4) := (x 3 - p.y i) / p.L

/-- Reference value at x of the normalized launch depth. -/
def model (i : Seat) (x : K4) :=
  p.v x + p.bend i * (p.z i x)^2

end

/-- A patch covered by the working box. -/
structure Patch (i : Seat) (x : K4) : Prop where
  depth : |p.v x| < 10
  lat : |p.z i x| < 5

variable {p}

theorem Box.M₀ {a} (ha : p.Box a) : |p.M₀ a| < 110 := by
  unfold Park.M₀
  ks p [show |_| < _ from ha.label]

theorem Box.σ {a} (ha : p.Box a) : |p.σ a| < 11 := by
  unfold Park.σ
  ks p [show |_| < _ from ha.time]

end Park

variable [GenericTheory] [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory]
variable {p : Park} {i : Seat}

namespace Ride
open scoped KSize KSolve

variable {r : Ride p i}

namespace Sails
variable (s : r.Sails) {a b : Coord K} (ha : p.Box a)
include s ha

theorem lat : |p.z i (r.f.pos a) - p.vy i * p.σ a| ≤ p.ε 603 := by
  unfold Park.z Park.σ
  rw [← mul_div_assoc, ← sub_div, mul_comm (p.vy i), abs_div,
    abs_of_pos p.L_pos, div_le_iff₀ p.L_pos]
  exact s.latitude ha.label ha.time

theorem lat_bound : |p.z i (r.f.pos a)| ≤ 12 := by
  ks p [s.lat ha, ha.σ, s.pilot.vy i]

theorem deep :
    |p.v (r.f.pos a) - p.M₀ a + p.accel i / 2 * p.σ a ^ 2| ≤ p.ε 601 := by
  unfold Park.v Park.M₀ Park.σ
  have hp := pow_pos p.L_pos 2
  rw [← sub_div, div_pow, ← mul_div_assoc, ← add_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact s.depth ha.label ha.time

theorem depth_law : |p.M₀ a - p.model i (r.f.pos a)| ≤ 2*p.ε 601 := by
  have h : |(p.z i (r.f.pos a))^2 - (p.vy i * p.σ a)^2| ≤ 24*p.ε 603 := by
    rw [sq_sub_sq]
    have b : |p.z i (r.f.pos a) + p.vy i * p.σ a| ≤ 24 := by
      ksolve [s.lat_bound ha, ha.σ, s.pilot.vy i]
    rw [abs_mul]
    exact mul_le_mul b (s.lat ha) (abs_nonneg _) (by norm_num)
  have g := s.deep ha
  rw [s.pilot.accel_eq] at g
  unfold Park.model
  have f : |p.bend i * ((p.z i (r.f.pos a))^2 - (p.vy i * p.σ a)^2)| ≤ 24*p.ε 603 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by ksolve [s.pilot.bend i])).trans h
  ks p [f, g]

variable (hb : p.Box b)
include hb

theorem inverse : size (a-b) ≤ 5 * size (r.f.pos a - r.f.pos b) := by
  have h := s.alike.span_estimate ha hb
  have h₁ := h.depth
  have h₂ := h.time
  simp only [span, add_zero, mul_zero, Park.start_size] at h₁ h₂
  exact size_prod_le h₁ (show size (a.2-b.2) ≤ _ by ksize [h₂])

theorem injective (e : r.f.pos a = r.f.pos b) : a = b :=
  sub_eq_zero.mp (size_eq_zero.mp (by
    have h := s.inverse ha hb
    rw [e] at h
    ksize [h]))

theorem affine :
    size (r.f.pos a - r.f.pos b -
        (pack (a.1-b.1) 0 + (a.2-b.2) • p.vec i)) ≤ p.ε 603 * size (a-b) := by
  have h := (s.alike.span_estimate ha hb).secant
  simp only [span, add_zero, Park.start_sub, Launch.pack_size] at h
  apply h.trans
  rw [size_prod, Prod.fst_sub, Prod.snd_sub]
  kv p []

end Sails

/-! ### Inverting -/

namespace Inverse
section
omit [ArcTheory] [D.Geo.MeridianTheory]

/-- Compact search box (point x in the patch). -/
private def box (p : Park) (x : K4) : Set (Coord K) :=
  {l | ∀ j, |l j| ≤ if j = 2 then 100*p.L^2 else size x + 1} ×ˢ {t | |t| ≤ 6*p.L}

omit [Request] [Design] [Block] [GenericTheory] in
private theorem compact_abs {c : K} (hc : 0 ≤ c) : CompactZ {t | |t| ≤ c} := by
  have e : {t | |t| ≤ c} = uIcc (-c) c := by
    rw [uIcc_of_le (by ksolve [hc])]
    ext; exact abs_le
  rw [e, ← boxZ_set_k]
  exact MeasureZ.Finite.compact_set

variable {x : K4}

private theorem compact : CompactZ (box p x) := by
  refine CompactZ.prod ?_ (compact_abs (by ks p []))
  exact CompactZ.pi (s := fun j => {t | |t| ≤ if j = 2 then 100*p.L^2 else size x + 1})
    fun j => compact_abs (by split <;> kv p [])

omit [IntegrationTheory]

private theorem nonempty : (box p x).Nonempty := by
  refine ⟨(0, 0), fun j => ?_, show |(0:K)| ≤ _ by ks p []⟩
  simp only [Pi.zero_apply, abs_zero]
  split <;> kv p []

omit [GenericTheory] in
private theorem small {a} (ha : a ∈ box p x) : p.Box a := by
  have h := ha.1 2
  rw [ite_eq_left rfl] at h
  exact ⟨by unfold Park.Label; ks p [h],
    by unfold Park.Time; ks p [show |_| ≤ _ from ha.2]⟩

end

omit [ArcTheory] [IntegrationTheory] in
private theorem solve (pilot : p.Pilot) (z : K4) :
    ∃ w : Coord K, pack w.1 0 + w.2 • p.vec i = z ∧ size w ≤ 5 * size z := by
  let t := z 3 / p.vy i
  have eq : t * p.vec i 3 = z 3 :=
    div_mul_cancel₀ _ (pilot.vy_pos i).ne'
  have sm : |t| ≤ 2 * size z := by
    ksolve [show t * p.vy i = _ from eq, abs_apply_le_size z 3, pilot.vy i]
  let u := z - t • p.vec i
  have endeq : u 3 = 0 := by simp [u, eq]
  refine ⟨(nip u, t), ?_, size_prod_le ((Nip.size_le _).trans ?_) (by ksize [sm])⟩
  · change pack (nip u) 0 + t • p.vec i = z
    rw [← endeq, Nip.pack_nip]
    exact sub_add_cancel ..
  · unfold u
    ksize [sm, (pilot.target i).speed]

variable (s : r.Sails) {x : K4} {a : Coord K}
include s

/-- Assuming one successful linear solve, we stay in the search box. -/
private theorem stay (hx : p.Patch i x) (ha : p.Box a) (w : Coord K)
    (he : pack w.1 0 + w.2 • p.vec i = x - r.f.pos a) :
    a + w ∈ box p x := by
  have lat : w.2 * p.vy i = x 3 - r.f.pos a 3 := by
    have u := congrFun he 3
    rw [Pi.add_apply, show pack w.1 0 3 = 0 by rfl, zero_add] at u
    exact u
  have atime : |a.2| < 11*p.L := ha.time
  have time : |a.2+w.2| ≤ 6*p.L := by
    have h := hx.lat
    rw [Park.z, abs_div, abs_of_pos p.L_pos, div_lt_iff₀ p.L_pos] at h
    have k := s.latitude ha.label ha.time
    rw [Prod.mk.eta] at k
    have f : |(a.2+w.2)*p.vy i| ≤ 5.1*p.L := by ks p [lat, h, k]
    ks p [f, s.pilot.vy i]
  have wt : |w.2| ≤ 17*p.L := by ksolve [atime, time]
  refine ⟨fun j => ?_, time⟩
  rw [Prod.fst_add, Pi.add_apply]
  split
  · rename_i j2
    subst j
    have d : w.1 2 = x 2 - r.f.pos a 2 := by
      have u := congrFun he 2
      rw [Pi.add_apply, Pi.smul_apply, (s.pilot.target i).tangent, smul_zero, add_zero] at u
      exact u
    have k := s.depth ha.label ha.time
    rw [Prod.mk.eta] at k
    have h := hx.depth
    have lp := pow_pos p.L_pos 2
    rw [Park.v, abs_div, abs_of_pos lp, div_lt_iff₀ lp] at h
    ks p [k, h, d, atime, s.pilot.accel i]
  · have u := s.pos_rough ha.label ha.time
    rw [Prod.mk.eta, Park.start] at u
    have k := size_vector_le_iff.mp u j.castSucc
    have d := congrFun he j.castSucc
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pack, Fin.snoc_castSucc] at d k
    kv p [d, k, wt, (s.pilot.target i).speed]

/-- For each target in the patch, minimize the error and use one
linear correction step. -/
theorem solve_pos (hx : p.Patch i x) : ∃ a, p.Box a ∧ r.f.pos a = x := by
  have lf : LiftsOn r.f.pos (box p x) := s.lift_phase.fst.mono (fun _ h => small h)
  obtain ⟨a, ha, low⟩ := compact.exists_isMinOn nonempty
    (lifts_size.comp ((LiftsOn.const x).sub lf) (mapsTo_univ ..))
  have h := small ha
  refine ⟨a, h, Eq.symm (sub_eq_zero.mp (size_eq_zero.mp ?_))⟩
  obtain ⟨w, he, sw⟩ := solve (i := i) s.pilot (x - r.f.pos a)
  have t := stay s hx h w he
  have k := s.affine (small t) h
  rw [Prod.fst_add, Prod.snd_add, add_sub_cancel_left, add_sub_cancel_left, he,
    sub_sub_sub_cancel_right, add_sub_cancel_left, size_sub_rev] at k
  have l : size (x - r.f.pos a) ≤ size (x - r.f.pos (a+w)) := low t
  kv p [l, k, sw]

end Inverse

/-! ### The depth secant

The delicate issue in anisotropic estimates for this window is
that the depth law counts latitudinal distances at scale L, while
depth distances are measured at scale L². When comparing points at
different latitudes, other coordinates (such as launch T) can also
shift on the L scale. We need a suitably small depth error even so.
This comes from improved sensitivity under slides.
-/

namespace Sails

section
variable (s : r.Sails) {a b} (ha : p.Box a) (hb : p.Box b)
include s ha hb

/-- Launch displacement effect at fixed time. -/
private theorem label_effect :
    size (r.f.pos (a.1, b.2) - r.f.pos b - pack (a.1-b.1) 0) ≤
      p.ε 609 * |a.1 2 - b.1 2| + p.ε 643 * size (r.f.pos a - r.f.pos b) := by
  let u := p.start i a.1 - p.start i b.1
  let S := u - Pi.single 2 (u 2)
  have d : u 2 = a.1 2 - b.1 2 := rfl
  have e : r.Alike r S (p.ε 643 * size S) :=
    s.shift (by simp [S]) (by simp [S, u, Park.start_last])
  have coin : r.Coin r S (max (p.ε 643 * size S) |u 2|) a.1 b.1 :=
    ⟨e.mono (le_max_left ..), ha.label, hb.label, by
      rw [← sub_sub, show u - S = Pi.single 2 (u 2) from sub_sub_cancel _ _, size_single]
      ksize []⟩
  have h := coin.pos hb.time
  rw [Prod.mk.eta, ← sub_sub, ← sub_sub (p.start i _), sub_sub_sub_cancel_right,
    Park.start_sub] at h
  have us : size u ≤ 5 * size (r.f.pos a - r.f.pos b) := by
    rw [show size u = size (a-b).1 from Park.start_size _ _]
    exact (size_fst_le _).trans (s.inverse ha hb)
  have ss : size S ≤ 2*size u := by unfold S; ksize []
  refine h.trans ?_
  rw [← d]
  ks p [ss, us, size_nonneg S]

end

/-- Normalized endpoints. -/
structure Duo where
  v : K -- end displacement in normalized depth
  l : K -- launch displacement in normalized depth
  z : K
  w : K
  x : K -- latitude of first endpoint, represented by σ*vy
  y : K
  b : K -- bend
  e : K -- small additive error from slides

structure Good (p : Park) (g : Duo) : Prop where
  unit : |g.b| ≤ 1
  zx : |g.z-g.x| ≤ p.ε 603
  wy : |g.w-g.y| ≤ p.ε 603
  z : |g.z| ≤ 12
  w : |g.w| ≤ 12
  e : 0 ≤ g.e
  latitude :
    |(g.z-g.w) - (g.x-g.y)| ≤ p.ε 602 * (|g.x-g.y| + |g.l|) + g.e
  depth :
    |(g.v-g.l) + g.b * (g.x^2-g.y^2)| ≤ p.ε 601 * (|g.x-g.y| + |g.l|) + g.e

namespace Good
omit [GenericTheory] [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory]

variable {g : Duo} (h : Good p g)
include h

private theorem shift : |g.x-g.y| ≤
    2 * (|g.z-g.w| + p.ε 602 * |g.l| + g.e) := by
  ks p [h.latitude, h.e]

private theorem mass : |g.l| ≤ 100 * (|g.v| + |g.z-g.w| + g.e) := by
  have quad : |g.b * (g.x^2-g.y^2)| ≤ 25 * |g.x-g.y| := by
    have add : |g.x+g.y| ≤ 25 := by ks p [h.zx, h.wy, h.z, h.w]
    rw [sq_sub_sq, abs_mul, abs_mul]
    apply (mul_le_of_le_one_left (by positivity) h.unit).trans
    gcongr
  have f : |g.l| ≤ |g.v| + 26*|g.x-g.y| + p.ε 601*|g.l| + g.e := by
    ks p [quad, h.depth]
  have t := h.shift
  have vl := abs_nonneg g.v
  have zl := abs_nonneg (g.z-g.w)
  have ll := abs_nonneg g.l
  generalize |g.x-g.y| = u, |g.l| = l, |g.v| = v, |g.z-g.w| = z at f t vl zl ll ⊢
  ks p [h.e, f, t, vl, zl, ll]

private theorem square :
    |g.b * (g.z^2-g.w^2) - g.b * (g.x^2-g.y^2)| ≤
      30*p.ε 602 * (|g.x-g.y| + |g.l|) + 24*g.e := by
  rw [← mul_sub, abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) h.unit).trans
  rw [sq_sub_sq, sq_sub_sq,
    ← sub_add_sub_cancel _ ((g.z+g.w)*(g.x-g.y)), ← mul_sub, ← sub_mul]
  apply (abs_add_le ..).trans
  have a : |g.z+g.w| ≤ 24 := by ksolve [h.z, h.w]
  have b : |(g.z+g.w)-(g.x+g.y)| ≤ 2*p.ε 603 := by ksolve [h.zx, h.wy]
  rw [abs_mul, abs_mul]
  apply (add_le_add (mul_le_mul a h.latitude (abs_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_right b (abs_nonneg _))).trans
  ks p []

private theorem parabola :
    |g.l - (g.v + g.b * (g.z^2-g.w^2))| ≤ p.ε 600 * (|g.v| + |g.z-g.w|) + 30*g.e := by
  have d : |g.l - (g.v + g.b * (g.z^2-g.w^2))| ≤
      2*p.ε 601 * (|g.x-g.y| + |g.l|) + 25*g.e := by
    rw [abs_sub_comm, add_comm, add_sub_assoc,
      ← sub_add_cancel (g.b * (g.z^2-g.w^2)) (g.b * (g.x^2-g.y^2)),
      add_assoc, add_comm _ (g.v-_)]
    refine (abs_add_le ..).trans ((add_le_add h.square h.depth).trans ?_)
    ks p []
  apply d.trans
  have f := h.mass
  have t := h.shift
  have vl := abs_nonneg g.v
  have zl := abs_nonneg (g.z-g.w)
  have ll := abs_nonneg g.l
  generalize |g.x-g.y| = u, |g.l| = l, |g.v| = v, |g.z-g.w| = z at f t vl zl ll ⊢
  ks p [h.e, f, t, vl, zl, ll]

end Good

variable (s : r.Sails) {a b} (ha : p.Box a) (hb : p.Box b)
include s ha hb

private def pair (r : Ride p i) (a b : Coord K) : Duo where
  v := p.v (r.f.pos a) - p.v (r.f.pos b)
  l := p.M₀ a - p.M₀ b
  z := p.z i (r.f.pos a)
  w := p.z i (r.f.pos b)
  x := p.vy i * p.σ a
  y := p.vy i * p.σ b
  b := p.bend i
  e := p.ε 642 * size (r.f.pos a - r.f.pos b)

/-- Normalized velocity vector secant (last component). -/
private theorem step_lat :
    |r.f.pos a 3 - r.f.pos b 3 - (a.2-b.2)*p.vy i| ≤
      2*p.ε 604 * |a.2-b.2| +
      (p.ε 609 * |a.1 2 - b.1 2| + p.ε 643 * size (r.f.pos a - r.f.pos b)) := by
  have t := size_vector_le_iff.mp (s.secant ha.label ha.time hb.time) 3
  rw [Prod.mk.eta, Pi.sub_apply, Pi.sub_apply] at t
  have d := size_vector_le_iff.mp (s.label_effect ha hb) 3
  rw [Pi.sub_apply, Pi.sub_apply, show pack (a.1-b.1) 0 3 = 0 by rfl, sub_zero] at d
  rw [← sub_add_sub_cancel (r.f.pos a 3) (r.f.pos (a.1, b.2) 3), add_sub_right_comm]
  exact (abs_add_le ..).trans (add_le_add t d)

private theorem step_v :
    |(r.f.pos a 2 - r.f.pos b 2 - (a.1 2 - b.1 2)) +
      p.bend i * ((p.vy i * a.2)^2 - (p.vy i * b.2)^2)| ≤
      20*p.ε 602 * p.L * |a.2-b.2| +
      (p.ε 609 * |a.1 2 - b.1 2| + p.ε 643 * size (r.f.pos a - r.f.pos b)) := by
  have t := s.secant_x ha.label ha.time hb.time
  rw [Prod.mk.eta] at t
  have d := size_vector_le_iff.mp (s.label_effect ha hb) 2
  rw [Pi.sub_apply, Pi.sub_apply] at d
  have c : p.bend i * ((p.vy i * a.2)^2 - (p.vy i * b.2)^2)
      = p.accel i / 2 * (a.2^2-b.2^2) := by
    rw [s.pilot.accel_eq]; ring
  rw [← sub_add_sub_cancel (r.f.pos a 2) (r.f.pos (a.1, b.2) 2), c, add_sub_assoc,
      add_right_comm]
  exact (abs_add_le ..).trans (add_le_add t d)

private theorem good : Good p (pair r a b) where
  unit := by change |p.bend i| ≤ _; ksolve [s.pilot.bend i]
  zx := s.lat ha
  wy := s.lat hb
  z := s.lat_bound ha
  w := s.lat_bound hb
  e := by simp only [pair]; kv p []
  latitude := by
    simp only [pair, Park.z, Park.M₀, Park.σ, ← mul_div_assoc, ← sub_div]
    rw [sub_sub_sub_cancel_right, ← mul_sub, mul_comm (p.vy i)]
    simp only [abs_div, abs_mul, abs_pow, abs_of_pos p.L_pos, abs_of_pos (s.pilot.vy_pos i)]
    rw [div_le_iff₀ p.L_pos]
    apply (s.step_lat ha hb).trans
    have u := abs_nonneg (a.2-b.2)
    have v := abs_nonneg (a.1 2-b.1 2)
    generalize |a.2-b.2| = x, |a.1 2-b.1 2| = y at u v ⊢
    ks p [s.pilot.vy i, size_nonneg (r.f.pos a - r.f.pos b), u, v]
  depth := by
    simp only [pair, Park.v, Park.M₀, Park.σ, ← mul_div_assoc, div_pow, ← sub_div, ← add_div]
    rw [← mul_sub (p.vy i)]
    simp only [abs_div, abs_mul, abs_pow, abs_of_pos p.L_pos, abs_of_pos (s.pilot.vy_pos i)]
    rw [div_le_iff₀ (pow_pos p.L_pos _)]
    apply (s.step_v ha hb).trans
    have u := abs_nonneg (a.2-b.2)
    have v := abs_nonneg (a.1 2-b.1 2)
    generalize |a.2-b.2| = x, |a.1 2-b.1 2| = y at u v ⊢
    ks p [s.pilot.vy i, size_nonneg (r.f.pos a - r.f.pos b), u, v]

/-- Parabola law for differences of readings. Compared to the
one-point estimate at either endpoint we see error proportional to
distance, properly scaled, and a tiny term reflecting possible
shifts in the long variables. -/
theorem parabola :
    let x := r.f.pos a
    let y := r.f.pos b
    |(p.M₀ a - p.M₀ b) - (p.model i x - p.model i y)| ≤
      p.ε 600 * (|p.v x - p.v y| + |p.z i x - p.z i y|) + p.ε 641 * size (x-y) := by
  intro x y
  rw [Park.model, Park.model, add_sub_add_comm, ← mul_sub]
  apply (s.good ha hb).parabola.trans
  apply add_le_add (le_refl _)
  change 30 * (_ * size (x-y)) ≤ _
  kv p []

end Sails

/-- Pocket coordinate witness. -/
structure At (r : Ride p i) (a : Coord K) (x : K4) : Prop where
  box : p.Box a
  pos : r.f.pos a = x

/-- Read coordinates in the window. Used only through the covered set. -/
def chart (r : Ride p i) (x : K4) : Coord K := by
  classical
  exact if h : ∃ a, r.At a x then h.choose else 0

/-- Launch reading, normalized depth. -/
@[expose] def level (r : Ride p i) (x : K4) := p.M₀ (r.chart x)

namespace Sails
variable (s : r.Sails) {x y : K4}
include s

theorem chart_of_at {a} (ha : r.At a x) : r.chart x = a := by
  have h : ∃ a, r.At a x := ⟨a, ha⟩
  rw [chart, dite_eq_left h]
  exact s.injective h.choose_spec.box ha.box (h.choose_spec.pos.trans ha.pos.symm)

theorem level_of_at {a} (ha : r.At a x) : r.level x = p.M₀ a := by
  rw [level, s.chart_of_at ha]

variable (hx : p.Patch i x)
include hx

theorem spot : r.At (r.chart x) x := by
  obtain ⟨a, ha, he⟩ := Inverse.solve_pos s hx
  have h : r.At a x := ⟨ha, he⟩
  rw [s.chart_of_at h]
  exact h

theorem level_model : |r.level x - p.model i x| ≤ 2*p.ε 601 := by
  have h := s.spot hx
  have u := s.depth_law h.box
  rw [h.pos] at u
  exact u

theorem level_sec (hy : p.Patch i y) :
    |(r.level x - r.level y) - (p.model i x - p.model i y)| ≤
      p.ε 600 * (|p.v x - p.v y| + |p.z i x - p.z i y|) + p.ε 641 * size (x-y) := by
  have a := s.spot hx
  have b := s.spot hy
  have u := s.parabola a.box b.box
  rw [a.pos, b.pos] at u
  exact u

end Sails

end Ride

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
