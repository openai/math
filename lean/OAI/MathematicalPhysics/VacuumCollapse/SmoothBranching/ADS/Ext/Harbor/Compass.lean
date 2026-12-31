module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Book
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Ballast

/-!
# Contact and flow under transplant

Exact identities for the exterior legacy construction.

We continue the transplant of the normalizer in `Current`.
* The variable-endpoint orbit map satisfies a contact form identity.
  We compute this using the global rotor chart. The angle differential
  comes from endpoint values, yaw displacement, and one
  inclination derivative integrating to that yaw displacement.
* Euler's formula for the donor generator gives a second contact form
  identity. Combined, these give the exact contact formula for the
  transplant (`Ships.contact`).
* `Ships.flow`: the new induced toric vector field flows, in the old
  toric coordinates, along the old toric orbits where the frequencies
  came from indeed the old frequencies.
* `Echo.worth` reduces worthiness to few strict bounds; `Voyage.trim`
  transfers the bounds.

This is for ADS PartIII, in particular the upper-room screening
normal form. We work directly with the differential identities and
pulling a covector, rather than writing a generating function also
for the new base.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZSignal KArith
open Ultra ZoomCalc AxK
open scoped Matrix Matrix.Norms.Elementwise

open Filter Set G
open scoped FastInstances Gear Stores Quick

attribute [local irreducible] HasDifZ difZ

section
variable [Stores] [Zoom]

namespace Helm

open G.TS

/-- Differential of a rotor relation, in the global angular chart.
The angles themselves can vary. -/
structure Turn (z v y w : TS K) (j dj dl : K) : Prop where
  u : y.u = rx z.u z.v j
  v_eq : y.v = TS.ry z.u z.v j
  du : difZ TS.u y w = rx (difZ TS.u z v) (difZ TS.v z v) j + dj*y.v
  dv : difZ TS.v y w = TS.ry (difZ TS.u z v) (difZ TS.v z v) j - dj*y.u
  dL : difZ L y w = difZ L z v - dj + dl

theorem turn {z v w : TS K} {f : TS K → TS K}
    (h : z.Crown) (g : HasDifZ f z v w) {j l : TS K → K} {dj dl}
    (dj' : HasDifZ j z v dj) (dl' : HasDifZ l z v dl)
    (a : ∀ᶠ y in nhdsZ z,
      (f y).Aimed (y.L-j y+l y) (rx y.u y.v (j y)) (TS.ry y.u y.v (j y))) :
    Turn z v (f z) w (j z) dj dl := by
  have b := mem_of_mem_nhdsZ a
  have x := h.holAt_u.hasDifZ v
  have y := h.holAt_v.hasDifZ v
  refine ⟨b.u, b.v, ?_, ?_, ?_⟩
  · have d := (x.mul dj'.cos).add (y.mul dj'.sin)
    have e := ((g.comp b.crown.holAt_u).congr (a.mono fun _ c => c.u)).uniq d
    rw [e, b.v, rx, TS.ry]
    karith
  · have d := (y.mul dj'.cos).sub (x.mul dj'.sin)
    have e := ((g.comp b.crown.holAt_v).congr (a.mono fun _ c => c.v)).uniq d
    rw [e, b.u, rx, TS.ry]
    karith
  · exact ((g.comp b.crown.holAt_L).congr (a.mono fun _ c => c.L)).uniq
      (((h.holAt_L.hasDifZ v).sub dj').add dl')

variable {z v y w : TS K} {j dj dl : K}

omit [Stores] in
theorem Turn.area (a : Turn z v y w j dj dl) :
    y.v * difZ TS.u y w - y.u * difZ TS.v y w =
      z.v*difZ TS.u z v - z.u*difZ TS.v z v + dj*(y.u^2+y.v^2) := by
  rw [a.du, a.dv, a.u, a.v_eq]
  unfold rx TS.ry
  karith [K.sin_sq_add_cos_sq j * (z.v*difZ TS.u z v - z.u*difZ TS.v z v)]

theorem Turn.contact (a : Turn z v y w j dj dl) (hz : z.Crown) (hy : y.Crown)
    (c : y.c = z.c) {m : K} (e : m*y.I = z.I) (p : m*y.2.2 1 = z.2.2 1)
    (r : w.2.1 1 = v.2.1 1) :
    m*(y.2.2 ⬝ᵥ w.2.1) = z.2.2 ⬝ᵥ v.2.1 + z.I*(dj-z.c*dl) := by
  have h := congrArg (m * ·) (hy.contact w)
  rw [c, a.dL, add_sub_assoc, a.area, ← mul_assoc m y.I, e] at h
  have cr := hy.circle
  rw [c] at cr
  apply mul_left_cancel₀ (add_pos zero_lt_one hz.c_pos).ne'
  simp only [dotProduct, Fin.sum_univ_three, r]
  rw [← p]
  karith [h, hz.contact v, cr * (dj*z.I)]

/-- Coordinates of a toric tangent with given velocities. -/
structure Spun (z v : TS K) (t j l : K) : Prop where
  clock : v.1 = t
  radial : v.2.1 1 = 0
  p : v.2.2 0 = 0
  pr : v.2.2 1 = 0
  du : difZ u z v = j*z.v
  dv : difZ TS.v z v = -(j*z.u)
  dL : difZ L z v = l-j

omit [Stores] in
private theorem tick_zero {f : TS K → K} (h : ∀ t, f (t, z.2) = f z) :
    difZ f z tick = 0 :=
  difZ_of_linear (.of_forall fun t => by
    change f (_, z.2+t • 0) = _
    rw [smul_zero, smul_zero, add_zero, add_zero, h])

theorem spun (h : z.Crown) (t j l) :
    Spun z (t • tick + (j • z.U + l • Z)) t j l where
  clock := by
    change t*1+(j*0+l*0) = _
    karith
  radial := by
    change t*0+(j*z.U.2.1 1 + l*0) = 0
    rw [h.r_U]
    karith
  p := by
    change t*0+(j*z.U.2.2 0 + l*0) = 0
    rw [h.pp_U]
    karith
  pr := by
    change t*0+(j*z.U.2.2 1 + l*0) = 0
    rw [h.pr_U]
    karith
  du := by
    simp only [h.holAt_u.difZ_dir_add, h.holAt_u.difZ_dir_smul, h.du_U, Crown.du_Z, smul_eq_mul]
    rw [tick_zero (fun _ => rfl)]
    karith
  dv := by
    simp only [h.holAt_v.difZ_dir_add, h.holAt_v.difZ_dir_smul, h.dv_U, h.dv_Z, smul_eq_mul]
    rw [tick_zero (fun _ => rfl)]
    karith
  dL := by
    simp only [h.holAt_L.difZ_dir_add, h.holAt_L.difZ_dir_smul, h.dL_U, h.dL_Z, smul_eq_mul]
    rw [tick_zero (fun _ => rfl)]
    karith

variable {t l : K}

theorem Spun.eq (s : Spun z v t j l) (h : z.Crown) :
    v = t • tick + (j • z.U + l • Z) :=
  let a := spun h t j l
  h.tangent_unique v (s.clock.trans a.clock.symm) (s.radial.trans a.radial.symm)
    (s.p.trans a.p.symm) (s.pr.trans a.pr.symm)
    (s.du.trans a.du.symm) (s.dv.trans a.dv.symm) (s.dL.trans a.dL.symm)

theorem Spun.dc (s : Spun z v t j l) (h : z.Crown) : difZ TS.c z v = 0 := by
  have e := h.d_circle v
  rw [s.du, s.dv] at e
  apply mul_left_cancel₀ h.c_pos.ne'
  karith [e]

omit [Stores] in
theorem Turn.spun (a : Turn z v y w j dj dl) {b} (s : Spun z v t b l)
    (r : w.2.1 1 = 0) (p : w.2.2 0 = 0) (pr : w.2.2 1 = 0) :
    Spun y w w.1 (b+dj) (l+dl) :=
  ⟨rfl, r, p, pr,
    by rw [a.du, s.du, s.dv, a.v_eq]; unfold rx TS.ry; karith,
    by rw [a.dv, s.du, s.dv, a.u]; unfold rx TS.ry; karith,
    by rw [a.dL, s.dL]; karith⟩

omit [Stores] in
theorem dot {f g : TS K → KV 3} {a b} (h : HasDifZ f z v a) (i : HasDifZ g z v b) :
    HasDifZ (fun x => f x ⬝ᵥ g x) z v (a ⬝ᵥ g z + f z ⬝ᵥ b) := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDifZ.sum (fun j _ => (h.apply j).mul (i.apply j))

theorem cast_contact {a : TS K → K} (h : HolAt a z)
    (g : ∀ᶠ x in nhdsZ z, x.2.2 ⬝ᵥ (gradTS a x).2.2 = a x) (v) :
    z.2.2 ⬝ᵥ (difZ (castTo a) z v).2.1 =
      (gradTS a z).1 * v.1 + (z.2.2 + (gradTS a z).2.1) ⬝ᵥ v.2.1 := by
  have d := ((dot (HasDifZ.id (x := z) (v := v)).snd.snd ((holAt_grad h).hasDifZ v).snd.snd).congr g).difZ
  rw [← pair_grad h, pair, dotProduct_comm v.2.1] at d
  rw [(hasDifZ_cast h v).difZ]
  dsimp only
  rw [dotProduct_add, add_dotProduct]
  rw [add_comm _ (z.2.2 ⬝ᵥ _)] at d
  have e := add_right_cancel d.symm
  rw [e, mul_comm v.1, add_left_comm]

variable [Request] [Design] [Block] [Morn] [Bell] [AlmanacTables]
  {p : Port} {k : Helm K} {r : Hy (Helm ℝ)}

omit [Stores] [Morn] [Bell] [AlmanacTables] in
theorem at_swell {X : Type} [Arcs X] (s : p.Scale)
    {f : TS K → X} (h : Hol f (p.swell z)) : HolAt f z :=
  ⟨p.w, h.mono (fun _ m => Port.Mist.disc s m)⟩

namespace Kit
variable (H : Kit p k r)
include H

theorem at_A (h : Chest z) : HolAt k.A z :=
  at_swell H.toScale (H.hol_A h)

omit [Stores] in
theorem home_A (h : Chest z) :
    ∀ᶠ b in nhdsZ 1, k.A (z.rise b) = b*k.A z := by
  have pos : ∀ᶠ b : K in nhdsZ 1, 0 < b :=
    mem_nhdsZ.mpr ⟨0, fun _ m => lt_of_lt_of_le (by karith) (Future.nudge m).1⟩
  filter_upwards [H.home _ h, H.home _ h.hush, pos] with b m n t
  rw [A, m, c_rise _ t, show quiet (z.rise b) = (quiet z).rise b from rfl, n, A]
  karith

theorem euler (h : Chest z) :
    z.2.2 ⬝ᵥ (gradTS k.A z).2.2 = k.A z := by
  rw [← pair_dp z.2.2 (gradTS k.A z), pair_grad (H.at_A h)]
  apply difZ_of_linear
  have f : Tendsto (fun t : K => 1+t) (nhdsZ 0) (nhdsZ 1) := by
    intro s hs
    obtain ⟨w, g⟩ := mem_nhdsZ.mp hs
    refine mem_nhdsZ.mpr ⟨w, fun t m => g (mem_disc.mpr ?_)⟩
    rw [add_sub_cancel_left]
    simpa only [sub_zero] using mem_disc.mp m
  filter_upwards [f.eventually (H.home_A h)] with t e
  rw [line_rise, e, add_mul, one_mul, smul_eq_mul]

end Kit

/-- Destination in the donor toric chart. -/
def target (k : Helm K) (z) := k.out (k.sit z)
/-- Mixed point in the donor physical chart with toric momentum. -/
def old (k : Helm K) (z) := k.mixed (k.sit z)

namespace Ships

variable (H : Ships p k r)
include H

theorem hol_target (d : p.Deep z) : Hol k.target (p.swell z) :=
  fun _ a m => ((H.run d a m).out H.toStock).arc

theorem hol_old (d : p.Deep z) : Hol k.old (p.swell z) :=
  fun _ a m => ((H.run d a m).mixed H.toStock).arc

theorem at_target (d : p.Deep z) : HolAt k.target z :=
  at_swell H.toScale (H.hol_target d)

theorem at_old (d : p.Deep z) : HolAt k.old z :=
  at_swell H.toScale (H.hol_old d)

theorem at_x (d : p.Deep z) : HolAt k.lens.x z :=
  (at_swell H.toScale (H.hol_base d)).snd.fst

theorem cabin (d : p.Deck z) : Cabin (k.old z) :=
  (H.seat d).mixed H.toKit

theorem target_crown (d : p.Deck z) : (k.target z).Crown :=
  (H.seat d).out_crown

theorem target_c (d : p.Deck z) : (k.target z).c = z.c :=
  (H.seat d).out_c

theorem target_I (d : p.Deck z) : C z * (k.target z).I = z.I := by
  have e : (k.target z).I = z.west.I := (H.seat d).out_I
  rw [e, d.west_I, mul_inv_cancel_left₀ d.Cpos.ne']

theorem cast (d : p.Deck z) : (k.old z).castTo k.A = k.target z := by
  have e : (k.target z).2.1 - (k.old z).2.1 - (gradTS k.A (k.old z)).2.2 +
      k.fix z = k.fix z := H.launch d
  rw [add_eq_right, sub_sub, sub_eq_zero] at e
  exact Prod.ext rfl (Prod.ext e.symm rfl)

theorem d_cast (d : p.Deep z) (v) :
    difZ k.target z v = difZ (castTo k.A) (k.old z) (difZ k.old z v) :=
  ((((H.at_old d).hasDifZ v).comp (holAt_cast
    (H.at_A (H.cabin d.deck).chest))).congr
    ((d.eventually H.toScale).mono fun _ f => H.cast f.deck)).difZ

theorem cast_form (d : p.Deep z) (v) :
    (k.target z).2.2 ⬝ᵥ (difZ k.target z v).2.1 =
      (gradTS k.A (k.old z)).1 * (difZ k.old z v).1 +
      ((k.target z).2.2 + (gradTS k.A (k.old z)).2.1) ⬝ᵥ (difZ k.old z v).2.1 := by
  rw [H.d_cast d]
  exact cast_contact (H.at_A (H.cabin d.deck).chest)
    (mem_nhdsZ.mpr ⟨0, fun _ g => H.euler ((H.cabin d.deck).near g)⟩) _

end Ships

section
variable (k : Helm K)

/-- Differential of the yaw angle, as function of both endpoint motions. -/
def dL (z v : TS K) (t dt : K) :=
  (v.1/k.a * -k.yaw (z.1/k.a, z.c) + dt*k.yaw (t, z.c) +
    difZ TS.c z v * -Wind.span (Wind.turn k.yaw) (k.clocks z t)) - k.b*v.1

/-- Differential of the orbital angle. The inclination derivative
of the scalar primitive canceled in this formula. -/
def dJ (z v : TS K) (t dt : K) :=
  dt*k.f (t, z.c) - v.1*k.freq (z.1, z.c) + z.c*k.dL z v t dt

end

theorem Kit.route (H : Kit p k r) {c} (hc : c ∈ Icc 0.07 1) :
    Wind.Route (p.fee c) (Wind.turn k.yaw) c := by
  have near {x} (g : x ∈ disc (p.fee c) c) : |x| ≤ 2 :=
    let t := Harbor.Future.nudge (disc_anti (H.w_nn.trans H.w_fee) g)
    abs_le.mpr ⟨by karith [t.1, hc.1], by karith [t.2, hc.2]⟩
  exact ⟨⟨fun x => -fderiv ℝ r.yawR x (0, 1), fun _ h _ =>
    ((H.draw_yaw (near h.2)).difZ (.pair .zero .one)).neg.reads⟩,
    fun t => (((H.routes hc).2.hol t).hol_difZ_const (.disc ..) _).neg⟩

theorem Kit.d_angles (H : Kit p k r) (d : p.Deck z)
    {t : TS K → K} {dt} (ht : HasDifZ t z v dt) :
    HasDifZ (fun y => k.beta y (t y)) z v (k.dJ z v (t z) dt) ∧
    HasDifZ (fun y => k.gamma y (t y) - k.b*y.1) z v (k.dL z v (t z) dt) := by
  obtain ⟨a, b⟩ := H.routes d.band
  have i := (HasDifZ.id (x:=z) (v:=v)).fst
  have c := d.crown.holAt_c.hasDifZ v
  have u : HasDifZ (fun y : TS K => y.1/k.a) z v (v.1/k.a) := by
    simp only [div_eq_mul_inv]
    apply (i.mul (HasDifZ.const k.a⁻¹)).congr_value
    karith
  have s := u.pair (ht.pair c)
  have f := s.comp (g:=Wind.span k.f) ⟨_, a.spanHol⟩
  have g := s.comp (g:=Wind.span k.yaw) ⟨_, b.spanHol⟩
  rw [a.dif_span b] at f
  rw [b.dif_span (H.route d.band)] at g
  constructor
  · refine (f.add (c.mul g)).congr_value ?_
    simp only [dJ, freq, dL, yaw, clocks, div_eq_mul_inv]
    karith
  · have e := (HasDifZ.const k.b).mul i
    rw [zero_mul, zero_add] at e
    exact g.sub e

omit [Stores] [Request] [Design] [Block] [Morn] [Bell] [AlmanacTables] in
theorem target_r (k : Helm K) (z) : (k.target z).2.1 1 = z.2.1 1 := rfl

namespace Ships
variable (H : Ships p k r)
include H

theorem aim (d : p.Deck z) :
    (k.target z).Aimed
      (z.L-k.beta z (k.target z).1+(k.gamma z (k.target z).1-k.b*z.1))
      (rx z.u z.v (k.beta z (k.target z).1))
      (TS.ry z.u z.v (k.beta z (k.target z).1)) := by
  have e : z.west.Crown := d.belt.crown
  have a := e.aim_rotor (k.beta z (k.target z).1) (k.gamma z (k.target z).1-k.b*z.1)
  have p := inv_pos.mpr d.Cpos
  rw [show z.west.L=z.L from L_rise _ p, show z.west.v=z.v from v_rise _ p] at a
  exact ⟨H.target_crown d, a.L, a.u, a.v⟩

theorem turns (d : p.Deep z) (v) :
    Turn z v (k.target z) (difZ k.target z v) (k.beta z (k.target z).1)
      (k.dJ z v (k.target z).1 (difZ k.target z v).1)
      (k.dL z v (k.target z).1 (difZ k.target z v).1) :=
  let h := (H.at_target d).hasDifZ v
  let g := H.d_angles d.deck h.fst
  turn d.deck.crown h g.1 g.2 ((d.eventually H.toScale).mono fun _ a => H.aim a.deck)

theorem d_radial (d : p.Deep z) (v) :
    (difZ k.target z v).2.1 1 = v.2.1 1 :=
  (((H.at_target d).hasDifZ v).snd.fst.apply 1).uniq
    (((HasDifZ.id (x := z) (v := v)).snd.fst.apply 1).congr (.of_forall fun _ => (target_r k _).symm))

omit [Stores] [Morn] [Bell] [AlmanacTables] H in
theorem target_pr (d : p.Deck z) : C z * (k.target z).2.2 1 = z.2.2 1 :=
  mul_inv_cancel_left₀ d.Cpos.ne' _

theorem d_time (d : p.Deep z) (v) :
    (difZ k.old z v).1 = (difZ k.target z v).1 := by
  have a : HasDifZ (fun y => (k.old y).1) z v (difZ k.target z v).1 :=
    ((H.at_target d).hasDifZ v).fst
  exact ((H.at_old d).hasDifZ v).fst.uniq a

theorem form (d : p.Deep z) (v) :
    C z * ((k.target z).2.2 ⬝ᵥ (difZ k.target z v).2.1) =
      z.2.2 ⬝ᵥ v.2.1 + z.I * ((difZ k.old z v).1*k.f ((k.target z).1, z.c) -
        v.1*k.freq (z.1, z.c)) := by
  rw [(H.turns d v).contact d.deck.crown (H.target_crown d.deck) (H.target_c d.deck)
    (H.target_I d.deck) (target_pr d.deck) (H.d_radial d v), dJ,
    add_sub_cancel_right, H.d_time d]

end Ships

section
omit [Request] [Design] [Block] [Morn] [Bell] [AlmanacTables]

omit [Stores] in
theorem d_ktx {f : TS K → K} {g : TS K → KV 3} {a b}
    (h : HasDifZ f z v a) (i : HasDifZ g z v b) :
    HasDifZ (fun x => ktx (f x) (g x)) z v (ktx a b) := by
  refine hasDifZ_pi_iff.mpr (Fin.cases h ?_)
  simpa only [ktx_succ] using i.apply

omit [Stores] in
theorem dot_ktx (x : KV 4) (t : K) (p : KV 3) :
    x ⬝ᵥ ktx t p = x 0*t + ksp x ⬝ᵥ p := by
  simp only [dotProduct, Fin.sum_univ_succ, ktx_zero, ktx_succ, ksp]

theorem mulVec {f : KV 4 → KV 4} {x} (h : HolAt f x) (v) :
    Cal.Jac f x *ᵥ v = difZ f x v := by
  have e : Cal.Jac f x = LinearMap.toMatrix' h.difZLinear := by
    ext i j
    rw [Cal.Jac, Matrix.of_apply, ← (Cal.niceV_zoom.mpr h).difZ_D,
      LinearMap.toMatrix'_apply]
    rfl
  rw [e, LinearMap.toMatrix'_mulVec]
  rfl

end

namespace Ships
variable (H : Ships p k r)
include H

theorem d_pass (d : p.Deep z) (v) :
    k.J (k.sit z) *ᵥ ktx v.1 (difZ k.lens.x z v) =
      ktx (difZ k.old z v).1 (difZ k.old z v).2.1 := by
  have h := H.at_pass ((H.seat d.deck).shallow H.toKit)
  rw [J, mulVec h]
  have a : HasDifZ (fun y => k.entry (k.sit y)) z v (ktx v.1 (difZ k.lens.x z v)) :=
    d_ktx (HasDifZ.id (x := z) (v := v)).fst ((H.at_x d).hasDifZ v)
  have b := (H.at_old d).hasDifZ v
  exact (a.comp h).uniq ((d_ktx b.fst b.snd.fst).congr
    (.of_forall fun y => ktx_ksp (k.dest (k.sit y))))

theorem pull_form (d : p.Deep z) (v) :
    k.pull (k.sit z) ⬝ᵥ ktx v.1 (difZ k.lens.x z v) =
      (k.target z).2.2 ⬝ᵥ (difZ k.target z v).2.1 -
      (k.target z).I*k.f ((k.target z).1, z.c) * (difZ k.old z v).1 := by
  rw [pull, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    H.d_pass d, dot_ktx, H.cast_form d]
  change ((gradTS k.A (k.old z)).1 - (k.target z).I*k.f ((k.target z).1, (k.target z).c)) *
    (difZ k.old z v).1 +
    ((k.target z).2.2+(gradTS k.A (k.old z)).2.1) ⬝ᵥ _ = _
  rw [H.target_c d.deck]
  karith

theorem contact (d : p.Deep z) : k.lens.Contact z := by
  intro v
  have a := congrArg (C z * ·) (H.pull_form d v)
  rw [dot_ktx, mul_sub, H.form d, ← mul_assoc, ← mul_assoc, H.target_I d.deck] at a
  change (C z • ksp (k.pull (k.sit z))) ⬝ᵥ _ =
    _ + (-(C z*k.pull (k.sit z) 0)-z.I*k.freq (z.1, z.c))*_
  rw [smul_dotProduct, smul_eq_mul]
  karith [a]

end Ships

omit [Request] [Design] [Block] [Morn] [Bell] [AlmanacTables] in
theorem spin_lens (b : Lens K) (h : z.Crown) (hf : HolAt b.freq (z.1, z.c)) :
    Spun z (b.X z) 1 (b.freq (z.1, z.c)+z.c*b.speed (z.1, z.c)) (b.speed (z.1, z.c)) := by
  let u : Booth K := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0, b.freq⟩
  have e := Booth.foot_orbit (b:=u) h hf (HolAt.const 0) (difZ_const 0 z)
  rw [show u.target (fun _ => 0) = b.ham from funext fun _ => add_zero _] at e
  have g : b.X z = tick + TS.ham b.ham z :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  rw [g, e, Booth.orbit, add_assoc]
  exact (one_smul K (tick : TS K)) ▸ spun h 1 _ _

namespace Kit
variable (H : Kit p k r)
include H

variable {q : K × K}

theorem at_f (hc : q.2 ∈ Icc 0.07 2) (v : K) : HolAt k.f (v, q.2) :=
  (H.hol_f hc v).atZ (.prod ⟨_, subset_rfl⟩ ⟨_, subset_rfl⟩)

theorem at_freq (hc : q.2 ∈ Icc 0.07 2) : HolAt k.freq q :=
  let i := HolAt.id (x:=q)
  let s := (i.fst.div (.const k.a) H.feeA.ne_zero).pair i.snd
  ((alongZ s (H.at_f hc _)).div (.const k.a) H.feeA.ne_zero).sub ((HolAt.const k.b).mul i.snd)

theorem speed (hc : q.2 ∈ Icc 0.07 2) :
    k.lens.speed q = k.yaw (q.1/k.a, q.2)/k.a+k.b := by
  have i := HasDifZ.id (x:=q) (v:=(0, 1))
  have s : HasDifZ (fun y => y.1/k.a) q (0, 1) 0 := by
    simp only [div_eq_mul_inv]
    exact (i.fst.mul (.const _)).congr_value (by simp)
  have d := (((s.pair i.snd).comp (H.at_f hc _)).mul (.const k.a⁻¹)).sub
    ((HasDifZ.const k.b).mul i.snd)
  have g := d.difZ
  change -difZ k.freq q _ = _
  unfold freq yaw Wind.turn
  simp only [div_eq_mul_inv] at g ⊢
  rw [g]
  karith

theorem spins (d : p.Deck z) :
    Spun z (k.lens.X z) 1 (k.freq (z.1, z.c)+z.c*k.lens.speed (z.1, z.c)) (k.lens.speed (z.1, z.c)) :=
  spin_lens k.lens d.crown (H.at_freq (elbow d.band))

end Kit

namespace Ships
variable (H : Ships p k r)
include H

theorem d_flat (d : p.Deep z) (hv : v.2.2 0 = 0) (hr : v.2.2 1 = 0) :
    (difZ k.target z v).2.2 0 = 0 ∧ (difZ k.target z v).2.2 1 = 0 := by
  have t := ((H.at_target d).hasDifZ v).snd.snd
  constructor
  · exact (t.apply 0).uniq ((HasDifZ.const (-1)).congr
      ((d.eventually H.toScale).mono fun _ g => (H.cabin g.deck).west.symm))
  have i := (HasDifZ.id (x:=z) (v:=v)).snd.snd
  have c : HasDifZ C z v 0 := by rw [← neg_zero, ← hv]; exact (i.apply 0).neg
  have b := (c.mul (t.apply 1)).uniq ((i.apply 1).congr
    ((d.eventually H.toScale).mono fun _ f => (target_pr f.deck).symm))
  rw [zero_mul, zero_add, hr] at b
  exact (mul_eq_zero.mp b).resolve_left d.deck.Cpos.ne'

theorem spun (d : p.Deep z) :
    let y := k.target z
    let w := difZ k.target z (k.lens.X z)
    Spun y w w.1 (w.1*(k.f (y.1, z.c)+z.c*k.yaw (y.1, z.c))) (w.1*k.yaw (y.1, z.c)) := by
  intro y w
  have s := H.spins d.deck
  have e : k.lens.speed (z.1, z.c) + k.dL z (k.lens.X z) y.1 w.1 = w.1*k.yaw (y.1, z.c) := by
    rw [H.speed (Kit.elbow d.deck.band), dL, s.clock, s.dc d.deck.crown]
    simp only [div_eq_mul_inv]
    karith
  have j : k.freq (z.1, z.c)+z.c*k.lens.speed (z.1, z.c) + k.dJ z (k.lens.X z) y.1 w.1 =
      w.1*(k.f (y.1, z.c)+z.c*k.yaw (y.1, z.c)) := by
    rw [dJ, s.clock]
    karith [e*z.c]
  rw [← j, ← e]
  have t := H.d_flat d s.p s.pr
  exact (H.turns d _).spun s ((H.d_radial d _).trans s.radial) t.1 t.2

theorem flow (d : p.Deep z) {b : Booth K} (m : k.f =ᶠ[nhdsZ ((k.target z).1, z.c)] b.freq) :
    difZ k.target z (k.lens.X z) =
      (difZ k.target z (k.lens.X z)).1 • b.orbit (k.target z) := by
  have y : k.yaw ((k.target z).1, z.c) = b.yawRate ((k.target z).1, z.c) :=
    congrArg (- ·) (difZ_congr m _)
  rw [Booth.orbit, Booth.roundRate, H.target_c d.deck, ← y, ← mem_of_mem_nhdsZ m,
    add_assoc, smul_add, smul_add, smul_smul, smul_smul]
  exact (H.spun d).eq (H.target_crown d.deck)

end Ships

end Helm

/-! ## Passing to the actual lens

A lens agreeing with the transplant formulas on suitable domains.
We get the full worthy property from just its strict smallness clauses.
-/

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Morn] [Bell] [AlmanacTables]
   {p : Port} {q : K × K} {z : TS K}

namespace Port.Sound
variable (h : p.Sound)
include h

theorem freq {q} (g : q ∈ p.freqDom) : |q.2| ≤ 1.1 := by
  have b : p.gap < 0.01 := by karith [h.gap_small, h.small]
  have e : p.gap ^ 2 ≤ 0.01^2 := pow_le_pow_left₀ h.gap_pos.le b.le _
  exact abs_le.mpr ⟨by karith [g.1], by karith [g.2, e]⟩

theorem within (g : q ∈ p.freqDom) : |q.2| ≤ 2 :=
  (h.freq g).trans (by karith)

theorem belt (g : q ∈ p.freqDom) : q.2 ∈ Icc 0.07 2 :=
  ⟨by karith [g.1], (le_abs_self _).trans (h.within g)⟩

theorem near (g : q ∈ p.freqDom) {x} (a : High 0 (x-q.2)) : |x| ≤ 2 :=
  (Harbor.Future.nudge_abs a (h.freq g)).trans (by karith)

theorem clock {x} (g : x ∈ disc p.delay 0) : High p.wait (x/p.slow) :=
  (show High p.delay x from by simpa only [sub_zero] using mem_disc.mp g).div h.slow_cost.low

theorem arc_clock {x} (a : Arc x) : Arc (fun t => x t/p.slow) := by
  simp only [div_eq_mul_inv]
  exact a.mul (.const _)

end Port.Sound

namespace Helm

open ZoomCalc.Cart

/-- Strict smallness clauses. -/
def FitsFreq (p : Port) (b : Lens K) (q : K × K) : Prop :=
  |b.freq q - weight| + |b.speed q| < p.pow (s 259) ∧
  (q.2 ∈ Icc 0.239 0.241 →
    b.speed q ∈ Ioo (p.s / 1000) p.s ∧
    -difZ b.speed q (0, 1) ∈ Ioo (p.s^2 / 1000) (p.s^2))

def FitsBase (p : Port) (b : Lens K) (z : TS K) : Prop :=
  size (b.shift z) < p.pow (s 370) ∧
  (∀ v, size v ≤ 1 → size (difZ b.shift z v) < p.pow (s 259)) ∧
  |b.x z 1 - z.2.1 1 - p.s * z.c| + |b.mom z 1 - z.2.2 1| < p.s * p.pow (s 290)

def Trim (p : Port) (k : Helm K) : Prop :=
  (∀ q ∈ p.freqDom, FitsFreq p k.lens q) ∧
    ∀ z ∈ p.tube, FitsBase p k.lens z

/-- The lens is given by the transplant formulas in a region of interest. -/
structure Echo (p : Port) (k : Helm K) (r : Hy (Helm ℝ)) (b : Lens K) : Prop
    extends Ships p k r where
  scalar (q : K × K) : |q.2| ≤ 2 → b.freq q = k.lens.freq q
  base_eq (z : TS K) : p.Deep z → b.base z = k.lens.base z

variable {k : Helm K} {r : Hy (Helm ℝ)}

theorem Ships.echo (H : Ships p k r) : Echo p k r k.lens :=
  ⟨H, fun _ _ => rfl, fun _ _ => rfl⟩

namespace Echo
variable {b : Lens K} (H : Echo p k r b)
include H

theorem freq_eq (g : q ∈ p.freqDom) : b.freq q = k.lens.freq q :=
  H.scalar q (H.within g)

theorem freq_eventually (g : q ∈ p.freqDom) : b.freq =ᶠ[nhdsZ q] k.lens.freq :=
  mem_nhdsZ.mpr ⟨0, fun _ m => H.scalar _ (H.near g (mem_disc.mp m).snd)⟩

theorem speed_eventually (g : q ∈ p.freqDom) : b.speed =ᶠ[nhdsZ q] k.lens.speed :=
  (eventually_eventually_nhdsZ (H.freq_eventually g)).mono
    fun _ e => congrArg (- ·) (difZ_congr e _)

theorem freq_models : ModelsOn b.freq r.lensR.freq p.freqDom := by
  intro q g y ry
  rw [H.freq_eq g]
  exact (H.draw_freq (H.within g)).reads ry

theorem x_eq (d : p.Deep z) : b.x z = k.lens.x z := by
  unfold Lens.x
  rw [H.base_eq z d]

theorem mom_eq (d : p.Deep z) : b.mom z = k.lens.mom z := by
  unfold Lens.mom
  rw [H.base_eq z d]

theorem shift_eq (d : p.Deep z) : b.shift z = k.lens.shift z := by
  unfold Lens.shift
  rw [H.base_eq z d]

theorem ham_eq (d : p.Deep z) : b.ham z = k.lens.ham z := by
  have c := d.deck.band
  unfold Lens.ham
  rw [H.scalar _ (by dsimp only; rw [abs_le]; constructor <;> karith [c.1, c.2])]

theorem sigma_eq (d : p.Deep z) : b.sigma z = k.lens.sigma z :=
  congrArg Prod.fst (H.base_eq z d)

theorem X_eq (d : p.Deep z) : b.X z = k.lens.X z := by
  have e := (d.eventually H.toScale).mono fun _ g => H.ham_eq g
  unfold Lens.X gradTS
  simp only [difZ_congr e]

theorem defect_eq (d : p.Deep z) (g) : b.defect g z = k.lens.defect g z := by
  rw [Lens.defect, H.x_eq d, H.mom_eq d, H.sigma_eq d, H.ham_eq d]
  rfl

theorem base_models : ModelsOn b.base r.lensR.base p.tube := by
  intro z h y ry
  rw [H.base_eq z (H.deep h)]
  exact (H.draw (H.deep h)).reads ry

theorem charted {g minIncl} (h : k.lens.Charted p g minIncl) :
    b.Charted p g minIncl := by
  have e {z} (hz : z ∈ p.tube) : b.defect g =ᶠ[nhdsZ z] k.lens.defect g :=
    ((H.deep hz).eventually H.toScale).mono fun _ d => H.defect_eq d g
  constructor
  · intro z hz c f
    simp only [difZ_congr (e hz), H.defect_eq (H.deep hz)]
    exact h.jet z hz c f
  · intro z hz c f a d u v
    have e' := (eventually_eventually_nhdsZ (e hz)).mono fun _ j => difZ_congr j (normal a d)
    rw [difZ_congr e']
    exact h.normal_hessian z hz c f a d u v

theorem freq_hol (g : q ∈ p.freqDom) :
    Hol (fun y : (K × K) × K => b.freq (y.1.1+y.2/p.slow, y.1.2))
      (disc (p.fee q.2) q ×ˢ disc p.delay 0) := by
  intro y a m
  have s := H.arc_div (a.fst.fst.add (H.arc_clock a.snd))
  have f := H.hol_f (H.belt g) (q.1/k.a) (s.pair a.fst.snd) (fun t h =>
    have d := mem_disc.mp (m h).1
    have w := (d.fst.mono (H.wait_w.trans H.w_fee)).add (H.clock (m h).2)
    ⟨H.high_div (by rwa [add_sub_right_comm]), d.snd⟩)
  exact ((H.arc_div f).sub ((Arc.const k.b).mul a.fst.snd)).congr
    fun t h => (H.scalar ((y t).1.1+(y t).2/p.slow, (y t).1.2) (H.near g
      ((mem_disc.mp (m h).1).snd.mono (H.w_nn.trans H.w_fee)))).symm

theorem base_hol (d : p.Deep z) :
    Hol (fun y : TS K × K × K => b.base (Lens.send y.1 (y.2.2/p.slow) y.2.1))
      (disc (p.fee z.c) z ×ˢ (disc p.azimuth 0 ×ˢ disc p.delay 0)) := by
  have e : Hol b.base (p.swell z) :=
    (H.hol_base d).congr fun _ h => (H.base_eq _ (d.mist h)).symm
  simp only [send_eq]
  intro y a m
  refine e (a.fst.add (arc_slide (H.arc_clock a.snd.snd) a.snd.fst)) ?_
  intro t h
  have n := Port.Mist.disc H.toScale ((mem_disc.mp (m h).1).mono H.w_fee)
  have k : High p.wait ((y t).2.2/p.slow-0) := by
    rw [sub_zero]; exact H.clock (m h).2.2
  have b := n.add (Port.Mist.slide k (mem_disc.mp (m h).2.1))
  rwa [show (TS.slide 0 0 : TS K) = 0 by
    exact TS.same rfl rfl rfl rfl rfl rfl rfl, add_zero] at b

theorem fitsBase (g : z ∈ p.tube) (a : Trim p k) : FitsBase p b z := by
  have d := H.deep g
  have e := (d.eventually H.toScale).mono fun _ j => H.shift_eq j
  simp only [FitsBase, H.shift_eq d, difZ_congr e, H.x_eq d, H.mom_eq d]
  exact a.2 z g

theorem fitsFreq (g : q ∈ p.freqDom) (a : Trim p k) : FitsFreq p b q := by
  rw [FitsFreq, H.freq_eq g, difZ_congr (H.speed_eventually g),
    mem_of_mem_nhdsZ (H.speed_eventually g)]
  exact a.1 q g

theorem worth (a : Trim p k) : b.Worthy p where
  freq_lifts := ⟨_, H.freq_models⟩
  freq_hol _ := H.freq_hol
  freq_close _ g := (H.fitsFreq g a).1.le
  freq_time q g t h := by
    rw [H.freq_eq (Port.freq_slide g t), H.freq_eq g]
    exact lull_freq (.inl (H.fixed t 0 h IntK.zero)) (H.within g)
  twist _ g c :=
    let f := (H.fitsFreq g a).2 c
    ⟨Ioo_subset_Icc_self f.1, Ioo_subset_Icc_self f.2⟩
  lifts := ⟨_, H.base_models⟩
  hol _ g := H.base_hol (H.deep g)
  contact z g := by
    have d := H.deep g
    intro v
    rw [H.mom_eq d, H.sigma_eq d,
      difZ_congr ((d.eventually H.toScale).mono fun _ j => H.x_eq j)]
    exact H.contact d v
  periods z g t i h l := by
    rw [H.shift_eq (H.deep (by rw [send_eq]; exact Port.tube_slide g (TS.slide_drift ..))),
      H.shift_eq (H.deep g)]
    exact H.periodic (H.deck g) h l
  hom z g s u v := by
    rw [H.base_eq _ (H.deep v), H.sigma_eq (H.deep g), H.x_eq (H.deep g), H.mom_eq (H.deep g)]
    exact H.base_rise (H.deck g) u (H.deck v)
  close _ g := (H.fitsBase g a).1.le
  close_dif _ g v h := ((H.fitsBase g a).2.1 v h).le
  radial _ g := (H.fitsBase g a).2.2.le

end Echo

/-- When the real transplant is the persistent lens. -/
structure Carries [Legacy] (p : Port) (k : Helm K) (r : Hy (Helm ℝ)) : Prop
    extends Ships p k r where
  rawLens [UIdx] : p.atWorld Legacy.lens = r.lensR

namespace Carries

variable [Legacy] (H : Carries p k r)
include H

theorem draw_base (d : p.Deep z) :
    DrawsAt k.lens.base (p.atWorld Legacy.lens.base) z := by
  have e : (p.atWorld Legacy.lens.base : Hy _) = (r.lensR.base : Hy _) :=
    funext fun _ => congrArg Lens.base H.rawLens
  rw [e]; exact H.draw d

theorem draw_scalar (g : |q.2| ≤ 2) :
    DrawsAt k.lens.freq (p.atWorld Legacy.lens.freq) q := by
  have e : (p.atWorld Legacy.lens.freq : Hy _) = (r.lensR.freq : Hy _) :=
    funext fun _ => congrArg Lens.freq H.rawLens
  rw [e]; exact H.draw_freq g

theorem sound : Echo p k r p.lens :=
  ⟨H.toShips,
    fun _ g => ((H.draw_scalar g).reads (.rep _)).ofZ_eq,
    fun _ d => ((H.draw_base d).reads (.rep _)).ofZ_eq⟩

theorem models_freq : ModelsOn p.lens.freq (p.atWorld Legacy.lens.freq) p.freqDom := by
  intro q g y ry
  rw [H.sound.freq_eq g]
  exact (H.draw_scalar (H.within g)).reads ry

theorem models_base : ModelsOn p.lens.base (p.atWorld Legacy.lens.base) p.tube := by
  intro z g y ry
  rw [H.sound.base_eq z (H.deep g)]
  exact (H.draw_base (H.deep g)).reads ry

theorem tame_freq : TameZ (p.atWorld Legacy.lens.freq) p.freqDom :=
  tameZ_of_drawsAt fun _ g => H.draw_scalar (H.within g)

theorem recorded : p.Recorded := by
  have w : p.w ≤ p.buffer := by unfold Port.buffer; karith [H.w_nn]
  exact ⟨fun _ g => tameZ_of_drawsAt fun _ m => H.draw_base ((H.deep g).mist
    (Port.Mist.disc H.toScale ((mem_disc.mp m).mono w))),
    fun _ g => tameZ_of_drawsAt fun _ m => H.draw_scalar (H.near g
      ((mem_disc.mp m).snd.mono (H.w_nn.trans w)))⟩

end Carries

namespace Ships
variable (H : Ships p k r) {a b : K}
include H

theorem freq_period (g : q ∈ p.freqDom) (l : p.lattice a b) :
    ∀ᶠ y in nhdsZ q, k.lens.freq (y+(a, 0)) = k.lens.freq y := by
  apply mem_nhdsZ.mpr
  refine ⟨0, fun y m => ?_⟩
  simp only [mem_ofPred]
  rw [show y+(a, 0) = (y.1+a, y.2) from Prod.ext rfl (add_zero _)]
  exact lull_freq (.inl (H.lattice l)) (H.near g (mem_disc.mp m).snd)

theorem fits_freq_period (g : q ∈ p.freqDom) (l : p.lattice a b) :
    FitsFreq p k.lens (q+(a, 0)) ↔ FitsFreq p k.lens q := by
  have t := H.freq_period g l
  have s : ∀ᶠ y in nhdsZ q, k.lens.speed (y+(a, 0)) = k.lens.speed y :=
    (eventually_eventually_nhdsZ t).mono fun _ e => congrArg (- ·) (d_translate e _)
  rw [FitsFreq, mem_of_mem_nhdsZ t, mem_of_mem_nhdsZ s, d_translate s]
  simp only [FitsFreq, Prod.snd_add, add_zero]

theorem shift_period (d : p.Deep z) (l : p.lattice a b) :
    ∀ᶠ y in nhdsZ z, k.lens.shift (y+TS.slide a b) = k.lens.shift y :=
  (d.eventually H.toScale).mono fun _ g =>
    H.shift_slide g.deck (calm (H.lattice l))

theorem fits_base_period (d : p.Deep z) (l : p.lattice a b) :
    FitsBase p k.lens (z+TS.slide a b) ↔ FitsBase p k.lens z := by
  have e := H.shift_period d l
  have e0 := mem_of_mem_nhdsZ e
  have x := congrArg (fun z : TS K => z.2.1 1) e0
  have m := congrArg (fun z : TS K => z.2.2 1) e0
  change k.lens.x (z+TS.slide a b) 1 - _ = k.lens.x z 1 - _ at x
  change k.lens.mom (z+TS.slide a b) 1 - _ = k.lens.mom z 1 - _ at m
  simp only [mem_ofPred] at e0
  simp only [FitsBase, e0, d_translate e, x, m, (TS.slide_drift a b).c_add]

theorem draw_shift (d : p.Deep z) :
    DrawsAt k.lens.shift (fun y => r.lensR.base y - (0, y.2)) z :=
  (H.draw d).sub ((DrawsAt.const .zero).pair DrawsAt.id.snd)

end Ships
end Helm

omit [Request] [Design] [Block] [Bell] [AlmanacTables] [Morn] [Stores] in
theorem reads_weight : Reads weight (√27)⁻¹ :=
  (Reads.ofNat _).sqrt.inv (K.sqrt_pos.mpr (by karith)).ne'

namespace Flash

omit [Zoom] in
theorem freqDom : ∃ s : Signal (ℝ × ℝ), ∀ [Zoom] {p : Port}, p.Scale →
    ∀ {q} {x}, Reads q x → Flashes p (¬ q ∈ p.freqDom) x s := by
  apply Exists.intro
  intro _ _ hp _ _ r
  simp only [Port.freqDom, mem_ofPred, mem_Icc]
  zsignal [r, hp.reads_gap, readsScientific]

end Flash

theorem Flashes.freq {D : Type} {Q : K × K → Prop}
    {u : Signal (D × ℝ × ℝ)} {w : Hy D} (hp : p.Sound)
    (reduce : ∀ x ∈ p.freqDom, ∀ a b, p.lattice a b → Q (x+(a, 0)) → Q x)
    (h : ∀ x ∈ p.freqDom, ∀ y : Hy (ℝ × ℝ), Reads x y → Flashes p (Q x) (w, y) u) :
    Flashes p (∀ x ∈ p.freqDom, Q x) w
      (Signal.window ((Flash.freqDom.choose.along Prod.snd).either u)) := by
  apply Flashes.window hp
  · intro l x g
    obtain ⟨a, b, d, e, _⟩ := hp.fold x.1 0
    apply reduce x g a b d
    rw [show x+(a, 0) = (x.1+a, x.2) from Prod.ext rfl (add_zero _)]
    refine l _ ?_ (Port.freq_slide g a)
    refine Cart.size_le_iff.mpr ⟨by karith [hp.limit_lo], ?_⟩
    rintro (_|_)
    · exact e.trans (by unfold Port.limit; karith [hp.period_pos])
    · exact (hp.within g).trans (by karith [hp.limit_lo])
  intro x y r
  exact (Flashes.along Prod.snd (Flash.freqDom.choose_spec hp.toScale r)).imp (fun g => h x g y r)

end
namespace Voyage
variable [Request] [Design] [Block] [Morn] [Bell] [AlmanacTables] [Stores]

open Helm ZoomCalc.Cart
variable [Tack] [Keel] [Tor.Actual] [Outer] [Donor]

theorem trim (ships : Across (fun p k => Ships p k (p.atWorld raw)))
    (a : Trim standard first) : Across Trim := by
  apply sustain a
  apply ships.mono
  intro _ p k H
  have hp := H.toScale
  unfold Trim
  apply Flashes.both
  · apply Flashes.freq H.toSound
    · exact fun _ g _ _ l => (H.fits_freq_period g l).mp
    intro q g _ r
    have f := H.draw_freq (H.within g)
    have d : DrawsAt k.lens.speed (fun y =>
        -fderiv ℝ (p.atWorld raw.lensR.freq) y (0, 1)) q :=
      (f.difZ (.pair .zero .one)).neg
    simp only [FitsFreq, mem_Ioo, mem_Icc]
    have r1 := d.reads r
    have r2 := d.reads_difZ r (.pair .zero .one)
    have r0 : Reads (k.lens.freq q) _ := f.reads r
    zsignal [r0, r1, r2, r, reads_weight, readsScientific, hp.reads_pow, hp.reads_s] <;> karith
  intro _
  apply Flashes.tube H.toSound
  · exact fun _ g _ _ l => (H.fits_base_period (H.deep g) l).mp
  intro z g _ r
  have d := H.deep g
  have f := H.draw_shift d
  unfold FitsBase
  apply Flashes.both
  · zsignal [(f.reads r).size, hp.reads_pow]
  intro _
  apply Flashes.both
  · apply Flashes.window H.toSound
    · exact fun l v b => l v (b.trans (by karith [H.limit_lo])) b
    intro v _ rv
    zsignal [rv.size, (f.reads_difZ r rv).size, hp.reads_pow]
  intro _
  have x := (H.draw d).reads r
  have c := (draw_c d.deck.crown).reads r
  unfold Lens.x Lens.mom
  zsignal [x, c, r, hp.reads_pow, hp.reads_s]

end Voyage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
