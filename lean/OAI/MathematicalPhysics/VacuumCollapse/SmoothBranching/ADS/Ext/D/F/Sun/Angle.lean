module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye.Energy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Conic angle gap on the emitter floor

Elementary geometry for the optical clearing step of ADS d-stations.
Metrical comparison near a glider has a *quadratic* null gain in
the price estimates. Here we package it using a Cartesian angular
mismatch. We don't assume unit size for either momentum.

Also give

* two aperture cutoffs: `stop`, around the scanner cone away from
  zero angular momentum, and `shade`, cutting out nearly co-moving
  glider directions;
* `lamp`, the accordingly guarded divisor (for use when averaging
  pure glider modes by fast oscillation);
* `Well.charVec`, computing the scanner velocity,
  and `Advects`, spelling out what we need of the advection of
  glider momenta under that velocity;
* `Advects.price_drift`: efficient velocity-derivative estimate
  on demodulated probes. One might spend too much by estimating
  momentum derivatives on their own when targeting the wage
  needed for the smallest active glider divisor! Instead use
  advection, probing also on a cheaper-width, depth-preserving,
  would-be-glider motion which carries the glider momentum and
  thus preserves nearly gliding angular chambers (`faces_surf`).
  There is no need to integrate such a motion or to do anything
  exactly on the space of rays: just carry along a frozen momentum
  offset.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZMove
open Ultra ZoomCalc T.Glide
open scoped Matrix

variable [Zoom]
abbrev G := KMat 4 4
abbrev Mom := KV 3

@[scoped zmove]
theorem arc_mulVec {m n : ℕ} {a : K → KMat m n} {b : K → KV n}
    (ha : Arc a) (hb : Arc b) : Arc fun t => a t *ᵥ b t :=
  fun i => ZMove.arcDot (ha i) hb

@[scoped zmove]
theorem lift_mulVec {m n : ℕ} {A R : Type} [Reps A R] {s : Set A}
    {a : A → KMat m n} {b : A → KV n}
    (ha : LiftsOn a s) (hb : LiftsOn b s) : LiftsOn (fun t => a t *ᵥ b t) s :=
  LiftsOn.pi fun i => ZMove.liftDot (ha.apply i) hb

attribute [scoped zmove] Arc.ktx Arc.ksp J.Eye.lifts_ktx

namespace Shell
variable (g : G)

def energy (p : Mom) := OpticK.root g p
def ν (p : Mom) := ktx (-energy g p) p
def raised (p : Mom) := g⁻¹ *ᵥ ν g p
def speed (p : Mom) := raised g p 0
def vel (p : Mom) := (speed g p)⁻¹ • raised g p

def bearing (p : Mom) := (energy g p)⁻¹ • p
def mismatch (p q : Mom) := bearing g p - bearing g q
def square (v : Mom) := quadForm g (ktx 0 v)
def gap (p q : Mom) := square g (mismatch g p q) / 2

variable {g} {p q : Mom} {e a : K}
variable [Silo.Warden.LowTheory] (h : Healthy g)
include h

theorem pos (hp : p ≠ 0) : 0 < energy g p := h.root_pos hp

theorem speed_pos (hp : p ≠ 0) : 0 < speed g p := h.root_transverse hp

theorem null (p) : ν g p ⬝ᵥ raised g p = 0 := h.root_quad _

theorem energy_smul (ha : 0 ≤ a) (p) : energy g (a • p) = a * energy g p :=
  h.root_smul ha p

theorem ν_smul (ha : 0 ≤ a) (p) : ν g (a • p) = a • ν g p := by
  rw [ν, ν, energy_smul h ha, ← mul_neg, ktx_smul]

theorem raised_smul (ha : 0 ≤ a) (p) : raised g (a • p) = a • raised g p := by
  rw [raised, ν_smul h ha, Matrix.mulVec_smul, raised]

theorem speed_smul (ha : 0 ≤ a) (p) : speed g (a • p) = a * speed g p := by
  rw [speed, raised_smul h ha]; rfl

theorem bearing_smul (ha : 0 < a) (p) : bearing g (a • p) = bearing g p := by
  rw [bearing, energy_smul h ha.le, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ ha.ne',
    mul_one, bearing]

theorem vel_smul (ha : 0 < a) (p) : vel g (a • p) = vel g p := by
  rw [vel, raised_smul h ha.le, speed_smul h ha.le, mul_inv_rev, smul_smul, mul_assoc,
    inv_mul_cancel₀ ha.ne', mul_one, vel]

theorem energy_bearing (hp : p ≠ 0) : energy g (bearing g p) = 1 := by
  rw [bearing, energy_smul h (inv_pos.mpr (pos h hp)).le, inv_mul_cancel₀ (pos h hp).ne']

omit [Silo.Warden.LowTheory] in
theorem switch (p q) : ν g p ⬝ᵥ raised g q = ν g q ⬝ᵥ raised g p := by
  rw [raised, raised, Matrix.dotProduct_mulVec, ←Matrix.mulVec_transpose, h.symm.inv.eq, dotProduct_comm]

theorem vee_sub (hp : p ≠ 0) (hq : q ≠ 0) :
    ktx 0 (mismatch g p q) = ν g (bearing g p) - ν g (bearing g q) := by
  rw [ν, ν, energy_bearing h hp, energy_bearing h hq, ←ktx_sub, sub_self]
  rfl

theorem gap_eq (hp : p ≠ 0) (hq : q ≠ 0) :
    gap g p q = -(ν g (bearing g p) ⬝ᵥ raised g (bearing g q)) := by
  rw [gap, square, quadForm, vee_sub h hp hq, Matrix.mulVec_sub, ←raised, ←raised, sub_dotProduct,
    dotProduct_sub, dotProduct_sub, null h, null h, switch h (bearing g q) (bearing g p)]
  ring

theorem pairing (hp : p ≠ 0) (hq : q ≠ 0) :
    ν g p ⬝ᵥ raised g q = -energy g p * energy g q * gap g p q := by
  rw [gap_eq h hp hq, bearing, bearing, ν_smul h (inv_pos.mpr (pos h hp)).le,
      raised_smul h (inv_pos.mpr (pos h hq)).le, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  field_simp [(pos h hp).ne', (pos h hq).ne']

variable {s : ℝ}
theorem exact_energy (hp : ExactPrice s p) : ExactPrice s (energy g p) := by
  have e : ExactPrice 0 (mon (-s) • p) := by
    simpa using (ExactPrice.mon (-s)).smul hp
  have a : ExactPrice 0 (energy g (mon (-s) • p)) := h.root_exact e
  rw [energy_smul h (mon_pos _).le] at a
  zprice [a]

theorem exact_speed (hp : ExactPrice s p) : ExactPrice s (speed g p) := by
  have e : ExactPrice 0 (mon (-s) • p) := by
    simpa using (ExactPrice.mon (-s)).smul hp
  have a : ExactPrice 0 (speed g (mon (-s) • p)) := h.root_transverse_exact e
  rw [speed_smul h (mon_pos _).le] at a
  zprice [a]

theorem price_bearing (hp : p ≠ 0) : Price 0 (bearing g p) := by
  obtain ⟨_,s⟩ := exists_exact hp
  simpa [bearing] using ((exact_energy h s).inv.smul s).price

theorem price_ν (hp : ExactPrice s p) : Price s (ν g p) :=
  (exact_energy h hp).price.neg.ktx hp.price

theorem price_raised (hp : ExactPrice s p) : Price s (raised g p) := by
  simpa [raised] using h.inv_price.mulVec (price_ν h hp)

theorem price_vel (hp : p ≠ 0) : Price 0 (vel g p) := by
  obtain ⟨_,s⟩ := exists_exact hp
  simpa [vel] using (exact_speed h s).inv.price.smul (price_raised h s)

omit [Silo.Warden.LowTheory] in
theorem price_square (hp : Price s p) : Price (2*s) (square g p) := by
  have a := (Price.zero (A := K)).ktx hp
  unfold square quadForm
  zprice [a, h.inv_price]

omit [Silo.Warden.LowTheory] in
theorem exact_square (hp : ExactPrice s p) : ExactPrice (2*s) (square g p) := by
  refine ⟨price_square h hp.price, ?_⟩
  have e : ExactPrice 0 (mon (-s) • p) := by
    simpa using (ExactPrice.mon (-s)).smul hp
  have v : Low 0 (square g (mon (-s) • p)) := h.spatial_low _ e.low
  have k : square g (mon (-s) • p) = mon (-s)^2 * square g p := by
    have a : ktx 0 (mon (-s) • p) = mon (-s) • ktx 0 p := by rw [←ktx_smul, mul_zero]
    rw [square, quadForm, a, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [square, quadForm, smul_eq_mul, sq, mul_assoc]
  rw [k] at v
  zprice [v]

theorem price_mismatch (hp : p ≠ 0) (hq : q ≠ 0) : Price 0 (mismatch g p q) :=
  (price_bearing h hp).sub (price_bearing h hq)

omit [Silo.Warden.LowTheory] in
theorem price_gap (hm : Price s (mismatch g p q)) : Price (2*s) (gap g p q) := by
  rw [gap]
  zprice [price_square h hm]

omit [Silo.Warden.LowTheory] in
theorem exact_gap (hm : ExactPrice s (mismatch g p q)) : ExactPrice (2*s) (gap g p q) := by
  rw [gap]
  zprice [exact_square h hm]

omit h
section
variable {g : K → G} {p : K → Mom}

structure NullTrack (g : K → G) (p : K → Mom) (s : ℝ) : Prop where
  metric : Arc g
  inv : Arc (fun t => (g t)⁻¹)
  momentum : Arc p
  healthy (t) : t ∈ delta → Healthy (g t)
  exact (t) : t ∈ delta → ExactPrice s (p t)

namespace NullTrack
variable (l : NullTrack g p s)
include l

theorem energy_exact (t) (ht : t ∈ delta) : ExactPrice s (energy (g t) (p t)) :=
  exact_energy (l.healthy t ht) (l.exact t ht)

theorem speed_exact (t) (ht : t ∈ delta) : ExactPrice s (speed (g t) (p t)) :=
  exact_speed (l.healthy t ht) (l.exact t ht)

theorem energy_arc : Arc fun t => energy (g t) (p t) := by
  let c := mon (-s)
  have a : Arc fun t => c⁻¹ * energy (g t) (c • p t) := by
    refine (Arc.const _).mul (l.metric.opticRoot
      ((Arc.const _).smul l.momentum) l.healthy ?_)
    intro t ht
    simpa [c] using (ExactPrice.mon (-s)).smul (l.exact t ht)
  refine a.congr fun t ht => ?_
  dsimp only [c]
  rw [energy_smul (l.healthy t ht) (mon_pos _).le, inv_mul_cancel_left₀ (mon_pos _).ne']

theorem ν_arc : Arc fun t => ν (g t) (p t) :=
  l.energy_arc.neg.ktx l.momentum

theorem raised_arc : Arc fun t => raised (g t) (p t) :=
  by unfold raised; zmove [l.inv,l.ν_arc]

theorem speed_arc : Arc fun t => speed (g t) (p t) :=
  l.raised_arc.apply _

variable [ArcTheory]

theorem vel_arc : Arc fun t => vel (g t) (p t) :=
  (l.speed_arc.inv (fun _ h => (l.speed_exact _ h).price)
    (l.speed_exact _ High.zero).low).smul l.raised_arc

theorem bearing_arc : Arc fun t => bearing (g t) (p t) :=
  (l.energy_arc.inv (fun _ h => (l.energy_exact _ h).price)
    (l.energy_exact _ High.zero).low).smul l.momentum

theorem gap_arc {q r} (k : NullTrack g q r) : Arc fun t => gap (g t) (p t) (q t) := by
  simp only [gap, square, quadForm, mismatch]
  zmove [l.bearing_arc, k.bearing_arc, l.inv,
    (Arc.const 0).ktx (l.bearing_arc.sub k.bearing_arc)]

end NullTrack
end

include h

theorem hol_bearing [ArcTheory] (hp : ExactPrice s p) :
    Hol (bearing g) (disc s p) := by
  intro u hu hm
  have l : NullTrack (fun _ => g) u s :=
    ⟨.const _, .const _, hu, fun _ _ => h, fun _ ht => J.Eye.exact_disc hp (hm ht)⟩
  exact l.bearing_arc

/-- The mismatch inherits the price of any unnormalized comparison. -/
theorem price_mismatch_of [ArcTheory] {r : ℝ}
    (hp : ExactPrice s p) (hq : q ≠ 0) (he : 0 < e) (hd : Price (s+r) (p - e • q)) :
    Price r (mismatch g p q) := by
  rcases le_or_gt r 0 with hr|hr
  · exact (price_mismatch h hp.ne_zero hq).mono hr
  have a := (hol_bearing h hp).price_sub_disc
    (fun _ hx => price_bearing h (J.Eye.exact_disc hp hx).ne_zero) mem_disc_self
    (hd.sub_symm.high (lt_add_of_pos_right _ hr)) hd
  rwa [bearing_smul h he, show 0 + (s+r)-s = r by ring] at a

theorem price_recover (hp : p ≠ 0) :
    p = energy g p • bearing g p := by
  rw [bearing, smul_smul, mul_inv_cancel₀ (pos h hp).ne', one_smul]

def matchSize (g : G) (p q : Mom) := energy g p / energy g q

theorem recover (hp : p ≠ 0) (q) : p - matchSize g p q • q = energy g p • mismatch g p q := by
  rw [mismatch, smul_sub, ←price_recover h hp, bearing, smul_smul, ←div_eq_mul_inv, matchSize]

theorem matchSize_pos (hp : p ≠ 0) (hq : q ≠ 0) : 0 < matchSize g p q :=
  div_pos (pos h hp) (pos h hq)

theorem exact_matchSize {r} (hp : ExactPrice s p) (hq : ExactPrice r q) :
    ExactPrice (s-r) (matchSize g p q) :=
  (exact_energy h hp).div (exact_energy h hq)

omit h
section
variable {A R : Type} [Reps A R] {g : A → G} {p : A → Mom} {U : Set A}
structure Render (g : A → G) (p : A → Mom) (U : Set A) : Prop where
  inv : LiftsOn (fun t => (g t)⁻¹) U
  momentum : LiftsOn p U
  healthy (t) : t ∈ U → Healthy (g t)
  ne (t) : t ∈ U → p t ≠ 0

namespace Render
variable (l : Render g p U)
include l
omit [Silo.Warden.LowTheory] in
theorem energy : LiftsOn (fun t => energy (g t) (p t)) U :=
  J.Eye.lifts_root l.inv l.healthy l.momentum

theorem bearing : LiftsOn (fun t => bearing (g t) (p t)) U :=
  (l.energy.inv (fun _ h => (pos (l.healthy _ h) (l.ne _ h)).ne')).smul l.momentum

theorem gap {q} (k : Render g q U) : LiftsOn (fun t => gap (g t) (p t) (q t)) U := by
  unfold Shell.gap square quadForm mismatch
  zmove [l.bearing,k.bearing,l.inv]

theorem vel : LiftsOn (fun t => vel (g t) (p t)) U := by
  have a : LiftsOn (fun t => raised (g t) (p t)) U := by
    unfold raised ν; zmove [l.energy,l.inv,l.momentum]
  exact ((a.apply 0).inv (fun _ h => (speed_pos (l.healthy _ h) (l.ne _ h)).ne')).smul a

end Render
end

section
omit [Silo.Warden.LowTheory]

/-- Capped angular level at a point. Not part of a lifted recipe. -/
@[no_expose] def gauge (cap : ℝ) (g : G) (p q : Mom) : ℝ :=
  (min (valZ (mismatch g p q)) cap).toReal

variable {cap : ℝ}
theorem gauge_eq (cap) (g : G) (p q : Mom) :
    (gauge cap g p q : EReal) = min (valZ (mismatch g p q)) cap := by
  exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) (min_le_right ..))
    (lt_min (bot_lt_valZ _) (EReal.bot_lt_coe _)).ne'

theorem gauge_price (cap) (g : G) (p q : Mom) :
    Price (gauge cap g p q) (mismatch g p q) := by
  rw [price_iff_valZ, gauge_eq]
  exact min_le_left ..

theorem le_gauge :
    s ≤ gauge cap g p q ↔ Price s (mismatch g p q) ∧ s ≤ cap := by
  rw [←EReal.coe_le_coe_iff, gauge_eq, le_min_iff, price_iff_valZ, EReal.coe_le_coe_iff]

theorem gauge_le (cap) (g : G) (p q : Mom) : gauge cap g p q ≤ cap :=
  (le_gauge.mp le_rfl).2

theorem gauge_exact (u : gauge cap g p q < cap) : ExactPrice (gauge cap g p q) (mismatch g p q) := by
  rw [← EReal.coe_lt_coe_iff, gauge_eq, min_lt_iff] at u
  rw [exactPrice_iff_valZ, gauge_eq, min_eq_left (u.resolve_right (lt_irrefl _)).le]

theorem gauge_eq_of_high {g' : G} {p' q' : Mom}
    (hi : High (gauge cap g p q) (mismatch g' p' q' - mismatch g p q)) :
    gauge cap g' p' q' = gauge cap g p q := by
  rcases (gauge_le cap g p q).eq_or_lt with e | e
  · refine le_antisymm (e.symm ▸ gauge_le cap g' p' q') ?_
    apply le_gauge.mpr
    refine ⟨?_, e.le⟩
    simpa only [sub_add_cancel] using hi.price.add (gauge_price cap g p q)
  · have h := exactPrice_iff_valZ.mp (J.Eye.exact_disc (gauge_exact e) hi)
    rw [← EReal.coe_eq_coe_iff, gauge_eq, h, min_eq_left (EReal.coe_le_coe e.le)]

theorem NullTrack.gauge_const [Silo.Warden.LowTheory] [ArcTheory]
    {g : K → G} {p q : K → Mom} {r} (lp : NullTrack g p s) (lq : NullTrack g q r)
    (h : ∀ t ∈ delta, Price (gauge cap (g 0) (p 0) (q 0)) (mismatch (g t) (p t) (q t))) :
    ∀ t ∈ delta, gauge cap (g t) (p t) (q t) = gauge cap (g 0) (p 0) (q 0) :=
  fun _ ht => gauge_eq_of_high ((lp.bearing_arc.sub lq.bearing_arc).high_sub h ht High.zero)
end

include h
omit [Silo.Warden.LowTheory] in
theorem mulVec_raised (p) : g *ᵥ raised g p = ν g p := by
  rw [raised, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_neg.ne),
    Matrix.one_mulVec]

end Shell

abbrev Posn := KV 4
abbrev Pt := Plate.Pt K

theorem shift_dot {g : G} (h : g.IsSymm) (v w : Posn) :
    v ⬝ᵥ (g *ᵥ w) = (g *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h.eq]

def splice : K × Mom →ₗ[K] Posn :=
  ⟨⟨fun v => ktx v.1 v.2, fun _ _ => ktx_add ..⟩, fun _ _ => ktx_smul ..⟩

theorem dot_ktx (t : K) (p : Mom) (v : Posn) :
    ktx t p ⬝ᵥ v = t * v 0 + p ⬝ᵥ ksp v :=
  (ktx_ksp v ▸ ktx_dotProduct t (v 0) p (ksp v))

/-! ## Characteristic velocity in Cartesian coordinates -/

def force (g : Posn → G) (x : Posn) (v : Posn) (i : Fin 3) : K :=
  v ⬝ᵥ (difZ g x (Pi.single i.succ 1) *ᵥ v) / 2

def pilot (g : Posn → G) (z : Pt) := Shell.energy (g z.1) z.2

open Shell Filter

/-- Cheap regularity around an observer. -/
structure Well (g : Posn → G) (x : Posn) (w : ℝ) : Prop where
  width : 0 ≤ w
  hol : Hol g (disc w x)
  inv : Hol (fun t => (g t)⁻¹) (disc w x)
  healthy {x'} : x' ∈ disc w x → Healthy (g x')

namespace Well
variable {g : Posn → G} {x : Posn} {w : ℝ} (l : Well g x w)
include l

theorem base : Healthy (g x) := l.healthy mem_disc_self

theorem move {x'} (hx : x' ∈ disc w x) : Well g x' w :=
  ⟨l.width, l.hol.mono (disc_subset hx), l.inv.mono (disc_subset hx), fun hy =>
    l.healthy (disc_subset hx hy)⟩

theorem healthy_eventually : ∀ᶠ y in nhdsZ x, Healthy (g y) :=
  eventually_nhdsZ_iff.mpr ⟨w+1, fun _ h => l.healthy (h.high (lt_add_one w))⟩

theorem path {s} {p} (hp : ExactPrice s p) {z : K → Pt} (hz : Arc z)
    (hm : Set.MapsTo z delta (disc (max w s) (x,p))) :
    Shell.NullTrack (fun t => g (z t).1) (fun t => (z t).2) s := by
  have a (t) (ht : t ∈ delta) : (z t).1 ∈ disc w x :=
    (high_prod_iff.mp (hm ht)).1.mono (le_max_left ..)
  exact ⟨l.hol hz.fst a, l.inv hz.fst a, hz.snd, fun _ h => l.healthy (a _ h),
    fun _ h => J.Eye.exact_disc hp ((high_prod_iff.mp (hm h)).2.mono (le_max_right ..))⟩

variable [ArcTheory] [Silo.Warden.LowTheory] {p : Mom} (hp : p ≠ 0)
include hp

omit [ArcTheory] in
theorem pilot_holAt : HolAt (pilot g) (x,p) :=
  let ⟨_,s⟩ := exists_exact hp
  ⟨_, fun _ ha hm => (l.path s ha hm).energy_arc⟩

omit [ArcTheory] in
theorem raised_holAt : HolAt (fun z : Pt => raised (g z.1) z.2) (x,p) :=
  let ⟨_,s⟩ := exists_exact hp
  ⟨_, fun _ ha hm => (l.path s ha hm).raised_arc⟩

set_option maxHeartbeats 20000 in
theorem dif_pilot (d : Pt) :
    let v := raised (g x) p
    difZ (pilot g) (x,p) d * speed (g x) p =
      d.2 ⬝ᵥ ksp v - v ⬝ᵥ (difZ g x d.1 *ᵥ v) / 2 := by
  let z := (x,p)
  let v := raised (g x) p
  let v' := difZ (fun z : Pt => raised (g z.1) z.2) z d
  let n' := ktx (-difZ (pilot g) z d) d.2
  have dn : HasDifZ (fun z : Pt => ν (g z.1) z.2) z d n' :=
    (((l.pilot_holAt hp).hasDifZ d).neg.pair (HasDifZ.id (x := z) (v := d)).snd).linear splice
  have dv := (l.raised_holAt hp).hasDifZ d
  have dg := (HasDifZ.id (x := z) (v := d)).fst.comp (l.hol.at_disc mem_disc_self)
  have h : ∀ᶠ z in nhdsZ z, Healthy (g z.1) :=
    eventually_nhdsZ_iff.mpr ⟨w+1, fun _ h => l.healthy ((price_prod_iff.mp h).1.high (lt_add_one w))⟩

  have a : difZ g x d.1 *ᵥ v + (g x) *ᵥ v' = n' :=
    ((dg.bilinear dv (Matrix.mulVecBilin K K)).congr
      (h.mono fun y hy => mulVec_raised hy y.2)).uniq dn
  have b : n' ⬝ᵥ v + ν (g x) p ⬝ᵥ v' = 0 :=
    ((dn.bilinear dv (dotProductBilin K K)).congr
      (h.mono fun y hy => Shell.null hy y.2)).uniq (.const _)
  have c := congrArg (v ⬝ᵥ ·) a
  rw [dotProduct_add, shift_dot l.base.symm v v', show g x *ᵥ v = _ from mulVec_raised l.base p,
    dotProduct_comm v n'] at c
  dsimp only [n'] at b c
  rw [dot_ktx] at b c
  change difZ (pilot g) z d * v 0 = d.2 ⬝ᵥ ksp v - v ⬝ᵥ (difZ g x d.1 *ᵥ v) / 2
  linear_combination (c - b) / 2

theorem charVec :
    Plate.charVec (pilot g) (x,p) =
      (Shell.vel (g x) p, (speed (g x) p)⁻¹ • force g x (raised (g x) p)) := by
  have a := (speed_pos l.base hp).ne'
  refine Prod.ext (ktx_ext ?_ ?_) ?_
  · exact (inv_mul_cancel₀ a).symm
  · change ksp (ktx 1 (Plate.dp _ _)) = _
    rw [ksp_ktx]
    funext i
    have h := l.dif_pilot hp (0, Pi.single i 1)
    have gz : difZ g x 0 = 0 := map_zero (l.hol.at_disc mem_disc_self).difZLinear
    dsimp only at h
    rw [gz, Matrix.zero_mulVec, dotProduct_zero, zero_div, sub_zero, single_dotProduct,
      one_mul, mul_comm _ (speed _ _)] at h
    exact (eq_inv_mul_iff_mul_eq₀ a).mpr h
  · funext i
    have h := l.dif_pilot hp (Pi.single i.succ 1, 0)
    dsimp only at h
    rw [zero_dotProduct, zero_sub, mul_comm _ (speed _ _), ←neg_eq_iff_eq_neg, ←mul_neg] at h
    exact (eq_inv_mul_iff_mul_eq₀ a).mpr h

omit hp
omit [ArcTheory] in
theorem pilot_hol (ep : ExactPrice 0 p) :
    Hol (pilot g) (disc w (x,p)) := by
  intro _ ha hm
  exact (l.path ep ha (by rwa [max_eq_left l.width])).energy_arc

omit [ArcTheory] in
theorem pilot_price (ep : ExactPrice 0 p) (z : Pt) (hz : z ∈ disc w (x,p)) :
    Price 0 (pilot g z) :=
  (exact_energy (l.healthy (high_prod_iff.mp hz).1)
    (J.Eye.exact_disc ep ((high_prod_iff.mp hz).2.mono l.width))).price

theorem char_hol (ep : ExactPrice 0 p) :
    Hol (Plate.charVec (pilot g)) (disc w (x,p)) := by
  intro _ ha hm
  have a (d) := (l.pilot_hol ep).hol_difZ_const (.disc ..) d ha hm
  exact ((Arc.const 1).ktx (arc_pi_iff.mpr fun _ => a _)).pair
    (arc_pi_iff.mpr (fun _ => a _)).neg

omit l [Silo.Warden.LowTheory] [ArcTheory] in
theorem price_single {n} (i : Fin n) : Price 0 (Pi.single i 1 : KV n) := by
  intro j
  rw [Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

theorem char_price (ep : ExactPrice 0 p) (z : Pt) (hz : z ∈ disc w (x,p)) :
    Price (-w) (Plate.charVec (pilot g) z) := by
  have a (d) (hd : Price 0 d) : Price (-w) (difZ (pilot g) z d) := by
    simpa using (l.pilot_hol ep).price_difZ_disc (l.pilot_price ep) hz hd

  have p1 : Price (-w) (Plate.dp (pilot g) z) :=
    fun i => a _ ⟨Price.zero, price_single i⟩
  have p2 : Price (-w) (Plate.dx (pilot g) z) :=
    fun i => a _ ⟨price_single i.succ, Price.zero⟩
  exact ⟨(Price.one.mono (neg_nonpos.mpr l.width)).ktx p1, p2.neg⟩

/-- Compare the scanner velocity at the angular mismatch with the velocity that
advects the ray of `q` at the energy level of `p`. -/
theorem char_gap (ep : ExactPrice 0 p) {q} (hq : q ≠ 0) {r}
    (hm : Price r (mismatch (g x) p q)) :
    Price (r - 2*w) (Plate.charVec (pilot g) (x,p) -
      Plate.charVec (pilot g) (x, matchSize (g x) p q • q)) := by
  let z := (x,p); let z' := (x, matchSize (g x) p q • q)
  rcases le_or_gt r w with hr|hr
  · obtain ⟨s,eq⟩ := exists_exact hq
    have hs : ExactPrice 0 z'.2 := by
      simpa [z'] using (exact_matchSize l.base ep eq).smul eq
    exact ((l.char_price ep z mem_disc_self).sub (l.char_price hs z' mem_disc_self)).mono
      (by linarith only [hr])
  · have hd : Price r (z - z') := by
      dsimp only [z,z']
      rw [Prod.mk_sub_mk, recover l.base ep.ne_zero, sub_self]
      exact ⟨Price.zero, by simpa using (exact_energy l.base ep).price.smul hm⟩
    rw [show r - 2*w = -w + r - w by ring]
    exact (l.char_hol ep).price_sub_disc (l.char_price ep) mem_disc_self (hd.sub_symm.high hr) hd

end Well

namespace Shell
variable [Silo.Warden.LowTheory] {g : G} (h : Healthy g)
include h

/-- Future inverse to `ν`. -/
theorem of_null {ν₀ : Posn} (hn : ν₀ ⬝ᵥ (g⁻¹ *ᵥ ν₀) = 0)
    (hp : 0 < (g⁻¹ *ᵥ ν₀) 0) : ksp ν₀ ≠ 0 ∧ ν g (ksp ν₀) = ν₀ := by
  have a : ksp ν₀ ≠ 0 := by
    intro e
    have d : ν₀ 0 * (g⁻¹ *ᵥ ν₀) 0 = 0 := by
      have z := dot_ktx (ν₀ 0) (ksp ν₀) (g⁻¹ *ᵥ ν₀)
      rwa [ktx_ksp, hn, e, zero_dotProduct, add_zero, eq_comm] at z
    have : ν₀ = 0 := ktx_ext ((mul_eq_zero.mp d).resolve_right hp.ne') e
    rw [this, Matrix.mulVec_zero] at hp
    exact lt_irrefl _ hp
  refine ⟨a, ktx_ext ?_ (ksp_ktx ..)⟩
  let u := ν g (ksp ν₀)
  have r : (u - ν₀) ⬝ᵥ ((g⁻¹ *ᵥ u) + g⁻¹ *ᵥ ν₀) = 0 := by
    rw [sub_dotProduct, dotProduct_add, dotProduct_add, hn, add_zero, shift_dot h.symm.inv ν₀ u,
      dotProduct_comm _ u, add_sub_cancel_right]
    exact Shell.null h _

  have e : ksp (u - ν₀) = 0 := by
    rw [ksp_sub, show ksp u = ksp ν₀ from ksp_ktx .., sub_self]
  rw [←ktx_ksp (u - ν₀), dot_ktx, e, zero_dotProduct, add_zero] at r
  exact sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_right
    (add_pos (speed_pos h a) hp).ne')

theorem ray_normalize {k : Posn} (hn : k ⬝ᵥ (g *ᵥ k) = 0) (hp : 0 < k 0) :
    let p := ksp (g *ᵥ k)
    p ≠ 0 ∧ ν g p = g *ᵥ k ∧ raised g p = k := by
  have e : g⁻¹ *ᵥ g *ᵥ k = k := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_neg.ne),
      Matrix.one_mulVec]
  have z : (g *ᵥ k) ⬝ᵥ (g⁻¹ *ᵥ g *ᵥ k) = 0 := by rw [e, dotProduct_comm, hn]
  obtain ⟨a,b⟩ := of_null h z (by rwa [e])
  exact ⟨a,b, by rw [raised, b, e]⟩

end Shell

/-! ## Mismatch stability -/

open J.Eye

namespace Shell
variable {a : Sky} {g g' : G} (h : g' = a.turn.m * g * a.turn.mᵀ)

theorem ksp_turn (b : Sky) (x : Posn) : ksp (b.turn.m *ᵥ x) = swing b (ksp x) := by
  rw [←ktx_ksp x, ←ktx_swing, ksp_ktx, ksp_ktx]

theorem swing_sub (b : Sky) (p q : Mom) : swing b (p - q) = swing b p - swing b q := by
  rw [← ksp_ktx (0-0) (swing b (p-q)), ktx_swing, ktx_sub, Matrix.mulVec_sub, ksp_sub]
  rw [ksp_turn, ksp_turn, ksp_ktx, ksp_ktx]

include h

theorem turn_ν (p) : ν g' (swing a p) = a.turn.m *ᵥ ν g p := by
  rw [ν, energy, turn_root h, ktx_swing]; rfl

theorem turn_raised (p) : raised g' (swing a p) = a.turn.m *ᵥ raised g p := by
  rw [raised, turn_ν h, turn_inv_vec h]; rfl

theorem turn_speed (p) : speed g' (swing a p) = speed g p := by
  rw [speed, turn_raised h, turn_time]; rfl

theorem turn_vel (p) : vel g' (swing a p) = a.turn.m *ᵥ vel g p := by
  rw [vel, turn_speed h, turn_raised h, ←Matrix.mulVec_smul]; rfl

theorem turn_bearing (p) : bearing g' (swing a p) = swing a (bearing g p) := by
  rw [bearing, energy, turn_root h, ←swing_smul]; rfl

theorem turn_gap (p q) : gap g' (swing a p) (swing a q) = gap g p q := by
  rw [gap, square, quadForm, mismatch, turn_bearing h, turn_bearing h, ←swing_sub, ktx_swing,
    turn_inv_vec h, turn_dot]
  rfl

omit h
theorem gap_smul [Silo.Warden.LowTheory] (hg : Healthy g) {c : K} (hc : 0 < c) (p q) :
    gap g (c • p) q = gap g p q := by
  rw [gap, mismatch, bearing_smul hg hc]
  rfl

end Shell

/-- Aperture separating meridional normals from the hall cone. -/
def stopArg (x : Posn) (p : Mom) := 10^12 * Hall.pPhi x p ^ 2 / (p ⬝ᵥ p) - 1
def stop (x : Posn) (p : Mom) := K.smoothTransition (stopArg x p)

variable {x : Posn} {p : Mom}

theorem pPhi_smul (x) (p : Mom) (c : K) : Hall.pPhi x (c • p) = c * Hall.pPhi x p := by
  simp only [Hall.pPhi, Pi.smul_apply, smul_eq_mul]; ring

theorem stop_smul (x) (p) {c : K} (hc : c ≠ 0) : stop x (c • p) = stop x p := by
  unfold stop stopArg
  rw [pPhi_smul, smul_dotProduct, dotProduct_smul]
  rw [mul_pow]; simp only [sq, smul_eq_mul]
  rw [mul_left_comm (10 ^ 12), ←mul_assoc c c, mul_div_mul_left _ _ (mul_ne_zero hc hc)]

theorem turn_pPhi (a : Sky) (x : Posn) (p : Mom) :
    Hall.pPhi (a.turn.pos x) (swing a p) = Hall.pPhi x p := by
  rw [turn_pos]
  let s := (a 1).sin; let c := (a 1).cos
  change (c * x 1 - s * x 2) * (s * p 0 + c * p 1) -
    (s * x 1 + c * x 2) * (c * p 0 - s * p 1) = x 1 * p 1 - x 2 * p 0
  have h : s^2 + c^2 = 1 := K.sin_sq_add_cos_sq _
  linear_combination (x 1 * p 1 - x 2 * p 0) * h

theorem turn_stop (a : Sky) (x) (p) : stop (a.turn.pos x) (swing a p) = stop x p := by
  rw [stop, stopArg, turn_pPhi, swing_dot]; rfl

theorem stop_one (hu : p ⬝ᵥ p = 1) (hl : 1e-5 ≤ |Hall.pPhi x p|) : stop x p = 1 := by
  have h := pow_le_pow_left₀ (by norm_num) hl 2
  rw [sq_abs] at h
  apply K.smoothTransition.one_of_one_le
  rw [stopArg, hu, div_one]
  linarith only [h]

theorem stop_price (x) (p) : Price 0 (stop x p) := Price.smoothTransition _

theorem pPhi_price {s} (hx : Price 0 (ksp x)) (hp : Price s p) : Price s (Hall.pPhi x p) := by
  change Price s (ksp x 0 * p 1 - ksp x 1 * p 0)
  zprice [hx,hp]

theorem stopArg_price {s} (hx : Price 0 (ksp x)) (hp : ExactPrice s p) :
    Price 0 (stopArg x p) := by
  unfold stopArg; zprice [pPhi_price hx hp.price, dot_exact hp]

theorem stop_zero {s} (hp : ExactPrice s p) (hl : High s (Hall.pPhi x p)) : stop x p = 0 := by
  have u : High 0 (10^12 * Hall.pPhi x p ^ 2 / (p ⬝ᵥ p)) := by zprice [hl, dot_exact hp]
  apply K.smoothTransition.zero_of_nonpos
  rw [stopArg, sub_nonpos]
  simpa using le_trans (le_abs_self _) u.abs_lt_mon.le

theorem low_stop {s} (hp : ExactPrice s p) (hs : stop x p ≠ 0) : Low s (Hall.pPhi x p) :=
  fun hl => hs (stop_zero hp hl)

@[scoped zmove]
theorem arc_pPhi {x : K → Posn} {p : K → Mom} (hx : Arc x) (hp : Arc p) :
    Arc fun t => Hall.pPhi (x t) (p t) := by unfold Hall.pPhi; zmove [hx,hp]

@[scoped zmove]
theorem lifts_pPhi {A R : Type} [Reps A R] {U : Set A} {x : A → Posn} {p : A → Mom}
    (hx : LiftsOn x U) (hp : LiftsOn p U) :
    LiftsOn (fun t => Hall.pPhi (x t) (p t)) U := by unfold Hall.pPhi; zmove [hx,hp]

theorem arc_stop [ArcTheory] [ElemTheory] {x : K → Posn} {p : K → Mom} {s}
    (hx : Arc x) (hp : Arc p) (px : ∀ t ∈ delta, Price 0 (ksp (x t)))
    (ep : ∀ t ∈ delta, ExactPrice s (p t)) : Arc fun t => stop (x t) (p t) := by
  apply Arc.smoothTransition
  · exact ((Arc.div (by zmove [hx,hp]) (ZMove.arcDot hp hp)
      (fun _ h => (dot_exact (ep _ h)).price) (dot_exact (ep _ High.zero)).low)).sub (Arc.const _)
  · exact fun _ h => (stopArg_price (px _ h) (ep _ h)).sub
      (stopArg_price (px _ High.zero) (ep _ High.zero))

@[scoped zmove]
theorem lifts_stop {A R : Type} [Reps A R] {U : Set A} {x : A → Posn} {p : A → Mom}
    (hx : LiftsOn x U) (hp : LiftsOn p U) (hne : ∀ t ∈ U, p t ≠ 0) :
    LiftsOn (fun t => stop (x t) (p t)) U := by
  have e : ∀ t ∈ U, p t ⬝ᵥ p t ≠ 0 := fun _ h => mt dotProduct_self_eq_zero.mp (hne _ h)
  unfold stop stopArg
  apply LiftsOn.smoothTransition; apply LiftsOn.sub _ (LiftsOn.const _)
  apply LiftsOn.div _ (ZMove.liftDot hp hp) e; zmove [hx,hp]

/-- Lifting a quotient with only a lower bound on the denominator
when the numerator is nonzero. -/
theorem lifts_fee {A R : Type} [Reps A R] {U : Set A} {f g : A → K} {w}
    (hf : LiftsOn f U) (hg : LiftsOn g U) (hl : ∀ t ∈ U, f t ≠ 0 → Low w (g t)) :
    LiftsOn (fun t => f t / g t) U := by
  let b := mon (w+1)
  have hp : 0 < b := mon_pos _
  refine (LiftsOn.div (hf.mul hg) ((hg.mul hg).max (.const (b*b)))
    (fun _ _ => ne_of_gt ((mul_pos hp hp).trans_le (le_max_right ..)))).congr ?_
  intro t ht
  dsimp only
  by_cases e : f t = 0
  · rw [e, zero_mul, zero_div, zero_div]
  have hb : High w b := (Price.mon _).high (lt_add_one _)
  have h := hl t ht e
  rw [max_eq_left (by simpa [sq] using sq_le_sq.mpr (hb.abs_lt h).le)]
  exact mul_div_mul_right _ _ h.ne_zero

/-- Aperture away from an inner angular window. -/
def clear (r : ℝ) (x : K) := K.smoothTransition ((x / mon r)^2 - 1)

theorem clear_price (r) (x) : Price 0 (clear r x) := Price.smoothTransition _

section
variable {r s : ℝ} {x : K}
theorem clear_zero (hx : High r x) : clear r x = 0 := by
  apply K.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, div_pow, div_le_one (sq_pos_of_pos (mon_pos _))]
  exact sq_le_sq.mpr (hx.abs_lt_mon.le.trans (le_abs_self _))

theorem clear_low (hn : clear r x ≠ 0) : Low r x :=
  fun hx => hn (clear_zero hx)

theorem clear_price_of (h : clear r x ≠ 1) : Price r x := by
  have hl : (x / mon r)^2 - 1 < 1 :=
    lt_of_not_ge (fun hh => h (K.smoothTransition.one_of_one_le hh))
  rw [sub_lt_iff_lt_add, div_pow, div_lt_iff₀ (sq_pos_of_pos (mon_pos _))] at hl
  have b : x^2 ≤ (2*mon r)^2 := by
    rw [mul_pow]
    linarith only [hl, sq_nonneg (mon r)]
  exact Price.of_abs_le (show Price r (2*mon r) by zprice []) (sq_le_sq.mp b)

theorem clear_one (hx : Low s x) (hs : s < r) : clear r x = 1 := by
  by_contra h; exact hx ((clear_price_of h).high hs)

theorem arc_clear [ElemTheory] {x : K → K} (hx : Arc x) (p : ∀ t ∈ delta, Price r (x t)) :
    Arc fun t => clear r (x t) := by
  apply Arc.smoothTransition
  · simp only [div_eq_mul_inv, sq]
    exact ((hx.mul (.const _)).mul (hx.mul (.const _))).sub (.const _)
  · intro t ht
    zprice [p t ht, p _ High.zero]

@[scoped zmove]
theorem lifts_clear {A R : Type} [Reps A R] {U : Set A} {x : A → K} (r : ℝ) (hx : LiftsOn x U) :
    LiftsOn (fun t => clear r (x t)) U := by
  apply LiftsOn.smoothTransition
  simp only [div_eq_mul_inv, sq]
  exact ((hx.mul (.const _)).mul (hx.mul (.const _))).sub (.const _)

end

namespace Shell

/-- Membership in one of the angular chambers. -/
structure Faces (cap u : ℝ) (g : G) (p q : Mom) : Prop where
  healthy : Healthy g
  probe : p ≠ 0
  glider : q ≠ 0
  nonneg : 0 ≤ u
  gauge_eq : gauge cap g p q = u

namespace Faces
variable {cap u : ℝ} {g : G} {p q : Mom}

theorem self [Silo.Warden.LowTheory] (h : Healthy g) (hp : p ≠ 0) (hq : q ≠ 0)
    (hc : 0 ≤ cap) : Faces cap (gauge cap g p q) g p q :=
  ⟨h, hp, hq, le_gauge.mpr ⟨price_mismatch h hp hq, hc⟩, rfl⟩

variable (l : Faces cap u g p q)
include l

theorem bound : u ≤ cap := by rw [← l.gauge_eq]; exact gauge_le ..
theorem price : Price u (mismatch g p q) := by rw [← l.gauge_eq]; exact gauge_price _ _ _ _
theorem angle : Price (2*u) (gap g p q) := price_gap l.healthy l.price

theorem exact (far : u < cap) : ExactPrice (2*u) (gap g p q) := by
  rw [← l.gauge_eq] at *
  exact exact_gap l.healthy (gauge_exact far)

theorem sunlit (far : u < cap) : clear (2*cap) (gap g p q) = 1 :=
  clear_one (l.exact far).low (by linarith only [far])

theorem shade (lit : clear (2*cap) (gap g p q) ≠ 0) : Low (2*u) (gap g p q) := by
  rcases l.bound.eq_or_lt with rfl|h
  · exact clear_low lit
  · exact (l.exact h).low

theorem of_price_delta [Silo.Warden.LowTheory] [ArcTheory]
    {g' : K → G} {p' q' : K → Mom} {s r}
    (pg : NullTrack g' p' s) (qg : NullTrack g' q' r)
    {v : K} (hv : v ∈ delta)
    (start : mismatch (g' v) (p' v) (q' v) = mismatch g p q)
    (price : ∀ t ∈ delta, Price u (mismatch (g' t) (p' t) (q' t))) :
    ∀ t ∈ delta, Faces cap u (g' t) (p' t) (q' t) := by
  intro t ht
  refine ⟨pg.healthy _ ht, (pg.exact _ ht).ne_zero, (qg.exact _ ht).ne_zero, l.nonneg, ?_⟩
  rw [← l.gauge_eq]
  apply gauge_eq_of_high
  rw [l.gauge_eq, ← start]
  exact (pg.bearing_arc.sub qg.bearing_arc).high_sub price ht hv

end Faces

theorem arc_clear_gap [Silo.Warden.LowTheory] [ArcTheory] [ElemTheory]
    {cap u} {g : K → G} {p q : K → Mom} {s r}
    (pg : NullTrack g p s) (qg : NullTrack g q r)
    (l : ∀ t ∈ delta, Faces cap u (g t) (p t) (q t)) :
    Arc fun t => clear (2*cap) (gap (g t) (p t) (q t)) := by
  rcases (l _ High.zero).bound.eq_or_lt with rfl|h
  · exact arc_clear (pg.gap_arc qg) (fun _ ht => (l _ ht).angle)
  · exact (Arc.const 1).congr fun _ ht => ((l _ ht).sunlit h).symm

end Shell

/-- Local regularity of the reference momentum and the metric.
`x` may be pocket coordinates; `g`, `q` still give Cartesian components. -/
structure Mirror (g : Posn → G) (q : Posn → Mom) (x : Posn) (w s : ℝ) : Prop
    extends Well g x w where
  gl : Hol q (disc w x)
  exact {x'} : x' ∈ disc w x → ExactPrice s (q x')

namespace Mirror
variable {g : Posn → G} {q : Posn → Mom} {w s : ℝ} (l : Mirror g q x w s)
include l

theorem move {x'} (hx : x' ∈ disc w x) : Mirror g q x' w s :=
  ⟨l.toWell.move hx, l.gl.mono (disc_subset hx), fun hy => l.exact (disc_subset hx hy)⟩

theorem track {y : K → Posn} (hy : Arc y) (hm : Set.MapsTo y delta (disc w x)) :
    NullTrack (g ∘ y) (q ∘ y) s :=
  ⟨l.hol hy hm, l.inv hy hm, l.gl hy hm, fun _ ht => l.healthy (hm ht), fun _ ht => l.exact (hm ht)⟩

def slant (g : Posn → G) (q : Posn → Mom) (z : Pt) :=
  mismatch (g z.1) z.2 (q z.1)

variable [Silo.Warden.LowTheory] [ArcTheory] (ep : ExactPrice 0 p)
include ep

theorem slant_hol : Hol (slant g q) (disc w (x,p)) := by
  intro _ ha hm
  exact (l.path ep ha (by rwa [max_eq_left l.width])).bearing_arc.sub
    (l.track ha.fst (fun _ ht => (high_prod_iff.mp (hm ht)).1)).bearing_arc

omit [ArcTheory] in
theorem slant_price (z : Pt) (hz : z ∈ disc w (x,p)) : Price 0 (slant g q z) := by
  obtain ⟨hx,hp⟩ := high_prod_iff.mp hz
  exact price_mismatch (l.healthy hx) (exact_disc ep (hp.mono l.width)).ne_zero (l.exact hx).ne_zero

variable {cap u : ℝ} (face : Faces cap u (g x) p (q x))
include face

/-- Stability in a round (unamplified) disc. -/
theorem faces_disc (z : Pt) (hz : z ∈ disc (u+w) (x,p)) :
    Faces cap u (g z.1) z.2 (q z.1) := by
  have hw := disc_anti (le_add_of_nonneg_left face.nonneg) hz
  obtain ⟨hx,hp⟩ := high_prod_iff.mp hw
  refine ⟨l.healthy hx, (exact_disc ep (hp.mono l.width)).ne_zero, (l.exact hx).ne_zero, face.nonneg, ?_⟩
  rw [← face.gauge_eq]
  apply gauge_eq_of_high
  rw [face.gauge_eq]
  obtain ⟨_,lt,h⟩ := hz
  exact ((l.slant_hol ep).price_sub_disc (l.slant_price ep) hw mem_disc_self h).high
    (by linarith only [lt])

omit l ep face
def surf (g : Posn → G) (q : Posn → Mom) (x : Posn) (p : Mom) (y : Posn) :=
  p + matchSize (g x) p (q x) • (q y - q x)

omit [Silo.Warden.LowTheory] [ArcTheory] in
theorem surf_self (g : Posn → G) (q : Posn → Mom) (x : Posn) (p : Mom) : surf g q x p x = p := by
  rw [surf, sub_self, smul_zero, add_zero]

include l
omit [Silo.Warden.LowTheory] [ArcTheory] in
theorem surf_hol (p) : Hol (surf g q x p) (disc w x) :=
  fun _ ha hm => (Arc.const p).add ((Arc.const _).smul ((l.gl ha hm).sub (Arc.const _)))

omit [Silo.Warden.LowTheory] in
theorem surf_dif (p) (v) : HasDifZ (surf g q x p) x v (matchSize (g x) p (q x) • difZ q x v) := by
  have h := (l.gl.at_disc mem_disc_self).hasDifZ v
  simpa only [sub_zero, zero_add] using!
    (HasDifZ.const p).add ((h.sub (.const (q x))).const_smul (matchSize (g x) p (q x)))

include ep

theorem surf_high {y} {r} (hw : w ≤ r) (hy : y ∈ disc r x) :
    High (r-w) (surf g q x p y - p) := by
  rw [surf, add_sub_cancel_left]
  have a := exact_matchSize l.base ep (l.exact mem_disc_self)
  have hyn := disc_anti hw hy
  obtain ⟨_,lt,h⟩ := hy
  have b := l.gl.price_sub_disc (fun _ hx => (l.exact hx).price) hyn mem_disc_self h
  exact (a.price.smul b).high (by linarith only [lt])

theorem surf_exact {y} (hy : y ∈ disc w x) : ExactPrice 0 (surf g q x p y) :=
  exact_disc ep (by simpa using! l.surf_high ep le_rfl hy)

theorem surf_slant_hol : Hol (fun y => slant g q (y, surf g q x p y)) (disc w x) := by
  intro y ha hm
  have k := l.track ha hm
  have a : NullTrack (g ∘ y) (surf g q x p ∘ y) 0 :=
    ⟨k.metric, k.inv, l.surf_hol p ha hm, k.healthy, fun _ h => l.surf_exact ep (hm h)⟩
  exact a.bearing_arc.sub k.bearing_arc

include face

theorem surf_slant_price (y : Posn) (hy : y ∈ disc w x) :
    Price u (slant g q (y, surf g q x p y)) := by
  apply price_mismatch_of (l.healthy hy) (l.surf_exact ep hy) (l.exact hy).ne_zero
    (matchSize_pos l.base ep.ne_zero face.glider)
  rw [surf, smul_sub, add_sub_assoc, sub_right_comm, sub_self, zero_sub, ←sub_eq_add_neg,
    recover l.base ep.ne_zero]
  exact (exact_energy l.base ep).price.smul face.price

/-- Co-moving (amplified) stability. -/
theorem faces_surf {y} (hy : y ∈ disc w x) :
    Faces cap u (g y) (surf g q x p y) (q y) := by
  refine ⟨l.healthy hy,(l.surf_exact ep hy).ne_zero,(l.exact hy).ne_zero,face.nonneg,?_⟩
  rw [←face.gauge_eq]
  apply gauge_eq_of_high
  obtain ⟨_,lt,h⟩ := show High _ _ from hy
  have a := (l.surf_slant_hol ep).price_sub_disc (l.surf_slant_price ep face) hy mem_disc_self h
  rw [surf_self] at a
  rw [face.gauge_eq]
  exact a.high (by linarith only [lt])

end Mirror

/-! ## Advected frame

Here `x` denotes observer coordinates (application: pocket);
`F` maps to Cartesian; `R` rolls tangent vectors back. -/

theorem Well.char_smul [ArcTheory] [Silo.Warden.LowTheory]
    {g : Posn → G} {X : Posn} {w} (l : Well g X w)
    (hp : p ≠ 0) {c : K} (hc : 0 < c) :
    Plate.charVec (pilot g) (X,c • p) =
      ((Plate.charVec (pilot g) (X,p)).1, c • (Plate.charVec (pilot g) (X,p)).2) := by
  rw [l.charVec (smul_ne_zero hc.ne' hp), l.charVec hp, vel_smul l.base hc,
    speed_smul l.base hc.le, raised_smul l.base hc.le]
  dsimp only
  congr 1
  ext i
  simp only [force, Pi.smul_apply, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [mul_inv_rev]
  field_simp [hc.ne']

def runVec (g : Posn → G) (X : Posn) (R : G) (p : Mom) : Pt :=
  let v := Plate.charVec (pilot g) (X,p)
  (R *ᵥ v.1, v.2)

structure Advects (g : Posn → G) (F : Posn → Posn) (R : G) (q : Posn → Mom)
    (x : Posn) (w s : ℝ) : Prop extends Mirror (g ∘ F) q x w s where
  world : Well g (F x) w
  chart : HolAt F x
  rolls (v) : difZ F x (R *ᵥ v) = v
  frame : Price (-w) R
  depth : (runVec g (F x) R (q x)).1 2 = 0
  advect : let v := runVec g (F x) R (q x); difZ q x v.1 = v.2

namespace Advects
variable [ArcTheory] {g : Posn → G} {F : Posn → Posn} {q : Posn → Mom} {R : G}
    {w s : ℝ} (l : Advects g F R q x w s)
include l

theorem dif_run {f : Pt → KC} (hf : HolAt f (F x,p)) :
    difZ (fun z : Pt => f (F z.1,z.2)) (x,p) (runVec g (F x) R p) =
      difZ f (F x,p) (Plate.charVec (pilot g) (F x,p)) := by
  have d := HasDifZ.id (x := (x,p)) (v := runVec g (F x) R p)
  have a := (((d.fst.comp l.chart).pair d.snd).comp hf).difZ
  unfold runVec at a
  simp only [l.rolls, Prod.mk.eta] at a
  exact a

variable [Silo.Warden.LowTheory] {u : ℝ}
local notation "V" => runVec g (F x) R
local notation "factor" => matchSize (g (F x)) p (q x)
local notation "aim" => (factor • q x)
local notation "surf" => Mirror.surf (g ∘ F) q x p

omit [ArcTheory] [Silo.Warden.LowTheory] in
theorem ne : q x ≠ 0 := (l.exact mem_disc_self).ne_zero

theorem pos_velocity (hp : p ≠ 0) : (V p).1 = R *ᵥ Shell.vel (g (F x)) p := by
  rw [runVec, l.world.charVec hp]

theorem price_velocity (hp : p ≠ 0) : Price (-w) (V p).1 := by
  rw [l.pos_velocity hp]
  simpa using l.frame.mulVec (price_vel l.world.base hp)

theorem run_price (ep : ExactPrice 0 p) : Price (-w) (V p) :=
  ⟨l.price_velocity ep.ne_zero,(l.world.char_price ep _ mem_disc_self).2⟩

theorem run_aim (hp : p ≠ 0) : V aim = ((V (q x)).1, factor • (V (q x)).2) := by
  rw [runVec, l.world.char_smul l.ne (matchSize_pos l.world.base hp l.ne)]; rfl

theorem run_diff (ep : ExactPrice 0 p) (hm : Price u (mismatch (g (F x)) p (q x))) :
    Price (u - 3*w) (V p - V aim) := by
  obtain ⟨h₁,h₂⟩ := price_prod_iff.mp (l.world.char_gap ep l.ne hm)
  rw [runVec,runVec,Prod.mk_sub_mk,←Matrix.mulVec_sub]
  exact ⟨(l.frame.mulVec h₁).mono (by linarith only), h₂.mono (by linarith only [l.width])⟩

theorem via_surf (hp : p ≠ 0) {f : Pt → KC} (hf : HolAt f (x,p)) :
    HasDifZ (fun y => f (y,surf y)) x (V (q x)).1 (difZ f (x,p) (V aim)) := by
  have hz : HolAt f (x,surf x) := by rwa [Mirror.surf_self]
  have a := ((HasDifZ.id.pair (l.surf_dif p (V (q x)).1)).comp hz)
  rw [l.advect, Mirror.surf_self] at a
  rw [l.run_aim hp]
  exact a

/-- Gliding disc in the depth level. -/
def rail (r : ℝ) (x : Posn) := {y | y ∈ disc r x ∧ y 2 = x 2}

omit [Silo.Warden.LowTheory] l in
private theorem price_rail {r c : ℝ} {f : Posn → KC}
    (h : Hol f (rail r x)) (p : ∀ y ∈ rail r x, Price c (f y))
    (ha : HolAt f x) {v : Posn} (pv : Price (-w) v) (d : v 2 = 0) :
    Price (c - (r+w)) (difZ f x v) := by
  let F (t : K) := x + t • v
  have mem (t) (ht : t ∈ disc (r+w) 0) : F t ∈ rail r x := by
    have e : High (r+w) t := by simpa using (show High (r+w) (t-0) from ht)
    refine ⟨?_, by simp [F,d]⟩
    change High r _
    simpa [F] using e.smul_price pv
  have H : Hol (fun t => f (F t)) (disc (r+w) 0) :=
    fun _ hq hm => h ((Arc.const _).add (hq.smul (.const _))) (fun _ ht => mem _ (hm ht))
  have dy : HasDifZ F 0 1 v := by
    simpa [F] using! (HasDifZ.const x).add ((HasDifZ.id (x := 0) (v := (1 : K))).smul (.const v))
  have h₀ : HolAt f (F 0) := by simpa [F] using ha
  have a := H.price_difZ_disc (fun t ht => p _ (mem t ht)) mem_disc_self Price.one
  rw [(dy.comp h₀).difZ] at a
  simpa [F] using a

/-- Wage for the drift of a demodulated envelope.
The apparent angular derivative cost, also the radial derivative cost,
is discounted by `u`; the undiscounted cost is paid at depth-preserving
co-moving tangential width. -/
theorem price_drift (ep : ExactPrice 0 p) (hm : Price u (mismatch (g (F x)) p (q x)))
    {r t c b : ℝ} {f : Pt → KC}
    (hr : Hol f (disc r (x,p)))
    (pr : ∀ z ∈ disc r (x,p), Price c (f z))
    (ht : Hol (fun y => f (y,surf y)) (rail t x))
    (pt : ∀ y ∈ rail t x, Price c (f (y,surf y)))
    (br : b ≤ c + u - 3*w - r) (bt : b ≤ c - (t+w)) :
    Price b (difZ f (x,p) (V p)) := by
  have h := hr.at_disc mem_disc_self
  have ha : HolAt (fun y => f (y,surf y)) x :=
    (show HolAt f (x,surf x) by rwa [Mirror.surf_self]).comp (f := fun y => (y,surf y))
      (HolAt.id.pair ((l.surf_hol p).at_disc mem_disc_self))
  have a := price_rail ht pt ha (l.price_velocity l.ne) l.depth
  rw [(l.via_surf ep.ne_zero h).difZ] at a
  have d := hr.price_difZ_disc pr mem_disc_self (l.run_diff ep hm)
  rw [←sub_add_cancel (V p) (V aim), h.difZ_dir_add]
  exact (d.mono (by linarith only [br])).add (a.mono bt)

end Advects

/-! ## Glider divisor -/

/-- Arc version of the guarded quotient. -/
theorem arc_fee [ArcTheory] {f g : K → K} {w} (hf : Arc f) (hg : Arc g)
    (hp : ∀ t ∈ delta, Price w (g t))
    (hl : ∀ t ∈ delta, f t ≠ 0 → Low w (g t)) :
    Arc fun t => f t / g t := by
  by_cases h : High w (g 0)
  · refine (Arc.const _).congr fun t ht => (show f t / g t = 0 from ?_).symm
    have : f t = 0 := by
      by_contra n
      apply hl _ ht n
      simpa using (hg.high_sub hp ht High.zero).add h
    rw [this,zero_div]
  · exact hf.div hg hp h

namespace Shell

def shade (cap : ℝ) (g : G) (p q : Mom) := clear (2*cap) (gap g p q)
def chord (g : G) (p q : Mom) := ν g q ⬝ᵥ vel g p

/-- After multiplying by the square of the annular length, pays for the
apex pairing. -/
def lamp (cap : ℝ) (g : G) (p q : Mom) := shade cap g p q / chord g p q

variable [Silo.Warden.LowTheory] {g : G} {p q : Mom} {cap u s r : ℝ}

theorem chord_eq (h : Healthy g) (hp : p ≠ 0) (hq : q ≠ 0) :
    chord g p q = -(energy g p / speed g p) * energy g q * gap g p q := by
  rw [chord, vel, dotProduct_smul, switch h, pairing h hp hq, smul_eq_mul]
  ring

theorem chord_low (h : Healthy g) (hp : p ≠ 0) (hq : Low r q)
    (hl : Low s (gap g p q)) : Low (r+s) (chord g p q) := by
  obtain ⟨_,ep⟩ := exists_exact hp
  obtain ⟨_,eq⟩ := exists_exact hq.ne_zero
  rw [chord_eq h hp hq.ne_zero]
  zprice [exact_energy h ep, exact_speed h ep, eq, hq, exact_energy h eq, hl]

theorem lamp_chord (h : Healthy g) (hp : p ≠ 0) (hq : q ≠ 0) :
    lamp cap g p q * chord g p q = shade cap g p q := by
  by_cases hs : shade cap g p q = 0
  · rw [lamp, hs, zero_div, zero_mul]
  obtain ⟨_,eq⟩ := exists_exact hq
  exact div_mul_cancel₀ _ (chord_low h hp eq.low (clear_low hs)).ne_zero

theorem lamp_price (l : Faces cap u g p q) (hq : Low r q) :
    Price (-(r+2*u)) (lamp cap g p q) := by
  by_cases hs : shade cap g p q = 0
  · rw [lamp, hs, zero_div]; exact Price.zero
  simpa only [zero_sub] using! (clear_price (2*cap) (gap g p q)).div
    (chord_low l.healthy l.probe hq (l.shade hs))

theorem lamp_smul (h : Healthy g) {a : K} (ha : 0 < a) :
    lamp cap g (a • p) q = lamp cap g p q := by
  rw [lamp,shade,chord,vel_smul h ha,gap_smul h ha]; rfl

omit [Silo.Warden.LowTheory] in
theorem turn_lamp {g' : G} {a : Sky} (h : g' = a.turn.m * g * a.turn.mᵀ) :
    lamp cap g' (swing a p) (swing a q) = lamp cap g p q := by
  rw [lamp, shade, chord, turn_ν h, turn_vel h, turn_dot, turn_gap h]; rfl

theorem arc_lamp [ArcTheory] [ElemTheory] {g : K → G} {p q : K → Mom}
    (pg : NullTrack g p s) (qg : NullTrack g q r)
    (l : ∀ t ∈ delta, Faces cap u (g t) (p t) (q t)) :
    Arc fun t => lamp cap (g t) (p t) (q t) := by
  apply arc_fee (w := r+2*u) (arc_clear_gap pg qg l) (ZMove.arcDot qg.ν_arc pg.vel_arc)
  · intro t ht
    have a := l t ht
    change Price _ (chord _ _ _)
    rw [chord_eq a.healthy a.probe a.glider]
    zprice [pg.energy_exact t ht, pg.speed_exact t ht, qg.energy_exact t ht, a.angle]
  · intro t ht hs
    have a := l t ht
    exact chord_low a.healthy a.probe (qg.exact _ ht).low (a.shade hs)

theorem lifts_lamp {A R : Type} [Reps A R] {g : A → G} {p q : A → Mom} {U : Set A}
    (pg : Render g p U) (qg : Render g q U) (low : ∀ t ∈ U, Low r (q t)) :
    LiftsOn (fun t => lamp cap (g t) (p t) (q t)) U := by
  apply lifts_fee (lifts_clear _ (pg.gap qg))
    (ZMove.liftDot (lifts_ktx qg.energy.neg qg.momentum) pg.vel)

  exact fun _ h hs => chord_low (pg.healthy _ h) (pg.ne _ h) (low _ h) (clear_low hs)

end Shell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun
