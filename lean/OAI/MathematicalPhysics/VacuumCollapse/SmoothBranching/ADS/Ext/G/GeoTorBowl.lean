module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorNormal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Circular integrations

Kernels for inversion of a derivative or a derivative plus a
zeroth-order term along a rotation. The zero mode is treated specially
by averaging, and primitives are chosen to have good behavior under
reversal of the motion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc Set
open scoped FastAdd

variable [Zoom]

namespace Tor

def lap : K := 2*K.pi

abbrev circle := boxZ 0 lap

theorem lap_bounds : lap ∈ Icc 6 7 :=
  by unfold lap; exact ⟨by karith [TS.pi_bounds.1],by karith [TS.pi_bounds.2]⟩

theorem lap_pos : 0 < lap := by karith [lap_bounds.1]

theorem lap_val : ExactPrice 0 lap :=
  ⟨(Price.ofNat 7).of_le lap_pos.le lap_bounds.2,
    low_coin (by karith [lap_bounds.1])⟩

theorem circle_mass : Price 0 circle.mass := by
  rw [boxZ_mass_k,sub_zero]
  exact lap_val.price

theorem circle_set : circle.set = Icc 0 lap :=
  (boxZ_set_k _ _).trans (uIcc_of_le lap_pos.le)

variable {t : K}

theorem circle_rev (h : t ∈ circle.set) : lap-t ∈ circle.set := by
  rw [circle_set] at h ⊢
  exact ⟨by karith [h.2],by karith [h.1]⟩

namespace Bowl

/-- Integrate against a circular kernel k. -/
def apply (k f : K → K) : K := ∫ᶻ t, k t * f t ∂circle

def avg (_ : K) : K := lap⁻¹

/-- Kernel for obtaining a primitive of the negative of the oscillating part. -/
def primitive (t : K) : K := (K.pi-t)*lap⁻¹

/-- Kernel for inverting minus the derivative minus σ (used for σ = ±1). -/
def wave (σ t : K) : K :=
  K.exp (σ*t)/(1 - K.exp (σ*lap))

/-- Regularity needed of a kernel on the integration interval. -/
structure Mild (k : K → K) : Prop where
  lift : LiftsOn k circle.set
  price (t : K) : t ∈ circle.set → Price 0 (k t)

variable {k l f g : K → K}

theorem cong (h : ∀ t ∈ circle.set, k t * f t = l t * g t) :
    apply k f = apply l g := integralZ_congr h

theorem congr_mul (a : K) (h : ∀ t ∈ circle.set, k t * f t = a * (l t * g t)) :
    apply k f = a * apply l g :=
  (integralZ_congr h).trans (integralZ_const_mul ..)

theorem congr_line {a} {i : K → K} (h : ∀ t ∈ circle.set, i t = f t + a * g t) :
    apply k i = apply k f + a * apply k g := by
  unfold apply
  rw [← integralZ_const_mul, ← integralZ_add]
  exact integralZ_congr fun t ht => by rw [h t ht,mul_add,mul_left_comm _ a]

theorem reverse [IntegrationTheory] (h : LiftsOn f circle.set) :
    (∫ᶻ t, f (lap-t) ∂circle) = integralZ circle f := by
  have h' : LiftsOn f (boxZ lap 0).set := by
    rw [boxZ_set_k,uIcc_comm, ← boxZ_set_k]; exact h
  rw [boxZ_eq_unitZ (h.comp ((LiftsOn.const lap).sub .id) (fun _ => circle_rev)),
    boxZ_symm_k (a := lap) (b := 0) (by rw [← boxZ_set_k]; exact h'), boxZ_eq_unitZ h',
    ← neg_smul]
  rw [Cart.content_k, Cart.content_k, neg_sub]
  apply congrArg ((lap-0) • ·)
  refine integralZ_congr fun x _ => congrArg f ?_
  change lap - (0+(lap-0)*x) = lap+(0-lap)*x
  karith

/-- Change by reversing the angle on both kernel and function. -/
theorem congr_reverse_mul [IntegrationTheory] (a : K) (m : Mild k) (u : LiftsOn f circle.set)
    (h : ∀ t ∈ circle.set, k (lap-t) * f (lap-t) = a * (l t * g t)) :
    apply k f = a * apply l g :=
  (reverse (m.lift.mul u)).symm.trans
    ((integralZ_congr h).trans (integralZ_const_mul ..))

theorem mild_avg : Mild avg :=
  ⟨.const _,fun _ _ => lap_val.low.inv.mono (neg_zero).ge⟩

theorem mild_primitive : Mild primitive where
  lift := ((LiftsOn.const K.pi).sub .id).mul (.const _)
  price x hx := by
    rw [circle_set] at hx
    exact ((Price.sub (show Price 0 K.pi from .real _)
      (lap_val.price.of_le hx.1 hx.2)).mul (mild_avg.price 0 (by
        rw [circle_set]; exact ⟨le_rfl,lap_pos.le⟩))).mono (zero_add _).ge

theorem primitive_reverse (t) : primitive (lap-t) = -primitive t := by
  unfold primitive lap
  karith

section Wave

variable {σ : K} (s : σ^2 = 1)
include s

theorem bound (h : t ∈ circle.set) : σ*t ≤ lap := by
  rw [circle_set] at h
  rcases sq_eq_one_iff.mp s with rfl|rfl <;> karith [h.1,h.2]

omit s in
theorem lap_real : lap = K.real (2 * Real.pi) := by rw [lap,K.pi,map_mul,map_ofNat]

omit s in
theorem lap_ok : ExpOK lap := by rw [lap_real]; exact .real _

theorem ok (h : t ∈ circle.set) : ExpOK (σ*t) :=
  lap_ok.of_le (bound s h)

theorem div_low : Low 0 (1 - K.exp (σ*lap)) := by
  obtain ⟨a,ea⟩ : ∃ a, σ*lap = K.real a := by
    rcases sq_eq_one_iff.mp s with rfl|rfl
    · exact ⟨_,(one_mul _).trans lap_real⟩
    · exact ⟨-(2*Real.pi),by rw [lap_real,neg_one_mul,map_neg]⟩
  have ha : a ≠ 0 := by
    intro e
    apply mul_ne_zero _ lap_pos.ne'
    · rw [ea,e,map_zero]
    · rcases sq_eq_one_iff.mp s with rfl|rfl <;> simp
  rw [ea,K.exp_real, ← map_one K.real, ← map_sub]
  exact (ExactPrice.real (sub_ne_zero.mpr (fun h => ha (Real.exp_injective (h.symm.trans Real.exp_zero.symm))))).low

theorem mild_wave : Mild (wave σ) where
  lift := (((LiftsOn.const σ).mul .id).exp (fun _ => ok s)).div (.const _)
    (fun _ _ => (div_low s).ne_zero)
  price _ h :=
    have p : Price 0 lap.exp := by rw [lap_real,K.exp_real]; exact .real _
    ((p.of_le (K.exp_nonneg (ok s h)) (K.exp_le_exp lap_ok (bound s h))).div
      (div_low s)).mono (sub_zero _).ge

theorem wave_reverse (h : t ∈ circle.set) : wave σ (lap-t) = -wave (-σ) t := by
  have sn : (-σ)^2 = 1 := by rwa [neg_sq]
  have l : lap ∈ circle.set := by rw [circle_set]; exact ⟨lap_pos.le,le_rfl⟩
  rw [wave,wave, ← neg_div, div_eq_div_iff (div_low s).ne_zero (div_low sn).ne_zero,
    mul_sub (K.exp _) 1,mul_sub (-(K.exp _)) 1,neg_mul (K.exp _) (K.exp _),
    ← K.exp_add (ok s (circle_rev h)) (ok sn l),
    ← K.exp_add (ok sn h) (ok s l),
    show σ*(lap-t)+(-σ)*lap = (-σ)*t by karith,
    show (-σ)*t + σ*lap = σ*(lap-t) by karith]
  karith

theorem wave_bc : wave σ lap - wave σ 0 = -1 := by
  rw [wave,wave,mul_zero,K.exp_zero, ← sub_div, div_eq_iff (div_low s).ne_zero]
  karith

theorem wave_slope [ElemTheory] (h : t ∈ circle.set) :
    HasDifZ (wave σ) t 1 (σ * wave σ t) := by
  have i := ((HasDifZ.const σ).mul (HasDifZ.id (x := t) (v := 1))).exp (ok s h)
  unfold wave
  simp only [div_eq_mul_inv]
  refine (i.mul (.const _)).congr_value ?_
  karith

end Wave

theorem primitive_bc : primitive lap - primitive 0 = -1 := by
  rw [primitive,primitive,sub_zero,← sub_mul, show K.pi-lap-K.pi = -lap by karith,
    neg_mul,mul_inv_cancel₀ lap_pos.ne']

theorem primitive_slope (t) :
    HasDifZ primitive t 1 (-avg t) := by
  refine (((HasDifZ.const K.pi).sub (HasDifZ.id (x := t) (v := 1))).mul
    (.const lap⁻¹)).congr_value ?_
  rw [avg, zero_sub, neg_one_mul, mul_zero, add_zero]

variable [IntegrationTheory]

/-- Integration by parts on the circle; allow a kernel with differing
endpoint values. -/
theorem parts (h : Mild k) (i : Mild l) {a : K}
    (d : ∀ t ∈ circle.set, HasDifZ k t 1 (a*l t))
    (u : LiftsOn f circle.set) (v : LiftsOn g circle.set)
    (w : ∀ t ∈ circle.set, HasDifZ f t 1 (g t))
    (e : f lap = f 0) :
    a*apply l f + apply k g = (k lap-k 0)*f 0 := by
  rw [apply,apply, ← integralZ_const_mul, ← integralZ_add]
  have s := boxZ_set_k 0 lap
  rw [integralZ_eq_sub (s ▸ h.lift.mul u)]
  · rw [e, sub_mul]
  · rw [← s]
    exact ((LiftsOn.const a).mul (i.lift.mul u)).add (h.lift.mul v)
  · intro t ht
    have m : t ∈ circle.set := s.symm ▸ uIoo_subset_uIcc_self ht
    rw [← mul_assoc]
    exact (d t m).mul (w t m)

/-- Through an additional variable, integrating the last argument. -/
theorem through {A A' : Type} [Reps A A'] {P : Pad A} [GenericTheory] [ArcTheory]
    {p : ℝ} {F : A × K → K}
    (h : Mild k) (u : Fringe (P.prod (.loose circle.set)) p F) :
    Fringe P p (fun x => apply k (fun t => F (x,t))) :=
  ((((Fringe.loose h.lift h.price).comp .right).mul u).integral circle_mass).mono
    (by rw [zero_add,zero_add])

theorem parts_shift [ArcTheory] (h : Mild k) (i : Mild l) {a : K}
    (d : ∀ t ∈ circle.set, HasDifZ k t 1 (a*l t))
    {p w : ℝ} (u : Fringe (Mesh.disc w univ).pad p f) (e : f lap = f 0) :
    a*apply l f + difZ (fun x => apply k (fun t => f (x+t))) 0 1 =
      (k lap-k 0)*f 0 := by
  let m := Mesh.disc w (univ : Set K)
  have c : m.Cozy := Mesh.cozy_disc (fun _ _ => subset_univ _)
  have s (t) := (u.holAt c (mem_univ t)).hasDifZ 1
  rw [← parts h i d (u.lift.mono (subset_univ _))
    ((u.diff c Price.one).lift.mono (subset_univ _)) (fun t _ => s t) e]
  have b : Light (Pad.loose circle.set) w (fun t => t) :=
    Light.id.comp (.loose .id (mapsTo_univ ..))
  have l : Light (m.pad.prod (.loose circle.set)) w (fun x => x.1+x.2) :=
    (Light.id.comp .left).add (b.comp .right)
  have j := ((Fringe.loose h.lift h.price).comp .right).mul (u.comp (l.map (mapsTo_univ ..)))
  congr 1
  unfold apply
  rw [j.difZ_integral c (mem_univ 0)]
  refine integralZ_congr fun t _ => ?_
  change difZ (fun y => k t * f (y+t)) 0 1 = _
  rw [((HasDifZ.const _).mul ((HasDifZ.id.add (.const _)).comp
    (u.holAt c (mem_univ _)))).difZ,zero_mul,zero_add,zero_add,add_zero]

end Bowl

/-! ## The two circle directions -/

inductive Axis
  | round | axial

namespace Axis

def turn : Axis → TS K → K → TS K
  | .round, z, x => z.rotor x 0
  | .axial, z, x => z.rotor 0 x

def vec : Axis → TS K → TS K
  | .round, z => z.U
  | .axial, _ => TS.Z

variable (i : Axis) {z : TS K} (h : z.Crown)

theorem foot (z : TS K) (x) :
    (i.turn z x).foot = i.turn z.foot x := by
  cases i <;> exact TS.rotor_foot ..

theorem act (m : Motion) (z : TS K) (x) :
    m.act (i.turn z x) = i.turn (m.act z) (m.e*x) := by
  cases i <;> simp only [turn,m.act_rotor,mul_zero]

include h

theorem zero : i.turn z 0 = z := by cases i <;> exact h.rotor_zero

theorem add (x y) : i.turn z (x+y) = i.turn (i.turn z x) y := by
  cases i <;> simp only [turn,h.rotor_add,add_zero]

theorem comm (j : Axis) (x y) :
    i.turn (j.turn z y) x = j.turn (i.turn z x) y := by
  cases i <;> cases j <;> simp only [turn,h.rotor_add,add_comm]

theorem axial_eq (x) : axial.turn z x = z + TS.slide 0 x := by
  have e := z.rotor_lon 0 0 x
  rw [zero_add,h.rotor_zero] at e
  exact e

theorem slope [ArcTheory] [ElemTheory] (x) :
    HasDifZ (i.turn z) x 1 (i.vec (i.turn z x)) := by
  cases i
  · exact h.rotor_flow 0 x
  · have k := ((HasDifZ.const 0).pair (HasDifZ.id (x := x) (v := 1))).comp (h.holAt_rotor _)
    rw [h.difZ_rotor, zero_smul, one_smul, zero_add] at k
    exact k

end Axis
end Tor
open Tor

theorem Booth.Thick.turn {b : Booth K} {e j z} (h : b.Thick e false j z)
    (i : Axis) (t) : b.Thick e false j (i.turn z t) := by
  cases i <;> exact h.rotor ..

namespace Tor

/-- Invariance under a full turn (longitude period). -/
abbrev Seam (S : Set (TS K)) (f : TS K → K) : Prop :=
  (Motion.shift 0 lap).Law S 1 f

/-- Invariance under the full circle action. -/
def Axis.Invariant (i : Axis) (S : Set (TS K)) (f : TS K → K) : Prop :=
  ∀ ⦃z⦄, z ∈ S → ∀ t, f (i.turn z t) = f z

namespace Seam

theorem lap_turn {b : Booth K} {e j z f} (h : Seam (Set.ofPred (b.Thick e false j)) f)
    (hz : b.Thick e false j z) (i : Axis) : f (i.turn z lap) = f z := by
  cases i with
  | axial =>
    rw [Axis.axial_eq hz.crown]
    exact shift_law.mp h hz (hz.drift (TS.slide_drift ..))
  | round =>
    have s := hz.turn .round lap
    have k := shift_law.mp h s (s.drift (TS.slide_drift ..))
    have p := z.rotor_period 0 0 IntK.one
    rw [one_mul, zero_add, hz.crown.rotor_zero] at p
    have n : TS.slide 0 (-lap) = -TS.slide 0 lap :=
      let a := (neg_zero (G := K)).symm
      TS.same a rfl a a a a a
    change _ = z + TS.slide 0 (-lap) at p
    rw [n] at p
    rw [← k, Axis.turn, lap, p,
      show 2*K.pi = lap from rfl, neg_add_cancel_right]

end Seam

namespace Axis

def conv (i : Axis) (k : K → K) (f : TS K → K) (z : TS K) : K :=
  Bowl.apply k (fun t => f (i.turn z t))

variable (i : Axis) {k : K → K} {f g : TS K → K} {z : TS K}

theorem level (h : TS.Level f) : TS.Level (i.conv k f) := by
  intro x
  refine Bowl.cong fun t _ => ?_
  rw [← foot,h]

variable {b : Booth K} {e : K} {j : Booth.Span}
local notation "S" => Set.ofPred (b.Thick e false j)

theorem conv_line {a : K} {h : TS K → K}
    (r : ∀ z ∈ S, h z = f z + a*g z) (hz : b.Thick e false j z) :
    i.conv k h z = i.conv k f z + a * i.conv k g z :=
  Bowl.congr_line fun _ _ => r _ (hz.turn ..)

theorem Invariant.conv {j' : Axis} (h : j'.Invariant S f) :
    j'.Invariant S (i.conv k f) := by
  intro z hz t
  change b.Thick e false j z at hz
  exact Bowl.cong fun _ _ => by rw [i.comm hz.crown,h (hz.turn ..)]

theorem relates_plus {m : Motion} (s : m.e = 1) {a : K}
    (r : ∀ z ∈ S, m.act z ∈ S → f (m.act z) = a * g z)
    (hz : b.Thick e false j z) (hw : b.Thick e false j (m.act z)) :
    i.conv k f (m.act z) = a * i.conv k g z := by
  refine Bowl.congr_mul a (fun t _ => ?_)
  have d := i.act m z t
  rw [s,one_mul] at d
  rw [← d,r _ (hz.turn ..) (d.symm ▸ hw.turn i t),mul_left_comm]

theorem law_plus {m : Motion} (s : m.e = 1) {a : K} (h : m.Law S a f) :
    m.Law S a (i.conv k f) :=
  fun _ x y => i.relates_plus s (fun _ a b => h a b) x y

theorem relates_minus [IntegrationTheory] {m : Motion} (s : m.e = -1)
    {l : K → K} {a d : K}
    (mild : Bowl.Mild k) (neg : ∀ t ∈ circle.set, k (lap-t) = d * l t)
    (w : Seam S f) (r : ∀ z ∈ S, m.act z ∈ S → f (m.act z) = a * g z)
    (hz : b.Thick e false j z) (hw : b.Thick e false j (m.act z))
    (u : LiftsOn (fun t => f (i.turn (m.act z) t)) circle.set) :
    i.conv k f (m.act z) = (d*a) * i.conv l g z := by
  refine Bowl.congr_reverse_mul (d*a) mild u fun t ht => ?_
  have p := i.act m z t
  rw [s,neg_one_mul] at p
  rw [neg t ht, sub_eq_neg_add, i.add hw.crown,
    Seam.lap_turn w (hw.turn ..), ← p,
    r _ (hz.turn ..) (p.symm ▸ hw.turn i (-t)),mul_mul_mul_comm]

end Axis

/-! ## Kernel operators on a window -/

namespace Desk

variable (D : Desk) {j : Booth.Span}
variable [ArcTheory] [ElemTheory] {p : ℝ} {f : TS K → K} {k : K → K}

theorem turn {A A' : Type} [Reps A A'] {P : Pad A} {z : A → TS K} {t : A → K}
    (i : Axis) (m : P.Map (D.pool false j) z) (n : Light P D.w t) :
    P.Map (D.pool false j) (fun x => i.turn (z x) (t x)) := by
  have g {x y} := (D.fee.comp m).rotor (j := x) (k := y)
     D.rates (fun _ hx => D.crown (m.maps hx))
  have s : MapsTo (fun x => i.turn (z x) (t x)) P.s (D.pool false j).s :=
    fun _ hx => Booth.Thick.turn (m.maps hx) ..
  cases i
  · exact (g n (.const 0)).map s
  · exact (g (.const 0) (n.mono D.rates.lon)).map s

theorem track (h : Fringe (D.pool false j) p f) (i : Axis)
    {z} (x : D.At false j z) :
    Fringe (Mesh.disc D.w univ).pad p (fun t => f (i.turn z t)) :=
  h.comp (D.turn i (.const x) Light.id)

variable [IntegrationTheory] [GenericTheory]

theorem conv (h : Fringe (D.pool false j) p f) (i : Axis) (m : Bowl.Mild k) :
    Fringe (D.pool false j) p (i.conv k f) :=
  have a : Light (Pad.loose circle.set) D.w (fun t => t) :=
    Light.id.comp (.loose .id (mapsTo_univ ..))
  Bowl.through m (h.comp (D.turn i .left (a.comp .right)))

variable (h : Fringe (D.pool false j) p f) (i : Axis)
include h

open Tor.Bowl

theorem slope {l a} (m : Mild k) (n : Mild l)
    (d : ∀ t ∈ circle.set, HasDifZ k t 1 (a*l t))
    (e : Seam (D.pool false j).s f)
    {z} (x : D.At false j z) :
    a*i.conv l f z + difZ (i.conv k f) z (i.vec z) = (k lap-k 0)*f z := by
  have c := D.crown x
  have g := D.track h i x
  have t := i.slope c 0
  rw [i.zero c] at t
  have q := (D.conv h i m).holAt D.cozy x
  have r := t.comp (by rw [i.zero c]; exact q : HolAt (i.conv k f) _)
  rw [i.zero c] at r
  rw [← r.difZ]
  have v := parts_shift m n d g (by rw [i.zero c]; exact Seam.lap_turn e x i)
  simp only [i.add c, i.zero c] at v
  exact v

theorem slope_primitive (e : Seam (D.pool false j).s f)
    {z} (x : D.At false j z) :
    difZ (i.conv primitive f) z (i.vec z) = -f z + i.conv avg f z := by
  have v := D.slope h i mild_primitive mild_avg (a := -1)
    (fun t _ => by rw [neg_one_mul]; exact primitive_slope t) e x
  rw [primitive_bc] at v
  karith [v]

theorem slope_wave {σ} (s : σ^2 = 1) (e : Seam (D.pool false j).s f)
    {z} (x : D.At false j z) :
    difZ (i.conv (wave σ) f) z (i.vec z) =
      -f z - σ*i.conv (wave σ) f z := by
  have v := D.slope h i (mild_wave s) (mild_wave s) (fun _ => wave_slope s) e x
  rw [wave_bc s] at v
  karith [v]

theorem slope_avg (e : Seam (D.pool false j).s f)
    {z} (x : D.At false j z) :
    difZ (i.conv avg f) z (i.vec z) = 0 := by
  have v := D.slope h i mild_avg mild_avg (a := 0)
    (fun _ _ => by rw [zero_mul]; exact .const _) e x
  rw [zero_mul,zero_add,show avg lap = avg 0 from rfl,sub_self,zero_mul] at v
  exact v

omit [GenericTheory] in
theorem invariant (k : ∀ z, D.At false j z → difZ f z (i.vec z) = 0) :
    i.Invariant (D.pool false j).s f := by
  intro z x t
  have c := D.crown x
  have v := integralZ_eq_sub (a := 0) (b := t) ((D.track h i x).lift.mono (subset_univ _))
    (LiftsOn.const (0:K)) (fun u _ =>
      ((i.slope c u).comp (h.holAt D.cozy (Booth.Thick.turn x i u))).congr_value
        (k _ (Booth.Thick.turn x i u)))
  rw [integralZ_zero,i.zero c] at v
  exact sub_eq_zero.mp v.symm

theorem avg_invariant (e : Seam (D.pool false j).s f) :
    i.Invariant (D.pool false j).s (i.conv avg f) :=
  D.invariant (D.conv h i mild_avg) i (fun _ => D.slope_avg h i e)

variable {m : Motion} {a : K}

omit [GenericTheory] in
theorem avg_law (e : Seam (D.pool false j).s f) (w : m.Law (D.pool false j).s a f) :
    m.Law (D.pool false j).s a (i.conv avg f) := by
  rcases m.e_or with s|s
  · exact i.law_plus s w
  intro z x y
  have v := i.relates_minus s mild_avg (d := 1) (l := avg) (fun _ _ => (one_mul _).symm)
    e (fun _ a b => w a b) x y ((D.track h i y).lift.mono (subset_univ _))
  rwa [one_mul] at v

omit [GenericTheory] in
theorem primitive_law (e : Seam (D.pool false j).s f) (w : m.Law (D.pool false j).s a f) :
    m.Law (D.pool false j).s (a*m.e) (i.conv primitive f) := by
  rcases m.e_or with s|s
  · rw [s,mul_one]; exact i.law_plus s w
  rw [mul_comm,s]
  intro z x y
  exact i.relates_minus s mild_primitive (fun _ _ => by rw [primitive_reverse,neg_one_mul])
    e (fun _ a b => w a b) x y ((D.track h i y).lift.mono (subset_univ _))

end Desk
end Tor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
