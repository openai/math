module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drain

/-!
# Gauge change of a whole triad

Apply the straightening lemma successively, gauging all coefficients
of a triad of variations. Only one leg is involved here.

We work on the actual family of samples, keeping prescribed orders,
prices, grades, supports. The Einstein equation coefficients (even
the cubic one) do not change: gauge changes see only strictly lower
terms, which vanish in the collar where we operate.

First a little algebra of the Einstein variations and gauge action on
signals. Then we put together our conditions on a `Suite` (three
first, three second and one cubic coefficient), culminating in a lemma
straightening it: the contractions against T go up to high order.

Finally we study the stress (the cubic Einstein coefficient of the
straightened suite, minus its linear part). In particular:

* `Suite.Good.fix`: adjusting a suite and preserving many properties
* `Suite.Good.chimes_stress`: grade, etc. of the cubic stress
* `Suite.Adjusts.div`: preserving its divergence
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped FastAdd
section

open ZoomCalc

variable [Zoom]

open Filter WAction
open scoped Matrix

variable {d : Day}
variable {p : Packet d} {j : K} {x : KV 4}

/-! ## Einstein variations -/

abbrev Part (d : Day) := Signal d Form

/- The background score; its compact Einstein metric residual and the
first three derivatives of the residual at the score. -/

def score (d : Day) : Part d := fun _ _ => sheet d
def e0 (d : Day) : Part d := fun _ _ => B omega (sheet d)
def e1 (u : Part d) : Part d := fun p j => dB omega (sheet d) (u p j)
def e2 (u v : Part d) : Part d := fun p j => d2B omega (sheet d) (u p j) (v p j)
def e3 (u v w : Part d) : Part d := fun p j => d3B omega (sheet d) (u p j) (v p j) (w p j)

def Plays (u : Part d) : Prop :=
  ∀ ⦃p : Packet d⦄ ⦃j x⦄, j ∈ p.S.set → x ∈ stage d → SymAt (u p j) x

def Unison (u v : Part d) : Prop :=
  ∀ ⦃p : Packet d⦄ ⦃j x⦄, j ∈ p.S.set → x ∈ stage d → u p j x = v p j x

def YardNull (u : Part d) : Prop :=
  ∀ ⦃p : Packet d⦄ ⦃j x⦄, j ∈ p.S.set → x ∈ Yard → u p j x = 0

structure Bedrock (d : Day) : Prop where
  metric (p : Packet d) {x} : x ∈ stage d → EE.Spot.IsMetricAt (sheet d) x
  vac : YardNull (e0 d)
  inverse : Rings (d := d) 0 0 0 0 (fun _ _ x => (sheet d x)⁻¹)

variable {u v w u' v' : Part d}

namespace Unison

theorem self : Unison u u := fun _ _ _ _ _ => rfl

theorem symm (h : Unison u v) : Unison v u := fun _ _ _ a b => (h a b).symm

theorem trans (h : Unison u v) (k : Unison v w) : Unison u w :=
  fun _ _ _ a b => (h a b).trans (k a b)

theorem add (h : Unison u v) (k : Unison u' v') : Unison (u+u') (v+v') :=
  fun _ _ _ a b => congrArg₂ (· + ·) (h a b) (k a b)

theorem drop (k : Unison w 0) (h : u = v+w) : Unison u v := by
  simpa only [h, add_zero] using (self (u := v)).add k

theorem yardNull (h : Unison u v) (k : YardNull v) : YardNull u :=
  fun _ _ _ a b => (h a (yard_subset_ice b)).trans (k a b)

end Unison

theorem e2_comm (u v : Part d) : e2 u v = e2 v u :=
  funext fun p => funext fun j => d2T_comm .ein omega 0 (sheet d) (u p j) (v p j)

theorem e3_rot (u v w : Part d) : e3 u v w = e3 v w u :=
  funext fun p => funext fun j =>
    (d3T_comm12 .ein omega 0 (sheet d) (u p j) (v p j) (w p j)).trans (d3T_comm23 ..)

section
variable [Cal.ZoomTheory]

theorem e1_add (a : Plays u) (b : Plays v) : Unison (e1 (u+v)) (e1 u + e1 v) :=
  fun _ _ _ hj hx => (dB_slot omega (sheet d) _).add (a hj hx).nice (b hj hx).nice

theorem e2_add (a : Plays u) (b : Plays v) (w) : Unison (e2 (u+v) w) (e2 u w + e2 v w) :=
  fun p j _ hj hx => (d2B_slot1 omega (sheet d) _ (w p j)).add (a hj hx).nice (b hj hx).nice

theorem e2_add_right (w) (a : Plays u) (b : Plays v) : Unison (e2 w (u+v)) (e2 w u + e2 w v) := by
  rw [e2_comm, e2_comm w u, e2_comm w v]
  exact e2_add a b _

theorem e3_add (a : Plays u) (b : Plays v) (w y) :
    Unison (e3 (u+v) w y) (e3 u w y + e3 v w y) :=
  fun p j _ hj hx =>
    (d3B_slot1 omega (sheet d) _ (w p j) (y p j)).add (a hj hx).nice (b hj hx).nice

theorem Plays.zero : Plays (0 : Part d) :=
  fun _ _ _ _ _ => ⟨fun _ _ => Cal.nice_const 0, Eventually.of_forall fun _ => rfl⟩

theorem Plays.add (a : Plays u) (b : Plays v) : Plays (u+v) :=
  fun _ _ _ hj hx => (a hj hx).add (b hj hx)

end

theorem Plays.hol (a : Plays u) (hj : j ∈ p.S.set) (hx : x ∈ stage d) :
    HolAt (u p j) x := Cal.niceM_zoom.mp (a hj hx).nice

theorem Bedrock.score (g : Bedrock d) : Plays (score d) :=
  fun p _ _ _ hx => .of_metric (g.metric p hx)

section
variable [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory]

theorem Unison.of_interior (a : Plays u) (b : Plays v)
    (h : ∀ (p : Packet d) j, j ∈ p.S.set → ∀ x ∈ stage d, omega x ≠ 0 → u p j x = v p j x) :
    Unison u v := by
  intro p j x hj hx
  refine p.beltIce.cancel_omega wallFee_pos hx (a.hol hj hx) (b.hol hj hx)
    (Eventually.mono (stage_near p hx) ?_)
  intro y hy
  by_cases hz : omega y = 0
  · rw [hz, zero_smul, zero_smul]
  · rw [h p j hj y hy hz]

theorem Packet.nice_omega (p : Packet d) (hx : x ∈ stage d) : Cal.nice omega x :=
  p.beltIce.fringe_omega.holAt p.beltIce.cozy hx

variable [Cal.ZoomTheory] [WAction.Theory]

theorem Bedrock.reg (g : Bedrock d) (p : Packet d) (hx : x ∈ stage d) :
    Regular omega (sheet d) x :=
  WAction.Theory.regular (Fintype.card_fin _) (p.nice_omega hx) (g.metric p hx)

theorem Bedrock.e1 (g : Bedrock d) (hu : Plays u) : Plays (e1 u) :=
  fun p _ _ hj hx => let m := g.metric p hx
    ⟨nice_dB (p.nice_omega hx) m.nice m.det_ne (hu hj hx).nice,
     Eventually.mono (stage_near p hx) fun _ hy =>
       (g.reg p hy).symm_dT .ein 0 (hu hj hy)⟩

theorem Bedrock.e2 (g : Bedrock d) (hu : Plays u) (hv : Plays v) :
    Plays (e2 u v) :=
  fun p _ _ hj hx => let m := g.metric p hx
    ⟨nice_d2B (p.nice_omega hx) m.nice m.det_ne (hu hj hx).nice (hv hj hx).nice,
     Eventually.mono (stage_near p hx) fun _ hy =>
       (g.reg p hy).symm_d2T .ein 0 (hu hj hy) (hv hj hy)⟩

theorem Bedrock.e3 (g : Bedrock d) (hu : Plays u) (hv : Plays v) (hw : Plays w) :
    Plays (e3 u v w) :=
  fun p _ _ hj hx => let m := g.metric p hx
    ⟨nice_d3B (p.nice_omega hx) m.nice m.det_ne
       (hu hj hx).nice (hv hj hx).nice (hw hj hx).nice,
     Eventually.mono (stage_near p hx) fun _ hy =>
       (g.reg p hy).symm_d3T .ein 0 (hu hj hy) (hv hj hy) (hw hj hy)⟩

end

/-! ## Lie action on the coefficients -/

section
variable {X : KV 4 → Note} {a : KV 4 → KC} {h k : KV 4 → Form}

theorem wLie_zero_right (hx : h =ᶠ[nhdsZ x] 0) :
    wLie .ric X a h x = 0 := by
  have hd i j k : Cal.D i (fun y => h y j k) x = 0 :=
    (difZ_congr (g := fun _ => 0) (hx.mono fun _ hy => congrArg (fun u : Form => u j k) hy) _).trans
      (difZ_const ..)
  obtain ⟨_, hx⟩ := hx
  have e : h x = 0 := hx mem_disc_self
  ext i k : 1
  simp only [wLie_eq, e, hd, mul_zero, add_zero, Finset.sum_const_zero,
    sub_zero, Matrix.zero_apply]

theorem wLie_add_right [Cal.ZoomTheory] (hh : Cal.niceM h x) (hk : Cal.niceM k x) :
    wLie .ric X a (h+k) x = wLie .ric X a h x + wLie .ric X a k x := by
  ext i l : 1
  simp only [Matrix.add_apply, wLie_eq, Pi.add_apply,
    Cal.D_add (hh _ _) (hk _ _), mul_add, Finset.sum_add_distrib]
  abel

theorem zero_vol [Cal.ZoomTheory] : EE.Spot.IsVolumeAt h 0 x := by
  refine ⟨Cal.nice_const _, Eventually.of_forall fun y i => ?_⟩
  rw [EE.linVol, Pi.zero_apply, mul_zero, zero_mul]
  exact Cal.D_const i 0

end

def lit (d : Day) (s : Bool) : Mask d :=
  fun p => Probe.Window d p.m.chord {s}

/-- Mask used for gauges: in this leg's window and in the collar. -/
def patch (d : Day) (s : Bool) : Mask d :=
  fun p x => lit d s p x ∧ x ∈ Yard

theorem yard_near [SpoolTheory] (hx : x ∈ Yard) : Yard ∈ nhdsZ x :=
  mem_of_superset (raw_yard.nhds hx) (raw_yard.sub hx)

variable {s : Bool} {φ ψ : Signal d K} {D : Drive d}

namespace Drives

variable {m q : ℤ} {c : ℝ} (b : Drives (patch d s) φ m q c D)
include b
variable [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory]

theorem act_zero (h : YardNull u) : Unison (D.act u) 0 := by
  intro p j x hj hx
  by_cases k : patch d s p x
  · exact wLie_zero_right (Eventually.mono (yard_near k.2) fun _ hy => h hj hy)
  · exact b.keeps_act u hj hx k

variable [Cal.ZoomTheory]

theorem plays_act (h : Plays u) : Plays (D.act u) :=
  fun _ _ _ hj hx => (h hj hx).wLie _
    (Cal.niceV_zoom.mpr (b.x.holAt b.tone hj hx)) (b.a.holAt b.tone hj hx)

theorem plays_shift (g : Bedrock d) : Plays D.shift :=
  b.plays_act g.score

variable [WAction.Theory]

theorem motion (g : Bedrock d) (hj : j ∈ p.S.set) (hx : x ∈ stage d) (hn : omega x ≠ 0) :
    MotionLaws omega 0 (sheet d) x (D.X p j) (D.a p j) :=
  (WAction.Theory.interior (Fintype.card_fin _) (p.nice_omega hx) (g.metric p hx) hn).motion
    zero_vol (Cal.niceV_zoom.mpr (b.x.holAt b.tone hj hx)) (b.a.holAt b.tone hj hx)
    (Eventually.mono (stage_near p hx) fun _ hy => b.eqn hj hy)

/-!
How gauge terms drop out.

Apply covariance (`motion`) away from the wall, use that drives
annihilate fields vanishing on the collar, and extend through the wall.
-/
theorem shift1 (g : Bedrock d) : Unison (e1 D.shift) 0 :=
  .of_interior (g.e1 (b.plays_shift g)) .zero fun _ _ hj _ hx hn =>
    ((b.motion g hj hx hn).lie_T .ein).symm.trans (b.act_zero g.vac hj hx)

theorem shift2 (g : Bedrock d) (h : Plays u) (n : YardNull (e1 u)) :
    Unison (e2 D.shift u + e1 (D.act u)) 0 :=
  .of_interior ((g.e2 (b.plays_shift g) h).add (g.e1 (b.plays_act h))) .zero
    fun _ _ hj _ hx hn =>
      ((b.motion g hj hx hn).lie_dT .ein (h hj hx)).symm.trans (b.act_zero n hj hx)

theorem shift3 (g : Bedrock d) (h : Plays u) (k : Plays v) (l : Plays w)
    (n : YardNull (e1 w + e2 u v)) :
    Unison (e2 D.shift w + e1 (D.act w) +
      (e3 D.shift u v + e2 (D.act u) v + e2 u (D.act v))) 0 := by
  have s := b.plays_shift g
  refine .of_interior (.add ((g.e2 s l).add (g.e1 (b.plays_act l)))
    (.add ((g.e3 s h k).add (g.e2 (b.plays_act h) k)) (g.e2 h (b.plays_act k)))) .zero ?_
  intro p j hj x hx hn
  have m := b.motion g hj hx hn
  exact (congrArg₂ (· + ·)
      (m.lie_dT .ein (l hj hx)).symm (m.lie_d2T .ein (h hj hx) (k hj hx)).symm).trans
    ((wLie_add_right (g.e1 l hj hx).nice (g.e2 h k hj hx).nice).symm.trans (b.act_zero n hj hx))

end Drives

/-! ## Parts of given leg, phase and degree -/

def fee (d : Day) (n : ℤ) : ℝ := n * (-2 * d.tickCost)

structure Tuned (s : Bool) (φ : Signal d K) (n : ℤ) (u : Part d) : Prop where
  plays : Plays u
  rings : Rings φ (-100*n) (2*n) (fee d n) u
  kept : Kept (lit d s) u
  tap : Kept (patch d s) (tap u)

abbrev Action (s : Bool) (φ : Signal d K) (n : ℤ) (D : Drive d) :=
  Drives (patch d s) φ (-100*n) (2*n) (fee d n) D

def Straight (φ : Signal d K) (n : ℤ) (u : Part d) :=
  Rings φ (2*n) (2*n) (fee d n) (tap u)

theorem tap_add : tap (u+v) = tap u + tap v :=
  funext fun _ => funext fun _ => funext fun _ => Matrix.add_mulVec ..

namespace Tuned

variable {m n : ℤ}

theorem localPart (a : Plays u)
    (r : Rings φ (-100*n) (2*n) (fee d n) u) (k : Kept (patch d s) u) :
    Tuned s φ n u :=
  ⟨a, r, k.mono (fun _ _ h => h.1), k.tap⟩

variable [Cal.ZoomTheory]

theorem zero : Tuned s φ n 0 := localPart .zero Rings.zero .zero

theorem add (h : Tuned s φ n u) (k : Tuned s φ n v) : Tuned s φ n (u+v) :=
  ⟨h.plays.add k.plays, h.rings.add k.rings, h.kept.add k.kept,
    by rw [tap_add]; exact h.tap.add k.tap⟩

variable [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory]

theorem shifted (h : Tuned s φ n u) (b : Action s φ n D) (g : Bedrock d) :
    Tuned s φ n (u + D.shift) :=
  h.add (localPart (b.plays_shift g) b.shift b.keeps_shift)

theorem acted (h : Tuned s ψ n u) (b : Action s φ m D) (t : Tone ψ)
    {θ} (eq : φ+ψ = θ) :
    Tuned s θ (m+n) (D.act u) := by
  refine localPart (b.plays_act h.plays) ?_ (b.keeps_act u)
  rw [mul_add, mul_add, fee, Int.cast_add, add_mul, ← eq]
  exact b.act h.rings t

omit [Cal.ZoomTheory] in
theorem straighten [IntegrationTheory] [GenericTheory]
    (h : Tuned s φ n u) (w : Wind (patch d s) φ) :
    ∃ D, Action s φ n D ∧ Straight φ n (u + D.shift) :=
  let ⟨_, b, t⟩ := w.straighten h.rings.tap h.tap
  ⟨_, b, by rw [Straight, tap_add]; exact t⟩

end Tuned

def φ1 (d : Day) (s : Bool) (i : Fin 3) : Signal d K :=
  fun p => p.legPhase i s

def φ2 (d : Day) (s : Bool) (i : Fin 3) :=
  φ1 d s (i+1) + φ1 d s (i+2)

def φ3 (d : Day) (s : Bool) : Signal d K :=
  fun p _ => p.total s

structure Tuning (d : Day) (s : Bool) : Prop extends Bedrock d where
  first (i) : Wind (patch d s) (φ1 d s i)
  second (i) : Wind (patch d s) (φ2 d s i)

theorem φ12 [Catalyst.Theory] (i) : φ1 d s i + φ2 d s i = φ3 d s := by
  funext p j x
  have h := p.sum_legPhase s j x
  rw [Word.cyc _ i] at h
  exact h

/-! ## Suites -/

/-- A tuple of first/second/third variations for three leaf inputs.
The v parts are indexed by the *missing* leaf. -/
structure Suite (d : Day) where
  u : Fin 3 → Part d
  v : Fin 3 → Part d
  c : Part d

namespace Suite

variable (A : Suite d)

/-- First Einstein coefficient. -/
def E1 (i) := e1 (A.u i)

/-- Second Einstein coefficient. -/
def E2 (i) := e1 (A.v i) + e2 (A.u (i+1)) (A.u (i+2))

/-- Cubic Einstein coefficient minus its linear part. -/
def stress := e3 (A.u 0) (A.u 1) (A.u 2) + ∑ i, e2 (A.u i) (A.v i)

/-- Third Einstein coefficient. -/
def E3 := e1 A.c + A.stress

attribute [local irreducible] e1 e2 e3 Drive.act Drive.shift

theorem stress_rot (i) : A.stress =
    e3 (A.u i) (A.u (i+1)) (A.u (i+2)) +
    (e2 (A.u i) (A.v i) + (e2 (A.u (i+1)) (A.v (i+1)) + e2 (A.u (i+2)) (A.v (i+2)))) := by
  rw [stress, Word.cyc _ i]
  refine congrArg₂ (· + ·) ?_ rfl
  fin_cases i
  · rfl
  · exact e3_rot ..
  · exact (e3_rot ..).symm

/-- Our invariant through gauge change. -/
structure Good (s : Bool) (A : Suite d) : Prop where
  first (i) : Tuned s (φ1 d s i) 1 (A.u i)
  second (i) : Tuned s (φ2 d s i) 2 (A.v i)
  third : Tuned s (φ3 d s) 3 A.c
  patch : Kept (patch d s) A.c
  null1 (i) : YardNull (A.E1 i)
  null2 (i) : YardNull (A.E2 i)

def Straight1 (s : Bool) (A : Suite d) (i) := Straight (φ1 d s i) 1 (A.u i)
def Straight2 (s : Bool) (A : Suite d) (i) := Straight (φ2 d s i) 2 (A.v i)

structure Fixed (s : Bool) (A : Suite d) : Prop extends Good s A where
  straight1 (i) : Straight1 s A i
  straight2 (i) : Straight2 s A i

/-- What we preserve between suites. -/
structure Adjusts (s : Bool) (A B : Suite d) : Prop where
  drive (i) : ∃ D, Action s (φ1 d s i) 1 D ∧ Unison (B.u i) (A.u i + D.shift)
  off2 (i) : Kept (patch d s) (B.v i - A.v i)
  e1 (i) : Unison (B.E1 i) (A.E1 i)
  e2 (i) : Unison (B.E2 i) (A.E2 i)
  e3 : Unison B.E3 A.E3

private theorem drive_self (g : Tuning d s) (u : Part d) (i) :
    ∃ D, Action s (φ1 d s i) 1 D ∧ Unison u (u+D.shift) := by
  refine ⟨0, Drives.zero (g.first i).quiet (g.first i).tone, ?_⟩
  have e : (0 : Drive d).shift = 0 := by
    funext _ _ _
    rw [Drive.shift, Drive.act]
    exact wLie_zero_left (Eventually.of_forall fun _ => rfl) rfl _
  rw [e, add_zero]
  exact .self

theorem Adjusts.refl (g : Tuning d s) : Adjusts s A A :=
  ⟨fun i => drive_self g _ i, fun _ => by rw [sub_self]; exact .zero,
    fun _ => .self, fun _ => .self, .self⟩

variable {A} {B C : Suite d}

section
variable [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory]

theorem Adjusts.off1 (h : Adjusts s A B) (i) : Kept (patch d s) (B.u i - A.u i) := by
  obtain ⟨_, b, e⟩ := h.drive i
  intro _ _ _ hj hx k
  simp only [Pi.sub_apply, e hj hx, Pi.add_apply, b.keeps_shift hj hx k, add_zero, sub_self]

theorem Adjusts.trans (h : Adjusts s A B) (k : Adjusts s B C) : Adjusts s A C where
  drive i := by
    obtain ⟨D, b, t⟩ := h.drive i
    obtain ⟨E, c, e⟩ := k.drive i
    refine ⟨_, b.add c, (e.trans (t.add .self)).trans ?_⟩
    rw [add_assoc]
    refine Unison.add .self (fun _ _ _ hj hx => ?_)
    simp only [Drive.shift]
    exact (b.act_add c hj hx _).symm
  off2 i := by
    rw [← sub_add_sub_cancel (C.v i) (B.v i)]
    exact (k.off2 i).add (h.off2 i)
  e1 i := (k.e1 i).trans (h.e1 i)
  e2 i := (k.e2 i).trans (h.e2 i)
  e3 := k.e3.trans h.e3

end

/-! ## Changing one leaf -/

/-- One change at a leaf, and the induced changes at the higher degrees. -/
structure Leaf (i : Fin 3) (D : Drive d) (A B : Suite d) : Prop where
  u : B.u i = A.u i + D.shift
  same (k) : k ≠ i → B.u k = A.u k
  v : B.v i = A.v i
  next : B.v (i+1) = A.v (i+1) + D.act (A.u (i+2))
  prev : B.v (i+2) = A.v (i+2) + D.act (A.u (i+1))
  c : B.c = A.c + D.act (A.v i)

variable {i : Fin 3}

omit [Zoom] in
private theorem plusNe : i+1 ≠ i := by fin_cases i <;> decide

omit [Zoom] in
private theorem prevNe : i+2 ≠ i := by fin_cases i <;> decide

omit [Zoom] in
private theorem cycle (i k : Fin 3) : k = i ∨ k = i+1 ∨ k = i+2 := by
  revert i k; decide

private theorem makeLeaf (i) (D) (A : Suite d) : ∃ B, Leaf i D A B := by
  refine ⟨⟨fun k => if k=i then A.u i + D.shift else A.u k,
    fun k => if k=i then A.v i else
      A.v k + D.act (A.u (if k=i+1 then i+2 else i+1)),
    A.c + D.act (A.v i)⟩, ?_⟩
  have h : i+2 ≠ i+1 := by fin_cases i <;> decide
  exact ⟨ite_eq_left rfl, fun _ e => ite_eq_right e, ite_eq_left rfl,
    by simp only [plusNe, ↓reduceIte], by simp only [prevNe, h, ↓reduceIte], rfl⟩

variable [Cal.ZoomTheory] [WAction.Theory]
variable [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory]

namespace Leaf

variable (g : Tuning d s) (b : Action s (φ1 d s i) 1 D)
variable (a : Good s A) (l : Leaf i D A B)
include g b a l

theorem unison1 (k) : Unison (B.E1 k) (A.E1 k) := by
  unfold E1
  rcases eq_or_ne k i with rfl|ne
  · rw [l.u]
    exact (e1_add (a.first _).plays (b.plays_shift g.toBedrock)).trans
      ((b.shift1 g.toBedrock).drop rfl)
  · rw [l.same k ne]; exact .self

theorem unison2 (k) : Unison (B.E2 k) (A.E2 k) := by
  unfold E2
  -- Common calculation when a constituent leaf changes
  have aux (m j') :
      Unison (e1 (A.v m + D.act (A.u j')) + e2 (A.u i + D.shift) (A.u j'))
        (e1 (A.v m) + e2 (A.u i) (A.u j')) :=
    let h := (a.first j').plays
    ((e1_add (a.second m).plays (b.plays_act h)).add
      (e2_add (a.first i).plays (b.plays_shift g.toBedrock) _)).trans
        ((b.shift2 g.toBedrock h (a.null1 j')).drop (by abel))
  rcases cycle i k with e|e|e <;> subst k
  · rw [l.v, l.same _ plusNe, l.same _ prevNe]
    exact .self
  · simp only [add_assoc, Fin.reduceAdd, add_zero]
    rw [l.next, l.same _ prevNe, l.u, e2_comm, e2_comm _ (A.u i)]
    exact aux _ _
  · simp only [add_assoc, Fin.reduceAdd, add_zero]
    rw [l.prev, l.same _ plusNe, l.u]
    exact aux _ _

theorem unison3 : Unison B.E3 A.E3 := by
  let u k := (a.first k).plays
  let v k := (a.second k).plays
  let t := b.plays_shift g.toBedrock
  unfold E3
  rw [B.stress_rot i, A.stress_rot i, l.c, l.u, l.same _ plusNe, l.same _ prevNe,
    l.v, l.next, l.prev]
  -- Expand by multilinearity
  refine ((e1_add a.third.plays (b.plays_act (v _))).add
    ((e3_add (u _) t _ _).add ((e2_add (u _) t _).add
      ((e2_add_right _ (v _) (b.plays_act (u _))).add
      (e2_add_right _ (v _) (b.plays_act (u _))))))).trans ?_
  -- The change is zero by covariance
  refine (b.shift3 g.toBedrock (u _) (u _) (v _) (a.null2 i)).drop ?_
  rw [e2_comm (D.act _)]
  abel

theorem adjusts : Adjusts s A B where
  drive k := by
    rcases eq_or_ne k i with rfl|ne
    · rw [l.u]
      exact ⟨D, b, .self⟩
    · rw [l.same k ne]
      exact drive_self g _ k
  off2 k := by
    rcases cycle i k with h|h|h <;> subst k
    · rw [l.v, sub_self]; exact .zero
    · rw [l.next, add_sub_cancel_left]; exact b.keeps_act _
    · rw [l.prev, add_sub_cancel_left]; exact b.keeps_act _
  e1 := l.unison1 g b a
  e2 := l.unison2 g b a
  e3 := l.unison3 g b a

theorem good : Good s B where
  first k := by
    rcases eq_or_ne k i with rfl|ne
    · rw [l.u]; exact (a.first k).shifted b g.toBedrock
    · rw [l.same k ne]; exact a.first k
  second k := by
    rcases cycle i k with h|h|h <;> subst k
    · rw [l.v]; exact a.second i
    · rw [l.next]
      refine (a.second _).add ((a.first _).acted b (g.first _).tone ?_)
      simp only [φ2, add_assoc, Fin.reduceAdd, add_zero]
      exact add_comm ..
    · rw [l.prev]
      refine (a.second _).add ((a.first _).acted b (g.first _).tone ?_)
      simp only [φ2, add_assoc, Fin.reduceAdd, add_zero]
  third := by
    rw [l.c]
    exact a.third.add ((a.second _).acted b (g.second _).tone (φ12 i))
  patch := by rw [l.c]; exact a.patch.add (b.keeps_act _)
  null1 k := (l.unison1 g b a k).yardNull (a.null1 k)
  null2 k := (l.unison2 g b a k).yardNull (a.null2 k)

end Leaf

/-! ## Changing a pair -/

theorem change_pair (g : Tuning d s) (b : Action s (φ2 d s i) 2 D) (a : Good s A) :
    ∃ B, Adjusts s A B ∧ Good s B ∧ B.u = A.u ∧
      B.v i = A.v i + D.shift ∧ ∀ k, k ≠ i → B.v k = A.v k := by
  let B : Suite d := ⟨A.u, fun k => if k=i then A.v i + D.shift else A.v k,
    A.c + D.act (A.u i)⟩
  have bu : B.u = A.u := rfl
  have bv : B.v i = A.v i + D.shift := ite_eq_left rfl
  have same (k) (e : k ≠ i) : B.v k = A.v k := ite_eq_right e
  have bc : B.c = A.c + D.act (A.u i) := rfl
  let t := b.plays_shift g.toBedrock
  have r : Adjusts s A B := {
    drive := fun k => drive_self g _ k
    off2 := fun k => by
      rcases eq_or_ne k i with e|e
      · rw [e, bv, add_sub_cancel_left]; exact b.keeps_shift
      · rw [same _ e, sub_self]; exact .zero
    e1 := fun _ => .self
    e2 := fun k => by
      unfold E2
      rw [bu]
      refine Unison.add ?_ .self
      rcases eq_or_ne k i with e|e
      · rw [e, bv]
        exact (e1_add (a.second i).plays t).trans ((b.shift1 g.toBedrock).drop rfl)
      · rw [same _ e]; exact .self
    e3 := by
      unfold E3
      rw [B.stress_rot i, A.stress_rot i, bc, bu, bv, same _ plusNe, same _ prevNe]
      refine ((e1_add a.third.plays (b.plays_act (a.first i).plays)).add
        (.add .self ((e2_add_right _ (a.second i).plays t).add .self))).trans ?_
      refine (b.shift2 g.toBedrock (a.first i).plays (a.null1 i)).drop ?_
      rw [e2_comm D.shift]
      abel
  }
  have ok : Good s B := {
    first := a.first
    second := fun k => by
      rcases eq_or_ne k i with e|e
      · rw [e, bv]; exact (a.second i).shifted b g.toBedrock
      · rw [same _ e]; exact a.second k
    third := a.third.add
      ((a.first i).acted b (g.first i).tone ((add_comm ..).trans (φ12 i)))
    patch := a.patch.add (b.keeps_act _)
    null1 := a.null1
    null2 := fun k => (r.e2 k).yardNull (a.null2 k)
  }
  exact ⟨B, r, ok, bu, bv, same⟩

/-! ## Putting the changes together -/

variable [IntegrationTheory] [GenericTheory]

/-- Straighten a suite: by an adjustment preserving the Einstein coefficients,
we can make the contractions against T for all the single and pair terms
have high order. The single terms change only by gauge. -/
theorem Good.fix (a : Good s A) (g : Tuning d s) :
    ∃ B, Adjusts s A B ∧ Fixed s B := by
  have singles (t : Finset (Fin 3)) :
      ∃ B, Adjusts s A B ∧ Good s B ∧ ∀ i ∈ t, Straight1 s B i := by
    induction t using Finset.induction_on with
    | empty => exact ⟨A, .refl _ g, a, by simp⟩
    | @insert i t hi ih =>
      obtain ⟨B, r, ok, f⟩ := ih
      obtain ⟨D, b, h⟩ := (ok.first i).straighten (g.first i)
      obtain ⟨C, l⟩ := makeLeaf i D B
      refine ⟨C, r.trans (l.adjusts g b ok), l.good g b ok, fun k hk => ?_⟩
      unfold Straight1
      rcases eq_or_ne k i with e|e
      · rw [e, l.u]; exact h
      · rw [l.same _ e]; exact f k ((Finset.mem_insert.mp hk).resolve_left e)
  have pairs (t : Finset (Fin 3)) :
      ∃ B, Adjusts s A B ∧ Good s B ∧
        (∀ i, Straight1 s B i) ∧ ∀ i ∈ t, Straight2 s B i := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨B, r, ok, f⟩ := singles Finset.univ
      exact ⟨B, r, ok, fun i => f i (Finset.mem_univ i), by simp⟩
    | @insert i t hi ih =>
      obtain ⟨B, r, ok, f, f'⟩ := ih
      obtain ⟨D, b, h⟩ := (ok.second i).straighten (g.second i)
      obtain ⟨C, l, ok', u, v, same⟩ := change_pair g b ok
      refine ⟨C, r.trans l, ok', fun _ => ?_, fun k hk => ?_⟩
      · rw [Straight1, u]; exact f _
      · unfold Straight2
        rcases eq_or_ne k i with e|e
        · rw [e, v]; exact h
        · rw [same _ e]; exact f' k ((Finset.mem_insert.mp hk).resolve_left e)
  obtain ⟨B, r, ok, f, f'⟩ := pairs Finset.univ
  exact ⟨B, r, ok, f, fun i => f' i (Finset.mem_univ i)⟩

end Suite

end

/-!
# The cubic stress of a suite

The ringing property passes to the Einstein variations, with no
loss of *grade* thanks to the weighting by the defining function.

The main application here is to track `Suite.stress`.
-/

open ZoomCalc WAction
open scoped Matrix

variable [Zoom] {d : Day}

/-! ## Chimes: ringing, tracking the grade (and phase), not price or order -/

section
variable {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A] [SMul K A] [SMul KC A]

def Chimes (φ : Signal d K) (q : ℤ) (f : Signal d A) : Prop :=
  ∃ m c, Rings φ m q c f

theorem Rings.chimes {φ : Signal d K} {m q : ℤ} {c : ℝ} {f : Signal d A}
    (h : Rings φ m q c f) : Chimes φ q f :=
  ⟨_, _, h⟩

end

variable {φ ψ : Signal d K} {q r : ℤ}

namespace Chimes

section
variable {A A₀ : Type} [Reps A A₀] [Prices A] [Arcs A] [AddCommGroup A] [Module K A]
  [Cart A] [AddCommGroup A₀] [Module ℝ A₀] [RepsCart A A₀]
variable [Module KC A] {f g : Signal d A}

theorem add (h : Chimes φ q f) (k : Chimes φ q g) :
    Chimes φ q (fun p j x => f p j x + g p j x) :=
  let ⟨_, _, h⟩ := h
  let ⟨_, _, k⟩ := k
  ((h.mono (min_le_left ..) le_rfl (min_le_left ..)).add
    (k.mono (min_le_right ..) le_rfl (min_le_right ..))).chimes

end

theorem matrix {u : Part d}
    (h : ∀ i k, Chimes φ q (fun p j x => u p j x i k)) : Chimes φ q u := by
  choose m c h using h
  obtain ⟨n, hn⟩ := (Set.finite_range (Function.uncurry m)).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range (Function.uncurry c)).bddBelow
  exact ⟨n, b, .matrix fun i k => (h i k).mono (hn ⟨(i, k), rfl⟩) le_rfl (hb ⟨(i, k), rfl⟩)⟩

variable {u v : Signal d KC}

theorem neg (h : Chimes φ q u) : Chimes φ q (fun p j x => -u p j x) :=
  let ⟨_, _, h⟩ := h
  h.neg.chimes

theorem sub (h : Chimes φ q u) (k : Chimes φ q v) :
    Chimes φ q (fun p j x => u p j x - v p j x) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Chimes φ q u) (k : Chimes ψ r v) :
    Chimes (φ+ψ) (q+r) (fun p j x => u p j x * v p j x) :=
  let ⟨_, _, h⟩ := h
  let ⟨_, _, k⟩ := k
  (h.mul k).chimes

theorem times (h : Chimes 0 r u) (k : Chimes φ q v) {n} (e : r+q = n) :
    Chimes φ n (fun p j x => u p j x * v p j x) := by
  simpa only [zero_add, e] using h.mul k

variable [Catalyst.Theory] [SpoolTheory]

theorem congr (h : Chimes φ q u)
    (e : ∀ (p : Packet d) j, j ∈ p.S.set → ∀ x ∈ stage d, u p j x = v p j x) :
    Chimes φ q v :=
  let ⟨_, _, h⟩ := h
  (h.congr e).chimes

theorem const (a : KC) : Chimes (d := d) 0 0 (fun _ _ _ => a) := by
  obtain ⟨_, h⟩ := exists_price a
  exact (Rings.const h).chimes

theorem left (h : Chimes φ q u) (a : KC) :
    Chimes φ q (fun p j x => a * u p j x) :=
  (const a).times h (zero_add _)

variable [ArcTheory] [ElemTheory]

theorem diff (h : Chimes φ q u) (t : Tone φ) (i) :
    Chimes φ (q-2) (fun p j => Cal.D i (u p j)) :=
  let ⟨_, _, h⟩ := h
  (h.diff t (price_axis i)).chimes

end Chimes

def scalar (φ : Signal d K) (q : ℤ) : Signal d KC :=
  fun p j x => KC.wave (φ p j x) * ((p.S.a j ^ q : K) : KC)

variable {p : Packet d} {j : K}

theorem scalar_add (hj : j ∈ p.S.set) (x) :
    scalar (φ+ψ) (q+r) p j x = scalar φ q p j x * scalar ψ r p j x := by
  simp only [scalar, Pi.add_apply, KC.wave_add, zpow_add₀ (p.S.ne hj), KC.ofK_mul]
  exact mul_mul_mul_comm ..

def mute (φ : Signal d K) (q : ℤ) := scalar (-φ) (-q)

theorem mute_add (hj : j ∈ p.S.set) (x) :
    mute (φ+ψ) (q+r) p j x = mute φ q p j x * mute ψ r p j x := by
  rw [mute, neg_add, neg_add, scalar_add hj]
  rfl

variable [Catalyst.Theory] [SpoolTheory] [ArcTheory] [ElemTheory]

theorem chimes_scalar (t : Tone φ) (q) : Chimes φ q (scalar φ q) := by
  simpa only [zero_add, add_zero] using! ((Rings.wave t).mul (Rings.monomial q)).chimes

theorem Chimes.muted {u : Signal d KC} (h : Chimes φ q u) (t : Tone φ) :
    Chimes 0 0 (fun p j x => mute φ q p j x * u p j x) := by
  simpa only [neg_add_cancel] using! (chimes_scalar t.neg (-q)).mul h

theorem Chimes.unmute {u : Signal d KC} (t : Tone φ)
    (h : Chimes 0 0 (fun p j x => mute φ q p j x * u p j x)) :
    Chimes φ q u := by
  have k := (chimes_scalar t q).mul h
  rw [add_zero, add_zero] at k
  refine k.congr fun _ _ hj _ _ => ?_
  rw [← mul_assoc, mute, ← scalar_add hj, add_neg_cancel, add_neg_cancel]
  simp only [scalar, Pi.zero_apply, KC.wave_zero, zpow_zero, KC.ofK_one, one_mul]

/-! ## Passing through Einstein polynomials

Stack the data for the Einstein variation, over the coefficient ring
of functions of (packet, sample, point).

For each varying jet, we first *mute* it (remove a wave and a power).
Now all entries have `Chimes 0 0`, which transfers to the output by
polynomiality. By multilinearity this is (on samples) also the muted
Einstein variation.
-/

namespace Chimes

private abbrev Space (d : Day) := Packet d × K × KV 4

private def base (r : Space d) := data omega 0 (sheet d) r.2.2

private def jet (φ : Signal d K) (q : ℤ) (u : Part d) (r : Space d) :=
  mute φ q r.1 r.2.1 r.2.2 • wjet omega (u r.1 r.2.1) r.2.2

private def relay (d : Day) : EE.Rel (Space d → KC) KC where
  r _ f _ := Chimes 0 0 (fun p j x => f (p, j, x))
  mono h _ := h
  add := add
  mul h k := times h k (zero_add _)
  neg := neg
  zero := const 0
  one := const 1
  half := const EE.half

variable {u v w : Part d}

private theorem through_jet (h : Chimes φ q u) (t : Tone φ) :
    (relay d).jet 0 0 (Raw.stackJet (jet φ q u)) 0 := by
  have g (i k) : Chimes φ q (fun p j x => u p j x i k) :=
    let ⟨_, _, h⟩ := h; (h.entry i k).chimes
  have z := (Rings.omega (d := d)).chimes
  have dz (i) := ((rings_dz (d := d)).apply i).chimes
  constructor
  · exact fun i k => (g i k).muted t
  · exact fun i k l =>
      ((z.times ((g k l).diff t i) (show _ = q by omega)).sub
        (((dz i).left 2).times (g k l) (zero_add _))).muted t
  · intro i j k l
    let G := g k l
    let D := G.diff t
    let α := ((dz j).diff .zero i).times G (show _ = q-2 by omega)
    let β := (dz j).times (D i) (zero_add _)
    let γ := (dz i).times (D j) (zero_add _)
    let b := (z.left 2).times ((α.add β).add γ) (show _ = q by omega)
    let c := (((dz i).left 6).times (dz j) (zero_add _)).times G (zero_add _)
    have z2 : Chimes (d := d) 0 4 (fun _ _ x => (omega x : KC)^2) := by
      simp only [pow_two]; exact z.times z rfl
    let a := z2.times ((D j).diff t i) (show _ = q by omega)
    exact ((a.sub b).add c).muted t

private theorem through_base (g : Bedrock d) :
    (relay d).state 0 0 (Raw.stackState base) 0 := by
  refine ⟨?_, fun i k => (g.inverse.entry i k).chimes, Chimes.const 0⟩
  have h := through_jet (u := score d) rings_sheet.chimes .zero
  have e : jet 0 0 (score d) = fun r => (base r).1 := by
    funext r
    simp only [jet, mute, scalar, neg_zero, Pi.zero_apply, KC.wave_zero, zpow_zero,
      KC.ofK_one, one_mul, one_smul]
    rfl
  rw [e] at h
  exact h

theorem e2 (g : Bedrock d) (h : Chimes φ q u) (k : Chimes ψ r v)
    (t : Tone φ) (t' : Tone ψ) :
    Chimes (φ+ψ) (q+r) (e2 u v) := by
  have a := (relay d).d2T .ein (through_base g) (through_jet h t) (through_jet k t')
  rw [← Raw.stack_d2T] at a
  refine matrix fun i j => unmute (t.add t') (congr (a i j) ?_)
  intro p b hb x _
  simp only [Raw.stackM, Matrix.of_apply, jet]
  rw [(Raw.d2T_linear1 ..).map_smul, (Raw.d2T_linear2 ..).map_smul, ← mul_smul,
    mute_add hb]
  rfl

theorem e3 {χ : Signal d K} {m : ℤ} (g : Bedrock d)
    (h : Chimes φ q u) (k : Chimes ψ r v) (l : Chimes χ m w)
    (t : Tone φ) (t' : Tone ψ) (t'' : Tone χ) :
    Chimes (φ+(ψ+χ)) (q+(r+m)) (e3 u v w) := by
  have a := (relay d).d3T .ein (through_base g)
    (through_jet h t) (through_jet k t') (through_jet l t'')
  rw [← Raw.stack_d3T] at a
  refine matrix fun i j => unmute (t.add (t'.add t'')) (congr (a i j) ?_)
  intro p b hb x _
  simp only [Raw.stackM, Matrix.of_apply, jet]
  rw [(Raw.d3T_linear1 ..).map_smul, (Raw.d3T_linear2 ..).map_smul,
    (Raw.d3T_linear3 ..).map_smul, ← mul_smul, ← mul_smul, mul_assoc, mute_add hb, mute_add hb]
  rfl

end Chimes

namespace Suite.Good

variable {s : Bool} {A : Suite d}

theorem chimes_stress (a : Good s A) (g : Tuning d s) :
    Chimes (φ3 d s) 6 A.stress := by
  let u i := (a.first i).rings.chimes
  let t i := (g.first i).tone
  have z (i) : Chimes (φ3 d s) 6 (Laurent.e2 (A.u i) (A.v i)) := by
    rw [← φ12 i]
    exact Chimes.e2 g.toBedrock (u i) (a.second i).rings.chimes (t i) (g.second i).tone
  rw [stress_rot A 0]
  refine Chimes.add ?_ ((z _).add ((z _).add (z _)))
  rw [← φ12 0]
  exact Chimes.e3 g.toBedrock (u _) (u _) (u _) (t _) (t _) (t _)

theorem plays_stress [Cal.ZoomTheory] [WAction.Theory]
    (a : Good s A) (g : Bedrock d) : Plays A.stress := by
  let u i := (a.first i).plays
  let z i := g.e2 (u i) (a.second i).plays
  rw [stress_rot A 0]
  exact (g.e3 (u _) (u _) (u _)).add ((z _).add ((z _).add (z _)))

omit [Catalyst.Theory] [ArcTheory] [ElemTheory] in
theorem keeps_stress [Cal.ZoomTheory] (a : Good s A) (k : Quiet (lit d s)) :
    Kept (lit d s) A.stress := by
  intro p j x hj hx e
  have vanish (i) {L : (KV 4 → Form) → Form} (h : Slot x L) : L (A.u i p j) = 0 :=
    (h.congr ((a.first i).plays hj hx).nice ((a.first i).kept.germ k hj hx e)).trans h.zero
  have z (i) : e2 (A.u i) (A.v i) p j x = 0 :=
    vanish i (d2B_slot1 omega (sheet d) _ (A.v i p j))
  rw [stress_rot A 0]
  simp only [Pi.add_apply, z, add_zero]
  exact vanish 0 (d3B_slot1 omega (sheet d) _ (A.u _ p j) (A.u _ p j))

end Suite.Good

/-! ## Preservation of divergence of stress -/

variable {s : Bool} {A B : Suite d} {x : KV 4}

open Filter

namespace Suite

variable [Cal.ZoomTheory] [WAction.Theory]

theorem Good.plays_E3 (a : Good s A) (g : Bedrock d) : Plays A.E3 :=
  (g.e1 a.third.plays).add (a.plays_stress g)

theorem Good.div (a : Good s A) (g : Tuning d s)
    (hj : j ∈ p.S.set) (hx : x ∈ stage d) :
    resDiv omega (sheet d) (A.E3 p j) x = resDiv omega (sheet d) (A.stress p j) x := by
  let L := resDiv_linear omega (sheet d)
  by_cases h : Laurent.patch d s p x
  · refine (L.add (g.toBedrock.e1 a.third.plays hj hx).nice
      (a.plays_stress g.toBedrock hj hx).nice).trans ?_
    rw [add_eq_right]
    exact resDiv_dB (Fintype.card_fin _) (p.nice_omega hx) (g.metric p hx)
      (a.third.plays hj hx) (Eventually.mono (yard_near h.2) fun _ hy => g.vac hj hy)
  · let q := (g.first 0).quiet
    refine L.congr (a.plays_E3 g.toBedrock hj hx).nice
      (((q hx h).and (stage_near p hx)).mono fun y ⟨k, hy⟩ => ?_)
    let slot := dB_slot omega (sheet d) y
    have e : e1 A.c p j y = 0 :=
      (slot.congr (a.third.plays hj hy).nice (a.patch.germ q hj hy k)).trans slot.zero
    simp only [E3, Pi.add_apply, e, zero_add]

theorem Adjusts.div (h : Adjusts s A B)
    (a : Good s A) (b : Good s B) (g : Tuning d s)
    (hj : j ∈ p.S.set) (hx : x ∈ stage d) :
    resDiv omega (sheet d) (B.stress p j) x = resDiv omega (sheet d) (A.stress p j) x := by
  rw [← b.div g hj hx, ← a.div g hj hx]
  exact (resDiv_linear ..).congr (b.plays_E3 g.toBedrock hj hx).nice
    (Eventually.mono (stage_near p hx) fun _ hy => h.e3 hj hy)

end Suite

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent
