module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary.Ward
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore

/-!
# Ward propagation: echoes

Reflecting proof (ADS G-end). To pass from waves to Einstein in
the regular Yang-Mills gauge, we need to propagate the subsidiary
systems in a certain quadratic Taylor sense. We work in a tiny
analytic disc at the wall, so we have two-way uniqueness even
for fast waves. Here:

* Cauchy uniqueness for the linear through-analytic systems;
* a Taylor ideal test involving several deformation paths;
* applying this test in the differential identities of Drums, and
  propagating vanishing by that uniqueness result.

All local near a wall point. Main result: `Sweep.propagate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Filter
open scoped Matrix
open scoped FastInstances

namespace Echo

open Drums Reed Set

variable [Zoom]

abbrev FieldZ := Space → K
abbrev d (v : Space) (f : FieldZ) : FieldZ := fun x => difZ f x v

/-- Vanishing to order `k` at the wall near `o`. -/
def Order (o : Space) : ℕ → FieldZ → Prop
  | 0, f => HolAt f o
  | k+1, f => HolAt f o ∧ (∀ᶠ x in nhdsZ o, z x = 0 → f x = 0) ∧
      (∀ v, Order o k (d v f))

variable {o : Space} {f g : FieldZ} {k : ℕ}

namespace Order

theorem hol (h : Order o k f) : HolAt f o := by
  cases k
  · exact h
  · exact h.1

theorem down (h : Order o (k+1) f) : Order o k f := by
  induction k generalizing f with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,h.2.1,fun v => ih (h.2.2 v)⟩

theorem iter (h : Order o (k+1) f) (ho : z o = 0) (vs) : iterZ k f o vs = 0 := by
  induction k generalizing f with
  | zero => exact of_eventually_nhdsZ h.2.1 ho
  | succ k ih => rw [iterZ_succ']; exact ih (h.2.2 _) _

theorem zero : Order o k (fun _ => 0) := by
  induction k with
  | zero => exact HolAt.const _
  | succ k ih =>
    refine ⟨.const _, Eventually.of_forall fun _ _ => rfl, fun v => ?_⟩
    unfold d
    simpa only [difZ_const] using ih

theorem congr (h : Order o k f) (e : f =ᶠ[nhdsZ o] g) : Order o k g := by
  induction k generalizing f g with
  | zero => exact h.hol.congr e
  | succ k ih =>
    refine ⟨h.hol.congr e, ?_, fun v => ih (h.2.2 v) ?_⟩
    · filter_upwards [h.2.1, e] with x hz ex
      rwa [← ex]
    · filter_upwards [eventually_eventually_nhdsZ e] using fun x ex => difZ_congr ex v

variable [ArcTheory]

theorem add (h : Order o k f) (h' : Order o k g) : Order o k (fun x => f x + g x) := by
  induction k generalizing f g with
  | zero => exact h.hol.add h'.hol
  | succ k ih =>
    refine ⟨h.hol.add h'.hol, ?_, fun v => (ih (h.2.2 v) (h'.2.2 v)).congr ?_⟩
    · filter_upwards [h.2.1, h'.2.1] with x a b hz; rw [a hz,b hz,add_zero]
    · filter_upwards [h.hol.eventually, h'.hol.eventually] using fun x a b => (a.difZ_add b v).symm

theorem mul (h : HolAt f o) (j : Order o k g) : Order o k (fun x => f x * g x) := by
  induction k generalizing f g with
  | zero => exact h.mul j.hol
  | succ k ih =>
    refine ⟨h.mul j.hol, ?_, fun v =>
      ((ih (h.holAt_difZ_const v) j.down).add (ih h (j.2.2 v))).congr ?_⟩
    · filter_upwards [j.2.1] with x a hz; rw [a hz,mul_zero]
    · filter_upwards [h.eventually,j.hol.eventually] using fun x a b => (a.difZ_mul b v).symm

theorem neg (h : Order o k f) : Order o k (fun x => -f x) := by
  simpa only [neg_one_mul] using mul (.const (-1)) h

theorem sum {J : Type} [Fintype J] {g : Space → J → K} (h : ∀ i, Order o k (fun x => g x i)) :
    Order o k (fun x => ∑ i, g x i) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simpa using (zero (o:=o) (k:=k))
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

end Order

/-! ## Noncharacteristic hypersurface -/

abbrev n (x : Space) := -AxK.dr x

structure Rim (o : Space) (s : Kit) : Prop where
  fit : s.FitAt o
  wall : ∀ᶠ x in nhdsZ o, z x = 0 → s.g x = s.d.blank x

def box (s : Kit) (f : FieldZ) (x : Space) : K :=
  ∑ i, ∑ j, s.u x i j * d (Reed.dir i) (d (Reed.dir j) f) x

variable [ArcTheory] [Theory] [FrameTheory] {s : Kit}

namespace Rim
variable (h : Rim o s)
include h

omit [ArcTheory] in
theorem unit :
    ∀ᶠ x in nhdsZ o, z x = 0 → n x ⬝ᵥ n x = 1 ∧ s.u x *ᵥ n x = n x := by
  filter_upwards [mem_nhdsZ.mpr (Theory.fit h.fit).near, h.wall] with x hx e hz
  have a := (show s.FitAt x from hx).loc.frame
  simp only [n,neg_dotProduct,dotProduct_neg,neg_neg,a.dr_dr,Kit.u,e hz,Matrix.mulVec_neg]
  constructor
  · trivial
  · nth_rw 1 [← a.blank_dr]
    simp [Matrix.mulVec_mulVec,a.det]

omit h [Theory] in
theorem normal {x : Space} (hf : HolAt f x) (hz : z x = 0) (hu : n x ⬝ᵥ n x = 1)
    (tz : ∀ᶠ y in nhdsZ x, z y = 0 → f y = 0) (v : Space) :
    d v f x = (n x ⬝ᵥ v) * d (n x) f x := by
  have a := Silk.around_of_wall hz
  let w := v - (n x ⬝ᵥ v) • n x
  have hw : AxK.dr x ⬝ᵥ w = 0 := by
    rw [show AxK.dr x = -n x from (neg_neg _).symm, neg_dotProduct]
    simp only [w,dotProduct_sub,dotProduct_smul,hu,smul_eq_mul,mul_one,sub_self,neg_zero]
  have e : (fun y => f (Silk.retract (AxK.srad x) y)) =ᶠ[nhdsZ x] fun _ => 0 := by
    obtain ⟨p,t⟩ := mem_nhdsZ.mp tz
    filter_upwards [disc_mem_nhdsZ (x:=x) (max p 0)] with y hy
    obtain ⟨b,c⟩ := Silk.retract_mem a (le_max_right ..) hy
    exact t (disc_anti (le_max_left ..) b) (c.trans hz)
  have l := difZ_congr e w
  rw [Silk.difZ_retract a hw hf,difZ_const,hf.difZ_dir_sub,hf.difZ_dir_smul] at l
  exact sub_eq_zero.mp l

end Rim

structure Cauchy (o : Space) (f : FieldZ) : Prop where
  hol : HolAt f o
  wall : ∀ᶠ x in nhdsZ o, z x = 0 → f x = 0 ∧ d (n x) f x = 0

namespace Rim
variable (h : Rim o s)
include h

theorem data (u : Cauchy o f) :
    ∀ᶠ x in nhdsZ o, z x = 0 → ∀ v, d v f x = 0 := by
  filter_upwards [eventually_eventually_nhdsZ u.wall,h.unit,u.hol.eventually] with x e hu hf hz v
  rw [normal hf hz (hu hz).1 (e.mono fun _ t c => (t c).1), (of_eventually_nhdsZ e hz).2, mul_zero]

theorem grow (u : Cauchy o f) (t : ∀ᶠ x in nhdsZ o, z x = 0 → box s f x = 0)
    (v : Space) : Cauchy o (d v f) := by
  refine ⟨u.hol.holAt_difZ_const _, ?_⟩
  filter_upwards [eventually_eventually_nhdsZ (h.data u), t, h.unit, u.hol.eventually]
    with x e t lo hf hz
  obtain ⟨hu,hu'⟩ := lo hz
  refine ⟨of_eventually_nhdsZ e hz v, ?_⟩
  let a := d (n x) (d (n x) f) x
  have hess (v w) : d w (d v f) x = (n x ⬝ᵥ w) * (n x ⬝ᵥ v) * a := by
    have r (v w) := normal (f:=d v f) (hf.holAt_difZ_const v) hz hu
      (e.mono fun _ i b => i b v) w
    have sym : d (n x) (d v f) x = d v (d (n x) f) x := hf.difZ_comm ..
    rw [r,sym,r (n x), mul_assoc]
  have q := t hz
  simp only [box,hess, Reed.dir,dotProduct_single,mul_one] at q
  have q' : (n x ⬝ᵥ (s.u x *ᵥ n x)) * a = 0 := by
    rw [← q]
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ac_rfl
  rw [hu',hu,one_mul] at q'
  rw [hess,q',mul_zero]

omit h [Theory] [FrameTheory] in
theorem commute {x : Space} (hu : HolAt s.u x) (hf : HolAt f x) (v : Space) :
    d v (box s f) x =
      (∑ i, ∑ j, d v (fun y => s.u y i j) x * d (Reed.dir i) (d (Reed.dir j) f) x) +
      box s (d v f) x := by
  have smooth (i j) : HolAt (fun y => s.u y i j) x := (hu.apply i).apply j
  have twice (w b) : HolAt (d w (d b f)) x := (hf.holAt_difZ_const _).holAt_difZ_const _
  have move (w b) : difZ (d w (d b f)) x v = d w (d b (d v f)) x := by
    have holb : HolAt (d b f) x := hf.holAt_difZ_const _
    refine (holb.difZ_comm v w).trans (difZ_congr ?_ w)
    exact hf.eventually.mono fun _ e => e.difZ_comm ..
  change difZ (box s f) x v = _
  unfold box
  simp only [← Finset.sum_add_distrib]
  rw [HolAt.difZ_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [HolAt.difZ_sum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [(smooth i j).difZ_mul (twice _ _), move]
    · exact fun j _ => (smooth i j).mul (twice ..)
  · exact fun i _ => .sum fun j _ => (smooth i j).mul (twice ..)

theorem start (u : Cauchy o f) : Order o 2 f :=
  ⟨u.hol, u.wall.mono (fun _ e b => (e b).1),
    fun v => ⟨u.hol.holAt_difZ_const v,(h.data u).mono (fun _ e b => e b v),
      fun w => (u.hol.holAt_difZ_const v).holAt_difZ_const w⟩⟩

/-- Zero Cauchy data and forcing to order k yields vanishing to order k+2. -/
theorem gain (u : Cauchy o f) (t : Order o k (box s f)) : Order o (k+2) f := by
  induction k generalizing f with
  | zero => exact h.start u
  | succ k ih =>
    have lo := ih u t.down
    refine ⟨lo.1,lo.2.1,fun v => ih (h.grow u t.2.1 v) ?_⟩
    have hu := (Theory.fit h.fit).u
    have rem : Order o k (fun x =>
        ∑ i, ∑ j, d v (fun y => s.u y i j) x * d (Reed.dir i) (d (Reed.dir j) f) x) :=
      .sum fun i => .sum fun j => Order.mul (((hu.apply i).apply j).holAt_difZ_const v)
        ((lo.2.2 _).2.2 _)
    refine (rem.neg.add (t.2.2 v)).congr ?_
    filter_upwards [hu.eventually,u.hol.eventually] with x hu hf
    rw [commute hu hf, neg_add_cancel_left]

end Rim

/-! ## Uniqueness for the system -/

variable {J : Type} [Fintype J]

theorem vanish (h : Rim o s) (ho : z o = 0)
    {c : Coeff J} (pc : c.Polynomial) {v : J → FieldZ}
    (eqn : ∀ i, ∀ᶠ x in nhdsZ o, c.op s v i x = 0)
    (data : ∀ i, Cauchy o (v i))
    (i : J) : ∀ᶠ x in nhdsZ o, v i x = 0 := by
  have pl := Theory.fit h.fit
  have it (k : ℕ) (i) : Order o (k+1) (v i) := by
    induction k generalizing i with
    | zero => exact (h.start (data i)).down
    | succ k ih =>
      apply h.gain (data i)
      have a : Order o k (fun x => ∑ b, ∑ l, c.first s b i l x * Cal.D b (v l) x) :=
        .sum fun b => .sum fun l => Order.mul (pl.poly (pc.first ..)) ((ih l).2.2 _)
      have b : Order o k (fun x => ∑ l, c.zero s i l x * v l x) :=
        .sum fun l => Order.mul (pl.poly (pc.zero ..)) (ih l).down
      refine (a.add b).neg.congr ((eqn i).mono fun x e => ?_)
      simp only [Coeff.op,finsum_eq_sum_of_fintype] at e
      exact neg_eq_of_add_eq_zero_left ((add_assoc ..).symm.trans e)
  obtain ⟨r,holo⟩ := (data i).hol
  refine mem_nhdsZ.mpr ⟨r, holo.eqOn_disc_of_iterZ (.const 0) ?_⟩
  intro k vs
  exact ((it k i).iter ho _).trans (Order.zero.iter ho _).symm

end Echo

/-! ## A Taylor test on several paths

Take finitely many paths through a field. Test vanishing of an
expression through first order on each path, and also vanishing of
the **sum** of second derivatives. This descends to an ideal test as
in Drums.

We call each term being tested a cut. For wave propagation we solve
cut by cut.
-/

namespace Audience

open Drums Reed

abbrev Cut (I : Type) := I ⊕ I ⊕ Unit

variable {I : Type}

@[match_pattern] abbrev base (i : I) : Cut I := .inl i
@[match_pattern] abbrev vel (i : I) : Cut I := .inr (.inl i)
@[match_pattern] abbrev beam : Cut I := .inr (.inr ())

def level : Cut I → ℕ
  | base _ => 0
  | vel _ => 1
  | beam => 2

variable [Zoom]

abbrev Family (I A : Type) := I × K → A

def Smooth {A : Type} [Arcs A] (f : Family I A) : Prop :=
  ∀ i, HolAt (fun t => f (i,t)) 0

variable [Fintype I]
variable {A B C : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

def proj : Cut I → Family I B → B
  | base i, f => f (i,0)
  | vel i, f => speed (fun t => f (i,t))
  | beam, f => ∑ i, accel (fun t => f (i,t))

structure Mute (f : Family I B) : Prop where
  smooth : Smooth f
  check (c) : proj c f = 0

structure Output (c : Cut I) (f : Family I B) (b : B) : Prop where
  smooth : Smooth f
  eq : proj c f = b

variable {f g : Family I B} {r : Family I A} {c : Cut I}

theorem Mute.congr (h : Mute f) (e : ∀ i, ∀ᶠ t in nhdsZ 0, f (i,t) = g (i,t)) :
    Mute g := by
  refine ⟨fun i => (h.smooth i).congr (e i), fun c => (.trans ?_ (h.check c))⟩
  symm
  rcases c with i|i|⟨⟩
  · have t := of_eventually_nhdsZ (e i); exact t
  · exact difZ_congr (e i) 1
  · exact Finset.sum_congr rfl fun i _ => iterZ_congr (e i) 2 (fun _ => 1)

theorem Mute.zero : Mute (fun _ : I × K => (0:B)) := by
  refine ⟨fun _ => .const _,fun c => ?_⟩
  rcases c with i|i|⟨⟩
  · rfl
  · exact difZ_const ..
  · simp [proj,accel,speed]

omit [Cart B] in
theorem Mute.out (h : Mute f) (c) : Output c f 0 :=
  ⟨h.smooth,h.check c⟩

variable [ArcTheory]

theorem proj_linear (hf : Smooth f) (L : B →ₗ[K] C) (c) :
    proj c (fun i => L (f i)) = L (proj c f) := by
  rcases c with i|i|⟨⟩
  · rfl
  · exact (hf i).difZ_linear L 1
  · rw [proj,proj,map_sum]
    exact Finset.sum_congr rfl fun i _ => (hf i).iterZ_linear L 2 fun _ => 1

theorem Output.add {a b} (hf : Output c f a) (hg : Output c g b) :
    Output c (fun i => f i + g i) (a+b) := by
  refine ⟨fun i => (hf.smooth i).add (hg.smooth i),?_⟩
  rw [← hf.eq,← hg.eq]
  rcases c with i|i|⟨⟩
  · rfl
  · exact (hf.smooth i).difZ_add (hg.smooth i) 1
  · rw [proj,proj,proj,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      (hf.smooth i).iterZ_add (hg.smooth i) 2 fun _ => 1

theorem Output.sum {J : Type} [Fintype J] {g : I × K → J → B} {b : J → B}
    (h : ∀ j, Output c (fun i => g i j) (b j)) :
    Output c (fun i => ∑ j, g i j) (∑ j, b j) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Mute.zero.out c
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem accel_bill (L : A →ₗ[K] B →ₗ[K] C) {u : K → A} {v : K → B}
    (hu : HolAt u 0) (hv : HolAt v 0) (z : v 0 = 0) (d : speed v = 0) :
    accel (fun t => L (u t) (v t)) = L (u 0) (accel v) := by
  have a := hu.holAt_difZ_const 1
  have b := hv.holAt_difZ_const 1
  unfold accel speed
  have e : _ := (hu.eventually.and hv.eventually).mono fun _ h => h.1.difZ_bilinear h.2 L 1
  unfold speed at d
  rw [difZ_congr e,(a.bilinear hv L).difZ_add (hu.bilinear b L),a.difZ_bilinear hv,
    hu.difZ_bilinear b,z,d]
  simp

theorem Output.bill {a b} (hf : Output c f b)
    (low : ∀ d, level d < level c → proj d f = 0)
    (hr : Smooth r) (hr₀ : ∀ i, r (i,0) = a)
    (L : A →ₗ[K] B →ₗ[K] C) :
    Output c (fun i => L (r i) (f i)) (L a b) := by
  refine ⟨fun i => (hr i).bilinear (hf.smooth i) L, ?_⟩
  rw [← hf.eq]
  rcases c with i|i|⟨⟩
  · rw [← hr₀ i]; rfl
  · have z : f (i,0) = 0 := low (base i) (by simp [level])
    rw [proj,speed,(hr i).difZ_bilinear (hf.smooth i), z,map_zero,zero_add,hr₀]
    rfl
  · rw [proj,proj,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [accel_bill L (hr i) (hf.smooth i) (low (base i) (by simp [level]))
      (low (vel i) (by simp [level])),hr₀]

namespace Mute

theorem linear (h : Mute f) (L : B →ₗ[K] C) : Mute (fun i => L (f i)) where
  smooth i := (h.smooth i).linear L
  check c := by rw [proj_linear h.smooth L c,h.check,map_zero]

theorem neg (h : Mute f) : Mute (fun i => -f i) := h.linear (-LinearMap.id)

omit [ArcTheory] [Cart B] in
theorem intro (h : ∀ c, Output c f 0) : Mute f :=
  ⟨(h beam).smooth,fun c => (h c).eq⟩

theorem add (hf : Mute f) (hg : Mute g) : Mute (fun i => f i + g i) :=
  intro fun c => by simpa only [add_zero] using (hf.out c).add (hg.out c)

theorem bill {a} (hf : Mute f) (hr : Smooth r) (hr₀ : ∀ i, r (i,0) = a)
    (L : A →ₗ[K] B →ₗ[K] C) :
    Mute (fun i => L (r i) (f i)) :=
  intro fun c => by
    simpa only [map_zero] using (hf.out c).bill (fun d _ => hf.check d) hr hr₀ L

end Mute

/-! ## Cutting and differentiating -/

section
variable {x : Space}

private theorem swap {g : K × Space → B} {t : K} (h : HolAt g (t,x)) (v) :
    difZ (fun y => difZ (fun t => g (t,y)) t 1) x v =
    difZ (fun t => difZ (fun y => g (t,y)) x v) t 1 := by
  simp only [difL (f:=g),difR (f:=g)]
  rw [difL (f:=fun z => difZ g z (0,v)),difR (f:=fun z => difZ g z (1,0)),h.difZ_comm]

variable {F : Space → Family I B}
  (h : ∀ i, HolAt (fun z : K × Space => F z.2 (i,z.1)) (0,x))
include h

theorem proj_hol (c) : HolAt (fun y => proj c (F y)) x := by
  rcases c with i|i|⟨⟩
  · exact atR (h i)
  · exact atR (jointL (h i) 1)
  · exact .sum fun i _ => atR (jointL (jointL (h i) 1) 1)

theorem proj_dif (c v) :
    difZ (fun y => proj c (F y)) x v =
      proj c (fun j => difZ (fun y => F y j) x v) := by
  rcases c with i|i|⟨⟩
  · rfl
  · exact swap (h i) _
  · simp only [proj]
    rw [HolAt.difZ_sum (f:=fun y i => accel (fun t => F y (i,t)))
      (fun i _ => atR (jointL (jointL (h i) 1) 1))]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (swap (jointL (h i) 1) v).trans (difZ_congr ?_ 1)
    exact (((HolAt.id.pair (.const x)).contAtZ.tendsto.eventually (h i).eventually)).mono
      fun _ hu => swap hu v

end

end Audience

/-! ## A simultaneous sweep of the field -/

open Drums Reed Audience

variable [Zoom]

structure Sweep (I : Type) where
  s : Kit
  v : I → Conn
  w : I → Conn

namespace Sweep

variable {I : Type} (P : Sweep I)

def kit (j : I × K) : Kit := plug P.s (curve P.s (P.v j.1) (P.w j.1) j.2)

@[simp] theorem kit_zero (i) : P.kit (i,0) = P.s := by simp only [kit,curve_zero]; rfl

structure Good (x : Space) : Prop where
  live : Live P.s x
  v (i) : NoteAt (P.v i) x
  w (i) : NoteAt (P.w i) x

def sample (x : Space) (d : Set (I × K)) : Sample (I × K) :=
  ⟨P.kit, fun _ => x, d⟩

def hear {B : Type} (f : Instrument B) (x : Space) : Family I B :=
  fun j => f (P.kit j) x

theorem at_zero {B : Type} (f : Instrument B) (x : Space) (i) :
    P.hear f x (i,0) = f P.s x :=
  congrArg (f · x) (P.kit_zero i)

variable [ArcTheory]
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

abbrev dif (v : Space) (f : Instrument B) : Instrument B :=
  fun s x => difZ (f s) x v

theorem audible_dif {f : Instrument B} (hf : Audible f) (v) : Audible (dif v f) :=
  fun h => jointR (hf h) v

section
variable [Fintype I]

def cut (c : Cut I) (f : Instrument B) (x : Space) := Audience.proj c (P.hear f x)

abbrev No (f : Instrument B) (x : Space) := Mute (P.hear f x)

end

variable {P} {x : Space}

namespace Good
variable (h : P.Good x) {f : Instrument B}
include h

theorem play (i) : Play P.s x 0 (curve P.s (P.v i) (P.w i)) :=
  h.live.port.curvePlay (h.v i).hol (h.w i).hol

theorem sound [Theory] [FrameTheory] (i) :
    ∀ᶠ t in nhdsZ 0, (P.kit (i,t)).SoundAt x :=
  (h.live.curve_near (h.v i) (h.w i)).mono fun _ g => g.sound

variable (hf : Audible f)
include hf

omit [AddCommGroup B] [Module K B] [Prices B] [Cart B] in
theorem joint (i) :
    HolAt (fun z : K × Space => P.hear f z.2 (i,z.1)) (0,x) :=
  hf (h.play i)

omit [AddCommGroup B] [Module K B] [Prices B] [Cart B] in
theorem smooth : Smooth (P.hear f x) := fun i => atL (h.joint hf i)

variable [Fintype I]

theorem hol (c) : HolAt (P.cut c f) x := proj_hol (h.joint hf) c

theorem comm (c v) : difZ (P.cut c f) x v = P.cut c (dif v f) x :=
  proj_dif (h.joint hf) c v

theorem mute_dif (m : ∀ᶠ y in nhdsZ x, P.No f y) (v) : P.No (dif v f) x where
  smooth := h.smooth (audible_dif hf v)
  check c :=
    (h.comm hf c v).symm.trans
      ((difZ_congr (m.mono fun _ a => a.check c) _).trans (difZ_const ..))

end Good

/-! ## Echo step

Given a system on instruments that vanishes in the Taylor test,
with zero data, propagate vanishing in the test to a neighborhood.
Induct on the Taylor cut. At leading order the cut passes through the
wave operator, leaving the operator at the base.
-/

variable [Fintype I]

/-- A tentative leading coefficient. -/
structure Flash (P : Sweep I) (c : Cut I) (x : Space) (u : Scalar) (g : Space → K) : Prop where
  aud : Audible u
  low (d) : level d < level c → ∀ᶠ y in nhdsZ x, P.cut d u y = 0
  eq : P.cut c u =ᶠ[nhdsZ x] g

variable {c : Cut I}

namespace Flash

variable {u : Scalar} {g : Space → K} (f : P.Flash c x u g)
include f

theorem move (hp : ∀ᶠ y in nhdsZ x, P.Good y) (v) :
    P.Flash c x (dif v u) (Echo.d v g) where
  aud := audible_dif f.aud v
  low d lt := by
    filter_upwards [hp,eventually_eventually_nhdsZ (f.low d lt)] with y h e
    exact (h.comm f.aud d v).symm.trans ((difZ_congr e _).trans (difZ_const ..))
  eq := by
    filter_upwards [hp,eventually_eventually_nhdsZ f.eq] with y h e
    exact (h.comm f.aud c v).symm.trans (difZ_congr e _)

variable [Theory] [FrameTheory]

theorem mul (h : P.Good x) {n r} (hr : Poly n r) :
    Output c (fun i => r (P.kit i) x * u (P.kit i) x) (r P.s x * g x) :=
  have o : Output c (P.hear u x) (g x) :=
    ⟨h.smooth f.aud, (by have e := of_eventually_nhdsZ f.eq; exact e)⟩
  o.bill (fun _ l => (by have e := of_eventually_nhdsZ (f.low _ l); exact e)) (h.smooth (Audible.of_poly hr))
    (P.at_zero _ _) (LinearMap.mul K K)

end Flash

variable [Theory] [FrameTheory]
variable {J : Type} [Fintype J] {C : Coeff J} {u : J → Scalar}

theorem flash_op (hp : ∀ᶠ y in nhdsZ x, P.Good y)
    (pc : C.Polynomial) {g : J → Space → K} (f : ∀ i, P.Flash c x (u i) (g i)) (i) :
    Output c (fun t => C.op (P.kit t) (fun j => u j (P.kit t)) i x) (C.op P.s g i x) := by
  have h := of_eventually_nhdsZ hp
  simp only [Coeff.op,finsum_eq_sum_of_fintype]
  refine .add (.add (.sum fun a => .sum fun b => ?_) (.sum fun a => .sum fun l => ?_))
    (.sum fun l => ?_)
  · exact (((f i).move hp (Reed.dir b)).move hp (Reed.dir a)).mul h (.u a b)
  · exact ((f l).move hp (Reed.dir a)).mul h (pc.first ..)
  · exact (f l).mul h (pc.zero ..)

variable {o : Space}

theorem echo (ho : z o = 0) (hr : Echo.Rim o P.s)
    (hp : ∀ᶠ x in nhdsZ o, P.Good x)
    (pc : C.Polynomial) (hu : ∀ i, Audible (u i))
    (eqn : ∀ᶠ x in nhdsZ o, ∀ i, P.No (fun s => C.op s (fun j => u j s) i) x)
    (data : ∀ᶠ x in nhdsZ o, z x = 0 → ∀ i, P.No (u i) x ∧ P.No (dif (Echo.n x) (u i)) x) :
    ∀ᶠ x in nhdsZ o, ∀ i, P.No (u i) x := by
  have cut0 (c : Cut I) : ∀ᶠ x in nhdsZ o, ∀ i, P.cut c (u i) x = 0 := by
    induction c using (measure level).wf.induction with
    | h c ih =>
      let g i := P.cut c (u i)
      refine eventually_all.mpr (Echo.vanish hr ho pc (v:=g) (fun i => ?_) (fun i => ?_))
      · have low : ∀ᶠ x in nhdsZ o, ∀ d, level d < level c → ∀ i, P.cut d (u i) x = 0 :=
          eventually_all.mpr fun d => eventually_all.mpr (ih d)
        filter_upwards [eventually_eventually_nhdsZ low,eventually_eventually_nhdsZ hp,eqn] with x l p e
        have f (j) : P.Flash c x (u j) (g j) :=
          ⟨hu j,fun d lt => l.mono fun _ hy => hy d lt j,.rfl⟩
        exact (flash_op p pc f i).eq.symm.trans ((e i).check c)
      · refine ⟨(of_eventually_nhdsZ hp).hol (hu i) c, ?_⟩
        filter_upwards [hp,data] with x h t hz
        exact ⟨(t hz i).1.check c,(h.comm (hu i) c _).trans ((t hz i).2.check c)⟩
  filter_upwards [eventually_all.mpr cut0,hp] with x e h i
  exact ⟨h.smooth (hu i),fun c => e c i⟩

/-! ## Using the Drums identities -/

def Wide (d : Set (I × K)) : Prop := ∀ i, ∀ᶠ t in nhdsZ 0, (i,t) ∈ d

namespace Good

variable (h : P.Good x)
include h

def test {d} (hd : Wide d) : Test (P.sample x d) where
  vanishes := Mute
  zero := Mute.zero
  add := Mute.add
  mul hp m := m.bill (h.smooth (Audible.of_poly hp)) (P.at_zero _ _) (LinearMap.mul K K)
  congr m e := m.congr (fun i => (hd i).mono fun _ ht => e ht)

omit [Fintype I] in
theorem domain : ∃ d, Wide d ∧ (P.sample x d).Sound :=
  ⟨{j | (P.kit j).SoundAt x}, h.sound, fun _ hj => hj⟩

theorem one {d} (hd : Wide d) {f : Scalar} (hf : Audible f)
    (m : ∀ᶠ y in nhdsZ x, P.No f y) :
    (h.test hd).One f where
  value := by have e := of_eventually_nhdsZ m; exact e
  dif _ := h.mute_dif hf m _

end Good

abbrev Graw (i : GaugeIx) : Scalar := fun s x => gaugeRow i (s.gauge x)
abbrev Y (i : PaintIx) : Scalar := fun s x => paintRow i (s.yang x)
abbrev T (i : ToneIx) : Scalar := fun s x => toneRow i (s.tone x)

def pixel (i : GaugeIx) : Sq 5 K →ₗ[K] K := ⟨⟨gaugeRow i,fun _ _ => rfl⟩,fun _ _ => rfl⟩
def dot (i : PaintIx) : Paint K →ₗ[K] K := ⟨⟨paintRow i,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def cell (i : ToneIx) : Tone K →ₗ[K] K where
  toFun := toneRow i
  map_add' _ _ := by cases i <;> rfl
  map_smul' _ _ := by cases i <;> rfl

def boundary (x : Space) : Paint K →ₗ[K] Sq 5 K :=
  ∑ i, (-(AxK.dr x i)) • LinearMap.proj i

theorem audible_G (i) : Audible (Graw i) := Audible.of_poly (Theory.weights.gauge i)
theorem audible_Y (i) : Audible (Y i) := Audible.of_poly (Theory.weights.yang i)
theorem audible_T (i) : Audible (T i) := Audible.of_poly (Theory.weights.tone i)

theorem audible_gauge : Audible Kit.gauge := fun h =>
  holAt_pi_iff.mpr fun i => holAt_pi_iff.mpr fun j => audible_G (i,j,()) h

/-- Cauchy condition on all the paths. -/
def Hits (P : Sweep I) (x : Space) : Prop :=
  ∃ τ : I × K → Space → Sq 4 K, ∀ i, ∀ᶠ t in nhdsZ 0, (P.kit (i,t)).WallAt (τ (i,t)) x

namespace Hits

variable (e : P.Hits x)
include e

omit [FrameTheory] in
theorem gauge (hw : P.No Kit.wave x) (i) :
    P.No (Graw i) x ∧ P.No (dif (Echo.n x) (Graw i)) x := by
  obtain ⟨τ,t⟩ := e
  constructor
  · refine Mute.zero.congr fun k => (t k).mono fun a m => ?_
    change 0 = pixel i ((P.kit (k,a)).gauge x)
    rw [(Theory.wall m).gauge,map_zero]
  · refine ((hw.linear (boundary x)).linear (pixel i)).congr fun k =>
      (t k).mono fun _ m => ?_
    have eq := ((Theory.fit m.toFitAt).gauge.difZ_linear (pixel i) (-AxK.dr x))
    rw [(Theory.wall m).gauge_dif] at eq
    simp only [boundary,LinearMap.sum_apply,LinearMap.smul_apply]
    exact eq.symm

theorem tone (h : P.Good x) (hy : ∀ i, P.No (Y i) x) (i) :
    P.No (T i) x ∧ P.No (dif (Echo.n x) (T i)) x := by
  obtain ⟨τ,t⟩ := e
  constructor
  · refine Mute.zero.congr fun k => (t k).mono fun _ m => ?_
    change 0 = cell i _
    rw [(Theory.wall m).tone,map_zero]
  · let d := {j | (P.kit j).WallAt (τ j) x}
    have w : Wide d := t
    have wall : (P.sample x d).Wall τ := fun _ hj => hj
    have a : P.No (fun s x => cell i (difZ s.tone x (Echo.n x))) x :=
      (Theory.wallLaws wall (h.test w)).tone hy i
    exact a.congr fun k => (t k).mono fun _ m =>
      ((Theory.fit m.toFitAt).tone.difZ_linear (cell i) _).symm

end Hits

theorem recombine (h : P.Good x) (g : ∀ i, P.No (Graw i) x) :
    P.No Kit.gauge x := by
  have r := h.smooth audible_gauge
  refine ⟨r,fun c => ?_⟩
  ext i j
  exact (proj_linear r (pixel (i,j,())) c).symm.trans ((g (i,j,())).check c)

omit [ArcTheory] [Theory] [FrameTheory] in
theorem minus_cov (s : Kit) (i) (y) :
    dot i (s.wave y) + - pixel i.2 (s.d.cov s.A s.gauge y i.1) = Y i s y :=
  have a : s.wave y = s.yang y + s.d.cov s.A s.gauge y := rfl
  (congrArg (dot i · + - pixel i.2 _) a).trans <|
    (congrArg (· + - pixel i.2 _) ((dot i).map_add ..)).trans
      (add_neg_cancel_right ..)

def amp (i : Fin 4) : Instrument (Sq 5 K) := fun s x => s.d.primer i + s.A x i

theorem yang (h : P.Good x) (hw : P.No Kit.wave x)
    (hg : ∀ᶠ y in nhdsZ x, P.No Kit.gauge y)
    (i) : P.No (Y i) x := by
  have ha : Audible (amp i.1) := by
    intro _ _ _ _ _ _ s _ _ _ p
    exact (HolAt.const (s.d.primer i.1)).add (p.hol.apply i.1)
  let m := LinearMap.mul K (Sq 5 K)
  have br := (of_eventually_nhdsZ hg).bill (h.smooth ha) (P.at_zero _ _) (m - m.flip)
  have cov : P.No (fun s x => s.d.cov s.A s.gauge x i.1) x :=
    (h.mute_dif audible_gauge hg (Reed.dir i.1)).add br
  exact ((hw.linear (dot i)).add (cov.linear (pixel i.2)).neg).congr
    fun k => .of_forall fun t => minus_cov (P.kit (k,t)) i x

/-- Sweeping out the subsidiary fields, up to quadratic order.
A through-analytic germ result; the oscillatory separation comes later. -/
theorem propagate (ho : z o = 0) (hr : Echo.Rim o P.s)
    (hp : ∀ᶠ x in nhdsZ o, P.Good x)
    (hits : ∀ᶠ x in nhdsZ o, z x = 0 → P.Hits x)
    (wave : ∀ᶠ x in nhdsZ o, P.No Kit.wave x) :
    ∀ᶠ x in nhdsZ o, ∀ i, P.No (T i) x := by
  obtain ⟨L,l⟩ := Theory.systems
  have g : ∀ᶠ x in nhdsZ o, ∀ i, P.No (Graw i) x := by
    refine echo ho hr hp l.gauge audible_G ?_ ?_
    · filter_upwards [hp,eventually_eventually_nhdsZ wave] with x h m i
      obtain ⟨d,w,b⟩ := h.domain
      exact l.gauge_eq b (h.test w) (fun j =>
        h.one w (Audible.of_poly (Theory.weights.wave j)) (m.mono fun _ u => u.linear (dot j))) i
    · filter_upwards [hits,wave] using fun x e hw hz => (e hz).gauge hw
  have k := (hp.and g).mono (fun _ a => recombine a.1 a.2)
  have y := ((hp.and wave).and (eventually_eventually_nhdsZ k)).mono (fun _ a => yang a.1.1 a.1.2 a.2)
  refine echo ho hr hp l.tone audible_T ?_ ?_
  · filter_upwards [hp,eventually_eventually_nhdsZ y] with x h m i
    obtain ⟨d,w,b⟩ := h.domain
    exact l.tone_eq b (h.test w) (fun j => h.one w (audible_Y j) (m.mono fun _ u => u j)) i
  · filter_upwards [hits,hp,y] using fun x e h m hz => (e hz).tone h m

theorem ein (h : P.Good x)
    (ht : ∀ᶠ y in nhdsZ x, ∀ i, P.No (T i) y) (i j) :
    P.No (fun s y => s.ein y i j) x :=
  let ⟨_,w,b⟩ := h.domain
  Theory.ein b (h.test w) (fun k => h.one w (audible_T k) (ht.mono fun _ u => u k)) i j

end Sweep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary
