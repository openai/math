module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.DrumsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Checkpoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# A reservoir of polynomial coefficients

Reflecting proof. We consider the Yang-Mills equations and their
subsidiary equations as functions of the connection. When the
connection is deformed, these functions vary holomorphically.
Moreover the Taylor coefficients are **polynomial** in background
fields and deformation two-jets, so that e.g. we can extract all
oscillatory factors from an interaction.

Here we give a class closed under taking Taylor coefficients,
by a gradient formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Filter
open scoped Matrix
open scoped FastInstances

namespace Reed

open Drums
variable [Zoom]

abbrev Space := KV 4
abbrev Conn := Space → Paint K
abbrev ZConn := Space → Paint KC

def plug (s : Kit) (A : Conn) : Kit := {s with A}

structure Port (s : Kit) (x : Space) : Prop extends s.FitAt x where
  around : x ∈ Around
  frame : s.d.Framed

/-! ## Two-jet entries -/

abbrev Stroke := Option (Fin 4)
abbrev Hole := Stroke × Stroke × PaintIx

def dir (i : Fin 4) : Space := Pi.single i 1

section
variable {B : Type} [Sub B] [SMul K B] [Prices B]

def tap : Stroke → (Space → B) → Space → B
  | none => id
  | some i => fun f x => difZ f x (dir i)

def slot (i : Hole) (v : Space → Paint B) : Space → B :=
  tap i.1 (tap i.2.1 fun x => paintRow i.2.2 (v x))
end

def slotA (i : Hole) : Scalar := fun s => slot i s.A

theorem slotPoly (i : Hole) : ∃ n, Poly n (slotA i) := by
  rcases i with ⟨_|a,_|b,i⟩
  · exact ⟨_,.A i⟩
  · exact ⟨_,.dA _ _⟩
  · exact ⟨_,.dA _ _⟩
  · exact ⟨_,.ddA _ _ _⟩

/-! ## The reservoir

This includes X, empty coframe and frame gradients. We do not
count operations. All inputs here will be price zero.

We use congruence on the port (`q=True`); for one auxiliary
regularity argument we also use exact formulas (`q=False`).
-/

inductive Stores (q : Prop) : Scalar → Prop
  | fixed {n u} : Poly n u → (∀ s v, u (plug s v) = u s) → Stores q u
  | velvet (f : Drum K → Space → K) : (∀ d : Drum K, d.Framed → Velvet (f d)) →
      Stores q (fun s => f s.d)
  | jet (i) : Stores q (slotA i)
  | inverse : (∀ i j, Stores q (fun s x => s.g x i j)) →
      ∀ i j, Stores q (fun s x => s.u x i j)
  | add {u v} : Stores q u → Stores q v → Stores q (u+v)
  | mul {u v} : Stores q u → Stores q v → Stores q (u*v)
  | congr {u v} : Stores q u → (∀ s x, Port s x → u s x = v s x) → q → Stores q v

abbrev Reservoir := Stores True

namespace Stores
variable {q : Prop} {f g : Scalar}

theorem rat (c : ℚ) : Stores q (fun _ _ => (c : K)) := .fixed (.rat c) fun _ _ => rfl

theorem zero : Stores q 0 := by
  simpa only [Rat.cast_zero] using! rat (q:=q) 0

theorem one : Stores q 1 := by
  simpa only [Rat.cast_one] using! rat (q:=q) 1

theorem negOne : Stores q (-1) := by
  simpa only [Rat.cast_neg,Rat.cast_one] using! rat (q:=q) (-1)

theorem neg (hf : Stores q f) : Stores q (-f) := by
  rw [← neg_one_mul f]; exact .mul .negOne hf

theorem sum {ι : Type} {u : ι → Scalar} (h : ∀ i, Stores q (u i)) (s : Finset ι) :
    Stores q (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i _ e ih => rw [Finset.sum_insert e]; exact .add (h i) ih

theorem total {ι : Type} [Fintype ι] {u : ι → Scalar} (h : ∀ i, Stores q (u i)) :
    Stores q (fun s x => ∑ i, u i s x) := by
  convert sum h Finset.univ using 1
  funext s x; simp only [Finset.sum_apply]

/-! The compact metric itself -/

theorem form (i j) : Stores q (fun _ _ => Drum.form i j) := by
  simp only [Drum.form, Matrix.diagonal_apply]
  split
  · split
    · exact .negOne
    · exact .one
  · exact .zero

variable [FrameTheory]

theorem X (i) : Stores q (fun _ x => Drum.X x i) :=
  .velvet _ fun _ _ => FrameTheory.velvet.X.apply i

omit [FrameTheory] in
theorem A (i j k) : Stores q (fun s x => s.A x i j k) := .jet (none,none,i,j,k,())

theorem coframe (i j) : Stores q (fun s x => s.d.coframe x (s.A x) i j) := by
  have h : Stores q (fun s x => s.d.coframe x 0 i j) :=
    .velvet (fun d x => d.coframe x 0 i j) fun d hd => (hd.velvet.coframe.apply i).apply j
  convert h.add (.total fun k => (A i j k).mul (X k)) using 1
  funext s x
  rw [Pi.add_apply,Pi.add_apply,Drum.coframe,Drum.coframe,Pi.zero_apply,add_zero,
    Matrix.add_mulVec,← add_assoc,Pi.add_apply]
  rfl

omit [FrameTheory] in
theorem dir_price (i) : Price 0 (dir i) := price_pi_iff.mpr fun j => by
  simp only [dir,Pi.single_apply]; split
  · exact .one
  · exact .zero

theorem dω (i) : Stores q (fun _ x => difZ omega x (dir i)) :=
  .velvet _ fun _ _ => FrameTheory.dif FrameTheory.velvet.scale (.const (dir_price i))

theorem fabric (i j) : Stores q (fun s x => s.g x i j) :=
  .add (.total fun a => (coframe i a).mul (.total fun b => (form a b).mul (coframe j b)))
    ((dω i).mul (dω j))

end Stores

theorem stores_poly [FrameTheory] {n f} (h : Poly n f) : Reservoir f := by
  induction h with
  | rat c => exact .rat c
  | basic h => exact .fixed (.basic h) (by cases h <;> exact fun _ _ => rfl)
  | A i => exact .jet (none,none,i)
  | u i j => exact .inverse Stores.fabric i j
  | dA a i => exact .jet (none,some a,i)
  | ddA a b i => exact .jet (some a,some b,i)
  | target i => exact .fixed (.target i) fun _ _ => rfl
  | dtarget a i => exact .fixed (.dtarget a i) fun _ _ => rfl
  | add _ _ h g => exact .add h g
  | mul _ _ h g => exact .mul h g
  | mono _ _ h => exact h
  | congr _ e h => exact .congr h (fun s x hx => e _ _ hx.toFitAt) trivial

/-! ## Variation in families -/

section
variable [ArcTheory]

section

variable {P Q B : Type} [AddCommGroup P] [Module K P] [Prices P] [Arcs P] [Cart P]
  [AddCommGroup Q] [Module K Q] [Prices Q] [Arcs Q] [Cart Q]
  [Arcs B] {p : P} {q : Q} {f : P × Q → B}

theorem atL (h : HolAt f (p,q)) : HolAt (fun t => f (t,q)) p :=
  h.comp (f:=fun t => (t,q)) (.pair .id (.const _))

theorem atR (h : HolAt f (p,q)) : HolAt (fun t => f (p,t)) q :=
  h.comp (.pair (.const _) .id)

section
omit [ArcTheory] [Prices P] [Prices Q] [Arcs P] [Arcs Q] [Cart P] [Cart Q] [Arcs B]
variable [AddCommGroup B] [SMul K B] [Prices B] [PriceGroup B]

theorem difL (v) :
    difZ (fun t => f (t,q)) p v = difZ f (p,q) (v,0) := by
  refine difZ_congr_line (.of_forall fun _ => congrArg f (Prod.ext rfl ?_))
  simp

theorem difR (v) :
    difZ (fun t => f (p,t)) q v = difZ f (p,q) (0,v) := by
  refine difZ_congr_line (.of_forall fun _ => congrArg f (Prod.ext ?_ rfl))
  simp
end

variable [AddCommGroup B] [Module K B] [Prices B] [Cart B]

theorem jointL (h : HolAt f (p,q)) (v) :
    HolAt (fun z : P × Q => difZ (fun t => f (t,z.2)) z.1 v) (p,q) :=
  (h.holAt_difZ_const (v,0)).congr (.of_forall fun _ => (difL (f:=f) v).symm)

theorem jointR (h : HolAt f (p,q)) (v) :
    HolAt (fun z : P × Q => difZ (fun t => f (z.1,t)) z.2 v) (p,q) :=
  (h.holAt_difZ_const (0,v)).congr (.of_forall fun _ => (difR (f:=f) v).symm)
end

variable {P : Type} [AddCommGroup P] [Module K P] [Prices P] [Arcs P] [Cart P]
  {s : Kit} {x : Space} {p : P} {a : P → Conn}

omit [ArcTheory] [Module K P] [Cart P] in
theorem rowHol {B : Type} [Arcs B] {f : P → Paint B} (h : HolAt f p) (i) :
    HolAt (fun y => paintRow i (f y)) p :=
  ((h.apply i.1).apply i.2.1).apply i.2.2.1

theorem jointTap {f : P × Space → K} (h : HolAt f (p,x)) (e) :
    HolAt (fun z : P × Space => tap e (fun y => f (z.1,y)) z.2) (p,x) :=
  match e with
  | none => h
  | some i => jointR h (dir i)

/-- Deforming the connection in a holomorphic family. -/
structure Play (s : Kit) (x : Space) (p : P) (a : P → Conn) : Prop where
  port : Port (plug s (a p)) x
  hol : HolAt (Function.uncurry a) (p,x)

variable [Theory]

namespace Play
variable (h : Play s x p a)
include h

private theorem aux {q f} (hh : q → ∀ᶠ z in nhdsZ (p,x), Port (plug s (a z.1)) z.2)
    (hf : Stores q f) :
    HolAt (fun z : P × Space => f (plug s (a z.1)) z.2) (p,x) := by
  induction hf with
  | @fixed n u g e =>
    have l := (Theory.fit h.port.toFitAt).poly g
    rw [e] at l
    simp only [e]
    exact l.comp (x:=(p,x)) (f:=Prod.snd) HolAt.id.snd
  | velvet g hg =>
    have l : HolAt (g s.d) x := ⟨_, (hg _ h.port.frame).hol h.port.around⟩
    exact l.comp (x:=(p,x)) (f:=Prod.snd) HolAt.id.snd
  | jet i => exact jointTap (jointTap (rowHol h.hol i.2.2) i.2.1) i.1
  | inverse _ i j g =>
    have hg : HolAt (fun z : P × Space => (plug s (a z.1)).g z.2) (p,x) :=
      holAt_matrix_iffZ.mpr g
    exact (hg.matrix_invZ h.port.det).entryZ i j
  | add _ _ u v => exact u.add v
  | mul _ _ u v => exact u.mul v
  | congr _ e hq u => exact u.congr ((hh hq).mono fun _ hz => e _ _ hz)

variable [FrameTheory]

theorem fabric :
    HolAt (fun z : P × Space => (plug s (a z.1)).g z.2) (p,x) :=
  holAt_matrix_iffZ.mpr fun i j => h.aux False.elim (Stores.fabric i j)

omit h [ArcTheory] [Theory] [FrameTheory] in
private theorem near_ne {x : K} (hx : x ≠ 0) : ∀ᶠ y in nhdsZ x, y ≠ 0 := by
  obtain ⟨p,hp⟩ := exists_exact hx
  have l : ∀ᶠ y in nhdsZ x, y ∈ disc p x := NearZ.disc ..
  refine l.mono fun y e => ?_
  simpa only [add_sub_cancel] using (hp.add (mem_disc.mp e)).ne_zero

theorem near : ∀ᶠ z in nhdsZ (p,x), Port (plug s (a z.1)) z.2 := by
  have lag : ∀ᶠ y in nhdsZ x, y ∈ disc 0 x := NearZ.disc ..
  have t := (HolAt.id (x:=(p,x))).snd.contAtZ.tendsto
  filter_upwards [t.eventually lag,t.eventually h.port.ink.eventually,h.hol.eventually,
      h.fabric.detZ.contAtZ.tendsto.eventually (near_ne h.port.det)] with z l i hz d
  have r := FrameTheory.velvet.disc_subset h.port.around l
  exact ⟨⟨h.port.frame.velvet.regularAt r,i,atR hz,d⟩,r,h.port.frame⟩

theorem runs {f} (hf : Reservoir f) :
    HolAt (fun z : P × Space => f (plug s (a z.1)) z.2) (p,x) :=
  h.aux (fun _ => h.near) hf

end Play

variable [FrameTheory]

def line (s : Kit) (v : Conn) (t : K) : Conn := s.A + t • v

omit [ArcTheory] [Theory] [FrameTheory] in
@[simp] theorem line_zero (s : Kit) (v : Conn) : line s v 0 = s.A := by simp [line]

variable {v w : Conn}

omit [Theory] [FrameTheory] in
theorem Port.linePlay (h : Port s x) (hv : HolAt v x) :
    Play s x 0 (line s v) where
  port := by rw [line_zero]; exact h
  hol :=
    have hi := HolAt.id (x:=((0:K),x))
    (h.A.comp (x:=((0:K),x)) (f:=Prod.snd) hi.snd).add
      (hi.fst.smul (hv.comp (x:=((0:K),x)) (f:=Prod.snd) hi.snd))

theorem Port.line_near (h : Port s x) (hv : HolAt v x) :
    ∀ᶠ t in nhdsZ (0:K), Port (plug s (s.A + t • v)) x :=
  ((HolAt.id (x:=(0:K))).pair (.const x)).contAtZ.tendsto.eventually
    (h.linePlay hv).near

/-! ## Gradient -/

section
omit [FrameTheory] [Theory]

variable {B C : Type}
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]

theorem tap_hol {f : Space → B} (hf : HolAt f x) (e) : HolAt (tap e f) x :=
  match e with
  | none => hf
  | some i => hf.holAt_difZ_const (dir i)

theorem tap_linear {f : Space → B} (hf : HolAt f x) (L : B →ₗ[K] C) {g}
    (h : ∀ᶠ y in nhdsZ x, g y = L (f y)) (e) : tap e g x = L (tap e f x) :=
  match e with
  | none => have he := of_eventually_nhdsZ h; he
  | some i => (((hf.hasDifZ (dir i)).linear L).congr (h.mono fun _ e => e.symm)).difZ

theorem slot_linear {f : Space → Paint B} (hf : HolAt f x) (L : B →ₗ[K] C) (i : Hole)
    {g : Space → Paint C} (h : ∀ x j, paintRow j (g x) = L (paintRow j (f x))) :
    slot i g x = L (slot i f x) :=
  have r := rowHol hf i.2.2
  tap_linear (tap_hol r _) L
    (r.eventually.mono fun _ hy => tap_linear hy L (.of_forall fun _ => h ..) _) _

private theorem tap_shift {f g : Space → K} (hf : HolAt f x) (hg : HolAt g x) (t : K)
    {k} (h : ∀ᶠ y in nhdsZ x, k y = f y + t • g y) (e) :
    tap e k x = tap e f x + t • tap e g x :=
  match e with
  | none => have he := of_eventually_nhdsZ h; he
  | some i =>
    (((hf.hasDifZ (dir i)).add ((hg.hasDifZ _).const_smul t)).congr
      (h.mono fun _ e => e.symm)).difZ

theorem slot_shift (hv : HolAt v x) (hw : HolAt w x) (t : K) (i : Hole) :
    slot i (v + t • w) x = slot i v x + t • slot i w x :=
  have r := rowHol hv i.2.2
  have s := rowHol hw i.2.2
  tap_shift (tap_hol r _) (tap_hol s _) t
    ((r.eventually.and s.eventually).mono fun _ h => tap_shift h.1 h.2 t (.of_forall fun _ => rfl) _) _

private theorem slot_d (hv : HolAt v x) (hw : HolAt w x) (i) :
    HasDifZ (fun u => slot i u x) v w (slot i w x) :=
  (HasDifZ.id (x:=slot i v x)).congr_line (.of_forall fun t => (slot_shift hv hw t i).symm)

end

def readout {B : Type} (f : Kit → Space → B) (s : Kit) (x : Space) : Conn → B :=
  fun v => f (plug s v) x

structure Gradient (f : Scalar) (p : Hole → Scalar) : Prop where
  pool (i) : Reservoir (p i)
  has {s : Kit} {x : Space} (hx : Port s x) {v : Conn} (hv : HolAt v x) :
    HasDifZ (readout f s x) s.A v (∑ i, p i s x * slot i v x)

def Flows (f : Scalar) : Prop := ∃ p, Gradient f p

namespace Flows
section
omit [ArcTheory] [Theory] [FrameTheory]

variable {f g : Scalar}

theorem fixed (h : ∀ s v, f (plug s v) = f s) : Flows f := by
  refine ⟨fun _ => 0,fun _ => .zero,?_⟩
  intro s x hx v _
  unfold readout
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero,h]
  exact .const _

theorem add (hf : Flows f) (hg : Flows g) : Flows (f + g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨fun i => p i + q i,fun i => .add (hp.pool i) (hq.pool i),?_⟩
  intro s x hx v hv
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact (hp.has hx hv).add (hq.has hx hv)

theorem mul (hf : Flows f) (hg : Flows g) (u : Reservoir f) (v : Reservoir g) :
    Flows (f * g) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨fun i => g * p i + f * q i,fun i => .add (.mul v (hp.pool i)) (.mul u (hq.pool i)),?_⟩
  intro s x hx w hw
  simp only [Pi.add_apply, Pi.mul_apply, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [mul_comm (g s x)]
  exact (hp.has hx hw).mul (hq.has hx hw)

theorem inverse (hg : ∀ i j, Reservoir (fun s x => s.g x i j))
    (h : ∀ i j, Flows (fun s x => s.g x i j)) (a b) : Flows (fun s x => s.u x a b) := by
  choose p hp using h
  let P k s x : Sq 4 K := Matrix.of fun i j => p i j k s x
  let Q k (s : Kit) x := -(s.u x * P k s x * s.u x)
  have u := Stores.inverse hg
  refine ⟨fun k s x => Q k s x a b,fun k => ?_,?_⟩
  · exact Stores.neg (.total fun j => .mul (.total fun i =>
      .mul (u a i) ((hp i j).pool k)) (u j b))
  intro s x hx v hv
  have hd : HasDifZ (readout Kit.g s x) s.A v (∑ k, slot k v x • P k s x) := by
    refine hasDifZ_matrix_iffZ.mpr fun i j => ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [mul_comm (slot _ v x)]
    exact (hp i j).has hx hv
  refine ((hd.matrix_invZ hx.det).entryZ a b).congr_value ?_
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Finset.sum_neg_distrib, ← smul_neg, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

end

omit [Theory] [FrameTheory] in
theorem jet (i) : Flows (slotA i) := by
  refine ⟨fun j => if j = i then 1 else 0,fun j => ?_,?_⟩
  · split
    · exact .one
    · exact .zero
  intro s x hx v hv
  simp only [ite_apply,Pi.one_apply,Pi.zero_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact slot_d hx.A hv i

theorem congr {f g : Scalar} (hf : Flows f) (e : ∀ s x, Port s x → f s x = g s x) : Flows g := by
  obtain ⟨p,hp⟩ := hf
  refine ⟨p,hp.pool,?_⟩
  intro s x hx v hv
  exact (hp.has hx hv).congr_line ((hx.line_near hv).mono fun _ ht => e _ _ ht)

end Flows

theorem gradient {f} (h : Reservoir f) : Flows f := by
  induction h with
  | fixed _ e => exact .fixed e
  | velvet => exact .fixed fun _ _ => rfl
  | jet i => exact .jet i
  | inverse u i j h => exact .inverse u h i j
  | add _ _ h g => exact .add h g
  | mul u v h g => exact .mul h g u v
  | congr _ e _ h => exact .congr h e

open Tint

abbrev Instrument (B : Type) := Kit → Space → B

section

variable {B Z : Type} [AddCommGroup B] [SMul K B] [Prices B] [Tint Z B] [Hue B Z]
  (f : Instrument B) (s : Kit) (x : Space)

def d₁ : Conn → B := difZ (readout f s x) s.A

def d₂ (v w : Conn) : B :=
  difZ (fun a => difZ (readout f s x) a w) s.A v

def z₁ : ZConn → Z := tint (d₁ f s x)

def z₂ : ZConn → ZConn → Z := tint2 (d₂ f s x)

/-- The Wick quadratic in one direction. -/
def wick (u : ZConn) : B :=
  d₂ f s x (re u) (re u) + d₂ f s x (im u) (im u)
end

omit [ArcTheory] [FrameTheory] [Theory] in
theorem Gradient.d₁_eq {f p} (h : Gradient f p) (hx : Port s x) (hv : HolAt v x) :
    d₁ f s x v = ∑ i, p i s x * slot i v x :=
  (h.has hx hv).difZ

theorem Gradient.d₂_eq {f p} (h : Gradient f p) (hx : Port s x) (hv : HolAt v x) (hw : HolAt w x) :
    d₂ f s x v w = ∑ i, d₁ (p i) s x v * slot i w x := by
  have hi (i) : HasDifZ (fun a => readout (p i) s x a * slot i w x) s.A v
      (d₁ (p i) s x v * slot i w x) := by
    obtain ⟨_,hi⟩ := gradient (h.pool i)
    rw [hi.d₁_eq hx hv]
    simpa only [mul_zero,add_zero] using! (hi.has hx hv).mul (.const (slot i w x))
  unfold d₂
  have hg : HasDifZ (fun a => ∑ i, readout (p i) s x a * slot i w x) s.A v
      (∑ i, d₁ (p i) s x v * slot i w x) := .sum fun i _ => hi i
  refine (hg.congr_line ?_).difZ
  exact (hx.line_near hv).mono fun _ ht => (h.d₁_eq ht hw).symm

section
omit [ArcTheory] [FrameTheory] [Theory]

variable {B Z : Type} [Tint Z B] [AddCommGroup B] [AddCommGroup Z] [Plus Z B]
  [Module K B] [Module K Z] [Via K Z B]

def realPart : Z →ₗ[K] B := ⟨⟨re,re_add⟩,re_smul⟩
def imagPart : Z →ₗ[K] B := ⟨⟨im,im_add⟩,im_smul⟩

def both : B × B →ₗ[K] Z := (axes K Z).symm.toLinearMap

def flipPart : Z →ₗ[K] Z := both.comp (realPart.prod (-imagPart))

variable [Prices Z] [Arcs Z] [Cart Z]
  [Prices B] [Arcs B] [Cart B]
  {u : Space → Z}

theorem hol_re (h : HolAt u x) : HolAt (re u) x := h.linear realPart
theorem hol_im (h : HolAt u x) : HolAt (im u) x := h.linear imagPart
theorem hol_pack {f g : Space → B} (hf : HolAt f x) (hg : HolAt g x) :
    HolAt (pack f g : Space → Z) x := (hf.pair hg).linear both

omit [Prices B] [Arcs B] [Cart B] in
theorem hol_bar (h : HolAt u x) : HolAt (bar u) x := h.linear flipPart
end

section
omit [ArcTheory] [FrameTheory] [Theory]

variable {ι B Z : Type} [Tint Z B] [AddCommGroup B] [AddCommGroup Z] [Plus Z B]

omit [Zoom] in
theorem re_sum (s : Finset ι) (f : ι → Z) : re (∑ i ∈ s, f i) = ∑ i ∈ s, re (f i) :=
  map_sum reAdd ..

omit [Zoom] in
theorem im_sum (s : Finset ι) (f : ι → Z) : im (∑ i ∈ s, f i) = ∑ i ∈ s, im (f i) :=
  map_sum imAdd ..

theorem re_mul (z w : KC) : re (z*w) = re z * re w - im z * im w := KC.mul_re ..
theorem im_mul (z w : KC) : im (z*w) = re z * im w + im z * re w := KC.mul_im ..
end

variable {u z : ZConn}

section
omit [Theory] [FrameTheory]
theorem slot_re (h : HolAt u x) (i) : slot i (re u) x = re (slot i u x) :=
  slot_linear h realPart i fun _ _ => rfl

theorem slot_im (h : HolAt u x) (i) : slot i (im u) x = im (slot i u x) :=
  slot_linear h imagPart i fun _ _ => rfl

theorem Gradient.z₁_eq {f p} (h : Gradient f p) (hx : Port s x) (hu : HolAt u x) :
    z₁ f s x u = ∑ i, p i s x • slot i u x := by
  apply Tint.ext
  · simp only [z₁,tint,re_pack,re_sum,re_smul,smul_eq_mul,h.d₁_eq hx (hol_re hu),slot_re hu]
  · simp only [z₁,tint,im_pack,im_sum,im_smul,smul_eq_mul,h.d₁_eq hx (hol_im hu),slot_im hu]
end

theorem Gradient.z₂_eq {f p} (h : Gradient f p) (hx : Port s x) (hu : HolAt u x) (hz : HolAt z x) :
    z₂ f s x u z = ∑ i, z₁ (p i) s x u * slot i z x := by
  apply Tint.ext
  · simp only [z₂,z₁,tint,tint2,re_pack,re_sum,re_mul,im_pack,
      h.d₂_eq hx (hol_re hu) (hol_re hz), h.d₂_eq hx (hol_im hu) (hol_im hz),
      Finset.sum_sub_distrib,slot_re hz,slot_im hz]
  · simp only [z₂,z₁,tint,tint2,im_pack,im_sum,im_mul,re_pack,
      h.d₂_eq hx (hol_im hu) (hol_re hz), h.d₂_eq hx (hol_re hu) (hol_im hz),
      Finset.sum_add_distrib,slot_re hz,slot_im hz]
    exact add_comm ..

end
/-! ## Variational calculus in the reservoir

An instrument is any field of the kit. We consider instruments that
are holomorphic under arbitrary finite-dimensional variations.
Taking two-dimensional slices yields a symmetric bilinear second
variation.
-/

open Tint

def Audible {B : Type} [Arcs B] (f : Instrument B) : Prop :=
  ∀ {P : Type} [AddCommGroup P] [Module K P] [Prices P] [Arcs P] [Cart P]
    {s : Kit} {x : Space} {p : P} {a : P → Conn},
    Play s x p a → HolAt (fun z : P × Space => f (plug s (a z.1)) z.2) (p,x)

namespace Audible

section
variable [ArcTheory] [Theory] [FrameTheory]

theorem of_pool {f} (hf : Reservoir f) : Audible f := fun h => h.runs hf

theorem of_poly {n f} (hf : Poly n f) : Audible f := of_pool (stores_poly hf)

theorem fabric : Audible Kit.g := fun h => h.fabric

theorem wave : Audible Kit.wave := fun h =>
  holAt_pi_iff.mpr fun i => holAt_matrix_iffZ.mpr fun j k =>
    of_poly (Theory.weights.wave (i,j,k,())) h
end
end Audible

abbrev Pair := K × K

def left : Pair := (1,0)
def right : Pair := (0,1)

def span (v w : Conn) : Pair →ₗ[K] Conn where
  toFun t := t.1 • v + t.2 • w
  map_add' _ _ := by rw [Prod.fst_add,Prod.snd_add,add_smul,add_smul,add_add_add_comm]
  map_smul' _ _ := by rw [Prod.smul_fst,Prod.smul_snd,smul_assoc,smul_assoc,← smul_add]; rfl

@[simp] theorem span_left (v w) : span v w left = v := by simp [span,left]
@[simp] theorem span_right (v w) : span v w right = w := by simp [span,right]

def plane (s : Kit) (v w : Conn) (t : Pair) : Conn := s.A + span v w t

def chart {B : Type} (f : Instrument B) (s : Kit) (x : Space) (v w : Conn) (t : Pair) : B :=
  readout f s x (plane s v w t)

variable {s : Kit} {x : Space} {v w : Conn}

theorem Port.planePlay [ArcTheory] (h : Port s x) (hv : HolAt v x) (hw : HolAt w x) :
    Play s x 0 (plane s v w) where
  port := by rw [plane,map_zero,add_zero]; exact h
  hol :=
    let c := ((0:Pair),x)
    have hi := HolAt.id (x:=c)
    (h.A.comp (x:=c) (f:=Prod.snd) hi.snd).add
      ((hi.fst.fst.smul (hv.comp (x:=c) (f:=Prod.snd) hi.snd)).add
        (hi.fst.snd.smul (hw.comp (x:=c) (f:=Prod.snd) hi.snd)))

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] {f : Instrument B}

section
variable [PriceGroup B]

theorem chart_d {u a} (e : span v w a = u) :
    difZ (chart f s x v w) 0 a = d₁ f s x u := by
  refine difZ_congr_line (.of_forall fun t => ?_)
  rw [chart,plane,zero_add,map_smul,e]

theorem chart_dd {u z a b} (e : span v w a = u) (h : span v w b = z) :
    difZ (fun t => difZ (chart f s x v w) t b) 0 a = d₂ f s x u z := by
  refine difZ_congr_line (.of_forall fun t => difZ_congr_line (.of_forall fun r => ?_))
  rw [chart,plane,zero_add,map_add,map_smul,map_smul,e,h,add_assoc]
end

variable [Arcs B] [Cart B] [ArcTheory]

namespace Audible

omit [AddCommGroup B] [Module K B] [Prices B] [Cart B] in
theorem chart_hol (h : Audible f) (hx : Port s x) (hv : HolAt v x) (hw : HolAt w x) :
    HolAt (chart f s x v w) 0 :=
  atL (h (hx.planePlay hv hw))

variable (h : Audible f) (hx : Port s x) (hv : HolAt v x)
include h hx hv

theorem d₁_smul (k : K) : d₁ f s x (k • v) = k • d₁ f s x v := by
  have d := (h.chart_hol hx hv hv).difZ_dir_smul k left
  simpa only [chart_d rfl,map_smul,span_left] using d

theorem d₁_add (hw : HolAt w x) : d₁ f s x (v+w) = d₁ f s x v + d₁ f s x w := by
  have d := (h.chart_hol hx hv hw).difZ_dir_add left right
  simpa only [chart_d rfl,map_add,span_left,span_right] using d

theorem d₂_neg (hw : HolAt w x) : d₂ f s x v (-w) = -d₂ f s x v w := by
  have l := h.chart_hol hx hv hw
  have d := (l.holAt_difZ_const left).difZ_dir_neg right
  rw [l.difZ_comm _ left,l.difZ_comm right left] at d
  simpa only [chart_dd rfl rfl,map_neg,span_left,span_right] using d

theorem polar (hw : HolAt w x) :
    d₂ f s x (v+w) (v+w) = d₂ f s x v v + d₂ f s x w w + (2:K) • d₂ f s x v w := by
  have l := h.chart_hol hx hv hw
  have d := (l.holAt_difZ_const (left+right)).difZ_dir_add left right
  rw [l.difZ_comm left,l.difZ_comm right,(l.holAt_difZ_const left).difZ_dir_add,
    (l.holAt_difZ_const right).difZ_dir_add,l.difZ_comm right left] at d
  simp only [chart_dd rfl rfl,map_add,span_left,span_right] at d
  rw [d,two_smul]
  abel

omit hv in
theorem wick_re {Z : Type} [Tint Z B] [Hue B Z] {u : ZConn} (hu : HolAt u x) :
    wick f s x u = re (z₂ f s x u (bar u)) := by
  rw [z₂,tint2,re_pack,re_bar,im_bar,h.d₂_neg hx (hol_im hu) (hol_im hu),sub_neg_eq_add,wick]

variable {C : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  {g : Instrument C} (L : B →ₗ[K] C)

theorem map_d₁_local
    (e : ∀ᶠ t in nhdsZ 0, L (chart f s x v v t) = chart g s x v v t) :
    L (d₁ f s x v) = d₁ g s x v := by
  rw [← chart_d (span_left v v),← chart_d (span_left v v),
    ← (h.chart_hol hx hv hv).difZ_linear]
  exact difZ_congr e _

theorem map_d₂_local (hw : HolAt w x)
    (e : ∀ᶠ t in nhdsZ 0, L (chart f s x v w t) = chart g s x v w t) :
    L (d₂ f s x v w) = d₂ g s x v w := by
  have l := h.chart_hol hx hv hw
  rw [← chart_dd (span_left v w) (span_right v w), ← chart_dd (span_left v w) (span_right v w),
    ← (l.holAt_difZ_const _).difZ_linear]
  apply difZ_congr
  filter_upwards [l.eventually, eventually_eventually_nhdsZ e] with t lt et
  rw [← lt.difZ_linear]
  exact difZ_congr et _

def project (L : B →ₗ[K] C) (f : Instrument B) : Instrument C := fun s x => L (f s x)

theorem map_d₁ : L (d₁ f s x v) = d₁ (project L f) s x v :=
  h.map_d₁_local hx hv L (.of_forall fun _ => rfl)

theorem map_d₂ (hw : HolAt w x) : L (d₂ f s x v w) = d₂ (project L f) s x v w :=
  h.map_d₂_local hx hv L hw (.of_forall fun _ => rfl)

omit hv
variable {u z : ZConn}

theorem map_wick (hu : HolAt u x) :
    L (wick f s x u) = wick (project L f) s x u := by
  rw [wick,map_add,h.map_d₂ hx (hol_re hu) L (hol_re hu),h.map_d₂ hx (hol_im hu) L (hol_im hu),wick]

theorem project_z₂ {Z W : Type} [Tint Z B] [Hue B Z] [Tint W C] [Hue C W]
    (hu : HolAt u x) (hz : HolAt z x) (M : Z → W)
    (pack_map : ∀ r i, M (pack r i) = pack (L r) (L i)) :
    M (z₂ f s x u z) = z₂ (project L f) s x u z := by
  rw [z₂,tint2,pack_map,map_sub,map_add,
    h.map_d₂ hx (hol_re hu) L (hol_re hz),h.map_d₂ hx (hol_im hu) L (hol_im hz),
    h.map_d₂ hx (hol_im hu) L (hol_re hz),h.map_d₂ hx (hol_re hu) L (hol_im hz)]
  rfl

end Audible

namespace Audible
variable (h : Audible f) (hx : Port s x)
include h hx

theorem d₁_hol (hv : HolAt v x) : HolAt (fun y => d₁ f s y v) x := by
  have g := h (hx.linePlay hv)
  refine (atR (jointL g 1)).congr (.of_forall fun y => ?_)
  refine difZ_congr_line (.of_forall fun t => ?_)
  rw [zero_add,smul_eq_mul,mul_one]
  rfl

theorem z₁_hol {Z : Type} [AddCommGroup Z] [Module K Z]
    [Prices Z] [Arcs Z] [Cart Z] [Tint Z B] [Hue B Z] [Plus Z B] [Via K Z B]
    {u : ZConn} (hu : HolAt u x) : HolAt (fun y => z₁ f s y u) x :=
  hol_pack (h.d₁_hol hx (hol_re hu)) (h.d₁_hol hx (hol_im hu))
end Audible

/-! ## Parabolic paths -/

def bend (t : K) : Pair := (t, (2:K)⁻¹ * (t*t))

def curve (s : Kit) (v w : Conn) (t : K) : Conn := plane s v w (bend t)

omit [ArcTheory] in
@[simp] theorem bend_zero : bend 0 = 0 := by simp [bend]

omit [ArcTheory] in
@[simp] theorem curve_zero : curve s v w 0 = s.A := by simp [curve,plane]

omit [ArcTheory] in
theorem bend_hol : HolAt bend 0 :=
  .pair .id (.mul (.const _) (.mul .id .id))

omit [ArcTheory] in
theorem bend_has (t) : HasDifZ bend t 1 (left + t • right) := by
  have i := HasDifZ.id (x:=t) (v:=1)
  refine (i.pair ((HasDifZ.const (2:K)⁻¹).mul (i.mul i))).congr_value ?_
  simp [left,right]
  ring

omit [ArcTheory] in
theorem bend_has_zero : HasDifZ bend 0 1 left := by simpa using bend_has 0

private theorem reparam
    {A B C D : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [Arcs D] {a : A} {c : C} {f : B → C → D} {g : A → B}
    (h : HolAt (Function.uncurry f) (g a,c)) (hg : HolAt g a) :
    HolAt (Function.uncurry fun t => f (g t)) (a,c) := by
  have i := HolAt.id (x:=(a,c))
  exact h.comp (x:=(a,c)) (f:=fun t => (g t.1,t.2))
    ((hg.comp (x:=(a,c)) (f:=Prod.fst) i.fst).pair i.snd)

theorem Port.curvePlay (h : Port s x) (hv : HolAt v x) (hw : HolAt w x) :
    Play s x 0 (curve s v w) where
  port := by rw [curve_zero]; exact h
  hol := reparam (f:=plane s v w)
    (by rw [bend_zero]; exact (h.planePlay hv hw).hol) bend_hol

def speed (f : K → B) : B := difZ f 0 1

def accel (f : K → B) : B := speed (fun t => difZ f t 1)

variable {F : Pair → B}

theorem bend_has_comp (h : HolAt F 0) :
    HasDifZ (fun t => F (bend t)) 0 1 (difZ F 0 left) := by
  have h₀ : HolAt F (bend 0) := by rwa [bend_zero]
  simpa only [bend_zero] using bend_has_zero.comp (g:=F) h₀

theorem bend_accel (h : HolAt F 0) :
    accel (fun t => F (bend t)) =
      difZ F 0 right + difZ (fun p => difZ F p left) 0 left := by
  have h₀ : HolAt F (bend 0) := by rwa [bend_zero]
  have m := (HasDifZ.id.smul (bend_has_comp (h.holAt_difZ_const right))).add
    (bend_has_comp (h.holAt_difZ_const left))
  simp only [zero_smul,add_zero,one_smul,bend_zero] at m
  refine (m.congr ?_).difZ
  filter_upwards [bend_hol.contAtZ.tendsto.eventually h₀.eventually] with t ht
  rw [((bend_has t).comp (g:=F) ht).difZ,ht.difZ_dir_add,ht.difZ_dir_smul,add_comm]

def listen (f : Instrument B) (s : Kit) (v w : Conn) (x : Space) (t : K) : B :=
  readout f s x (curve s v w t)

namespace Audible
variable (h : Audible f) (hx : Port s x) (hv : HolAt v x) (hw : HolAt w x)
include h hx hv hw

theorem speed_listen : speed (listen f s v w x) = d₁ f s x v :=
  ((bend_has_comp (h.chart_hol hx hv hw)).difZ).trans (chart_d (span_left v w))

theorem accel_listen :
    accel (listen f s v w x) = d₁ f s x w + d₂ f s x v v :=
  (bend_accel (h.chart_hol hx hv hw)).trans
    (congrArg₂ (· + ·) (chart_d (span_right v w)) (chart_dd (span_left v w) (span_left v w)))

end Audible

/-! ## Extracting oscillatory factors -/

open scoped ComplexConjugate

def demod (φ : K) (z : KC) : KC := (KC.wave φ)⁻¹ * z

section
omit [ArcTheory]
@[simp] theorem demod_zero (z) : demod 0 z = z := by simp [demod]

theorem undemod (φ z) : KC.wave φ * demod φ z = z :=
  mul_inv_cancel_left₀ (KC.wave_ne_zero _) _

theorem bar_conj (z : KC) : bar z = conj z :=
  Tint.ext ((re_bar z).trans (KC.conj_re z).symm) ((im_bar z).trans (KC.conj_im z).symm)

theorem demod_pair (φ ψ z w) :
    demod (φ-ψ) (z * bar w) = demod φ z * bar (demod ψ w) := by
  simp only [bar_conj,demod,KC.wave_sub,div_eq_mul_inv,map_mul,map_inv₀,KC.conj_wave,
    KC.wave_neg,inv_inv,mul_inv_rev]
  ring

end

theorem Gradient.peel {g p} (h : Gradient g p) (hx : Port s x) {u : ZConn} (hu : HolAt u x) (φ) :
    demod φ (z₁ g s x u) = ∑ i, p i s x • demod φ (slot i u x) := by
  rw [h.z₁_eq hx hu,demod,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul_comm ..

theorem Gradient.peel₂ [FrameTheory] [Theory]
    {g p} (h : Gradient g p) (hx : Port s x) {u z : ZConn}
    (hu : HolAt u x) (hz : HolAt z x) (φ ψ) :
    demod (φ-ψ) (z₂ g s x u (bar z)) =
      ∑ i, demod φ (z₁ (p i) s x u) * bar (demod ψ (slot i z x)) := by
  rw [h.z₂_eq hx hu (hol_bar hz),demod,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : slot i (bar z) x = bar (slot i z x) := slot_linear hz flipPart i fun _ _ => rfl
  rw [e]
  exact demod_pair ..

end Reed

/-! ## Skewness and sound variations -/

variable [Zoom]
open Tint

abbrev Color := Paint KC

/-- Skew projection for waves (as a linear map). -/
def sko : Color →ₗ[K] Color := Drum.skewLinear.restrictScalars K

theorem sko_c (a : KC) (u) : sko (a • u) = a • sko u :=
  Drum.skewLinear.map_smul a u

theorem sko_sko (u) : sko (sko u) = sko u := Drum.skew_skew u

private theorem sk_proj (f : KC →ₗ[K] K) (u : Color) :
    (fun a => (sko u a).map f) = Drum.skewLinear (fun a => (u a).map f) := by
  ext a i j
  change f (Drum.sk (u a) i j) = Drum.sk _ i j
  simp only [Drum.sk,Drum.form,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.transpose_apply,Matrix.map_apply]
  rw [show (2:KC)⁻¹ = ↑((2:K)⁻¹) by simp, ← KC.smul_def, map_smul, smul_eq_mul, map_sub]
  split <;> split <;> simp

theorem sko_re (u) : re (sko u) = Drum.skewLinear (re u) :=
  sk_proj Reed.realPart u

theorem sko_im (u) : im (sko u) = Drum.skewLinear (im u) :=
  sk_proj Reed.imagPart u

theorem sko_pack (u v) : sko (Tint.pack u v) = Tint.pack (Drum.skewLinear u) (Drum.skewLinear v) :=
  Tint.ext (by rw [sko_re,re_pack,re_pack]) (by rw [sko_im,im_pack,im_pack])

namespace Reed

open Drums

structure NoteAt (v : Conn) (x : Space) : Prop where
  hol : HolAt v x
  skew : ∀ᶠ y in nhdsZ x, Drum.skewLinear (v y) = v y

structure ChordAt (u : ZConn) (x : Space) : Prop where
  hol : HolAt u x
  skew : ∀ᶠ y in nhdsZ x, sko (u y) = u y

variable {x : Space} {v w : Conn} {u z : ZConn}

theorem NoteAt.add (h : NoteAt v x) (g : NoteAt w x) : NoteAt (v+w) x :=
  ⟨h.hol.add g.hol,(h.skew.and g.skew).mono fun _ e => by rw [Pi.add_apply,map_add,e.1,e.2]⟩

theorem NoteAt.smul (h : NoteAt v x) (t : K) : NoteAt (t • v) x :=
  ⟨(HolAt.const t).smul h.hol,h.skew.mono fun _ e => by rw [Pi.smul_apply,map_smul,e]⟩

theorem ChordAt.re (h : ChordAt u x) : NoteAt (re u) x :=
  ⟨hol_re h.hol, h.skew.mono fun _ e => (sko_re _).symm.trans (congrArg Tint.re e)⟩

theorem ChordAt.im (h : ChordAt u x) : NoteAt (im u) x :=
  ⟨hol_im h.hol, h.skew.mono fun _ e => (sko_im _).symm.trans (congrArg Tint.im e)⟩

theorem ChordAt.bar (h : ChordAt u x) : ChordAt (bar u) x where
  hol := hol_bar h.hol
  skew := by
    filter_upwards [h.re.skew,h.im.skew] with y r i
    change sko (pack (Tint.re u y) (-Tint.im u y)) = _
    rw [sko_pack,map_neg,r,i]
    rfl

structure Live (s : Kit) (x : Space) : Prop where
  port : Port s x
  sound : s.SoundAt x

namespace Live

variable {s : Kit} (h : Live s x) (hv : NoteAt v x) (hw : NoteAt w x)
include h

theorem note : NoteAt s.A x := ⟨h.port.A,h.sound.skew⟩

include hv hw

theorem on_plane (t : Pair) : NoteAt (plane s v w t) x :=
  h.note.add ((hv.smul t.1).add (hw.smul t.2))

variable [ArcTheory] [Theory] [FrameTheory]

theorem plane_near : ∀ᶠ t in nhdsZ 0, Live (plug s (plane s v w t)) x :=
  (((HolAt.id (x:=(0:Pair))).pair (.const x)).contAtZ.tendsto.eventually
    (h.port.planePlay hv.hol hw.hol).near).mono fun t e =>
    ⟨e,e.toFitAt,(h.on_plane hv hw t).skew⟩

theorem curve_near : ∀ᶠ t in nhdsZ 0, Live (plug s (curve s v w t)) x := by
  have g := bend_hol.contAtZ.tendsto
  rw [bend_zero] at g
  exact g.eventually (h.plane_near hv hw)

/-- Skew quadratic source. -/
theorem d₂_skew :
    Drum.skewLinear (d₂ Kit.wave s x v w) = d₂ Kit.wave s x v w :=
  Audible.wave.map_d₂_local h.port hv.hol _ hw.hol
    ((h.plane_near hv hw).mono fun _ e => Theory.wave_skew e.sound)

omit hv hw

theorem z₂_skew (hu : ChordAt u x) (hz : ChordAt z x) :
    sko (z₂ Kit.wave s x u z) = z₂ Kit.wave s x u z := by
  rw [z₂,tint2,sko_pack,map_sub,map_add,h.d₂_skew hu.re hz.re,h.d₂_skew hu.im hz.im,
    h.d₂_skew hu.im hz.re,h.d₂_skew hu.re hz.im]

theorem wick_skew (hu : ChordAt u x) :
    Drum.skewLinear (wick Kit.wave s x u) = wick Kit.wave s x u := by
  rw [wick,map_add,h.d₂_skew hu.re hu.re,h.d₂_skew hu.im hu.im]

end Live
end Reed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Unary
