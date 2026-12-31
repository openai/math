module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Anchor

/-!
# Pixel calculus

An algebra criterion for checking regularity properties of
pointwise window operations. We only require rational constants,
so can also use this criterion through rotations with conjugation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Axis
open scoped Matrix

variable [Zoom] {A : Type}

structure Oils (P : (A → KC) → Prop) : Prop where
  const (q : ℚ) : P (fun _ => algebraMap ℚ KC q)
  add {f g} : P f → P g → P (fun a => f a + g a)
  mul {f g} : P f → P g → P (fun a => f a * g a)

def Matwise (P : (A → KC) → Prop) (y : A → KM) : Prop :=
  ∀ i j, P (fun a => y a i j)

def Vecwise {ι : Type} (P : (A → KC) → Prop) (v : A → ι → KC) : Prop :=
  ∀ i, P (fun a => v a i)

variable {P : (A → KC) → Prop}

theorem Matwise.transpose {x} (hx : Matwise P x) :
    Matwise P (fun a => (x a)ᵀ) :=
  fun i j => hx j i

namespace Oils

variable (h : Oils P)
include h

theorem zero : P (fun _ => 0) := by
  simpa only [map_zero] using h.const 0

theorem one : P (fun _ => 1) := by
  simpa only [map_one] using h.const 1

theorem half : P (fun _ => EE.half) := h.const _

theorem neg {f} (hf : P f) : P (fun a => -f a) := by
  simpa only [map_neg, map_one, neg_one_mul] using h.mul (h.const (-1)) hf

theorem sub {f g} (hf : P f) (hg : P g) : P (fun a => f a - g a) := by
  simp only [sub_eq_add_neg]
  exact h.add hf (h.neg hg)

theorem sum {ι : Type} [Fintype ι] {f : A → ι → KC} (hf : ∀ i, P (fun a => f a i)) :
    P (fun a => ∑ i, f a i) := by
  have h' : P (∑ i, fun a => f a i) :=
    Finset.sum_induction _ P (fun _ _ => h.add) h.zero fun i _ => hf i
  convert h' using 1
  funext a
  rw [Finset.sum_apply]

variable {x y : A → KM} {u v : A → SW.Vec KC}

theorem matAdd (hx : Matwise P x) (hy : Matwise P y) :
    Matwise P (fun a => x a + y a) :=
  fun i j => h.add (hx i j) (hy i j)

theorem matSub (hx : Matwise P x) (hy : Matwise P y) :
    Matwise P (fun a => x a - y a) :=
  fun i j => h.sub (hx i j) (hy i j)

theorem matSMul {f} (hf : P f) (hx : Matwise P x) :
    Matwise P (fun a => f a • x a) :=
  fun i j => h.mul hf (hx i j)

theorem matOne : Matwise P (fun _ => 1) := by
  intro i j
  simp only [Matrix.one_apply]
  split
  · exact h.one
  · exact h.zero

theorem matMul (hx : Matwise P x) (hy : Matwise P y) :
    Matwise P (fun a => x a * y a) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact h.sum fun k => h.mul (hx i k) (hy k j)

theorem pair (hx : Matwise P x) (hy : Matwise P y) :
    P (fun a => EE.pair (x a) (y a)) := by
  unfold EE.pair
  exact h.sum fun i => h.sum fun j => h.mul (hx i j) (hy i j)

theorem raise (hx : Matwise P x) (hy : Matwise P y) :
    Matwise P (fun a => EE.raise (x a) (y a)) :=
  h.matMul (h.matMul hx hy) hx

theorem mulVec (hx : Matwise P x) (hu : Vecwise P u) :
    Vecwise P (fun a => x a *ᵥ u a) := by
  intro i
  unfold Matrix.mulVec dotProduct
  exact h.sum fun j => h.mul (hx i j) (hu j)

theorem outer (hu : Vecwise P u) (hv : Vecwise P v) :
    Matwise P (fun a => Matrix.vecMulVec (u a) (v a)) :=
  fun i j => h.mul (hu i) (hv j)

theorem sym (hu : Vecwise P u) (hv : Vecwise P v) :
    Matwise P (fun a => EE.sym (u a) (v a)) :=
  fun i j => h.add (h.mul (hu i) (hv j)) (h.mul (hv i) (hu j))

theorem sq (hx : Matwise P x) (hu : Vecwise P u) :
    P (fun a => SW.sq (x a) (u a)) := by
  unfold SW.sq dotProduct
  exact h.sum fun i => h.mul (hu i) (h.mulVec hx hu i)

theorem symm (hx : Matwise P x) :
    Matwise P (fun a => SW.symm (x a)) :=
  h.matSMul h.half (h.matAdd hx hx.transpose)

theorem proj (hu : Vecwise P u) (hv : Vecwise P v) :
    Matwise P (fun a => SW.proj (u a) (v a)) :=
  h.matSub h.matOne (h.outer hv hu)

theorem cut (hu : Vecwise P u) (hv : Vecwise P v) (hx : Matwise P x) :
    Matwise P (fun a => SW.cut (u a) (v a) (x a)) :=
  h.matMul (h.matMul (h.proj hu hv).transpose (h.symm hx)) (h.proj hu hv)

theorem test (hu : Vecwise P u) (hv : Vecwise P v) (hx : Matwise P x) :
    Matwise P (fun a => SW.test (u a) (v a) (x a)) :=
  h.matMul (h.matMul (h.proj hu hv) (h.symm hx)) (h.proj hu hv).transpose

theorem partner (hx : Matwise P x) (hu : Vecwise P u) (hv : Vecwise P v) :
    Vecwise P (fun a => SW.partner (x a) (u a) (v a)) :=
  fun i => h.sub (h.mulVec hx hv i) (h.mul (h.mul h.half (h.sq hx hv)) (hu i))

theorem virtual {iq} (hx : Matwise P x) (hu : Vecwise P u) (hv : Vecwise P v)
    (hi : P iq) (hy : Matwise P y) :
    Matwise P (fun a => SW.virtual (x a) (u a) (v a) (iq a) (y a)) :=
  let hz := h.test hu hv hy
  h.matSMul hi (h.cut hu hv (h.matSub (h.raise hx hz)
    (h.matSMul (h.mul h.half (h.pair hx hz)) hx)))

theorem complement (hx : Matwise P x) (hu : Vecwise P u) (hv : Vecwise P v) (hy : Matwise P y) :
    Matwise P (fun a => SW.complement (x a) (u a) (v a) (y a)) :=
  let hr := h.partner hx hu hv
  let he := h.matSub hx (h.sym hu hr)
  let hz := h.test hu hv hy
  h.cut hu hv <| h.matAdd
    (h.matSub
      (h.matSMul (h.mul h.half (h.pair he hz)) (h.outer hr hr))
      (h.sym hr (h.mulVec he (h.mulVec hz hr))))
    (h.matSMul (h.mul h.half (h.sq hz hr)) he)

variable {g : A → Fin 2 → KM}

theorem readTT (hx : Matwise P x) (hg : ∀ i, Matwise P fun a => g a i) (hy : Matwise P y) :
    Vecwise P (fun a => SW.readTT (x a) (g a) (y a)) :=
  fun i => h.mul h.half (h.pair (h.raise hx (hg i)) hy)

theorem writeTT (hg : ∀ i, Matwise P fun a => g a i) {t} (ht : Vecwise P t) :
    Matwise P (fun a => SW.writeTT (g a) (t a)) := by
  intro i j
  simp only [SW.writeTT, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact h.sum fun k => h.mul (ht k) (hg k i j)

end Oils

namespace Pixelwise
variable {p : A → Pixel KC} (hp : Pixelwise p P) (h : Oils P)
include hp h

variable {y : A → KM}

theorem Y (hy : Matwise P y) :
    Matwise P (fun a => (p a).Y (y a)) :=
  h.matSMul hp.scale (h.matMul (h.matMul (Matwise.transpose hp.jac) hy) hp.jac)

theorem back (hy : Matwise P y) :
    Matwise P (fun a => (p a).back (y a)) :=
  h.matSMul hp.iscale (h.matMul (h.matMul (Matwise.transpose hp.ijac) hy) hp.ijac)

theorem load (hy : Matwise P y) :
    Matwise P (fun a => (p a).load (y a)) :=
  h.matSMul hp.factor (h.matMul (h.matMul hp.ijac hy) (Matwise.transpose hp.ijac))

theorem slice (hy : Matwise P y) :
    Matwise P (fun a => (p a).slice (y a)) :=
  hp.back h (h.cut hp.p' hp.v (hp.Y h hy))

theorem invert (hy : Matwise P y) :
    Matwise P (fun a => (p a).invert (y a)) :=
  h.matSMul hp.n2 (hp.back h (h.virtual hp.m hp.p' hp.v hp.iq (hp.load h hy)))

theorem comp (hy : Matwise P y) :
    Matwise P (fun a => (p a).comp (y a)) :=
  h.matSMul hp.n2 (hp.back h (h.complement hp.m hp.p' hp.v (hp.load h hy)))

theorem label (hy : Matwise P y) :
    Vecwise P (fun a => (p a).label (y a)) :=
  fun i => h.mul hp.iamp (h.readTT hp.u hp.h (hp.Y h hy) i)

theorem emit {t} (ht : Vecwise P t) :
    Matwise P (fun a => (p a).emit (t a)) :=
  hp.back h (h.matSMul hp.amp (h.writeTT hp.h ht))

theorem make (hy : Matwise P y) :
    Vecwise P (fun a => (p a).make (y a)) :=
  fun i => h.mul (h.mul (h.mul (h.mul (h.mul hp.n1 h.half) h.half) hp.iamp) hp.b)
    (h.pair (hp.h i) (hp.load h hy))

end Pixelwise

/-! ## A convenient entrywise criterion -/

/-- Selectors of Pixel entries. -/
inductive PixelEntry : (Pixel KC → KC) → Prop where
  | jac (i j) : PixelEntry (fun x => x.jac i j)
  | ijac (i j) : PixelEntry (fun x => x.ijac i j)
  | scale : PixelEntry (fun x => x.scale)
  | iscale : PixelEntry (fun x => x.iscale)
  | m (i j) : PixelEntry (fun x => x.m i j)
  | u (i j) : PixelEntry (fun x => x.u i j)
  | p (i) : PixelEntry (fun x => x.p i)
  | v (i) : PixelEntry (fun x => x.v i)
  | iq : PixelEntry (fun x => x.iq)
  | h (k i j) : PixelEntry (fun x => x.h k i j)
  | amp : PixelEntry (fun x => x.amp)
  | iamp : PixelEntry (fun x => x.iamp)
  | b : PixelEntry (fun x => x.b)
  | factor : PixelEntry (fun x => x.factor)
  | n1 : PixelEntry (fun x => x.n1)
  | n2 : PixelEntry (fun x => x.n2)

namespace Pixelwise
variable {p : A → Pixel KC}

theorem entry (hp : Pixelwise p P) {r} (hr : PixelEntry r) :
    P (fun a => r (p a)) := by
  cases hr with
  | jac i j => exact hp.jac i j
  | ijac i j => exact hp.ijac i j
  | scale => exact hp.scale
  | iscale => exact hp.iscale
  | m i j => exact hp.m i j
  | u i j => exact hp.u i j
  | p i => exact hp.p' i
  | v i => exact hp.v i
  | iq => exact hp.iq
  | h k i j => exact hp.h k i j
  | amp => exact hp.amp
  | iamp => exact hp.iamp
  | b => exact hp.b
  | factor => exact hp.factor
  | n1 => exact hp.n1
  | n2 => exact hp.n2

theorem of_entry (h : ∀ r, PixelEntry r → P (fun a => r (p a))) :
    Pixelwise p P where
  jac i j := h _ (.jac i j)
  ijac i j := h _ (.ijac i j)
  scale := h _ .scale
  iscale := h _ .iscale
  m i j := h _ (.m i j)
  u i j := h _ (.u i j)
  p' i := h _ (.p i)
  v i := h _ (.v i)
  iq := h _ .iq
  h k i j := h _ (.h k i j)
  amp := h _ .amp
  iamp := h _ .iamp
  b := h _ .b
  factor := h _ .factor
  n1 := h _ .n1
  n2 := h _ .n2

theorem mono (hp : Pixelwise p P) {Q : (A → KC) → Prop} (h : ∀ f, P f → Q f) :
    Pixelwise p Q :=
  of_entry fun _ hr => h _ (hp.entry hr)

end Pixelwise

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
