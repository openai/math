module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Hall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Edit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspCabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnWage

/-!
# Comparison records at a positive choke step

The steps (D9) maintain a succession of actual record/shadow
record pairs. The latter acts within the vacuum chamber with the bare
load. At a step we spend on a transaction to chop the axial
violations — the invariants allow some *debt* in this process.

Here are predicates used to reason simultaneously about change,
memory and debt. We use the linear estimate in a hall through
`Profitable`, the shape needed by the nonlinear comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Kiln

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]

abbrev dusk (b : Book) := Rung.steps b.page

/-- A price near order. -/
abbrev rent (b : Book) (j : ℕ) (s : ℝ) :=
  b.pay j (Rung.order + s)

abbrev dry (b : Book) (s : ℝ) := rent b (dusk b) s

abbrev dot (b : Book) := b.f * b.page.v 223
abbrev weal (b : Book) := b.f * b.page.v 224

variable {m : Menu}

def Through (D : Set (KV 4)) (q : ℝ) (u : Packet m) : Prop :=
  ∀ X ∈ D, Here X q u

def Only (D : Set (KV 4)) (u : Packet m) : Prop :=
  ∀ a z, z.2 ∉ D → u a z = 0

def Agrees (D : Set (KV 4)) (u v : Packet m) : Prop :=
  ∀ a z, z.2 ∈ D → u a z = v a z

/-! ## Regional prices -/

section

variable {D E : Set (KV 4)} {p q : ℝ} {u v w z : Packet m}
omit [Place.Socket]

theorem through (h : Price p u) : Through D p u :=
  fun _ _ a k => h a (k,_)

theorem through_iff :
    Through D p u ↔ ∀ a z, z.2 ∈ D → Price p (u a z) :=
  ⟨fun h a z x => h _ x a z.1, fun h X x a k => h a (k,X) x⟩

namespace Through

theorem weaken (h : Through D p u) (l : q ≤ p) : Through D q u :=
  fun _ x a k => (h _ x a k).mono l

theorem restrict (h : Through D p u) (g : E ⊆ D) : Through E p u :=
  fun _ x => h _ (g x)

theorem zero : Through D p (0 : Packet m) := through .zero

theorem add (h : Through D p u) (g : Through D p v) :
    Through D p (u + v) :=
  fun _ x a k => (h _ x a k).add (g _ x a k)

theorem neg (h : Through D p u) : Through D p (-u) :=
  fun _ x a k => (h _ x a k).neg

theorem sub (h : Through D p u) (g : Through D p v) :
    Through D p (u - v) :=
  fun _ x a k => (h _ x a k).sub (g _ x a k)

theorem flip (h : Through D p (u-v)) : Through D p (v-u) :=
  neg_sub u v ▸ h.neg

theorem link (h : Through D p (u-v)) (g : Through D p (v-w)) : Through D p (u-w) := by
  simpa only [sub_add_sub_cancel] using h.add g

theorem pass (h : Through D p (u-v)) (g : Through D p v) : Through D p u :=
  sub_add_cancel u v ▸ h.add g

theorem diff_add (h : Through D p (u-w)) (g : Through D p (v-z)) :
    Through D p ((u+v)-(w+z)) :=
  sub_add_sub_comm u w v z ▸ h.add g

theorem diff_sub (h : Through D p (u-w)) (g : Through D p (v-z)) :
    Through D p ((u-v)-(w-z)) :=
  sub_sub_sub_comm u w v z ▸ h.sub g

theorem transfer (h : Through D p u) (e : Agrees D v u) : Through D p v :=
  through_iff.mpr fun a z x => (e a z x).symm ▸ through_iff.mp h a z x

end Through

namespace Agrees

theorem refl (u : Packet m) : Agrees D u u :=
  fun _ _ _ => rfl

theorem symm (h : Agrees D u v) : Agrees D v u :=
  fun a z x => (h a z x).symm

theorem trans (h : Agrees D u v) (g : Agrees D v w) : Agrees D u w :=
  fun a z x => (h a z x).trans (g a z x)

theorem restrict (h : Agrees D u v) (g : E ⊆ D) : Agrees E u v :=
  fun a z x => h a z (g x)

theorem add (h : Agrees D u w) (g : Agrees D v z) : Agrees D (u+v) (w+z) :=
  fun a z x => congrArg₂ (· + ·) (h a z x) (g a z x)

theorem sub (h : Agrees D u w) (g : Agrees D v z) : Agrees D (u-v) (w-z) :=
  fun a z x => congrArg₂ (· - ·) (h a z x) (g a z x)

theorem zero_iff : Agrees D (u-v) 0 ↔ Agrees D u v :=
  ⟨fun h a z x => sub_eq_zero.mp (h a z x),
   fun h a z x => sub_eq_zero.mpr (h a z x)⟩

theorem price (h : Agrees D u v) : Through D p (u-v) :=
  Through.zero.transfer (zero_iff.mpr h)

theorem of_price (h : ∀ r, Through D r (u-v)) : Agrees D u v :=
  fun a z x => eq_of_price (fun r => through_iff.mp (h r) a z x)

end Agrees

namespace Only

theorem zero : Only D (0 : Packet m) := fun _ _ _ => rfl

theorem mono (h : Only D u) (g : D ⊆ E) : Only E u :=
  fun a z x => h a z (x <| g ·)

theorem add (h : Only D u) (g : Only D v) : Only D (u+v) := by
  intro a z x
  rw [Pi.add_apply,Pi.add_apply,h a z x,g a z x, add_zero]

theorem sub (h : Only D u) (g : Only D v) : Only D (u-v) := by
  intro a z x
  rw [Pi.sub_apply,Pi.sub_apply,h a z x,g a z x,sub_zero]

theorem inter (h : Only D u) (g : Only E u) : Only (D ∩ E) u := by
  intro a z x
  by_cases y : z.2 ∈ D
  · exact g a z (fun t => x ⟨y,t⟩)
  exact h a z y

theorem price (h : Only D u) (g : Through D p u) : Price p u := by
  intro a z
  by_cases y : z.2 ∈ D
  · exact through_iff.mp g a z y
  rw [h a z y]
  exact .zero

theorem extend (h : Only E u) (g : Through (D ∩ E) p u) : Through D p u := by
  apply through_iff.mpr
  intro a z x
  by_cases y : z.2 ∈ E
  · exact through_iff.mp g a z ⟨x,y⟩
  rw [h a z y]
  exact .zero

end Only

end

variable {b : Book} (o : Office b) (j : ℕ)

/-- Relative to pilot. -/
def wake (Y : Page b) : Packet b.page :=
  fun a => total Y a - inert (o.oracle.venue a)

/-- Indebted TT launch. -/
def debt (K : Packet b.page) : Packet b.page :=
  fun a => K a - (o.rig.dock.ops .wall).C (K a)

abbrev late (j : ℕ) := Age.wage j true

abbrev Room := o.hearth (late j)

/-- A complete thread from the chamber. -/
structure Weft (x : Packet b.page) : Prop where
  cabin : Cabin o (late j) x
  met : x.Met (Room o j)

/-- The retained parts of the metric. -/
structure Yarn (u : Packet b.page) : Prop extends Weft o j u where
  tt : tt o u = u

/-- Used for linearized recovery of a difference. -/
def Profitable (ceiling : ℝ) (slack u : Packet b.page) : Prop :=
  ∀ t ∈ hours b, coreTime j ≤ t → ∀ p ≤ ceiling,
    Through (hall o.a t) p (forceP o 0 u + slack) →
    Through (hall o.a t) (p - dot b) u

structure Plumb (ceiling : ℝ) (u : Packet b.page) (g : Bass) : Prop where
  met : (Room o j).Met g
  symm (a x) : (g a x).IsSymm
  price : Price ceiling g
  pin (a X) : X ∈ hall o.a (coreTime j) →
    Pin.Normal o.a ((u.split.1 - g) a) X

/-- Through the fund: bare-vacuum record and an extension to a
usable full packet for comparison. -/
structure Warp (Y : Page b) (x : Packet b.page) : Prop where
  legal : Legal o (late j) Y
  bare : Through (fund o.a) (dry b 8) (out o .bare Y).F
  weft : Weft o j x
  agrees : Agrees (awning o.a j) x (wake o Y)

/-- Lack of smoke: the comparison fuel and actual fuel match to
high order, in the chamber. -/
def ClearAir (Y : Page b) (x : Packet b.page) : Prop :=
  Through (awning o.a j) (dry b 7)
    (coat o (.mac none) .bare Y - (tt o x).split.2)

/-- Pay as arranged in fresh launch modes, within small error. -/
def Prints (Y : Page b) (charge : Packet b.page) : Prop :=
  ∃ e : Packet b.page, Price (dry b 7) e ∧
    Lifts (Function.uncurry e) ∧
    ∀ d l, CartInt l → channel l.1 ∈ Kin.fresh j →
      Packet.seats (coat o .wall .bare Y - charge - e) d l = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step
