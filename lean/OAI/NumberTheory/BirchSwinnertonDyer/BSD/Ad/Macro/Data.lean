module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Wire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.CapsDefs

/-!
# Macroscopic objects

Objects are families of classical points (finite label wires),
with eventual uniform temperature bounds and vanishing normalized
self/negation defects. We quotient by the order relation: two
objects are identified iff the defects in both directions vanish.

For a concrete construction, use outgoing normalized gap to all
other valid families as an invariant. Basic operations are defined
using a fixed representative; independence will follow from the
finite-wire computations.

This realizes the macroscopic order on finite wires of Ad D.7.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro

variable {I : Type}

/-- Candidates for representatives. -/
abbrev Flock (e : Macro I) (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] :=
  ∀ i, (e.s i).Sky (X i)

variable {e : Macro I}
variable {X Y : I → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]

namespace Flock

@[expose] section

def defect (p : e.Flock X) (f : Wire X Y) (q : e.Flock Y) :=
  e.scale (fun i => (p i).defect (f i) (q i))

def Bounded (p : e.Flock X) : Prop :=
  ∃ a b, ∀ᶠ i in e.filter, (p i).Caps a b

structure Valid (p : e.Flock X) : Prop where
  bounded : p.Bounded
  same : p.defect (Wire.id X) p = 0
  neg : p.defect (-Wire.id X) p = 0

open Classical in
def reset (p : e.Flock X) : e.Flock X :=
  if p.Valid then p else fun i => (e.s i).beacon (X i) 0

end

lemma Valid.reset {p : e.Flock X} (h : p.Valid) : p.reset = p := _root_.ite_eq_left h

private def signature (p : e.Flock X) (q : {q : e.Flock X // q.Valid}) :=
  p.reset.defect (Wire.id X) q.val

end Flock

private structure Codec (e : Macro I) (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] where
  carrier : Type 1
  obj : e.Flock X → carrier
  surj : Function.Surjective obj
  kernel : ∀ {p q}, obj p = obj q ↔ p.signature = q.signature

private noncomputable opaque code (e : Macro I) (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] :
    Codec e X := {
  carrier := Set.range (Flock.signature (e := e) (X := X))
  obj p := ⟨_, p, rfl⟩
  surj := by rintro ⟨_,p,rfl⟩; exact ⟨p, rfl⟩
  kernel := ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
}

/-- Macroscopic objects. -/
def Obj (e : Macro I) (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] :
    Type 1 :=
  (code e X).carrier

def Flock.obj (p : e.Flock X) : e.Obj X :=
  (code e X).obj p

lemma Flock.obj_surj : Function.Surjective (Flock.obj (e := e) (X := X)) :=
  (code e X).surj

lemma Flock.kernel {p q : e.Flock X} :
    p.obj = q.obj ↔ ∀ r, Valid r →
      p.reset.defect (Wire.id X) r = q.reset.defect (Wire.id X) r :=
  (code e X).kernel.trans ⟨fun h r hr => congrFun h ⟨r,hr⟩,
    fun h => funext (fun r => h _ r.property)⟩

def anchor (e : Macro I) (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (t : ℝ) : e.Obj X :=
  Flock.obj (fun i => (e.s i).beacon (X i) t)

namespace Obj

instance : Nonempty (e.Obj X) := ⟨e.anchor X 0⟩

/-- Represents this object. -/
structure Rep (x : e.Obj X) (p : e.Flock X) : Prop where
  valid : p.Valid
  obj_eq : p.obj = x

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Flock.Valid.rep {p : e.Flock X} (h : p.Valid) : p.obj.Rep p :=
  ⟨h,rfl⟩

lemma Rep.unique {x y : e.Obj X} {p : e.Flock X} (h : x.Rep p) (k : y.Rep p) :
    x = y :=
  h.obj_eq.symm.trans k.obj_eq

/-- A chosen representative. -/
@[expose] def flock (x : e.Obj X) : e.Flock X :=
  Classical.epsilon x.Rep

-- Keep the numerical invariants sealed.
private structure Readout (e : Macro I) (X : I → Type)
    [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] where
  len (x : e.Obj X) : Dim e.u
  len_eq : ∀ x, len x = e.scale (fun i => (x.flock i).len)
  d2 (x y : e.Obj X) : Dim e.u
  d2_eq : ∀ x y, d2 x y = e.scale (fun i => dist (x.flock i) (y.flock i) ^ 2)

private noncomputable opaque readout (e : Macro I) (X : I → Type)
    [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] : Readout e X := {
  len x := e.scale (fun i => (x.flock i).len)
  len_eq _ := rfl
  d2 x y := e.scale (fun i => dist (x.flock i) (y.flock i) ^ 2)
  d2_eq _ _ := rfl
}

private noncomputable opaque readoutWire (e : Macro I) (X Y : I → Type)
    [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)] :
    {D : e.Obj X → Wire X Y → e.Obj Y → Dim e.u //
      ∀ x f y, D x f y = x.flock.defect f y.flock} :=
  ⟨fun x f y => x.flock.defect f y.flock, fun _ _ _ => rfl⟩

def len (x : e.Obj X) : Dim e.u := (readout e X).len x

def d2 (x y : e.Obj X) : Dim e.u := (readout e X).d2 x y

def defect (x : e.Obj X) (f : Wire X Y) (y : e.Obj Y) : Dim e.u :=
  (readoutWire e X Y).val x f y

lemma len_flock (x : e.Obj X) : x.len = e.scale (fun i => (x.flock i).len) :=
  (readout e X).len_eq x

lemma d2_flock (x y : e.Obj X) :
    x.d2 y = e.scale (fun i => dist (x.flock i) (y.flock i) ^ 2) :=
  (readout e X).d2_eq x y

lemma defect_flock (x : e.Obj X) (f : Wire X Y) (y : e.Obj Y) :
    x.defect f y = x.flock.defect f y.flock :=
  (readoutWire e X Y).property x f y


lemma anchor_obj (e : Macro I) (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (t : ℝ) : e.anchor X t = Flock.obj (fun i => (e.s i).beacon (X i) t) := by rfl

def shift (x : e.Obj X) (t : ℝ) : e.Obj X :=
  Flock.obj fun i => (x.flock i).shift t

def tensor (x : e.Obj X) (y : e.Obj Y) : e.Obj (Pair X Y) :=
  Flock.obj fun i => (x.flock i).ten (y.flock i)

lemma shift_obj (x : e.Obj X) (t : ℝ) :
    x.shift t = Flock.obj (fun i => (x.flock i).shift t) := by rfl

lemma tensor_obj (x : e.Obj X) (y : e.Obj Y) :
    x.tensor y = Flock.obj (fun i => (x.flock i).ten (y.flock i)) := by rfl

/-- Defect of identity arrow (argument order: target then source!). -/
@[expose] def D (x y : e.Obj X) := y.defect (Wire.id X) x

/-- A label wire is an arrow iff it has vanishing macroscopic defect. -/
@[expose] def Arrow (x : e.Obj X) (f : Wire X Y) (y : e.Obj Y) : Prop :=
  x.defect f y = 0

instance : LE (e.Obj X) := ⟨fun x y => x.D y = 0⟩

/-- Order bounds by anchor temperatures. -/
structure Caps (x : e.Obj X) (a b : ℝ) : Prop where
  le : a ≤ b
  lo : e.anchor X a ≤ x
  hi : x ≤ e.anchor X b

/-- Quotient along a surjective wire. Other inputs unspecified. Characterized
by `defect_out`. -/
@[expose] def out (x : e.Obj X) (q : Wire X Y) : e.Obj Y :=
  Classical.epsilon fun y => ∀ z, z.D y = x.defect q z

/-- Subgroup along an injective wire. Other inputs unspecified. -/
@[expose] def ins (x : e.Obj X) (j : Wire Y X) : e.Obj Y :=
  Classical.epsilon fun y => ∀ z, y.D z = z.defect j x

end Obj

/-- Full-index objects on labels drawn from the outer scale only. -/
abbrev Box (e : Macro I) (X : I → Type)
    [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] :=
  e.full.Obj (fun j => X j.1)

end BSD.Ad.Macro

end OAI.NumberTheory.BirchSwinnertonDyer
