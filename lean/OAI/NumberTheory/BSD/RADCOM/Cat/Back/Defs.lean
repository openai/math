module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR

/-- Data of the strict mirror. Laws separate (for unconditional
choice of data). `perp`, `orth` should automatically clip to their
host. -/
structure Mirror (C : Sheet) where
  cat : Sheet
  ob : C.Ob ≃ cat.Ob
  arr : C.Arr ≃ cat.Arr
  perp : C.Ob → C.Cut → cat.Cut
  orth : C.Ob → cat.Cut → C.Cut

variable {C : Sheet}

/-- Core laws of the strict mirror. -/
structure Mirror.Laws (m : C.Mirror) : Prop where
  arr_on (f) : m.arr f :ₒ m.ob f.tgt ⟶ m.ob f.src
  ob_zero : m.ob 0 = 0
  ob_plus (X Y) : m.ob (X ⊞ Y) = m.ob X ⊞ m.ob Y
  arr_id (X) : m.arr X.id = (m.ob X).id
  arr_comp {f g : C.Arr} : f.tgt = g.src → m.arr (g ⊚ f) = m.arr f ⊚ m.arr g
  arr_add {f g : C.Arr} : f.Par g → m.arr (f + g) = m.arr f + m.arr g
  arr_fst (X Y) : m.arr (X.fst Y) = (m.ob X).inl (m.ob Y)
  arr_snd (X Y) : m.arr (X.snd Y) = (m.ob X).inr (m.ob Y)
  perp_le (X U) : m.perp X U ≤ (m.ob X).full
  orth_le (X V) : m.orth X V ≤ X.full
  perp_orth (X V) : m.perp X (m.orth X V) = V ⊓ (m.ob X).full
  orth_perp (X U) : m.orth X (m.perp X U) = U ⊓ X.full
  perp_anti (X) : Antitone (m.perp X)
  orth_anti (X) : Antitone (m.orth X)
  perp_comap (f : C.Arr) {U} : U ≤ f.tgt.full →
    m.perp f.src (f.comap U) = (m.arr f).map (m.perp f.tgt U)

/-- Existence (via a seed). -/
class MirrorExists : Prop where
  mirror (C : Sheet) : ∃ m : C.Mirror, m.Laws

/-- Package including instances. -/
structure BackKit (C : Sheet) extends C.Mirror where
  ab [C.Ab] : cat.Ab
  tens [C.Tensor] : cat.Tensor
  rect [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] :
    letI := tens; cat.Rectangle
  bi [C.Tensor] [C.Biexact] : let := tens; cat.Biexact
  charge : C.Charge → cat.Charge
  length [C.Length] : cat.Length
  ranked [C.Length] [C.Ranked] : let := length; cat.Ranked
  complete [C.Length] [C.Complete] : let := length; cat.Complete
  prod [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] [C.Length] [C.ProductLength] :
    let := tens; let := rect; let := length; cat.ProductLength

namespace BackKit

attribute [local instance] ab tens rect length

/-- Compatibility laws. -/
structure Laws (k : C.BackKit) : Prop extends k.toMirror.Laws where
  arr_incl [C.Ab] (X U) : k.arr (X.incl U) = (k.ob X).proj (k.perp X U)
  arr_proj [C.Ab] (X U) : k.arr (X.proj U) = (k.ob X).incl (k.perp X U)
  ob_one [C.Tensor] : k.ob 1 = 1
  ob_mul [C.Tensor] (X Y) : k.ob (X*Y) = k.ob X * k.ob Y
  arr_mul [C.Tensor] (f g) : k.arr (f*g) = k.arr f * k.arr g
  arr_swap [C.Tensor] (X Y) : k.arr (X.swap Y) = (k.ob Y).swap (k.ob X)
  charge_perp (q : C.Charge) {X U} : U ≤ X.full →
    k.charge q (k.perp X U) = q.obj X - q U
  len_perp [C.Length] {X U} : U ≤ X.full → len (k.perp X U) = X.rk - len U

/-- Opaque boundary for package data. -/
opaque pick (C : Sheet) : {k : C.BackKit // (∃ k' : C.BackKit, k'.Laws) → k.Laws} := by
  classical
  by_cases h : ∃ k : C.BackKit, k.Laws
  · exact ⟨h.choose, fun _ => h.choose_spec⟩
  exact ⟨{
    cat := C
    ob := Equiv.refl _
    arr := Equiv.refl _
    perp := fun _ => id
    orth := fun _ => id
    ab := inferInstance
    tens := inferInstance
    rect := inferInstance
    bi := inferInstance
    charge := id
    length := inferInstance
    ranked := inferInstance
    complete := inferInstance
    prod := inferInstance
  }, fun e => (h e).elim⟩

end BackKit

def backKit (C : Sheet) : C.BackKit := (BackKit.pick C).val

/-- Service asserting the laws. -/
class BackAPI : Prop where
  laws (C : Sheet) : C.backKit.Laws

def Back (C : Sheet) : Sheet := C.backKit.cat

instance [C.Ab] : C.Back.Ab := C.backKit.ab
instance [C.Tensor] : C.Back.Tensor := C.backKit.tens
instance [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] : C.Back.Rectangle := C.backKit.rect
instance [C.Tensor] [C.Biexact] : C.Back.Biexact := C.backKit.bi
instance [C.Length] : C.Back.Length := C.backKit.length
instance [C.Length] [C.Ranked] : C.Back.Ranked := C.backKit.ranked
instance [C.Length] [C.Complete] : C.Back.Complete := C.backKit.complete
instance [C.Tensor] [C.Ab] [C.Biexact] [C.Rectangle] [C.Length] [C.ProductLength] :
    C.Back.ProductLength := C.backKit.prod

def Ob.back : C.Ob → C.Back.Ob := C.backKit.ob
def Ob.front : C.Back.Ob → C.Ob := C.backKit.ob.symm
def Arr.back : C.Arr → C.Back.Arr := C.backKit.arr
def Arr.front : C.Back.Arr → C.Arr := C.backKit.arr.symm

/-- From the primal cut to a cut on `X.back`. First clip to `X`. -/
def Ob.perp : C.Ob → C.Cut → C.Back.Cut := C.backKit.perp

/-- From a cut on `X.back` (else first clip) to a primal cut. -/
def Ob.orth : C.Ob → C.Back.Cut → C.Cut := C.backKit.orth

def Charge.back : C.Charge → C.Back.Charge := C.backKit.charge

namespace Ob

@[simp] theorem front_back (X : C.Ob) : X.back.front = X :=
  C.backKit.ob.symm_apply_apply X

@[simp] theorem back_front (Y : C.Back.Ob) : Y.front.back = Y :=
  C.backKit.ob.apply_symm_apply Y

variable [BackAPI]

@[simp] theorem back_zero : (0 : C.Ob).back = 0 :=
  (BackAPI.laws C).ob_zero

@[simp] theorem back_plus (X Y : C.Ob) : (X ⊞ Y).back = X.back ⊞ Y.back :=
  (BackAPI.laws C).ob_plus X Y

theorem perp_le (X : C.Ob) (U : C.Cut) : X.perp U ≤ X.back.full :=
  (BackAPI.laws C).perp_le X U

theorem orth_le (X : C.Ob) (V : C.Back.Cut) : X.orth V ≤ X.full :=
  (BackAPI.laws C).orth_le X V

theorem perp_anti (X : C.Ob) : Antitone X.perp :=
  (BackAPI.laws C).perp_anti X

theorem orth_anti (X : C.Ob) : Antitone X.orth :=
  (BackAPI.laws C).orth_anti X

theorem perp_orth_inf (X : C.Ob) (V : C.Back.Cut) :
    X.perp (X.orth V) = V ⊓ X.back.full :=
  (BackAPI.laws C).perp_orth X V

theorem orth_perp_inf (X : C.Ob) (U : C.Cut) :
    X.orth (X.perp U) = U ⊓ X.full :=
  (BackAPI.laws C).orth_perp X U

theorem perp_orth {X : C.Ob} {V : C.Back.Cut} (h : V ≤ X.back.full) :
    X.perp (X.orth V) = V := by rw [perp_orth_inf, inf_of_le_left h]

theorem orth_perp {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    X.orth (X.perp U) = U := by rw [orth_perp_inf, inf_of_le_left h]

@[simp] theorem back_id (X : C.Ob) : X.id.back = X.back.id :=
  (BackAPI.laws C).arr_id X

theorem back_incl [C.Ab] (X : C.Ob) (U : C.Cut) :
    (X.incl U).back = X.back.proj (X.perp U) :=
  (BackAPI.laws C).arr_incl X U

theorem back_proj [C.Ab] (X : C.Ob) (U : C.Cut) :
    (X.proj U).back = X.back.incl (X.perp U) :=
  (BackAPI.laws C).arr_proj X U

theorem back_fst (X Y : C.Ob) : (X.fst Y).back = X.back.inl Y.back :=
  (BackAPI.laws C).arr_fst X Y

theorem back_snd (X Y : C.Ob) : (X.snd Y).back = X.back.inr Y.back :=
  (BackAPI.laws C).arr_snd X Y

theorem len_perp [C.Length] {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    len (X.perp U) = X.rk - len U :=
  (BackAPI.laws C).len_perp h

variable [C.Tensor]

@[simp] theorem back_one : (1 : C.Ob).back = 1 :=
  (BackAPI.laws C).ob_one

theorem back_mul (X Y : C.Ob) : (X * Y).back = X.back * Y.back :=
  (BackAPI.laws C).ob_mul X Y

theorem back_swap (X Y : C.Ob) : (X.swap Y).back = Y.back.swap X.back :=
  (BackAPI.laws C).arr_swap X Y

end Ob

theorem Charge.back_perp [BackAPI] (q : C.Charge) {X : C.Ob} {U : C.Cut} (h : U ≤ X.full) :
    q.back (X.perp U) = q.obj X - q U :=
  (BackAPI.laws C).charge_perp q h

namespace Arr

@[simp] theorem front_back (f : C.Arr) : f.back.front = f :=
  C.backKit.arr.symm_apply_apply f

@[simp] theorem back_front (g : C.Back.Arr) : g.front.back = g :=
  C.backKit.arr.apply_symm_apply g

variable [BackAPI]

theorem back_on (f : C.Arr) : f.back :ₒ f.tgt.back ⟶ f.src.back :=
  (BackAPI.laws C).arr_on f

@[simp] theorem src_back (f : C.Arr) : f.back.src = f.tgt.back := f.back_on.src
@[simp] theorem tgt_back (f : C.Arr) : f.back.tgt = f.src.back := f.back_on.tgt

theorem back_comp_of_eq {f g : C.Arr} (h : f.tgt = g.src) :
    (g ⊚ f).back = f.back ⊚ g.back :=
  (BackAPI.laws C).arr_comp h

theorem back_add_of_par {f g : C.Arr} (h : f.Par g) :
    (f + g).back = f.back + g.back :=
  (BackAPI.laws C).arr_add h

theorem back_mul [C.Tensor] (f g : C.Arr) : (f * g).back = f.back * g.back :=
  (BackAPI.laws C).arr_mul f g

theorem perp_comap_of_le (f : C.Arr) {U : C.Cut} (h : U ≤ f.tgt.full) :
    f.src.perp (f.comap U) = f.back.map (f.tgt.perp U) :=
  (BackAPI.laws C).perp_comap f h

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
