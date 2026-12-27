module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Register
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Input


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Common TruncPath
open scoped Analytic _root_.Matrix

open Coeff Coeff.Register

variable {A B C Y : Primary} {p : Nat.Primes}
variable {π : A ⟶ Primary.unit} {σ : B ⟶ Primary.unit} {τ : C ⟶ Primary.unit}


open Fax Filter

namespace Fax.FormIn

variable (x : FormIn A p)

def page : (slip p).sec A.obj :=
  (⟨fun ℓ => ⟨x.v ℓ, x.fixed ℓ ℓ.property⟩,
    (mem_limited ..).mpr (x.integ.mono fun _ h _ => h)⟩,
    ⟨x.period, fun _ => x.phi⟩)

lemma unitary_of_eq (h : (slip p).map π.hom x.page = oneSlip p) : x.Unitary π :=
  ⟨fun ℓ e => congrArg (fun z => (z.1.val ⟨ℓ,e⟩).val ()) h, congrArg (fun z => z.2.val.val) h⟩

lemma align_of_eq (y : FormIn B p) (f : A.obj ⟶ B.obj) (h : (slip p).map f x.page = y.page) :
    x.Align y f :=
  ⟨fun ℓ e => congrArg (fun z => (z.1.val ⟨ℓ,e⟩).val) h, congrArg (fun z => z.2.val) h⟩

end Fax.FormIn

def form (A : Primary) (x : (slip p).sec A.obj) : FormIn A p where
  v ℓ := if e : ℓ ≠ p then (x.1.val ⟨_,e⟩).val else 0
  fixed ℓ e := by rw [_root_.dite_eq_left e]; exact (x.1.val ⟨ℓ,e⟩).property
  integ := by
    filter_upwards [eventually_cofinite_ne p, (mem_limited ..).mp x.1.property] with ℓ e h
    rw [_root_.dite_eq_left e]
    exact h e
  period := x.2.val
  phi := x.2.property ()


lemma page_form (A : Primary) (x : (slip p).sec A.obj) : (form A x).page = x := by
  refine Prod.ext (Subtype.ext (funext fun ℓ => Subtype.ext ?_)) rfl
  simp [form, FormIn.page, ℓ.property]

namespace Fax.Input
variable (x : Input π p)

abbrev leaf := x.toFormIn.page

lemma leaf_proj : (slip p).map π.hom x.leaf = oneSlip p :=
  Prod.ext (Subtype.ext (funext fun ℓ => Subtype.ext (funext fun _ => x.proj ℓ ℓ.property)))
    (Subtype.ext (Hodge.D.ext x.period_proj))

end Fax.Input


open Fax
section

variable {x : (slip p).sec A.obj} {y : (slip p).sec B.obj}

/-- Ready for horizontal delivery. -/
def Ready (A : Primary) (x : (slip p).sec A.obj) : Prop :=
  (form A x).Safe

lemma Ready.post (hx : Ready A x) (f : A.obj ⟶ B.obj) :
    Ready B ((slip p).map f x) := by
  exact FormIn.Safe.post hx ((form A x).align_of_eq _ f (by rw [page_form, page_form]))

def Ready.input (hx : Ready A x) (h : (slip p).map π.hom x = oneSlip p) : Input π p := by
  exact ⟨_, (form A x).unitary_of_eq (by rwa [page_form]), hx⟩

lemma Ready.input_leaf (hx : Ready A x) (h : (slip p).map π.hom x = oneSlip p) :
    (hx.input h).leaf = x := by
  exact page_form ..

lemma Fax.Input.ready (u : Input π p) : Ready A u.leaf := by
  exact FormIn.Safe.post u.safe (u.toFormIn.align_of_eq _ (𝟙 _) (by rw [page_form, Register.id]))

end

/-- Sendable for horizontal delivery. -/
def Sendable (A : Primary) (x : book.sec A.obj) : Prop :=
  ∀ p, Ready A (x.2 p)

variable {x : book.sec A.obj} {y : book.sec B.obj} {z : book.sec C.obj}

lemma Sendable.post (hx : Sendable A x) (f : A.obj ⟶ B.obj) :
    Sendable B (book.map f x) := fun p => (hx p).post f

lemma Sendable.collect (hy : Sendable B y) (hz : Sendable C z)
    (f : A.obj ⟶ B.obj) (g : A.obj ⟶ C.obj)
    (hf : book.map f x = y) (hg : book.map g x = z)
    (D E : Primary) (v : B.obj ⟶ D.obj) (w : C.obj ⟶ D.obj) (q : D.obj ⟶ E.obj)
    (h : Designated ((f ≫ v) + (g ≫ w)) q) :
    Sendable A x := by
  intro p
  exact FormIn.Safe.collect (hy p) (hz p)
    ((form A _).align_of_eq _ f (by rw [page_form, page_form, ← hf]; rfl))
    ((form A _).align_of_eq _ g (by rw [page_form, page_form, ← hg]; rfl))
    D E v w q h

lemma Sendable.revise (hx : Sendable A x) (w : arch.sec A.obj) :
    Sendable A (w,x.2) := hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
