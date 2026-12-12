module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Trace

/-!
# Contextual semantics

Semantic algebras over all worlds. A context carries:

* Its space of environments at each world;
* An injective coding to the raw universe;
* An elementarity property w.r.t. the trace calculus.

A type over it carries its display map; also injective encoding and a
trace for validity. Extending a context by variables in such a type
we preserve the elementarity property. This is a kind of category with
families (we needn't check strict equations/axioms here). A predicate
or map on a context is definable using the trace calculus.

This setup will let our proof-search language be *deeply enough* embedded
to generate internal reasoning, *shallowly enough* for usability:
expressions will operate literally on their input SDK types, with no
need for reified syntax even under substitution and quantification.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

namespace Core

open Filter Trace Raw

universe u v t

/-- Semantic type. Used for variable spaces, arguments of symbols and object types. -/
structure Box (w : World) where
  T : Type u
  enc : T → w.raw.R
  inj : Function.Injective enc

def emp (w : World) : Box w where
  T := Unit
  enc _ := w.raw.unit
  inj _ _ _ := Subsingleton.elim _ _

def tensor (w : World) (A : Box.{u} w) (B : A.T → Box.{v} w) : Box w where
  T := (x : A.T) × (B x).T
  enc z := w.raw.pair (A.enc z.1) ((B z.1).enc z.2)
  inj := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ e
    change w.raw.pair _ _ = w.raw.pair _ _ at e
    have ex : x = x' := A.inj ((w.solid _ _).1.symm.trans
        ((congrArg w.raw.fst e).trans (w.solid _ _).1))
    subst x'
    have ey : y = y' := (B x).inj ((w.solid _ _).2.symm.trans
        ((congrArg w.raw.snd e).trans (w.solid _ _).2))
    rw [ey]

@[reducible] def dput (w : World) (A : Box.{u} w) (B : A.T → Box.{v} w) (x : A.T) (y : (B x).T) :
    (tensor w A B).T := ⟨x,y⟩

-- Nondependent pair as a special case (for simp and expression size)
def both (w : World) (A : Box.{u} w) (B : Box.{v} w) : Box w :=
  tensor w A (fun _ => B)

@[reducible] def put (w : World) (A : Box.{u} w) (B : Box.{v} w) (x : A.T) (y : B.T) :
    (both w A B).T := ⟨x,y⟩

abbrev Ctx := ∀ w : World, Box.{u} w

abbrev Ty (Γ : Ctx.{u}) := ∀ w, (Γ w).T → Box.{v} w
abbrev Val (Γ : Ctx.{u}) (A : Ty.{u,v} Γ) := ∀ w x, (A w x).T
abbrev Form (Γ : Ctx.{u}) := ∀ w, (Γ w).T → Prop

abbrev Args (Γ : Ctx.{u}) (Δ : Ctx.{v}) := ∀ w, (Γ w).T → (Δ w).T

def ext (Γ : Ctx.{u}) (A : Ty.{u,v} Γ) : Ctx :=
  fun w => tensor w (Γ w) (A w)

def env (Γ : Ctx) : Env := ⟨fun w => (Γ w).T,fun w => (Γ w).enc⟩

def HasTy (Γ : Ctx.{u}) (A : Ty.{u,v} Γ) : Prop :=
  Rel (env Γ).more (fun w x => ∃ y, (A w x.1).enc y = x.2)

def HasVal (Γ : Ctx.{u}) (A : Ty.{u,v} Γ) (f : Val Γ A) : Prop :=
  Fn (env Γ) (fun w x => (A w x).enc (f w x))

abbrev HasArgs (Γ : Ctx.{u}) (Δ : Ctx.{v}) (f : Args Γ Δ) : Prop :=
  HasVal Γ (fun w _ => Δ w) f

def HasForm (Γ : Ctx.{u}) (p : Form Γ) : Prop :=
  Rel (env Γ) p

def HasCtx (Γ : Ctx) : Prop :=
  ∀ p : Form Γ, HasForm Γ p → (∀ x, p .std x) →
                                  ∀ᶠ w in World.sound, ∀ x, p w x

theorem emp_ok : HasCtx emp := by
  rintro p ⟨s,h⟩ hp
  have k := clauseImp .unit .unit (.act s .unit) .unit
    (fun _ _ _ => ((World.std_of h) ()).1 (hp ()))
  filter_upwards [h,k] with w h k x
  exact (h x).2 (k default default rfl)

namespace HasForm

section
variable (Γ : Ctx.{u}) (A : Ty.{u,v} Γ) (p : Form (ext Γ A))
    (ha : HasTy Γ A) (hp : HasForm (ext Γ A) p)
include ha hp

theorem ex : HasForm Γ (fun w x => ∃ y, p w ⟨x,y⟩) := by
  obtain ⟨s,hs⟩ := hp
  have k : Rel (env Γ) (fun w x =>
      ∃ r, (∃ y, (A w x).enc y = r) ∧
        w.raw.act s ((env Γ).more.enc w (x,r)) = w.raw.unit) :=
    Rel.exRaw (Rel.and ha ((Fn.enc.act s).eq .unit))
  apply k.congr
  filter_upwards [hs] with w h x
  constructor
  · rintro ⟨_,⟨y,rfl⟩,he⟩; exact ⟨y,(h _).2 he⟩
  · rintro ⟨y,hy⟩; exact ⟨_,⟨y,rfl⟩,(h _).1 hy⟩

theorem all : HasForm Γ (fun w x => ∀ y, p w ⟨x,y⟩) :=
  (Rel.not (ex Γ A _ ha (Rel.not hp))).congr (by simp)

end

theorem eq (Γ : Ctx.{u}) (A : Ty.{u,v} Γ) (s t : Val Γ A)
    (hs : HasVal Γ A s) (ht : HasVal Γ A t) :
    HasForm Γ (fun w x => s w x = t w x) :=
  (Fn.eq hs ht).congr (Eventually.of_forall fun w x => (A w x).inj.eq_iff)

theorem ne (Γ : Ctx.{u}) (A : Ty.{u,v} Γ) (s t : Val Γ A)
    (hs : HasVal Γ A s) (ht : HasVal Γ A t) :
    HasForm Γ (fun w x => s w x ≠ t w x) :=
  Rel.not (eq Γ A s t hs ht)

theorem not (Γ : Ctx.{u}) (p : Form Γ) (hp : HasForm Γ p) :
    HasForm Γ (fun w x => ¬ p w x) :=
  Rel.not hp

theorem nonempty (Γ : Ctx.{u}) (A : Ty.{u,v} Γ) (ha : HasTy Γ A) :
    HasForm Γ (fun w x => Nonempty (A w x).T) :=
  Rel.congr (ex Γ A _ ha Rel.top) (by simp)

theorem const (Γ : Ctx.{u}) (p : Prop) : HasForm Γ (fun _ _ => p) :=
  Rel.const _

section
variable (Γ : Ctx.{u}) (p q : Form Γ) (hp : HasForm Γ p) (hq : HasForm Γ q)
include hp hq

theorem imp : HasForm Γ (fun w x => p w x → q w x) := Rel.imp hp hq

theorem iff : HasForm Γ (fun w x => p w x ↔ q w x) := Rel.iff hp hq

theorem and : HasForm Γ (fun w x => p w x ∧ q w x) := Rel.and hp hq

theorem or : HasForm Γ (fun w x => p w x ∨ q w x) := Rel.or hp hq
end

end HasForm

theorem ext_ok (Γ : Ctx.{u}) (A : Ty.{u,v} Γ)
    (hc : HasCtx Γ) (ha : HasTy Γ A) : HasCtx (ext Γ A) := by
  intro p hp h
  filter_upwards [hc _ (HasForm.all Γ A p ha hp) (fun _ _ => h _)] with w k x
  exact k x.1 x.2

theorem HasTy.pull {Γ : Ctx} {Δ : Ctx}
    {A : Ty Δ} {f : Args Γ Δ}
    (ha : HasTy Δ A) (hf : HasArgs Γ Δ f) :
    HasTy Γ (fun w x => A w (f w x)) :=
  Rel.pull ha (Δ := (env Γ).more) (Γ := (env Δ).more)
    (g := fun w x => (f w x.1,x.2)) ((Fn.pull hf Fn.moreCtx).pair Fn.moreVar)

namespace HasVal

theorem unit (Γ : Ctx.{u}) : HasArgs Γ emp (fun _ _ => ()) := Fn.unit
theorem self (Γ : Ctx.{u}) : HasArgs Γ Γ (fun _ x => x) := Fn.enc

section
variable (Γ : Ctx.{u}) (Δ : Ctx.{v}) (A : Ty.{v,t} Δ)
  (f : Args Γ (ext Δ A)) (hf : HasArgs Γ (ext Δ A) f)
include hf

theorem prefixArgs : HasArgs Γ Δ (fun w x => (f w x).1) :=
  (Fn.fst hf).congr (Eventually.of_forall fun w _ => (w.solid _ _).1)

theorem last : HasVal Γ (fun w x => A w (f w x).1) (fun w x => (f w x).2) :=
  (Fn.snd hf).congr (Eventually.of_forall fun w _ => (w.solid _ _).2)
end

theorem depPair (Γ : Ctx.{u}) (A : Ty.{u,v} Γ)
    (B : ∀ w x, (A w x).T → Box.{t} w)
    (s : Val Γ A) (r : ∀ w x, (B w x (s w x)).T)
    (hs : HasVal Γ A s)
    (hr : HasVal Γ (fun w x => B w x (s w x)) r) :
    HasVal Γ (fun w x => tensor w (A w x) (B w x))
             (fun w x => dput w (A w x) (B w x) (s w x) (r w x)) :=
  Fn.pair hs hr

theorem pair (Γ : Ctx.{u}) (A : Ty.{u,v} Γ) (B : Ty.{u,t} Γ)
    (s : Val Γ A) (r : Val Γ B)
    (hs : HasVal Γ A s)
    (hr : HasVal Γ B r) :
    HasVal Γ (fun w x => both w (A w x) (B w x))
             (fun w x => put w (A w x) (B w x) (s w x) (r w x)) :=
  Fn.pair hs hr

end HasVal

/-- Charge an internal transfer. -/
theorem ticket (Γ : Ctx.{u}) (p : Form Γ) (hc : HasCtx Γ) (hp : HasForm Γ p) :
    ∀ᶠ w in World.good, (∀ x, p .std x) → ∀ x, p w x := by
  by_cases h : ∀ x, p .std x
  · exact World.good_le ((hc p hp h).mono fun _ k _ => k)
  · exact Eventually.of_forall fun _ k => (h k).elim

end Core
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
