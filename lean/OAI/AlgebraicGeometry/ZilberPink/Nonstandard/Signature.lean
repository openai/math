module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Context

/-!
# Signature declarations from native terms

Over any typed context we can declare:

* any predicate (via its intended interpretation);
* any sort family;
* any function valued in such a sort, under an inhabitance proviso.

The result is a typed expression with definability built in. Importantly,
at the standard world these evaluate literally (definitionally) to the
given Lean terms. This will make for very efficient transfer proofs.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

namespace Core

open Filter Trace Raw

universe u v t

/-- Universe permitted for internal types. -/
@[univ_out_params] class Fits : Prop where
  fits (α : Type v) : Nonempty {f : α → Tree // Function.Injective f}

lemma fits_aux.{w} (h : ∀ α : Type w, ∃ (β : Type 8) (f : α → β), Function.Injective f) :
    Fits.{w} := by
  refine ⟨fun α => ?_⟩
  obtain ⟨β,f,hf⟩ := h α
  refine ⟨⟨fun a => Tree.box β (f a), ?_⟩⟩
  intro a b h
  exact hf (eq_of_heq (Tree.box.inj h).2)

instance (priority := 1000) fits0 : Fits.{0} :=
  fits_aux fun α => ⟨ULift.{8} α, ULift.up, ULift.up_injective⟩
instance (priority := 999) fits1 : Fits.{1} :=
  fits_aux fun α => ⟨ULift.{8} α, ULift.up, ULift.up_injective⟩
instance (priority := 998) fits2 : Fits.{2} :=
  fits_aux fun α => ⟨ULift.{8} α, ULift.up, ULift.up_injective⟩
instance (priority := 997) fits3 : Fits.{3} :=
  fits_aux fun α => ⟨ULift.{8} α, ULift.up, ULift.up_injective⟩
instance (priority := 996) fits4 : Fits.{4} :=
  fits_aux fun α => ⟨ULift.{8} α, ULift.up, ULift.up_injective⟩
instance (priority := 995) fits5 : Fits.{5} :=
  fits_aux fun α => ⟨ULift.{8} α, ULift.up, ULift.up_injective⟩
instance (priority := 994) fits6 : Fits.{6} :=
  fits_aux fun α => ⟨ULift.{8} α, ULift.up, ULift.up_injective⟩
instance (priority := 993) fits7 : Fits.{7} :=
  fits_aux fun α => ⟨ULift.{8} α, ULift.up, ULift.up_injective⟩
instance (priority := 992) fits8 : Fits.{8} :=
  fits_aux fun α => ⟨ULift.{8} α, ULift.up, ULift.up_injective⟩

def relSym (Δ : Ctx) (p : (Δ .std).T → Prop) : Sym :=
  fun z => bit (∃ x, (Δ .std).enc x = z ∧ p x)

/-- Internal predicate symbol. -/
def predicate :
    ∀ (w : World) (Δ : Ctx.{v}), ((Δ .std).T → Prop) → (Δ w).T → Prop
  | .std => fun _ p => p
  | .small m h => fun Δ p x =>
    let w := World.small m h
    w.raw.act (relSym Δ p) ((Δ w).enc x) = w.raw.unit

theorem predicate_has (Δ : Ctx) (p : (Δ .std).T → Prop) :
    HasForm Δ (fun w => predicate w Δ p) := by
  refine ⟨relSym Δ p, Eventually.of_forall ?_⟩
  rintro (_|⟨⟩) x
  · change p x ↔ bit (∃ y, (Δ .std).enc y = (Δ .std).enc x ∧ p y) = Tree.nil
    rw [bit_spec]
    refine ⟨fun h => ⟨x, rfl, h⟩, ?_⟩
    rintro ⟨y, hy, h⟩
    exact (Δ .std).inj hy ▸ h
  · exact Iff.rfl

theorem predicate_ok (Γ : Ctx.{u}) (Δ : Ctx.{v}) (p : (Δ .std).T → Prop)
    (f : Args Γ Δ) (hf : HasArgs Γ Δ f) :
    HasForm Γ (fun w x => predicate w Δ p (f w x)) :=
  Rel.pull (predicate_has Δ p) hf

def rawBox (w : World) : Box w where
  T := w.raw.R
  enc := id
  inj := Function.injective_id

namespace Coding

def native (α : Type t) [Fits.{t}] : Box .std where
  T := α
  enc := (Fits.fits α).some.val
  inj := (Fits.fits α).some.property

variable (Δ : Ctx) (A : (Δ .std).T → Type t) [Fits.{t}]

def P (w) (x : (Δ w).T) (r : w.raw.R) : Prop :=
  predicate w (fun v => both v (Δ v) (rawBox v))
    (fun z => ∃ y, (native (A z.1)).enc y = z.2) ⟨x,r⟩

def Valid (w) (x : (Δ w).T) (r : w.raw.R) : Prop :=
  P Δ A w x r ∨
  ((∀ x, Nonempty (A x)) ∧ ¬∃ s, P Δ A w x s)

theorem valid_std (x : (Δ .std).T) (r : Tree) :
    Valid Δ A .std x r ↔ ∃ y, (native (A x)).enc y = r :=
  ⟨fun h => h.elim id (fun ⟨h,k⟩ => (k ⟨(native (A x)).enc (h x).some,(h x).some,rfl⟩).elim), Or.inl⟩

theorem valid_rel : Rel (env Δ).more (fun w z => Valid Δ A w z.1 z.2) :=
  have h : Rel (env Δ).more (fun w z => P Δ A w z.1 z.2) :=
    Rel.pull (Γ := env (fun v => both v (Δ v) (rawBox v))) (Δ := (env Δ).more)
      (g := fun _ z => ⟨z.1,z.2⟩)
      (predicate_has _ _) Fn.enc
  h.or ((Rel.const _).and (h.exRaw.not.pull Fn.moreCtx))

def fakeBox (m : Model Sym) (h : m.Solid)
    (x : (Δ (.small m h)).T) : Box.{t} (.small m h) where
  T := ULift {r : m.R // Valid Δ A (.small m h) x (.up r)}
  enc y := .up y.down.val
  inj _ _ hab := ULift.ext _ _ (Subtype.ext (congrArg ULift.down hab))

end Coding

/-- Internal sort symbol. -/
def sort : ∀ (w : World) (Δ : Ctx.{v}) (_ : (Δ .std).T → Type t)
    [Fits.{t}], (Δ w).T → Box.{t} w
  | .std => fun _ A _ x => Coding.native (A x)
  | .small m h => fun Δ A _ => Coding.fakeBox Δ A m h

theorem sort_has (Δ : Ctx) (A : (Δ .std).T → Type t) [Fits.{t}] :
    HasTy Δ (fun w => sort w Δ A) := by
  apply (Coding.valid_rel Δ A).congr
  apply Eventually.of_forall
  intro w
  cases w with
  | std => exact fun z => Coding.valid_std Δ A z.1 z.2
  | small m h =>
    rintro ⟨x,r⟩
    constructor
    · intro hr
      exact ⟨.up ⟨r.down,hr⟩,rfl⟩
    · rintro ⟨y,hy⟩
      change Coding.Valid Δ A _ x r
      change ULift.up y.down.val = r at hy
      rw [← hy]
      exact y.down.property

theorem sort_ok (Γ : Ctx.{u}) (Δ : Ctx.{v}) (A : (Δ .std).T → Type t) [Fits.{t}]
    (f : Args Γ Δ) (hf : HasArgs Γ Δ f) :
    HasTy Γ (fun w x => sort w Δ A (f w x)) :=
  (sort_has Δ A).pull hf

theorem sort_ne (Δ : Ctx.{v}) (A : (Δ .std).T → Type t) [Fits.{t}]
    (hA : ∀ x, Nonempty (A x)) :
    ∀ w x, Nonempty (sort w Δ A x).T := by
  intro w
  cases w with
  | std => exact hA
  | small m h =>
    intro x
    let w := World.small m h
    suffices ∃ r, Coding.Valid Δ A w x r from
      this.elim fun r hr => ⟨.up ⟨r.down,hr⟩⟩
    by_cases k : ∃ r, Coding.P Δ A w x r
    · exact k.elim fun t ht => ⟨t,.inl ht⟩
    · exact ⟨w.raw.unit,.inr ⟨hA,k⟩⟩

def simple (w : World) (α : Type t) [Fits.{t}] : Box.{t} w :=
  sort w emp (fun _ => α) ()

theorem simple_ok (Γ : Ctx.{u}) (α : Type t) [Fits.{t}] :
    HasTy Γ (fun w _ => simple w α) :=
  sort_ok Γ emp (fun _ => α) _ (HasVal.unit Γ)

theorem simple_ne (α : Type t) [Fits.{t}] (h : Nonempty α) (w : World) :
    Nonempty (simple w α).T :=
  sort_ne emp (fun _ => α) (fun _ => h) w ()

def opSym (Δ : Ctx) (A : Ty Δ) (f : (x : (Δ .std).T) → (A .std x).T) : Sym :=
  Function.extend (Δ .std).enc (fun x => (A .std x).enc (f x)) (fun _ => .nil)

/-- Internal function symbol. -/
def operation :
    ∀ (w : World) (Δ : Ctx.{v}) (A : Ty.{v,t} Δ),
    ((x : (Δ .std).T) → (A .std x).T) →
    (∀ y z, Nonempty (A y z).T) →
    (x : (Δ w).T) → (A w x).T
  | .std => fun _ _ f _ => f
  | .small m h => fun Δ A f hn x =>
    let w := World.small m h
    letI := hn w x
    Classical.epsilon fun y => (A w x).enc y =
      w.raw.act (opSym Δ A f) ((Δ w).enc x)

/-- Version for non-dependent return type (helpful for simp/rw involving
the term arguments). -/
@[reducible] def function (w : World) (Δ : Ctx.{v}) (α : Type t) [Fits.{t}]
    (f : (Δ .std).T → α)
    (hn : ∀ y, (Δ y).T → Nonempty (simple y α).T)
    (x : (Δ w).T) : (simple w α).T :=
  operation w Δ (fun y _ => simple y α) f hn x

/-- To conclude internality, it's enough that the target type is
internally definable *along* the given arguments. -/
theorem operation_ok (Γ : Ctx.{u}) (hc : HasCtx Γ)
    (Δ : Ctx.{v}) (A : Ty.{v,t} Δ) (f : (x : (Δ .std).T) → (A .std x).T)
    (hn : ∀ w z, Nonempty (A w z).T)
    (g : Args Γ Δ) (hg : HasArgs Γ Δ g)
    (ha : HasTy Γ (fun w x => A w (g w x))) :
    HasVal Γ (fun w x => A w (g w x))
      (fun w x => operation w Δ A f hn (g w x)) := by
  let s := opSym Δ A f
  have hs : ∀ x, (A .std x).enc (f x) = s ((Δ .std).enc x) :=
    fun x => ((Δ .std).inj.extend_apply
        (fun x => (A .std x).enc (f x)) (fun _ => Tree.nil) x).symm
  let target (w : World) x := w.raw.act s ((Δ w).enc (g w x))
  have ht : Fn (env Γ) target := Fn.act s hg
  have hv : ∀ᶠ w in World.sound, ∀ x, ∃ y, (A w (g w x)).enc y = target w x :=
    hc _ (Rel.pull ha (Γ := (env Γ).more) (Δ := env Γ)
      (g := fun w x => (x, target w x)) (Fn.enc.pair ht))
      (fun _ => ⟨_,hs _⟩)
  apply ht.congr
  filter_upwards [hv] with w hw
  cases w with
  | std => exact fun _ => (hs _).symm
  | small m h =>
    intro x
    let w := World.small m h
    let := hn w (g w x)
    exact (Classical.epsilon_spec (p := fun y => (A w (g w x)).enc y = target w x) (hw x)).symm

end Core
end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
