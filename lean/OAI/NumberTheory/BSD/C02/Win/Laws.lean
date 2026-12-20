module
public import OAI.NumberTheory.BSD.C02.Win.Relation

/-!
# The identities satisfied by concrete windows

The main realization criterion is isolated as gap `Box.HSP`.
Here we derive the closure properties we'll need from the criterion.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil G

namespace OAI.NumberTheory.BSD.C02.Win.Box

/-- Terms with variables labelled by `X`. The slots are the sorts. -/
inductive Term (X : Slots → Type 1) : Slots → Type 1
  | var {I} : X I → Term X I
  | bot {I} : Term X I
  | top {I} : Term X I
  | inf {I} : Term X I → Term X I → Term X I
  | sup {I} : Term X I → Term X I → Term X I
  | mix (I) : I.GLQ → Term X I → Term X I
  | perm (I J : Slots) : (I ≃ J) → Term X I → Term X J
  | block (I J : Slots) : (I → Term X J) → Term X (I.prod J)
  | slice (I J : Slots) : I → Term X (I.prod J) → Term X J

variable {X : Slots → Type 1}

def eval (B : Box) (v : ∀ I, X I → B I) : ∀ {I}, Term X I → B I
  | _, .var x => v _ x
  | _, .bot => ⊥
  | _, .top => ⊤
  | _, .inf t s => eval B v t ⊓ eval B v s
  | _, .sup t s => eval B v t ⊔ eval B v s
  | _, .mix I g t => B.mix I g (eval B v t)
  | _, .perm I J e t => B.perm I J e (eval B v t)
  | _, .block I J t => B.block I J (fun i => eval B v (t i))
  | _, .slice I J i t => B.slice I J i (eval B v t)

def Holds (B : Box) {I} (t s : Term X I) : Prop :=
  ∀ v, B.eval v t = B.eval v s

/-- Satisfies the unconditional identities of subspace boxes. -/
def Valid (B : Box) : Prop :=
  ∀ {X : Slots → Type 1} {I} (t s : Term X I),
    (∀ (V : Type 1) [AddCommGroup V] [Module ℚ V], (subspaces V).Holds t s) →
      B.Holds t s

/-- Representation theorem for windows. In particular implies closure
under homomorphic images, subobjects and products (with appropriate
slice/axis conditions). -/
class HSP : Prop where
  linear {B : Box.{1}} : B.Valid → B.Linear

variable {B : Box} {C : Box}

lemma Rel.eval_rel (ρ : Rel B C) {v : ∀ I, X I → B I} {w : ∀ I, X I → C I}
    (h : ∀ I x, ρ.r (v I x) (w I x)) {I} (t : Term X I) :
    ρ.r (B.eval v t) (C.eval w t) := by
  induction t with
  | var => rw [eval, eval]; apply h
  | bot => rw [eval, eval]; apply ρ.bot
  | top => rw [eval, eval]; apply ρ.top
  | inf _ _ h k => rw [eval, eval]; exact ρ.inf h k
  | sup _ _ h k => rw [eval, eval]; exact ρ.sup h k
  | mix _ _ _ h => rw [eval, eval]; exact ρ.mix _ _ h
  | perm _ _ _ _ h => rw [eval, eval]; exact ρ.perm _ _ _ h
  | block _ _ _ h => rw [eval, eval]; exact ρ.block _ _ h
  | slice _ _ _ _ h => rw [eval, eval]; exact ρ.slice _ _ _ h

lemma Rel.Covers.valid {ρ : Rel B C} (h : ρ.Covers) (k : C.Valid) : B.Valid := by
  intro X I t s ht v
  choose w hw using fun I x => h.lift (v I x)
  exact h.eq_of_eq (ρ.eval_rel hw t) (ρ.eval_rel hw s) (k t s ht w)

lemma Hom.map_eval (f : B.Hom C) (h : B.AxisFull) (k : C.AxisInj) {I} (t : Term X I)
    (v : ∀ I, X I → B I) :
    f I (B.eval v t) = C.eval (fun J x => f J (v J x)) t :=
  (f.graph h k).eval_rel (v := v) (w := fun J x => f J (v J x)) (fun _ _ => rfl) t

lemma valid_of_separate (full : B.AxisFull)
    (sep : ∀ I (x y : B I), (∀ (V : Type 1) [AddCommGroup V] [Module ℚ V]
      (f : B.Hom (subspaces V)), f I x = f I y) → x = y) :
    B.Valid := by
  intro X I t s ht v
  apply sep
  intro V _ _ f
  rw [f.map_eval full (inj_subspaces V), f.map_eval full (inj_subspaces V)]
  apply ht

lemma Linear.valid (h : B.Linear) : B.Valid := by
  apply valid_of_separate h.full
  intro I x y hxy
  let e := h.rep.some
  exact e.inj I (hxy _ e.enc)

lemma valid_pi {ι : Type*} (D : ι → Box) (h : ∀ a, (D a).Linear) :
    (pi D).Valid := by
  apply valid_of_separate (full_pi D fun a => (h a).full)
  intro I x y hxy
  funext a
  let e := (h a).rep.some
  exact e.inj I (hxy _ (e.enc.comp (proj D a)))

section hsp

variable [HSP]

theorem linear_iff_valid {B : Box.{1}} : B.Linear ↔ B.Valid :=
  ⟨Linear.valid, HSP.linear⟩

theorem linear_of_separate {B : Box.{1}} (full : B.AxisFull)
    (sep : ∀ I (x y : B I), (∀ (V : Type 1) [AddCommGroup V] [Module ℚ V]
      (f : B.Hom (subspaces V)), f I x = f I y) → x = y) :
    B.Linear :=
  HSP.linear (valid_of_separate full sep)

theorem Linear.of_surj {C : Box.{1}} (h : B.Linear) (f : B.Hom C)
    (surj : ∀ I, Function.Surjective (f I)) (inj : C.AxisInj) :
    C.Linear :=
  have k : (f.graph h.full inj).flip.Covers :=
    ⟨fun x => surj _ x, fun hx hy => hx.symm.trans hy⟩
  HSP.linear (k.valid h.valid)

theorem Rel.Covers.linear {B : Box.{1}} {ι : Type*} {D : ι → Box}
    {ρ : Rel B (pi D)} (h : ρ.Covers) (k : ∀ a, (D a).Linear) :
    B.Linear :=
  HSP.linear (h.valid (valid_pi D k))

end hsp

end OAI.NumberTheory.BSD.C02.Win.Box
