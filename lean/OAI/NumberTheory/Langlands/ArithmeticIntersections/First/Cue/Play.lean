module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Cue

/-! # Propagating opposite joint order, even word-by-word eventually -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Cue
open Filter

inductive Word (J : Type)
  | leaf (j : J)
  | mul (a b : Word J)

variable {C : Ac.{0}} [Tensor C] [Rows C]
    {Ω J : Type}

structure Act (S : LMS C) (Ω : Type) where
  A : Row C
  x : Ω → S A

variable {S : LMS C}

def Act.mul (a b : Act S Ω) : Act S Ω :=
  ⟨_,Cue.mul a.x b.x⟩

def play (f : J → Act S Ω) : Word J → Act S Ω
  | .leaf j => f j
  | .mul a b => (play f a).mul (play f b)

variable (t : Cue Ω)

def Joint (f : J → Act S Ω) : Prop :=
  ∀ w, t.Pass (play f w).x

variable {I : Type} (U : Filter I)

def OftenJoint (f : I → J → Act S Ω) : Prop :=
  ∀ w, ∀ᶠ i in U, t.Pass (play (f i) w).x

variable {t U} {f g : I → J → Act S Ω} {z : I → Act S Ω}

lemma oftenJoint (h : ∀ᶠ i in U, t.Joint (f i)) : t.OftenJoint U f :=
  fun w => h.mono fun _ hi => hi w

variable (t U f)

structure OK (z : I → Act S Ω) : Prop where
  pass : ∀ᶠ i in U, t.Pass (z i).x
  joint (w) : ∀ᶠ i in U, t.Pass (mul (play (f i) w).x (z i).x)

def Ready (x : I → Act S Ω) : Prop :=
  ∀ z, t.OK U f z → ∀ᶠ i in U, t.Pass (mul (x i).x (z i).x)

variable {t U f} {x y : I → Act S Ω}

lemma static_right {A B : Row C} {p : Ω → S A} (v : S B) :
    t.Pass (mul p (fun _ => v)) ↔ t.Pass p :=
  t.comm.trans (static_left _ _)

lemma OK.base (h : t.OftenJoint U f) (A : I → Row C) :
    t.OK U f (fun i => ⟨A i,fun _ => 0⟩) where
  pass := .of_forall fun _ => static ..
  joint w := (h w).mono fun _ => (static_right _).mpr

lemma OK.add (h : t.OK U f z) (w : Word J) :
    t.OK U f (fun i => (play (f i) w).mul (z i)) where
  pass := h.joint w
  joint v := (h.joint (.mul v w)).mono fun _ => t.assoc.mp

lemma Ready.OK (h : t.Ready U f x) (k : t.OK U f z) :
    t.OK U f (fun i => (x i).mul (z i)) where
  pass := h _ k
  joint w := (h _ (k.add w)).mono fun _ => t.exchange.mp

lemma Ready.mul (h : t.Ready U f x) (k : t.Ready U f y) :
    t.Ready U f (fun i => (x i).mul (y i)) := fun _ hz =>
  (h _ (k.OK hz)).mono fun _ => t.assoc.mpr

lemma Ready.static (A : I → Row C) (a : ∀ i, S (A i)) :
    t.Ready U f (fun i => ⟨A i,fun _ => a i⟩) := fun _ hz =>
  hz.pass.mono fun _ => (static_left _ _).mpr

lemma ready_leaf (j) : t.Ready U f (fun i => f i j) :=
  fun _ hz => hz.joint (.leaf j)

lemma Ready.meet {A : I → Row C} {a b : ∀ i, Ω → S (A i)}
    (h : t.Ready U f (fun i => ⟨_,a i⟩)) (k : t.Ready U f (fun i => ⟨_,b i⟩)) :
    t.Ready U f (fun i => ⟨_,fun u => a i u ⊓ b i u⟩) := fun z hz =>
  ((h z hz).and (k z hz)).mono fun _ h => t.meet h.1 h.2

theorem OftenJoint.transform (h : t.OftenJoint U f)
    (r : ∀ j, t.Ready U f (fun i => g i j)) : t.OftenJoint U g := by
  have k (w) : t.Ready U f (fun i => play (g i) w) := by
    induction w with
    | leaf j => exact r j
    | mul _ _ ha hb => exact ha.mul hb
  intro w
  exact (k w _ (OK.base h (fun i => (play (g i) w).A))).mono fun _ =>
    (static_right _).mp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Cue
