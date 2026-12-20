module

public import OAI.NumberTheory.HeckeWeil.T.Generator

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)

/-- Raw feature. -/
structure Feature (S A : Type) where
  /-- Underlying words. -/
  X : Type
  /-- Site projections. -/
  v : View S X
  sep : v.Separates
  /-- Additive scores. -/
  s : X → ℝ
  hs : v.Score s
  /-- Entries. -/
  val : X → A

variable {S S' A B C K : Type} [Field K]

lemma scoreWeightSum {X I : Type} {v : View S X} (f : I → X → ℝ) (t : Finset I)
    (h : ∀ i ∈ t, v.Score (f i)) : v.Score (fun x => ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i t hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

namespace Feature

/-- Replace values by new ones on the same words. -/
@[reducible] def set (F : Feature S A) (a : F.X → B) : Feature S B :=
  { F with val := a }

/-- Apply function to entries. -/
@[reducible] def map (F : Feature S A) (a : A → B) : Feature S B := F.set (a ∘ F.val)

/-- Add constant to score. -/
@[reducible] def shift (F : Feature S A) (c : ℝ) : Feature S A :=
  { F with s := fun x => F.s x + c, hs := F.hs.add (.const c) }

/-- Move sites. -/
@[reducible] def move (F : Feature S A) (f : S → S') : Feature S' A :=
  { F with
    v := F.v.map f
    sep := fun _ _ h => F.sep fun a => h (f a) _ rfl
    hs := F.hs.map f }

/-- Pull back along injection of words. -/
@[reducible] def comap (F : Feature S A) {X : Type} (f : X → F.X) (h : Function.Injective f) :
    Feature S A where
  X := X
  v := F.v.comap f
  sep := fun _ _ p => h (F.sep p)
  s := F.s ∘ f
  hs := F.hs.comap f le_rfl
  val := F.val ∘ f

/-- Restrict to specified words. -/
@[reducible] def cut (F : Feature S A) (t : Set F.X) : Feature S A :=
  F.comap (Subtype.val (p := (· ∈ t))) Subtype.val_injective

/-- Single word. -/
@[reducible] def pure (a : A) : Feature S A where
  X := Unit
  v := ⊥
  sep := fun _ _ _ => rfl
  s _ := 0
  hs := .const _
  val _ := a

/-- Single site sees the word. -/
@[reducible] def atom (a : S) {X : Type} (s : X → ℝ) (val : X → A) : Feature S A where
  X := X
  v := .atom a X
  sep := fun _ _ h => h a rfl
  s := s
  hs := .site a fun _ _ h => congrArg s (h rfl)
  val := val

/-- Combine by binary operation. -/
@[reducible] def both (F : Feature S A) (G : Feature S B) (h : A → B → C) : Feature S C where
  X := F.X × G.X
  v := F.v.prod G.v
  sep := fun _ _ p => Prod.ext (F.sep fun a => (p a).1) (G.sep fun a => (p a).2)
  s x := F.s x.1 + G.s x.2
  hs := (F.hs.comap Prod.fst le_sup_left).add (G.hs.comap Prod.snd le_sup_right)
  val x := h (F.val x.1) (G.val x.2)

instance [Mul A] : Mul (Feature S A) := ⟨fun F G => F.both G (· * ·)⟩

instance [One A] : One (Feature S A) := ⟨.pure 1⟩

/-- Family tuple. -/
@[reducible] def pi {I : Type} [Fintype I] {U : I → Type} (F : ∀ i, Feature S (U i)) :
    Feature S (∀ i, U i) where
  X := ∀ i, (F i).X
  v := .pi fun i => (F i).v
  sep := fun _ _ p => funext fun i => (F i).sep fun a => p a i
  s x := ∑ i, (F i).s (x i)
  hs := by
    refine scoreWeightSum (fun (i : I) (x : ∀ j, (F j).X) => (F i).s (x i)) _ fun i _ => ?_
    refine (F i).hs.comap (fun (x : ∀ j, (F j).X) => x i) ?_
    exact fun _ _ _ p => p i
  val x i := (F i).val (x i)

/-- Family product. -/
@[reducible] def prod [CommMonoid A] {I : Type} [Fintype I] (F : I → Feature S A) :
    Feature S A :=
  (pi F).map fun a => ∏ i, a i

/-- Finite rectangular cut sets. -/
abbrev boxes (F : Feature S A) := {t : Finset F.X // Box F.v t}

/-- Cut to finite box. -/
@[reducible] def fin (F : Feature S A) (t : F.boxes) := F.cut t.1

instance (F : Feature S A) (t : F.boxes) : Finite (F.fin t).X :=
  inferInstanceAs (Finite t.val)

variable {T : Tariff K}

/-- Price (finite case). -/
def score (F : Feature Site K) [Finite F.X] (P : Price Site T) : WithBot ℝ :=
  P.score F.v F.s F.val

end Feature

/-- Sale, simply the extended-real supremum. -/
def sale {T : Tariff K} (P : Price Site T) (F : Feature Site K) : EReal :=
  ⨆ t : F.boxes, WithBot.recBotCoe ⊥ (fun r => (r : EReal)) ((F.fin t).score P)

/-- Packet over physical sites. -/
abbrev Feat := Feature Site

/-- For sale lemmas, prices must be nonarchimedean (including cold). -/
class Quiet (T : Tariff K) : Prop where
  ultra : ¬ T.arch

instance (K : Type) [Field K] : Quiet (Tariff.cold K) := ⟨id⟩

end OAI.NumberTheory.HeckeWeil.Prism
