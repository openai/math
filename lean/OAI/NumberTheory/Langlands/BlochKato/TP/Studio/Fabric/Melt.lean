module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Stamps
public import Mathlib.Algebra.Ring.MinimalAxioms

/-!
The ring of endomorphisms of two-stamped slots, natural in the thicknesses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

variable {R P S C : Type} [Ring R]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
  {F : Fabric R (Twist P S)} {p : C → P} {x y : ℕ}

structure Melt (F : Fabric R (Twist P S)) (p : C → P) (x y : ℕ) where
  val : F.StampOp p x y
  melts : val.Melts

namespace Melt

lemma ext' {σ τ : F.Melt p x y} (h : ∀ a b, σ.val a b = τ.val a b) : σ = τ := by
  have : σ.val = τ.val := funext fun _ => funext fun _ => h _ _
  cases σ; cases τ; congr

instance : Zero (F.Melt p x y) := ⟨fun _ _ => 0, fun _ _ _ _ _ _ _ => Op.restrict_zero ..⟩
instance : One (F.Melt p x y) := ⟨fun _ _ => 1, fun _ _ _ _ _ _ _ => Op.restrict_one ..⟩
instance : Neg (F.Melt p x y) :=
  ⟨fun σ => ⟨fun a b => -(σ.val a b), fun _ _ _ _ i j h =>
    (Op.restrict_neg ..).trans (congrArg _ (σ.melts i j h))⟩⟩
instance : Add (F.Melt p x y) :=
  ⟨fun σ τ => ⟨fun a b => σ.val a b + τ.val a b, fun _ _ _ _ i j h =>
    (Op.restrict_add ..).trans (congrArg₂ _ (σ.melts i j h) (τ.melts i j h))⟩⟩
instance : Mul (F.Melt p x y) :=
  ⟨fun σ τ => ⟨fun a b => σ.val a b * τ.val a b, fun _ _ _ _ i j h =>
    (Op.restrict_mul ..).trans (congrArg₂ _ (σ.melts i j h) (τ.melts i j h))⟩⟩

instance : Ring (F.Melt p x y) := Ring.ofMinimalAxioms
  (fun _ _ _ => ext' fun _ _ => add_assoc ..)
  (fun _ => ext' fun _ _ => zero_add ..)
  (fun _ => ext' fun _ _ => neg_add_cancel ..)
  (fun _ _ _ => ext' fun _ _ => mul_assoc ..)
  (fun _ => ext' fun _ _ => one_mul ..)
  (fun _ => ext' fun _ _ => mul_one ..)
  (fun _ _ _ => ext' fun _ _ => mul_add ..)
  (fun _ _ _ => ext' fun _ _ => add_mul ..)

def thin (a b : C) :
    F.Melt p x y →+* F.Op F {mark x (p a), mark y (p b)} 0 where
  toFun σ := σ.val a b
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp]
lemma thin_mk (a b : C) (σ : F.StampOp p x y) (m : σ.Melts) :
    thin a b (mk σ m) = σ a b := rfl

lemma ext {σ τ : F.Melt p x y} (h : ∀ a b, thin a b σ = thin a b τ) : σ = τ :=
  ext' h

def freeze (p : C → P) (x y : ℕ) : F.Op F ∅ 0 →+* F.Melt p x y where
  toFun f := mk (fun _ _ => f.restrict (F.covers_subset (Set.empty_subset _)))
    (fun _ _ _ _ _ _ _ => Op.restrict_restrict ..)
  map_zero' := ext fun _ _ => Op.restrict_zero ..
  map_one' := ext fun _ _ => Op.restrict_one ..
  map_add' _ _ := ext fun _ _ => Op.restrict_add ..
  map_mul' _ _ := ext fun _ _ => Op.restrict_mul ..

lemma thin_freeze (a b : C) (f : F.Op F ∅ 0) :
    thin a b (freeze p x y f) = f.restrict (F.covers_subset (Set.empty_subset _)) := rfl

/-- Restrict from fixed thickness to a slot, e.g. a contact slot. -/
def slip (a b : C) {L : Set (Twist P S)}
    (h : F.Covers {mark x (p a), mark y (p b)} L) :
    F.Melt p x y →+* F.Op F L 0 :=
  (Op.restrictRing h).comp (thin a b)

lemma slip_freeze (a b : C) {L : Set (Twist P S)}
    (h : F.Covers {mark x (p a), mark y (p b)} L)
    (f : F.Op F ∅ 0) :
    slip a b h (freeze p x y f) =
    f.restrict (F.covers_subset (Set.empty_subset _)) :=
  Op.restrict_restrict ..

def probe (a b : C) (q : ℕ →₀ P) :
    F.Melt p x y →+* DC.End (F.slot {mark x (p a), mark y (p b)} (rect q)) :=
  (Op.diagRing _).comp (thin a b)

end Melt

open Melt

def CanErase (F : Fabric R (Twist P S)) (p : C → P) : Prop :=
  ∀ ⦃x y⦄, x ≠ y → ∀ σ : F.Melt p x y, (∀ a b q, probe a b q σ = 0) → σ = 0

lemma CanErase.eq (erase : F.CanErase p) (ne : x ≠ y)
    {σ τ : F.Melt p x y} (h : ∀ a b q, probe a b q σ = probe a b q τ) : σ = τ :=
  sub_eq_zero.mp <| erase ne _ fun a b q => by rw [map_sub, h, sub_self]

lemma CanErase.of
    (h : ∀ ⦃x y⦄, x ≠ y → ∀ σ : F.StampOp p x y, σ.Melts →
      (∀ q, σ.Quiet (rect q)) → ∀ a b, σ a b = 0) : F.CanErase p :=
  fun _ _ ne σ z => Melt.ext' (h ne σ.val σ.melts fun _ _ _ => z ..)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
