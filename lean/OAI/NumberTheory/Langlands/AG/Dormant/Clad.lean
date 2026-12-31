module

public import OAI.NumberTheory.Langlands.AG.Dormant.Sequence
public import OAI.NumberTheory.Langlands.AG.Dormant.Room
public import OAI.NumberTheory.Langlands.PerfModuleDefs

/-! # Modules with projective amplitude one, bundles over dense opens -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Dormant
open Space _root_.CategoryTheory

variable {k : Type} [Field k]

namespace Arrow

variable {X Y : Room k}

@[instance_reducible] def pull (u : Arrow X Y) := EQC.pull u.gd

end Arrow

structure Coat (X : Room k) (M : EQC X.gd) : Prop where
  fp : M.val.IsFP
  held : Held M X.cap

structure Clad (X : Room k) (M : EQC X.gd) : Prop extends Coat X M where
  len ⦃A⦄ (x : X.space A) : Flat (ofPoint x) → PerfLength A 1 (M.val.obj x)
  clear : ∃ s, X.Haze s ∧
    ∀ ⦃A⦄ (x : X.space A), (∀ p, point x p ∉ s) → FiniteProjective A (M.val.obj x)

lemma Coat.pull {X Y : Room k} (u : Arrow X Y) {M} (h : Coat Y M) :
    Coat X (u.pull.obj M) :=
  ⟨h.fp.pull u.f, h.held.pull u.gd u.cap⟩

end OAI.NumberTheory.Langlands.AG.Dormant
