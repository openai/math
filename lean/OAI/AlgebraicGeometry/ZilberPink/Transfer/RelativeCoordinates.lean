module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.TileProperties

/-!
# Coordinates on relative powers
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Groups (FI)

namespace Family

/-- Layout of variables for a family of subsets of an extended tile. -/
structure Layout where
  T : Tile
  J : FI
  B : FI

namespace Layout

variable (F : Layout) {r : ℕ}

abbrev varX := F.T.iext 1 F.J
abbrev X := F.T.Ext 1 F.J
abbrev Base := F.B → ℂ

abbrev extra (r : ℕ) := FI.of (F.B ⊕ (Fin r × F.J))
abbrev varA (r : ℕ) := F.T.iext r (F.extra r)
abbrev Ambient (r : ℕ) := F.T.Ext r (F.extra r)

def parV (j : F.B) : F.varA r := .inr (.inl j)

def atV (i : Fin r) : F.varX → F.varA r
  | .inl (_,j) => .inl (i,j)
  | .inr j => .inr (.inr (i,j))

def prevV : F.varA r → F.varA (r+1)
  | .inl (i,j) => .inl (i.succ,j)
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr (i,j)) => .inr (.inr (i.succ,j))

def par (u : F.Ambient r) : F.Base := u ∘ F.parV
def get (i : Fin r) (u : F.Ambient r) : F.X := u ∘ F.atV i
def prev (u : F.Ambient (r+1)) : F.Ambient r := u ∘ F.prevV
def top (u : F.Ambient (r+1)) : F.X := F.get 0 u

lemma get_prev (u : F.Ambient (r+1)) (i : Fin r) :
    F.get i (F.prev u) = F.get i.succ u :=
  funext (by rintro (⟨k,j⟩ | j) <;> rfl)

@[fun_prop] lemma morph_prev : Morph (F.prev (r := r)) :=
  Morph.pi fun _ => morph_apply _

@[fun_prop] lemma morph_top : Morph (F.top (r := r)) :=
  Morph.pi fun _ => morph_apply _

/-- Append a coordinate tuple. We place the newest tuple at index 0. -/
def push (u : F.Ambient r) (z : F.X) : F.Ambient (r+1)
  | .inl (i,j) => Fin.cases (z (.inl (0,j))) (fun k => u (.inl (k,j))) i
  | .inr (.inl j) => F.par u j
  | .inr (.inr (i,j)) => Fin.cases (z (.inr j)) (fun k => u (.inr (.inr (k,j)))) i

@[simp] lemma prev_push (u : F.Ambient r) (z : F.X) : F.prev (F.push u z) = u := by
  funext j
  rcases j with ⟨i,j⟩ | (j | ⟨i,j⟩)
  · simp [prev,prevV,push]
  · rfl
  · simp [prev,prevV,push]

@[simp] lemma top_push (u : F.Ambient r) (z : F.X) : F.top (F.push u z) = z := by
  funext j
  rcases j with ⟨i,j⟩ | j
  · rw [Subsingleton.elim i 0]; rfl
  · rfl

@[simp] lemma push_prev_top (u : F.Ambient (r+1)) : F.push (F.prev u) (F.top u) = u := by
  funext j
  rcases j with ⟨i,j⟩ | (j | ⟨i,j⟩)
  · cases i using Fin.cases with
    | zero => rfl
    | succ => rw [push,Fin.cases_succ]; rfl
  · rfl
  · cases i using Fin.cases with
    | zero => rfl
    | succ => rw [push,Fin.cases_succ]; rfl

@[fun_prop] lemma morph_push {S : Type} [Var S]
    {f : S → F.Ambient r} {g : S → F.X} (hf : Morph f) (hg : Morph g) :
    Morph (fun s => F.push (f s) (g s)) := by
  apply Morph.pi
  rintro (⟨i,j⟩ | (j | ⟨i,j⟩))
  · cases i using Fin.cases with
    | zero => exact hg.apply _
    | succ => simp_rw [push,Fin.cases_succ]; exact hf.apply _
  · exact hf.apply _
  · cases i using Fin.cases with
    | zero => exact hg.apply _
    | succ => simp_rw [push,Fin.cases_succ]; exact hf.apply _

lemma imm_push : Imm (fun p : F.Ambient r × F.X => F.push p.1 p.2) := by
  refine Imm.of_comp (g := fun u => (F.prev u,F.top u)) (by fun_prop) (by fun_prop) ?_
  simp_rw [prev_push,top_push]
  exact Imm.id
