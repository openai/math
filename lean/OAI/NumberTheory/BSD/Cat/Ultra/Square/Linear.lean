module

public import OAI.NumberTheory.BSD.Cat.Ultra.Linear
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Defs
import OAI.NumberTheory.BSD.Cat.Ultra.Square.Basic

/-!
# Linearity in a square

Given linearity around three sides, detect linearity of the right
or bottom side (with tensor structure), or of the top (with faithful right).
-/

@[expose] public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square

variable {ι : Type*} {κ : Type*} {K : Type*} [Semiring K]
variable {C : ι → Stage} {D : κ → Stage} {C' D' : Stage}
variable {ρ : κ → ι} {L : ∀ j, AddFun (C (ρ j)) (D j)} {R : AddFun C' D'}
variable {T : Transport C C'} {B : Transport D D'} (σ : Square ρ L R T B)

include σ

section

variable {S : ∀ i, (C i).Scalars K} {U : ∀ j, (D j).Scalars K}
variable {S' : C'.Scalars K} {U' : D'.Scalars K}

private theorem map_map_scalar (hb : B.Linear U U')
    (hl : ∀ j, (L j).Linear (S (ρ j)) (U j)) {X x} (t : T.Link X x) (r) :
    R.map (t.map t (fun i => (S i).map (X i) r)) = U'.map (R.obj x) r := by
  have h := σ.compat_bottom (fun j => (L j).root (X (ρ j))) (R.root x) t
  have e := (h.relHom h (t.rel_map _ (fun i => (S i).map (X i) r))
    (fun j => (hl j).rel_scalar _ r)).mpr (hb.rel_scalar _ _)
  exact (R.root_rel_map _).unique e

theorem linear_top [R.Faithful] (hb : B.Linear U U') (hr : R.Linear S' U')
    (hl : ∀ j, (L j).Linear (S (ρ j)) (U j)) :
    T.Linear S S' where
  rel_scalar t r :=
    R.injective_map ((σ.map_map_scalar hb hl t r).trans (hr _ _).symm)

theorem linear_right_of_surjective (ht : T.Linear S S') (hb : B.Linear U U')
    (hl : ∀ j, (L j).Linear (S (ρ j)) (U j))
    (hs : ∀ x, ∃ X, Nonempty (T.Link X x)) :
    R.Linear S' U' := by
  intro x r
  obtain ⟨X, ⟨t⟩⟩ := hs x
  rw [← (ht.rel_scalar t r).eq]
  exact σ.map_map_scalar hb hl t r

end

variable [∀ i, (C i).Tensor] [C'.Tensor] [D'.Tensor]
variable [T.Monoidal]

theorem linear_right [R.Monoidal]
    {S : ∀ i, (C i).Scalars K} {U : ∀ j, (D j).Scalars K}
    {S' : C'.KLin K} {U' : D'.KLin K}
    (ht : T.Linear S S'.toScalars) (hb : B.Linear U U'.toScalars)
    (hl : ∀ j, (L j).Linear (S (ρ j)) (U j)) :
    R.Linear S'.toScalars U'.toScalars := by
  apply R.linear_of_unit
  intro r
  rw [← (ht.rel_scalar T.unitLink r).eq]
  exact σ.map_map_scalar hb hl T.unitLink r

theorem linear_bottom [∀ j, (D j).Tensor] [B.Monoidal] [∀ j, (L j).Monoidal]
    {S : ∀ i, (C i).Scalars K} {U : ∀ j, (D j).KLin K}
    {S' : C'.Scalars K} {U' : D'.KLin K}
    (ht : T.Linear S S') (hr : R.Linear S' U'.toScalars)
    (hl : ∀ j, (L j).Linear (S (ρ j)) (U j).toScalars) :
    B.Linear (fun j => (U j).toScalars) U'.toScalars := by
  apply B.linear_of_unit U
  intro r
  have h := σ.compat_right (fun j => (L j).unitLink) T.unitLink B.unitLink
  exact (h.relHom h (ht.rel_scalar T.unitLink r)
    (fun j => (hl j).rel_scalar _ r)).mp (hr.rel_scalar _ r)

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
