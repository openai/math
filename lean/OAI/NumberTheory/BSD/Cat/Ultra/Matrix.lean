module

public import OAI.NumberTheory.BSD.Cat.Ultra.Link
public import OAI.NumberTheory.BSD.Cat.Mat.Matrix

/-!
# Matrix transport

`rel_iff_entry`: to relate morphisms between finite sums in a transport,
it suffices to relate the entries. Also a transport lemma for scalar
action by rationals (`rel_rat`).
-/

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
open Obj

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}

section

variable {J K : Type} [Finite J] [Finite K]
variable {X : J → ∀ i, (C i).Obj} {Y : K → ∀ i, (C i).Obj}
variable {x : J → D.Obj} {y : K → D.Obj}
variable {l : ∀ j, P.Link (X j) (x j)} {m : ∀ k, P.Link (Y k) (y k)}

variable {f : ∀ i, (C i).pi (fun j => X j i) ⟶ₒ (C i).pi (fun k => Y k i)}
variable {g : D.pi x ⟶ₒ D.pi y}

@[xfer] theorem relHom.entry (h : (pi l).relHom (pi m) f g) (k j) :
    (l j).relHom (m k) (fun i => (f i).entry k j) (g.entry k j) := by
  classical
  simp only [Hom.entry_eq]
  exact (rel_eval m k).comp (h.comp (rel_single l j))

theorem rel_iff_entry :
    (pi l).relHom (pi m) f g ↔
    ∀ k j, (l j).relHom (m k) (fun i => (f i).entry k j) (g.entry k j) :=
  ⟨fun h => h.entry, fun h => Hom.entry_ext fun k j =>
    ((rel_map ..).entry k j).unique (h k j)⟩

@[xfer] theorem rel_matrix
    {f : ∀ i k j, X j i ⟶ₒ Y k i} {g : ∀ k j, x j ⟶ₒ y k}
    (h : ∀ k j, (l j).relHom (m k) (fun i => f i k j) (g k j)) :
    (pi l).relHom (pi m) (fun i => Hom.matrix (f i)) (Hom.matrix g) := by
  simp only [rel_iff_entry, Hom.entry_matrix]
  exact h

end

variable {X : ∀ i, (C i).Obj} {x : D.Obj}

/-- Uniqueness of scalars suffices to relate scalar actions. -/
theorem rel_scalar_of_subsingleton
    {R : Type*} [Semiring R] [Subsingleton (R →+* x.End)]
    (l : P.Link X x) (ρ : ∀ i, R →+* (X i).End) (σ : R →+* x.End) (r : R) :
    l.relHom l (fun i => ρ i r) (σ r) :=
  let ml : (∀ i, (X i).End) →+* x.End :=
    { l.mapAdd l with
      map_one' := l.map_id
      map_mul' := l.map_comp l l }
  DFunLike.congr_fun (Subsingleton.elim (ml.comp (RingHom.pi ρ)) σ) r

variable [∀ i, (C i).Rational] [D.Rational]

theorem rel_rat (l : P.Link X x) (r : ℚ) :
    l.relHom l (fun i => (C i).rat.map (X i) r) (D.rat.map x r) :=
  rel_scalar_of_subsingleton l _ _ _

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
