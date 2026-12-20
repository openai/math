module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Module
public import OAI.NumberTheory.Transcendence.Geo.QC.Cohom

/-!
# Iterated extensions with equal factors

A predicate on `ModSh` suitable for induction in arguments using
filtrations with isomorphic layers.
-/

@[expose] public section

open _root_.AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}}

/-- Iterated extension of a *positive* number of copies of a sheaf `L`. -/
inductive IterExt (L : X.Mod) : ℕ → X.Mod → Prop
  /-- A single layer. -/
  | one {M : X.Mod} (e : L.Equiv M) : IterExt L 1 M
  /-- Extension of two iterated extensions. -/
  | add {a b : ℕ} {A B M : X.Mod} {u : A.Hom M} {v : M.Hom B} (s : ShortExact u v)
      (left : IterExt L a A) (right : IterExt L b B) : IterExt L (a + b) M

namespace IterExt
variable {L L' M M' : X.Mod} {n : ℕ}


lemma refl (L : X.Mod) : IterExt L 1 L := .one (.refl _)

lemma pos (h : IterExt L n M) : 0 < n := by
  induction h with
  | one => exact Nat.one_pos
  | add s l r il ir => exact Nat.add_pos_left il _

lemma equiv (h : IterExt L n M) (e : M.Equiv M') : IterExt L n M' := by
  cases h with
  | one f => exact .one (f.trans e)
  | @add a b A B _ u v s l r =>
    refine .add (u := e.toHom.comp u) (v := v.comp e.symm.toHom) ?_ l r
    exact
      { inj := fun x ↦ (e x).injective.comp (s.inj x)
        exact := fun x ↦ ((e x).conj_exact_iff_exact _ _).2 (s.exact x)
        surj := fun x ↦ (s.surj x).comp (e x).symm.surjective }

/-- Concatenate a refinement of the layers. -/
lemma refine {d : ℕ} (h : IterExt L n M) (h' : IterExt L' d L) : IterExt L' (n * d) M := by
  induction h with
  | one e => rw [one_mul]; exact h'.equiv e
  | add s _ _ il ir => rw [add_mul]; exact .add s il ir

lemma equiv_layer (h : IterExt L n M) (e : L.Equiv L') : IterExt L' n M := by
  simpa only [mul_one] using h.refine (.one e.symm)

end IterExt
end OAI.NumberTheory.Transcendence.ModSh
