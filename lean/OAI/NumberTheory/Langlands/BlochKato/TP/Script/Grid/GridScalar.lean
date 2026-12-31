module
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridBasic
public import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Module.End

/-!
# Scalars on wires and actors
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

open ED
open scoped Ac
open ArithmeticGeometry.Langlands.Script
open scoped Scalar

variable {C : Ac.{0}} [Abel C] [Scalar C]
variable {P : Type} [SemilatticeSup P] [Nonempty P] (g : Grid C P)

private theorem scalar_natural (c : K0) :
    g.Natural id fun p => Scalar.op (g.obj p) c :=
  g.natural_of_mono monotone_id _ fun h => (Scalar.natural (g.inc h) c).symm

private def scalar (c : K0) : g.Actor :=
  g.actor _ _ (g.scalar_natural c)

private theorem scalar_incl (c p x) :
    g.scalar c (g.incl p x) = g.incl p (c • x) :=
  g.actor_incl _ _ (g.scalar_natural c) p x

private def scalarHom : K0 →+* g.Actor where
  toFun := g.scalar
  map_zero' := Actor.ext_incl fun p x => by simp [scalar_incl]
  map_add' _ _ := Actor.ext_incl fun p x => by simp [scalar_incl, add_smul]
  map_one' := Actor.ext_incl fun p x => by simp [scalar_incl]
  map_mul' _ _ := Actor.ext_incl fun p x => by simp [scalar_incl, mul_smul]

@[no_expose] instance : Algebra K0 g.Actor :=
  g.scalarHom.toAlgebra' fun c a => by
    change g.scalar c * _ = _ * g.scalar c
    refine Actor.ext_incl fun p x => ?_
    obtain ⟨q, h⟩ := a.exists_sends p
    rw [Actor.mul_apply, Actor.mul_apply, ← h.incl_mor, scalar_incl, scalar_incl,
      ← h.incl_mor, Scalar.act_smul]

@[no_expose] instance : Module K0 g.Space :=
  Module.compHom _ (g.action.comp (algebraMap K0 g.Actor))

variable {g}

namespace Actor

@[simp] theorem algebraMap_apply (c : K0) (x) :
    algebraMap K0 g.Actor c x = c • x := (rfl)

@[simp] theorem smul_apply (c : K0) (a : g.Actor) (x) :
    (c • a) x = c • a x := by
  rw [Algebra.smul_def, mul_apply, algebraMap_apply]

@[simp] theorem apply_smul (a : g.Actor) (c : K0) (x) :
    a (c • x) = c • a x := by
  rw [← algebraMap_apply, ← mul_apply, ← Algebra.commutes, mul_apply, algebraMap_apply]

end Actor

@[simp] theorem incl_smul (p) (c : K0) (x) :
    g.incl p (c • x) = c • g.incl p x :=
  (g.scalar_incl c p x).symm

theorem smul_mem_wire (c : K0) {p x} (hx : x ∈ g.wire p) :
    c • x ∈ g.wire p := by
  obtain ⟨_, rfl⟩ := hx
  exact ⟨_, incl_smul ..⟩

theorem algebraMap_sends (c : K0) (p) : (algebraMap K0 g.Actor c).Sends p p :=
  fun _ hx => by rw [Actor.algebraMap_apply]; exact smul_mem_wire c hx

theorem algebraMap_shifts [AddCommMonoid P] (c : K0) :
    (algebraMap K0 g.Actor c).Shifts 0 :=
  fun _ => by rw [add_zero]; exact algebraMap_sends ..

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
