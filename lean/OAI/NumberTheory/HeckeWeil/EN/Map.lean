module
public import OAI.NumberTheory.HeckeWeil.EN.Lattice

/-!
# Morphisms

An axial-state geometry morphism is a nonexpanding, norm-preserving map
of states respecting shifts, gates and tensor products.

Main use: solar maps, the generic-to-local morphisms of a
`Sys` (System.lean).

(Not directly related to MapAPI, about mapping labels.)
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open AR

variable {s : Scale}

/-- Morphism of state geometries. -/
structure Mor (G H : Geo s) where
  /-- Underlying map of states, register by register. -/
  apply {A : Reg s} : G A → H A
  dist_le ⦃A⦄ (x y : G A) : dist (apply x) (apply y) ≤ dist x y
  size ⦃A⦄ (x : G A) : size (apply x) = size x
  shift ⦃A⦄ (x : G A) (t) : apply (shift x t) = shift (apply x) t
  act ⦃A B⦄ (g : Gate A B) (x : G A) : apply (g.act x) = g.act (apply x)
  tensor ⦃A B⦄ (x : G A) (y : G B) : apply (x ⊗ₑ y) = apply x ⊗ₑ apply y

variable {G H : Geo s} {A B : Reg s}

namespace Mor

instance : CoeFun (Mor G H) (fun _ => ∀ {A : Reg s}, G A → H A) := ⟨apply⟩

attribute [simp] size shift act tensor

variable (f : Mor G H)

@[simp] lemma zero : f (0 : G A) = 0 := by
  rw [← dist_eq_zero]
  simpa [AR.size] using f.size (0 : G A)

@[simp] lemma anchor (t) : f (AR.anchor t : G A) = AR.anchor t := by
  simp [AR.anchor]

lemma disp (x : G A) (g : Value A B) (y : G B) :
    Ent.disp (f x) g (f y) ≤ Ent.disp x g y := by
  simpa [Ent.disp, Gate.disp] using f.dist_le (x ⊗ₑ y) ((Gate.shear g).act (x ⊗ₑ y))

@[simp] lemma len (x : G A) : AR.len (f x) = AR.len x := by
  have e := f.size (AR.shift x 1)
  rw [shift] at e
  have e' := congrArg (· ^ 2) e
  dsimp [AR.size] at e'
  rw [dist_sq_shift, dist_sq_shift] at e'
  rw [G.rate_eq, H.rate_eq] at e'
  have ez := f.size x
  unfold AR.size at ez
  rw [ez, Axis.len_zero, Axis.len_zero] at e'
  linarith

lemma continuous : Continuous (f.apply : G A → H A) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by simpa using f.dist_le x y)).continuous

end Mor

lemma Emit.map {x : G A} {y : G B} {g : Value A B} (h : Emit x g y)
    (f : Mor G H) : Emit (f x) g (f y) := by
  simpa [Emit] using congrArg f.apply h

lemma Lower.map {x : G A} {t} (h : Lower x t) (f : Mor G H) : Lower (f x) t := by
  simpa [Lower] using Emit.map h f

lemma Upper.map {x : G A} {t} (h : Upper x t) (f : Mor G H) : Upper (f x) t := by
  simpa [Upper] using Emit.map h f

lemma IsEmitter.map {x : G A} (h : IsEmitter x) (f : Mor G H) : IsEmitter (f x) := by
  obtain ⟨e, a, b, u, v⟩ := h
  exact ⟨e.map f, a, b, u.map f, v.map f⟩

namespace Mor

variable (f : Mor G H)

/-- Restriction of a morphism to the emitter lattice. -/
def em (x : Em G A) : Em H A where
  val := f x.val
  mem := Set.MapsTo.closure (fun _ h => IsEmitter.map h f) f.continuous x.mem

@[simp] lemma val_em (x : Em G A) : (f.em x).val = f x.val := rfl

variable [EmAPI] [ProjLaw G] [ProjLaw H]

@[simp] lemma len_em (x : Em G A) : AR.len (f.em x) = AR.len x := by
  rw [← Em.len_val, val_em, len, Em.len_val]

@[simp] lemma size_em (x : Em G A) : AR.size (f.em x) = AR.size x := by
  rw [← Em.size_val, val_em, size, Em.size_val]

@[simp] lemma em_zero : f.em (0 : Em G A) = 0 := Em.ext (by simp)

@[simp] lemma em_anchor (t : ℝ) : f.em (AR.anchor t : Em G A) = AR.anchor t := Em.ext (by simp)

@[simp] lemma em_shift (x : Em G A) (t : ℝ) : f.em (AR.shift x t) = AR.shift (f.em x) t :=
  Em.ext (by simp)

lemma dist_em (x y : Em G A) : dist (f.em x) (f.em y) ≤ dist x y := by
  rw [← Em.dist_val, ← Em.dist_val x]
  exact f.dist_le _ _

lemma em_mono : Monotone (f.em : Em G A → Em H A) :=
  fun _ _ h => (Em.emit_iff _ _).mp (((Em.emit_iff _ _).mpr h).map f)

end Mor

end OAI.NumberTheory.HeckeWeil.Ent
