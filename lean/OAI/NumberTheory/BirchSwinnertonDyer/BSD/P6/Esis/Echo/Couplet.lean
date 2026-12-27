module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.OfWord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ev
public import Mathlib.Algebra.Field.Basic

/-!
## Cone mechanics at singleton vertices

A two-component computation. Also basic operations for the
evaluation of a theory at singletons.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate
namespace Echo

universe v u

variable {C : Type u} [Category.{v} C] {X Y Z : C}

abbrev listen (T : Theory C) (f : Dia.of X ⟶ᵈ Dia.of Y) :
    (T.obj Y).Hom (T.obj X) :=
  f.eval T

section
variable (T : Theory C)

lemma listen_post (f : Dia.of X ⟶ᵈ Dia.of Y) (g : Dia.of Y ⟶ᵈ Dia.of Z) (a) :
    listen T (f ≫ᵈ g) a = listen T f (listen T g a) := by
  rw [listen, Dia.Hom.eval_post]; rfl

lemma listen_sum {J : Type} [Fintype J] (f : J → (X ⟶ Y)) (a : T.obj Y) :
    listen T (∑ i, Dia.ofHom (f i)) a = ∑ i, T.pull (f i) a := by
  rw [listen, Dia.Hom.eval_sum]
  exact DG.Hom.sum_apply Finset.univ (fun j => T.pull (f j)) a

lemma listen_zero (a : T.obj X) : listen (X := X) T 0 a = 0 := by
  rw [listen, Dia.Hom.eval_zero]; rfl

lemma listen_zsmul (f : Dia.of X ⟶ᵈ Dia.of Y) (z : ℤ) (a) :
    listen T (z • f) a = z • listen T f a := by
  rw [listen, Dia.Hom.eval_zsmul]; rfl

lemma listen_word (w : Word (X ⟶ Y)) (a) :
    listen T (Dia.ofWord w) a = w.run fun f => T.pull f a := rfl

lemma listen_ofHom (f : X ⟶ Y) :
    listen T (Dia.ofHom f) = T.pull f := rfl

lemma listen_smul {R : Type} [CommRing R] [∀ X, Module R (T.obj X)] [T.Linear R]
    (f : Dia.of X ⟶ᵈ Dia.of Y) (c : R) (a : T.obj Y) :
    listen T f (c • a) = c • listen T f a := Dia.Hom.eval_smul _ _ _

end

section

variable {T : Theory C} {R : Type} [Field R]
  [∀ X, Module R (T.obj X)] [T.Linear R]

private lemma echo_view {D E K : Dia C} {f : D ⟶ᵈ E}
    (b : Dia.ConeView f K) (bar : T.Hom T)
    (a : K.eval T) (ha : (K.eval T).Cycle a)
    (z : E.eval T) (hz : (b.toFiber T a).1 = z)
    (ht : (b.toFiber T a).2 = 0)
    (s m : R) (hm : m ≠ 0)
    (y : E.eval T) (dy : (E.eval T).d y = s • (z - bar.eval E z))
    (c : D.eval T) (py : f.eval T y = m • c) :
    ∃ (hc : (D.eval T).Cycle c),
      s • ((K.eval T).cl a ha - bar.ev K ((K.eval T).cl a ha)) =
        (-m) • b.π.ev T ((D.eval T).cl c hc) := by
  have ker : f.eval T z = 0 := by
    have h := ((b.toFiber T).cycle ha)
    rw [DG.Hom.Fiber.cycle_iff, hz, ht, map_zero] at h
    exact h.2
  have hc : (D.eval T).Cycle c := by
    suffices m • (D.eval T).d c = 0 by
      rw [DG.Cycle, ← one_smul R ((D.eval T).d c), ← inv_mul_cancel₀ hm, mul_smul, this, smul_zero]
    rw [← DG.Linear.d_smul, ← py, DG.Hom.d_apply₀, dy, f.eval_smul, map_sub,
      ← bar.eval_natural, ker, map_zero, sub_self, smul_zero]
  refine ⟨hc, ?_⟩
  rw [bar.ev_cl, b.π.ev_cl, ← DG.cl_sub, ← DG.cl_smul, neg_smul, eq_neg_iff_add_eq_zero,
    ← DG.cl_smul, ← DG.cl_add, DG.cl_eq_zero]
  refine ⟨b.fromFiber T (y,0), ?_⟩
  apply (b.toFiber_bijective T).injective
  rw [← DG.Hom.d_apply₀, b.toFiber_fromFiber, map_add, b.toFiber_linear T R,
    b.toFiber_linear T R, map_sub, b.toFiber_π, b.toFiber_theory_apply]
  apply DG.Hom.Fiber.ext
  · rw [DG.Hom.Fiber.fst_d, DG.Hom.Fiber.fst_add,
      DG.Hom.Fiber.fst_smul, DG.Hom.Fiber.fst_smul, DG.Hom.Fiber.fst_sub, DG.Hom.fiberIn_apply]
    dsimp only
    rw [hz, dy, smul_zero, add_zero]
    rfl
  · rw [DG.Hom.Fiber.snd_d, DG.Hom.Fiber.snd_add,
      DG.Hom.Fiber.snd_smul, DG.Hom.Fiber.snd_smul, DG.Hom.Fiber.snd_sub, DG.Hom.fiberIn_apply]
    dsimp only
    rw [ht, py, map_zero, map_zero]
    simp

/-- Algebraic echo principle on a two-vertex slant cone:

* cycle represented by pair (z,0);
* have a primitive y for s*(z − conjugate z);
* along slant, primitive pulls to m*c, for nonzero scalar m.

Then s times (class − conjugate class) comes via inclusion from
−m times class of c (necessarily closed). -/
lemma echo_algebra
    (f : Dia.of X ⟶ᵈ Dia.of Y)
    (bar : T.Hom T)
    (a : f.cone.eval T) (ha : (f.cone.eval T).Cycle a)
    (z : T.obj Y) (hz : (f.toFiber T a).1 = z)
    (ht : (f.toFiber T a).2 = 0)
    (s m : R) (hm : m ≠ 0)
    (y : T.obj Y) (dy : (T.obj Y).d y = s • (z - bar.app Y z))
    (c : T.obj X) (py : listen T f y = m • c) :
    ∃ (hc : (T.obj X).Cycle c),
      s • ((f.cone.eval T).cl a ha - bar.ev f.cone ((f.cone.eval T).cl a ha)) =
        (-m) • f.π.ev T ((T.obj X).cl c hc) :=
  echo_view f.view bar a ha z hz ht s m hm y dy c py

end

lemma listen_run (T : Theory C) (w : Word (X ⟶ Y)) :
    listen T (Dia.ofWord w) = w.run (fun f => T.pull f) := by
  ext a
  rw [listen_word]
  exact (w.apply_run _ (g := fun (h : (T.obj Y).Hom (T.obj X)) => h a) (by simp)).symm

lemma listenH_word (T : Theory C) (w : Word (X ⟶ Y)) (x : (T.obj Y).H) :
    (listen T (Dia.ofWord w)).H x = w.run fun f => (T.pull f).H x := by
  rw [listen_run]
  exact w.apply_run _ (g := fun (h : (T.obj Y).Hom (T.obj X)) => h.H x) (by simp)

end Echo

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
