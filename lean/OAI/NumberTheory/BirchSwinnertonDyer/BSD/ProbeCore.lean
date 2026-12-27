module

public import Mathlib.CategoryTheory.Iso
public import Mathlib.Topology.Instances.ENNReal.Lemmas


@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.Probe

/--
Infrastructure for a loss function.

A silent map is the same as a map which factors through a quiet
object (an object whose identity is silent): the zero fiber of
an identity is the quiet part of its target.
-/
structure Kit (C : Type u) [SmallCategory C] where
  nonempty_hom (X Y : C) : Nonempty (X ⟶ Y)
  term : C
  term_unique {X : C} (f g : X ⟶ term) : f = g

  prod (X Y : C) : C
  fst {X Y : C} : prod X Y ⟶ X
  snd {X Y : C} : prod X Y ⟶ Y
  pair {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y) : A ⟶ prod X Y
  pair_fst {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y) : pair f g ≫ fst = f
  pair_snd {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y) : pair f g ≫ snd = g
  prod_ext {A X Y : C} {f g : A ⟶ prod X Y} :
    f ≫ fst = g ≫ fst → f ≫ snd = g ≫ snd → f = g

  silent {X Y : C} (f : X ⟶ Y) : Prop
  silent_pre {X Y Z : C} (f : X ⟶ Y) {g : Y ⟶ Z} : silent g → silent (f ≫ g)
  silent_post {X Y Z : C} {f : X ⟶ Y} (g : Y ⟶ Z) : silent f → silent (f ≫ g)
  silent_pair {A X Y : C} {f : A ⟶ X} {g : A ⟶ Y} :
    silent f → silent g → silent (pair f g)
  silent_term : silent (𝟙 term)

  fiber {X Y : C} (f : X ⟶ Y) : C
  ι {X Y : C} (f : X ⟶ Y) : fiber f ⟶ X
  mono_ι {X Y : C} (f : X ⟶ Y) : Mono (ι f)
  silent_fiber {X Y : C} (f : X ⟶ Y) : silent (ι f ≫ f)
  lift_exists {A X Y : C} (f : X ⟶ Y) (g : A ⟶ X) :
    silent (g ≫ f) → ∃ l : A ⟶ fiber f, l ≫ ι f = g
  quiet_unitFiber (X : C) : silent (𝟙 (fiber (𝟙 X)))

attribute [instance] Kit.mono_ι
attribute [simp] Kit.pair_fst Kit.pair_snd

namespace Kit

variable {C : Type u} [SmallCategory C] (K : Kit C)

def quiet (X : C) : Prop := K.silent (𝟙 X)

structure RealDim (K : Kit C) where
  δ : C → ℝ
  nonneg (X) : 0 ≤ δ X
  iso {X Y} (e : X ≅ Y) : δ X = δ Y
  quiet {X} : K.quiet X → δ X = 0
  prod (X Y) : δ (K.prod X Y) = δ X + δ Y
  fiber {X Y} (f : X ⟶ Y) : δ X ≤ δ Y + δ (K.fiber f)

variable {A X Y Z : C}

def exit (X : C) : X ⟶ K.term := (K.nonempty_hom ..).some

@[simp] theorem comp_exit (f : X ⟶ Y) : f ≫ K.exit Y = K.exit X :=
  K.term_unique ..

theorem quiet_term : K.quiet K.term := K.silent_term

theorem silent_src (f : X ⟶ Y) (h : K.quiet X) : K.silent f := by
  rw [← Category.id_comp f]; apply K.silent_post f h

theorem silent_tgt (f : X ⟶ Y) (h : K.quiet Y) : K.silent f := by
  rw [← Category.comp_id f]; apply K.silent_pre f h

theorem comp_pair (a : A ⟶ Z) (f : Z ⟶ X) (g : Z ⟶ Y) :
    a ≫ K.pair f g = K.pair (a ≫ f) (a ≫ g) := by
  apply K.prod_ext <;> simp

def lift (f : X ⟶ Y) (g : A ⟶ X) (h : K.silent (g ≫ f)) : A ⟶ K.fiber f :=
  (K.lift_exists f g h).choose

@[simp] theorem lift_ι (f : X ⟶ Y) (g : A ⟶ X) (h : K.silent (g ≫ f)) :
    K.lift f g h ≫ K.ι f = g :=
  (K.lift_exists f g h).choose_spec

theorem silent_factors {f : X ⟶ Y} (h : K.silent f) :
    ∃ (Q : C) (_ : K.quiet Q) (a : X ⟶ Q) (b : Q ⟶ Y), a ≫ b = f :=
  ⟨_, K.quiet_unitFiber Y, _, _, K.lift_ι _ _ (by simpa using h)⟩

@[simp] theorem silent_comp_ι_iff (f : X ⟶ Y) (a : A ⟶ K.fiber f) :
    K.silent (a ≫ K.ι f) ↔ K.silent a := by
  refine ⟨?_, K.silent_post _⟩
  intro h
  obtain ⟨Q, hQ, b, c, hbc⟩ := K.silent_factors h
  let d := K.lift f c (K.silent_src _ hQ)
  have : a = b ≫ d := by
    rw [← cancel_mono (K.ι f), Category.assoc]
    simp only [d, K.lift_ι, hbc]
  rw [this]
  exact K.silent_post _ (K.silent_tgt _ hQ)

end Kit
end BSD.Probe

namespace BSD

/-- A category of probes with an extended-real loss.

Extended losses axiomatize what is needed after taking standard parts
on an ultrapower. See `Kit.RealDim.probe` for probes whose losses
come from actual real-valued dimensions.
-/
structure Probe where
  C : Type u
  [cat : SmallCategory C]
  k : Probe.Kit C
  loss {X Y : C} (f : X ⟶ Y) : ℝ≥0∞
  loss_iso {X Y : C} (e : X ≅ Y) : loss e.hom = 0
  loss_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    loss (f ≫ g) ≤ loss f + loss g
  loss_pair {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y) :
    loss (k.pair f g) = loss f + loss (k.ι f ≫ g)

attribute [instance] Probe.cat

namespace Probe

variable (P : Probe.{u})

@[simp] theorem loss_id (X : P.C) : P.loss (𝟙 X) = 0 := P.loss_iso (Iso.refl X)

@[simp] theorem loss_comp_iso {X Y Z : P.C} (f : X ⟶ Y) (e : Y ≅ Z) :
    P.loss (f ≫ e.hom) = P.loss f := by
  apply le_antisymm
  · simpa [P.loss_iso] using P.loss_comp f e.hom
  · simpa [show P.loss e.inv = 0 from P.loss_iso e.symm] using
      P.loss_comp (f ≫ e.hom) e.inv

class Saturated (P : Probe.{u}) : Prop where
  tails (X : ℕ → P.C) :
    ∃ T : ℕ → P.C, ∀ n, Nonempty (T n ≅ P.k.prod (T (n+1)) (X n))
  cone {Y : P.C} {X : ℕ → P.C} {B : ℝ≥0∞}
      (f : ∀ n, X (n+1) ⟶ X n)
      (g : ∀ n, X n ⟶ Y)
      (hc : ∀ n, f n ≫ g n = g (n+1))
      (hb : ∀ n, P.loss (g n) ≤ B) :
      ∃ (T : P.C) (p : ∀ n, T ⟶ X n),
        (∀ n, p (n+1) ≫ f n = p n) ∧ P.loss (p 0 ≫ g 0) ≤ B

end Probe
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
