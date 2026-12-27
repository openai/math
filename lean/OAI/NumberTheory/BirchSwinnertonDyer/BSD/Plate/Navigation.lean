module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Connect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Drift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti

/-!
# Finite-coefficient comparison specification

Compare finite-coefficient Betti realizations along any two
embeddings of an algebraically closed field in ℂ.
This interface gathers the desired properties, including
compatibility with cup (formulated here for any externally given
pairing rule), and continuity as one embedding varies.

-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter

namespace BSD.Plate

namespace Theory

universe v u
variable {C : Type u} [Category.{v} C]

/-- How to pair classes given internal multiplication on a theory. -/
structure Rule (D E L : Dia C) where
  op (T : Theory C) (p : T.Pair T T) :
    (D.ev T) → (E.ev T) → L.ev T
  comm (T U : Theory C) (p : T.Pair T T) (q : U.Pair U U)
    (i : T.Hom U)
    (h : ∀ X x y, i.app X (p.app X x y) = q.app X (i.app X x) (i.app X y))
    (x y) :
    i.pass L (op T p x y) = op U q (i.pass D x) (i.pass E y)

namespace Rule

variable {C' : Type*} [Category* C'] {D E L : Dia C}

@[instance_reducible] def map (r : Rule D E L) (F : C ⥤ C') :
    Rule (D.map F) (E.map F) (L.map F) where
  op T p := r.op (T.pre F) (p.pre F)
  comm T U p q i h x y := by
    have g := r.comm _ _ (p.pre F) (q.pre F) (i.pre F) (fun X => h (F.obj X)) x y
    rw [i.pass_pre] at g
    exact g

abbrev betti (r : Rule D E L) (F : C ⥤ TopCat.{0}) (A : Type) [CommRing A] :
    (D.map F).B A → (E.map F).B A → (L.map F).B A :=
  (r.map F).op (Sing A) (Sing.tCup A)

abbrev atPt {R : Type} [CommRing R] {D E L : Dia (QP R)}
    (r : Rule D E L) (σ : R →+* ℂ) (A : Type) [CommRing A] :
    (D.pt σ).B A → (E.pt σ).B A → (L.pt σ).B A :=
  r.betti (QP.ptFunctor σ) A

end Rule
end Theory

namespace Et

variable {C C' : Type*} [Category* C] [Category* C'] {I : Type}

abbrev label (F : C ⥤ TopCat.{0}) (X : C) (A : Type) [AddCommGroup A] :
    A → ((Dia.of X).map F).B A :=
  Sing.bCnst (F.obj X) A

abbrev Joint (F G : C ⥤ TopCat.{0}) (A : Type) [AddCommGroup A]
    (p : ∀ D : Dia C, ((D.map F).B A).Hom ((D.map G).B A)) :=
  Theory.Connect ((Sing A).pre F) ((Sing A).pre G) p

/-- A comparison system for multiple functors. -/
structure Race (F : I → C ⥤ TopCat.{0}) where
  glide (A : Type) [CommRing A] [Finite A] (i j) (D : Dia C) :
    ((D.map (F i)).B A).Hom ((D.map (F j)).B A)
  connect (A : Type) [CommRing A] [Finite A] (i j) :
    Joint (F i) (F j) A (glide A i j)
  trans (A : Type) [CommRing A] [Finite A] (i j l) (D) (x) :
    glide A j l D (glide A i j D x) = glide A i l D x

  coeff {A B : Type} [CommRing A] [Finite A] [CommRing B] [Finite B]
      (u : A →+ B) (i j) (D : Dia C) (x) :
    (D.map (F j)).coeff u (glide A i j D x) = glide B i j D ((D.map (F i)).coeff u x)
  cnst (X : C) (A : Type) [CommRing A] [Finite A] (i j) (a : A) :
    glide A i j (.of X) (label (F i) X A a) = label (F j) X A a
  rule {D E L : Dia C} (r : Theory.Rule D E L)
      (A : Type) [CommRing A] [Finite A] (i j) (x y) :
    glide A i j L (r.betti (F i) A x y) =
      r.betti (F j) A (glide A i j D x) (glide A i j E y)

namespace Race

variable {F : I → C ⥤ TopCat.{0}} (b : Race F)

@[instance_reducible] def pre (G : C' ⥤ C) : Race (fun i => G ⋙ F i) where
  glide A _ _ i j D := b.glide A i j (D.map G)
  connect A _ _ i j := (b.connect A i j).pre G
  trans A _ _ i j l D := b.trans A i j l (D.map G)
  coeff u i j D := b.coeff u i j (D.map G)
  cnst X := b.cnst (G.obj X)
  rule r := b.rule (r.map G)

@[instance_reducible] def restrict {J : Type} (r : J → I) : Race (F ∘ r) where
  glide A _ _ i j := b.glide A (r i) (r j)
  connect A _ _ i j := b.connect A (r i) (r j)
  trans A _ _ i j l := b.trans A (r i) (r j) (r l)
  coeff u i j := b.coeff u (r i) (r j)
  cnst X A _ _ i j := b.cnst X A (r i) (r j)
  rule t A _ _ i j := b.rule t A (r i) (r j)

lemma ext {b c : Race F}
    (h : ∀ (A : Type) [CommRing A] [Finite A] i j D,
      b.glide A i j D = c.glide A i j D) : b = c := by
  have e : b.glide = c.glide := by
    funext A _ _ i j D
    exact h A i j D
  cases b; cases c; cases e; rfl

variable (A : Type) [CommRing A] [Finite A]

lemma self (i) (D) (x) : b.glide A i i D x = x :=
  ((b.connect A i i).iso D).injective (b.trans A i i i D x)

lemma natural (i j) {D E : Dia C} {n : ℤ} (f : D.Hom E n) (x) :
    b.glide A i j D ((f.map (F i)).B A x) = (f.map (F j)).B A (b.glide A i j E x) :=
  (b.connect A i j).natural f x

end Race

end Et

namespace Dia.Close

variable {R S : Type} [CommRing R] [CommRing S]
variable {D : Dia (QP R)} {a b : R →+* S}

/-- The point map of the drift. -/
@[instance_reducible] def ptHom (h : D.Close a b) (z : S →+* ℂ) :
    D.pt (z.comp a) ⟶ᵈ D.pt (z.comp b) :=
  h.hom.pt z

abbrev atId {a b : R →+* ℂ} (h : D.Close a b) :
    D.pt a ⟶ᵈ D.pt b :=
  h.ptHom (.id _)

end Dia.Close

namespace Et

/-- Single field comparison system. -/
structure Navigation (k : Type) [Field k] where
  race : Race (QP.ptFunctor (R := k))
  ptMap (D : Dia (QP k)) (A : Type) [CommRing A] [Finite A]
      (σ τ) (i : ℂ →+* ℂ) (h : i.comp τ = σ) (hi : Continuous i) (x) :
    race.glide A σ τ D x = (D.ptMap i h hi).B A x
  close (D : Dia (QP k)) (A : Type) [CommRing A] [Finite A]
      (σ : k →+* ℂ) (f : Filter (k →+* ℂ)) (hf : ∀ x, ∀ᶠ τ in f, τ x = σ x) :
    ∀ᶠ τ in f, ∀ (h : D.Close τ σ) x, race.glide A σ τ D x = h.atId.B A x

variable {k K : Type} [Field k] [Field K]
variable {R : Type} [CommRing R]

namespace Navigation

variable (N : Navigation k) (r : R →+* k)

@[instance_reducible] def over :
    Race (fun σ : k →+* ℂ => QP.ptFunctor (σ.comp r)) :=
  N.race.pre (QP.baseChange r)

lemma ptMap_over (D : Dia (QP R)) (A : Type) [CommRing A] [Finite A]
    (σ τ) (i : ℂ →+* ℂ) (h : i.comp τ = σ) (hi : Continuous i) (x) :
    (N.over r).glide A σ τ D x =
      (D.ptMap i (show i.comp (τ.comp r) = σ.comp r by rw [← h]; rfl) hi).B A x :=
  N.ptMap (D.bc r) A σ τ i h hi x

lemma close_over (D : Dia (QP R)) (A : Type) [CommRing A] [Finite A]
    {I : Type*} {f : Filter I} (σ : k →+* ℂ) (g : I → k →+* ℂ)
    (hg : ∀ x, ∀ᶠ i in f, g i x = σ x) :
    ∀ᶠ i in f, ∀ (h : D.Close ((g i).comp r) (σ.comp r)) x,
      (N.over r).glide A σ (g i) D x = h.atId.B A x := by
  have e := N.close (D.bc r) A σ (map g f) hg
  rw [eventually_map] at e
  have t : ∀ x, ∀ᶠ i in f, g i x = (fun _ => σ) i x := hg
  filter_upwards [e,(D.bc r).eventually_close t,D.eventually_close_bc r t] with i a b c
  intro h x
  have m := a b x
  unfold Dia.Close.atId Dia.Close.ptHom at m
  rw [c b h] at m
  exact m

end Navigation

/-- Finite-coefficient comparison system for all algebraically closed fields. -/
structure Fleet where
  nav (k : Type) [Field k] [IsAlgClosed k] : Navigation k
  bc {k K : Type} [Field k] [Field K] [IsAlgClosed k] [IsAlgClosed K]
    (i : k →+* K) :
    (nav K).over i = (nav k).race.restrict (fun σ : K →+* ℂ => σ.comp i)

lemma Fleet.extend (N : Fleet) [IsAlgClosed k] [IsAlgClosed K]
    (i : k →+* K) (r : R →+* k) :
    (N.nav K).over (i.comp r) = ((N.nav k).over r).restrict (fun σ : K →+* ℂ => σ.comp i) := by
  apply Race.ext
  intro A _ _ σ τ D
  exact without_expected_type congrArg (fun b => Race.glide b A σ τ (D.bc r)) (N.bc i)

end Et
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
