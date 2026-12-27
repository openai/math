module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Connect
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.Sheet

/-!
# Abstract étale comparison

Over an algebraically closed field, for every embedding τ into the complex
numbers we will have a "weather system": an operator Rτ on nonnegative
theories under the coefficients, with natural arrows

  T → Rτ T ← Hubτ.

This will use Godement complexes on the analytification, for the associated
sheaf of T via étale germs, respectively for the constant sheaf.

Write Sσ for singular cochains at embedding σ, finite coefficients.
Erasure and topological comparison will say, respectively:

* right arrow quasi-iso for Sσ at all σ,
* left arrow quasi-iso for Sτ.

Then the zigzag

  Sσ → Rτ Sσ ← Hubτ → Rτ Sτ ← Sτ

gives comparison on cohomology. Moreover this coincidence is forced: *any*
zigzag from Sσ to Sτ under constants with wrong-way arrows quasi-iso must give
that same map on cohomology of diagrams, by applying Rτ (which preserves
quasi-isos) and using both natural arrows. Hence we have well behaved
comparison isomorphisms.

This file handles these abstractions before constructing weather systems.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Plate.Et

open Theory

structure Cloud (k : Type) [CommRing k] (A : Type) [AddCommGroup A] where
  T : Theory (QP k)
  ge : NN T
  s : Stamp A T

variable {k k' : Type} [CommRing k] [CommRing k']
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

namespace Cloud

structure Arrow (X Y : Cloud k A) where
  hom : X.T.Hom Y.T
  respects : Respects X.s Y.s hom

variable {X Y Z : Cloud k A}

abbrev Arrow.pass (u : Arrow X Y) := u.hom.pass


@[instance_reducible] def pre (X : Cloud k A) (F : QP k' ⥤ QP k) : Cloud k' A where
  T := X.T.pre F
  ge _ := X.ge _
  s := {
    app P := X.s.app (F.obj P)
    natural f := X.s.natural (F.map f) }

@[instance_reducible] def restrict (X : Cloud k A) (f : B →+ A) : Cloud k B where
  T := X.T
  ge := X.ge
  s := {
    app P := (X.s.app P).comp (DG.singleMap _ f)
    natural g _ := X.s.natural g _ }

@[instance_reducible] def Arrow.pre (u : Arrow X Y) (F : QP k' ⥤ QP k) :
    Arrow (X.pre F) (Y.pre F) where
  hom := u.hom.pre F
  respects X := u.respects (F.obj X)

@[instance_reducible] def Arrow.restrict (u : Arrow X Y) (f : B →+ A) :
    Arrow (X.restrict f) (Y.restrict f) where
  hom := u.hom
  respects P _ := u.respects P _

/-- Zigzag inducing a map on cohomology. -/
inductive Flight : (X Y : Cloud k A) → Pass X.T Y.T → Prop
  | fwd {X Y : Cloud k A} (u : Arrow X Y) : Flight X Y u.pass
  | back {X Y : Cloud k A} (u : Arrow X Y) (e : u.pass.Iso) :
      Flight Y X (u.pass.inv e)
  | comp {X Y Z : Cloud k A} {p : Pass Y.T Z.T} {q : Pass X.T Y.T}
      (h : Flight Y Z p) (k : Flight X Y q) : Flight X Z (p.comp q)

namespace Flight

lemma id (X : Cloud k A) : Flight X X (Pass.id X.T) := by
  rw [← pass_id]
  exact .fwd ⟨_, fun _ _ => rfl⟩

lemma restrict {p} (h : Flight X Y p) (f : B →+ A) :
    Flight (X.restrict f) (Y.restrict f) p := by
  induction h with
  | fwd u => exact .fwd (u.restrict f)
  | back u e => exact .back (u.restrict f) e
  | comp _ _ h k => exact h.comp k

lemma pre {p} (h : Flight X Y p) (F : QP k' ⥤ QP k) :
    Flight (X.pre F) (Y.pre F) (p.pre F) := by
  induction h with
  | fwd u =>
    unfold Arrow.pass
    rw [← u.hom.pass_pre]
    exact .fwd (u.pre F)
  | back u e =>
    rw [Pass.inv_pre]
    have r : u.pass.pre F = (u.pre F).pass := (u.hom.pass_pre F).symm
    generalize_proofs h
    revert h
    rw [r]
    exact .back (u.pre F)
  | comp _ _ h k => exact h.comp k

lemma stamp {p} (h : Flight X Y p) (P : QP k) (a) :
    p (.of P) ((X.s.app P).H a) = (Y.s.app P).H a := by
  have arrow {X Y : Cloud k A} (u : Arrow X Y) :
      u.pass (.of P) ((X.s.app P).H a) = (Y.s.app P).H a := by
    change (u.hom.app P).H _ = _
    rw [← DG.Hom.comp_apply, ← DG.Hom.H_comp,
      show (u.hom.app P).comp (X.s.app P) = Y.s.app P from DG.Hom.ext (u.respects P)]
  induction h with
  | fwd u => exact arrow u
  | back u e => rw [Pass.inv_eq_iff, arrow]
  | comp _ _ h k => rw [Pass.comp_apply,k,h]

end Flight
end Cloud

open Cloud

/-- Abstract comparison structure. -/
structure Weather (k : Type) [CommRing k] (A : Type) [AddCommGroup A] where
  Hub : Cloud k A
  R : Cloud k A → Cloud k A
  η (X : Cloud k A) : Arrow X (R X)
  β (X : Cloud k A) : Arrow Hub (R X)
  map {X Y : Cloud k A} (u : Arrow X Y) :
    ∃ p : Pass (R X).T (R Y).T,
      u.pass.Square p (η X).pass (η Y).pass ∧
      (Pass.id Hub.T).Square p (β X).pass (β Y).pass ∧
      (u.pass.Iso → p.Iso)

namespace Weather

variable (w : Weather k A) {X Y : Cloud k A}

lemma map_flight {p} (h : Flight X Y p) :
    ∃ q : Pass (w.R X).T (w.R Y).T,
      p.Square q (w.η X).pass (w.η Y).pass ∧
      (Pass.id w.Hub.T).Square q (w.β X).pass (w.β Y).pass := by
  induction h with
  | fwd u =>
    obtain ⟨q,a,b,_⟩ := w.map u
    exact ⟨q,a,b⟩
  | back u e =>
    obtain ⟨q,a,b,t⟩ := w.map u
    refine ⟨_,a.inv e (t e),?_⟩
    intro D x
    rw [Pass.eq_inv_iff,← b]
    rfl
  | comp _ _ h k =>
    obtain ⟨q,a,b⟩ := h
    obtain ⟨r,c,d⟩ := k
    exact ⟨_,a.comp c,b.comp d⟩

abbrev Local (X : Cloud k A) := (w.η X).pass.Iso
abbrev Dense (X : Cloud k A) := (w.β X).pass.Iso

variable (hx : w.Dense X) (hy : w.Local Y)

/-- Comparison zigzag. -/
def route : Pass X.T Y.T :=
  ((w.η Y).pass.inv hy).comp
    ((w.β Y).pass.comp
      (((w.β X).pass.inv hx).comp (w.η X).pass))

lemma flight : Flight X Y (w.route hx hy) :=
  .comp (.back _ hy) (.comp (.fwd _) (.comp (.back _ hx) (.fwd _)))

lemma forced {p} (h : Flight X Y p) : p = w.route hx hy := by
  obtain ⟨q,a,b⟩ := w.map_flight h
  refine Pass.ext fun D x => ?_
  specialize b D
  simp only [Pass.id_apply] at b
  unfold route
  rw [Pass.comp_apply, Pass.comp_apply, Pass.comp_apply,
    Pass.eq_inv_iff, a, b, Pass.apply_inv]

include hx hy in
lemma unique {p q} (h : Flight X Y p) (g : Flight X Y q) :
    p = q := by rw [w.forced hx hy h, w.forced hx hy g]

lemma local_of_iso (u : Arrow X Y) (e : u.pass.Iso) (hx : w.Local X) :
    w.Local Y := by
  obtain ⟨q,a,_,t⟩ := w.map u
  refine Pass.Iso.left ?_ e
  rw [Pass.square_iff.mp a]
  exact (t e).comp hx

lemma connect (e : (w.route hx hy).Iso) (g : w.Dense Y) :
    Connect _ _ (w.route hx hy) := by
  have lx : w.Local X := ((e.right hy.inv).right g).right hx.inv
  exact .comp (.inv (.direct (w.η Y).hom Y.ge (w.R Y).ge hy) hy)
    (.comp (.direct _ w.Hub.ge (w.R Y).ge g)
      (.comp (.inv (.direct _ w.Hub.ge (w.R X).ge hx) hx)
        (.direct _ X.ge (w.R X).ge lx)))

end Weather

/-- Family of theories comparable by weather systems. -/
structure Climate (k : Type) [CommRing k] (A : Type) [AddCommGroup A] (I : Type) where
  X : I → Cloud k A
  w : I → Weather k A
  here i : (w i).Local (X i)
  dense i j : (w j).Dense (X i)

namespace Climate

variable {I : Type} (c : Climate k A I) (d : Climate k B I) (i j m : I)

def gal : Pass (c.X i).T (c.X j).T :=
  (c.w j).route (c.dense i j) (c.here j)

lemma flight : Flight _ _ (c.gal i j) :=
  (c.w j).flight _ _

lemma forced {p} (h : Flight (c.X i) (c.X j) p) : p = c.gal i j :=
  (c.w j).forced _ _ h

lemma self : c.gal i i = Pass.id _ :=
  (c.forced _ _ (.id _)).symm

lemma trans : (c.gal j m).comp (c.gal i j) = c.gal i m :=
  c.forced _ _ ((c.flight _ _).comp (c.flight _ _))

lemma iso : (c.gal i j).Iso :=
  Pass.iso_of_inverse ((c.trans i j i).trans (c.self i)) ((c.trans j i j).trans (c.self j))

lemma connect : Connect _ _ (c.gal i j) :=
  (c.w j).connect _ _ (c.iso i j) (c.dense _ _)

lemma coeff (f : A →+ B) (h : (c.w j).Local ((d.X j).restrict f))
    (u : Arrow (c.X i) ((d.X i).restrict f)) (v : Arrow (c.X j) ((d.X j).restrict f)) :
    (c.gal i j).Square (d.gal i j) u.pass v.pass := by
  rw [Pass.square_iff]
  exact (c.w j).unique (c.dense _ _) h (.comp (.fwd v) (c.flight _ _))
    (.comp ((d.flight _ _).restrict f) (.fwd u))

end Climate

/-!
Generic operation-on-classes compatibility.
-/

variable {X Y : Cloud k A}
variable {D E L : Dia (QP k)}

abbrev Bin (X : Cloud k A) (D E L : Dia (QP k)) :=
  (D.eval X.T).H → (E.eval X.T).H → (L.eval X.T).H

lemma Weather.pair (w : Weather k A) (hx : w.Dense X) (hy : w.Local Y)
    (a : Bin X D E L) (b : Bin Y D E L)
    (m : Bin w.Hub D E L)
    (a' : Bin (w.R X) D E L) (b' : Bin (w.R Y) D E L)
    (h₁ : ∀ x y, (w.η X).pass L (a x y) = a' ((w.η X).pass D x) ((w.η X).pass E y))
    (h₂ : ∀ x y, (w.β X).pass L (m x y) = a' ((w.β X).pass D x) ((w.β X).pass E y))
    (h₃ : ∀ x y, (w.β Y).pass L (m x y) = b' ((w.β Y).pass D x) ((w.β Y).pass E y))

    (h₄ : ∀ x y, (w.η Y).pass L (b x y) = b' ((w.η Y).pass D x) ((w.η Y).pass E y))
    (x y) :
    w.route hx hy L (a x y) = b (w.route hx hy D x) (w.route hx hy E y) := by
  have e (u v) : (w.β X).pass.inv hx L (a' u v) =
      m ((w.β X).pass.inv hx D u) ((w.β X).pass.inv hx E v) := by
    rw [Pass.inv_eq_iff,h₂,Pass.apply_inv,Pass.apply_inv]
  simp only [route, Pass.comp_apply]
  rw [Pass.inv_eq_iff,h₄,Pass.apply_inv,Pass.apply_inv,h₁,e,h₃]

end BSD.Plate.Et

end OAI.NumberTheory.BirchSwinnertonDyer
