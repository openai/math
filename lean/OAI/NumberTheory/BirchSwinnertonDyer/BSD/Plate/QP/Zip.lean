module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Wire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalFiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BRelative

/-!
# Testing realizations by transport

Over an algebraically closed field: any tensor-compatible semilinear transport, natural on all diagrams,
respects purity and projective trace (with twist measured by action on
the winding class). The hypotheses need only hold eventually for
each diagram or morphism tested.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP

open BSD.Common AlgebraicGeometry CategoryTheory
open scoped BSD.Common.Analytic

open Sing Filter

variable {k : Type} [CommRing k] {I : Type*}

/-- Family of tensor transports on Betti cohomology of diagrams. -/
structure Zip (s t : k →+* ℂ) (A : Type) [CommRing A] (l : Filter I) where
  move (D : Dia (QP k)) (i : I) : ((D.pt s).B A).Hom ((D.pt t).B A)
  auto (i : I) : A ≃+* A
  semi (D) : ∀ᶠ i in l, (move D i).Semilinear (auto i).toRingHom
  bij (D) : ∀ᶠ i in l, Function.Bijective (move D i)
  natural {D E : Dia (QP k)} {n : ℤ} (f : D.Hom E n) :
    ∀ᶠ i in l, ∀ x, move D i ((f.pt s).B A x) = (f.pt t).B A (move E i x)
  cupping (D E : Dia (QP k)) : ∀ᶠ i in l, ∀ x y,
    move (D.tensor E) i (D.cupAlong E (ptFunctor s) A x y) =
      D.cupAlong E (ptFunctor t) A (move D i x) (move E i y)

namespace Zip

variable {s t : k →+* ℂ} {A : Type} [CommRing A] {l : Filter I} (z : Zip s t A l)
variable {X U : QP k}

theorem cupping_via {D E B : Dia (QP k)} (f : B.Hom (D.tensor E) 0) :
    ∀ᶠ i in l, ∀ x y,
      z.move B i ((f.pt s).B A (D.cupAlong E (ptFunctor s) A x y)) =
        (f.pt t).B A (D.cupAlong E (ptFunctor t) A (z.move D i x) (z.move E i y)) := by
  filter_upwards [z.natural f, z.cupping D E] with i hi c x y
  rw [hi, c]

theorem natural_eval {D E : Dia (QP k)} {n} (f : D.Hom E n)
    {g : ((E.pt s).eval (Sing A)).Hom ((D.pt s).eval (Sing A)) n}
    {g' : ((E.pt t).eval (Sing A)).Hom ((D.pt t).eval (Sing A)) n}
    (e : f.eval ((Sing A).pre (ptFunctor s)) = g)
    (e' : f.eval ((Sing A).pre (ptFunctor t)) = g') :
    ∀ᶠ i in l, ∀ x, z.move D i (g.H x) = g'.H (z.move E i x) := by
  subst g g'
  exact z.natural f

def abs (X : QP k) (i : I) : (X.B s A).Hom (X.B t A) :=
  z.move (.of X) i

def rel (j : U ⟶ X) (i : I) : (j.relB s A).Hom (j.relB t A) :=
  z.move (.pair j) i

theorem move_cup (X : QP k) :
    ∀ᶠ i in l, ∀ x y : X.B s A, z.abs X i (bCup _ A x y) =
      bCup (X.pt t) A (z.abs X i x) (z.abs X i y) := by
  filter_upwards [z.cupping_via (Dia.ofHom (ProdCat.diag X) ≫ᵈ (Dia.ofProd X X).inv)]
    with i hi x y
  specialize hi x y
  simp only [Dia.Hom.pt, Dia.diag_cupAlong] at hi
  exact hi

theorem move_one (X : QP k) :
    ∀ᶠ i in l, z.abs X i (bOne (X.pt s) A) = bOne (X.pt t) A := by
  filter_upwards [z.move_cup X, z.bij (.of X)] with i c h
  obtain ⟨x,hx⟩ := h.surjective (bOne (X.pt t) A)
  change z.abs X i x = _ at hx
  have p := c (bOne _ _) x
  rw [bOne_bCup, hx, bCup_bOne] at p
  exact p.symm

theorem move_relCup (j : U ⟶ X) :
    ∀ᶠ i in l, ∀ x y, z.rel j i (bRelCup (j.cont s) A x y) =
      bRelCup (j.cont t) A (z.rel j i x) (z.abs X i y) := by
  filter_upwards [z.cupping_via (Dia.pairDiag j)] with i hi x y
  specialize hi x y
  simp only [Dia.Hom.pt, Dia.pairDiag_cupAlong] at hi
  exact hi

theorem rel_in (j : U ⟶ X) :
    ∀ᶠ i in l, ∀ x, z.rel j i (bRelIn (j.cont s) A x) =
      bRelIn (j.cont t) A (z.abs U i x) := by
  have h := z.natural_eval (Dia.pairπ j)
    (Dia.eval_pairπ j ((Sing A).pre (ptFunctor s)))
    (Dia.eval_pairπ j ((Sing A).pre (ptFunctor t)))
  exact h

theorem rel_out (j : U ⟶ X) :
    ∀ᶠ i in l, ∀ x, z.abs X i (bRelOut (j.cont s) A x) =
      bRelOut (j.cont t) A (z.rel j i x) := by
  have h := z.natural_eval (Dia.pairι j) (Dia.eval_pairι ..) (Dia.eval_pairι ..)
  exact h

theorem rel_natural {X' U' : QP k} {f : X' ⟶ X} {u : U' ⟶ U}
    {j : U ⟶ X} {j' : U' ⟶ X'} (w : j' ≫ f = u ≫ j) :
    ∀ᶠ i in l, ∀ x, z.rel j' i (relBMap w s A x) =
      relBMap w t A (z.rel j i x) := by
  have h := z.natural_eval (Dia.pairMap _ _ w)
    (Dia.eval_pairMap ..) (Dia.eval_pairMap ..)
  exact h

theorem abs_natural (f : U ⟶ X) :
    ∀ᶠ i in l, ∀ x, z.abs U i (f.B s A x) = f.B t A (z.abs X i x) :=
  z.natural (Dia.ofHom f)

/-- Restrict transport to singletons and pairs. -/
def wire : Wire s t A l where
  app := z.abs
  rel := z.rel
  one := z.move_one
  natural := z.abs_natural
  rel_natural := z.rel_natural
  rel_out := z.rel_out
  rel_in := z.rel_in
  rel_cup := z.move_relCup

/-- Scaling compatibility in purity and trace, at Tate factor `m`. -/
structure Good (m : I → A) : Prop where
  purity {X Y U : QP k} {i : Y ⟶ X} {j : U ⟶ X} {c}
    (h : ClosedCodim i c) (d : Complement i j) :
    ∀ᶠ a in l, ∀ x, z.rel j a (h.purity d s A x) =
      m a ^ c • h.purity d t A (z.abs Y a x)
  trace {X : QP k} {d} (p : X.Proj) (h : X.Dim d) :
    ∀ᶠ a in l, ∀ x, X.trace p t A (z.abs X a x) =
      m a ^ d * z.auto a (X.trace p s A x)
  mark : ∀ᶠ a in l, z.abs (gm k) a ((gmMark s).winding A) =
    m a • (gmMark t).winding A

/-- Main compatibility theorem, assuming scaling of Tate generator. -/
theorem good_of_marked {K : Type} [Field K] [IsAlgClosed K]
    {s t : K →+* ℂ} (w : Zip s t A l) {m : I → A}
    (mark : ∀ᶠ a in l, w.abs (gm K) a ((gmMark s).winding A) =
      m a • (gmMark t).winding A) :
    w.Good m :=
  have hm : w.wire.Marked m := mark
  ⟨fun h d => hm.purity h d,
   fun p h => hm.trace (fun a => (w.auto a).toRingHom)
     (w.semi _) p h, mark⟩

namespace Good

variable {z} {m : I → A} {Y : QP k} {i : Y ⟶ X} {j : U ⟶ X} {c : ℕ}

theorem gysin (g : z.Good m) (h : ClosedCodim i c) :
    ∀ᶠ a in l, ∀ x, z.abs X a (h.gysin s A x) =
      m a ^ c • h.gysin t A (z.abs Y a x) := by
  have := h.closed
  have d := i.outside_spec
  filter_upwards [g.purity h d, z.rel_out i.outsideι] with a p o x
  rw [← h.out_purity d, o, p, (bRelOut_linear _ _ A).map_smul, h.out_purity]

theorem residue (g : z.Good m) (h : ClosedCodim i c) (d : Complement i j) :
    ∀ᶠ a in l, ∀ x, h.residue d t A (z.abs U a x) =
      m a ^ c • z.abs Y a (h.residue d s A x) := by
  filter_upwards [g.purity h d, z.rel_in j] with a p n x
  apply (h.purity_bijective d t A).injective
  rw [h.purity_residue, (h.purity_linear _ _ _ A).map_smul, ← p, h.purity_residue, n]

theorem pd (g : z.Good m) (p : X.Proj) (h : X.Dim c) :
    ∀ᶠ a in l, ∀ x y, X.pd p t A (z.abs X a x) (z.abs X a y) =
      m a ^ c * z.auto a (X.pd p s A x y) := by
  filter_upwards [g.trace p h, z.move_cup X] with a v u x y
  rw [pd_eq, ← u, v, pd_eq]

end Good

section

/-! ## Descent -/

variable {R : Type} [CommRing R] (r : R →+* k)

theorem rel_bc {U X : QP R} (j : U ⟶ X) :
    ∀ᶠ a in l, z.move ((Dia.pair j).bc r) a = z.rel (j.bc r) a := by
  have h := z.natural_eval (Dia.mapPairIso j (baseChange r)).hom
    (Dia.eval_mapPairIso ..) (Dia.eval_mapPairIso ..)
  erw [DG.Hom.H_id, DG.Hom.H_id] at h
  exact h.mono fun _ e => DG.Hom.ext e

variable (z' : Zip (s.comp r) (t.comp r) A l)
variable (cmp : ∀ D, ∀ᶠ a in l, z.move (D.bc r) a = z'.move D a)
include cmp

private theorem cmp_abs (X : QP R) :
    ∀ᶠ a in l, z.abs (X.bc r) a = z'.abs X a :=
  cmp (.of X)

private theorem cmp_rel {U X : QP R} (j : U ⟶ X) :
    ∀ᶠ a in l, z.rel (j.bc r) a = z'.rel j a := by
  filter_upwards [z.rel_bc r j, cmp (.pair j)] with a e f using e.symm.trans f

/-- Descent of goodness along a ring map `r`, for compatible transports. -/
theorem good_desc {m : I → A} (e : z.auto = z'.auto) (g : z.Good m) : z'.Good m where
  purity {X Y U} _ {j} _ h d := by
    filter_upwards [g.purity (h.bc r) (d.bc r), z.cmp_abs r z' cmp Y, z.cmp_rel r z' cmp j]
      with a p b c x
    rw [← b, ← c]
    exact p x
  trace {X} _ p h := by
    filter_upwards [g.trace (p.bc r) (h.bc r), z.cmp_abs r z' cmp X] with a t b x
    rw [← e, ← b]
    exact t x
  mark := by
    filter_upwards [g.mark, z.cmp_abs r z' cmp (gm R)] with a t b
    rw [← b]
    exact t

end

/-! ## Helpers for combining transports -/

theorem ext (z' : Zip s t A l) (m : z.move = z'.move) (a : z.auto = z'.auto) :
    z = z' := by cases z; cases z'; congr

theorem good_transport {t' : k →+* ℂ} (z' : Zip s t' A l) (e : t' = t)
    (a : z.auto = z'.auto)
    (c : ∀ D i x, z'.move D i x = (D.ptTransport e).hom.B A (z.move D i x))
    {m} (g : z.Good m) : z'.Good m := by
  subst t'
  have h : z' = z := by
    refine z'.ext _ (funext fun D => funext fun i => DG.Hom.ext fun x => ?_) a.symm
    rw [c]
    simp
  exact h.symm ▸ g

def along {J : Type*} {r : Filter J} {f : J → I} (h : Tendsto f r l) : Zip s t A r where
  move D i := z.move D (f i)
  auto i := z.auto (f i)
  semi D := h.eventually (z.semi D)
  bij D := h.eventually (z.bij D)
  natural g := h.eventually (z.natural g)
  cupping D E := h.eventually (z.cupping D E)

abbrev tighten {r} (h : r ≤ l) := z.along (tendsto_id'.mpr h)

abbrev atIndex {i : I} (h : pure i ≤ l) : Zip s t A (pure ()) :=
  z.along (f := fun _ => i) (by simpa [Tendsto])

/-- Goodness on a union is verified on the two parts separately. -/
theorem good_join {r : Filter I} {B : Set I} (e : l = r ⊔ 𝓟 B) {m : I → A}
    (h : (z.tighten (show r ≤ l by rw [e]; exact le_sup_left)).Good m)
    (c : ∀ i (hi : i ∈ B),
      (z.atIndex (show pure i ≤ l by rw [e]; exact le_sup_of_le_right (by simpa))).Good
        (fun _ => m i)) : z.Good m := by
  subst l
  exact ⟨fun u v => eventually_sup.mpr
      ⟨h.purity u v, eventually_principal.mpr (fun i hi => (c i hi).purity u v)⟩,
    fun u v => eventually_sup.mpr
      ⟨h.trace u v, eventually_principal.mpr (fun i hi => (c i hi).trace u v)⟩,
    eventually_sup.mpr ⟨h.mark, eventually_principal.mpr (fun i hi => (c i hi).mark)⟩⟩

end Zip
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP
