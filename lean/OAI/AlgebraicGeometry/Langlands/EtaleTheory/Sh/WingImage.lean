module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Beam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Curve.CurveOps
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Spread

/-!
# Applying the diagonal spreading lemma to higher direct images
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

set_option autoImplicit false

open CategoryTheory NumberTheory.Langlands.AG Space Curve

variable {S : Site} {X Y D : Spc} {n i j : ℕ}

lemma Pair.fiberWing {A B C : Sh S X} (p : A.Pair B C) (d : i+j=n)
    (f : X ⟶ Y) (q : S.Pt Y)
    (r : D ⟶ X) (g : D ⟶ S.space q.probe) (e : r ≫ f = g ≫ q.x) (x y) :
    C.fiberTo f q r g e n ((p.image f d).pt q x y) =
      (p.pull r).cup d (A.fiberTo f q r g e i x) (B.fiberTo f q r g e j y) := by
  rw [fiberTo, AddMonoidHom.comp_apply, p.fiber]
  exact (p.pull _).pullH (pb.lift r g e) d _ _

lemma pull_fiberWing (A : Sh S X)
    (f : X ⟶ Y) (q : S.Pt Y)
    (r : D ⟶ X) (g : D ⟶ S.space q.probe) (e : r ≫ f = g ≫ q.x)
    {T : Spc} (u : T ⟶ D) (g' : T ⟶ S.space q.probe)
    (e' : (u ≫ r) ≫ f = g' ≫ q.x) (h : u ≫ g = g') (i x) :
    (A.pull r).pullH u i (A.fiberTo f q r g e i x) =
      A.fiberTo f q (u ≫ r) g' e' i x := by
  subst g'
  exact (A.pull (pb.fst f q.x)).pullH_pullH (pb.lift r g e) u i _

lemma base_fiberWing (A : Sh S X) {T U : Spc}
    (f : X ⟶ Y) (u : U ⟶ Y) (v : T ⟶ X) (g : T ⟶ U) (e : v ≫ f = g ≫ u)
    (q : S.Pt U)
    (r : D ⟶ T) (k : D ⟶ S.space q.probe) (d : r ≫ g = k ≫ q.x) (i x) :
    (A.pull v).fiberTo g q r k d i ((A.base f u v g e i).pt q x) =
      A.fiberTo f (q.map u) (r ≫ v) k (by
        rw [Category.assoc,e,← Category.assoc,d];rfl) i x := by
  rw [fiberTo, AddMonoidHom.comp_apply, fiber_base]
  exact A.pull_fiberWing f (q.map u) (pb.fst g q.x ≫ v) (pb.snd g q.x)
    (Coeff.baseSquare f u v g e q.x) (pb.lift r k d) k (by
      change (r ≫ v) ≫ f = _
      rw [Category.assoc,e,← Category.assoc,d];rfl) rfl i x

/-- Composition in both arguments. -/
def Pair.weave {A B A' B' C : Sh S X} (p : A'.Pair B' C)
    (l : A.Hom A') (r : B.Hom B') : A.Pair B C where
  pt q := (((p.pt q).comp (l.pt q)).flip.comp (r.pt q)).flip
  mem h k := p.mem (l.mem h) (r.mem k)

abbrev DoublePair (A : Sh S X) (f : X ⟶ Y) (C : Sh S (pb f f)) :=
  (A.pull (pb.fst f f)).Pair (A.pull (pb.snd f f)) C

namespace DoublePair

variable {A : Sh S X} {f : X ⟶ Y} {C : Sh S (pb f f)} (p : A.DoublePair f C)

def wings (p : A.DoublePair f C) (n : ℕ) : Wings n A.H (C.H n) :=
  fun _ _ d => (((p.cup d).comp (A.pullH (pb.fst f f) _)).flip.comp (A.pullH (pb.snd f f) _)).flip

def baseChange (p : A.DoublePair f C) {T : Spc}
    {r : D ⟶ X} {g : D ⟶ T} {u : T ⟶ Y} (e : r ≫ f = g ≫ u) :
    (A.pull r).DoublePair g (C.pull (diagMap e)) :=
  p.pull (diagMap e)

def over (p : A.DoublePair f C) (n : ℕ) :
    WingPairs n (A.image f) (C.image (double f) n) :=
  fun _ _ d => (p.image (double f) d).weave
    (A.base f (𝟙 _) (pb.fst f f) (double f) rfl _)
    (A.base f (𝟙 _) (pb.snd f f) (double f) (pb.condition f f).symm _)

set_option backward.isDefEq.respectTransparency.types false in
lemma fiber_over (q : S.Pt Y) {r : D ⟶ X} {g : D ⟶ S.space q.probe}
    (sq : IsPullback r g f q.x) (d : i+j=n) (x y) :
    C.fiberTo (double f) q (diagMap sq.w) (double g) (double_base sq).w n
      ((p.over n d).pt q x y) =
      (p.baseChange sq.w).wings n d
        (A.fiberTo f q r g sq.w i x) (A.fiberTo f q r g sq.w j y) := by
  let a := pb.fst f f
  let b := pb.snd f f
  let a' := pb.fst g g
  let b' := pb.snd g g
  have ea : (a' ≫ r) ≫ f = double g ≫ q.x := (double_base sq).w
  have eb : (b' ≫ r) ≫ f = double g ≫ q.x := by
    rw [Category.assoc,sq.w,← Category.assoc]
    exact congrArg (· ≫ q.x) (pb.condition g g).symm
  change C.fiberTo (double f) q (diagMap sq.w) (double g) (double_base sq).w n
    ((p.image (double f) d).pt q
      ((A.base f (𝟙 _) a (double f) rfl i).pt q x)
      ((A.base f (𝟙 _) b (double f) (pb.condition f f).symm j).pt q y)) =
    (p.baseChange sq.w).cup d
      ((A.pull r).pullH a' i (A.fiberTo f q r g sq.w i x))
      ((A.pull r).pullH b' j (A.fiberTo f q r g sq.w j y))
  rw [p.fiberWing, base_fiberWing, base_fiberWing,
    A.pull_fiberWing f q r g sq.w a' _ ea rfl,
    A.pull_fiberWing f q r g sq.w b' _ eb (pb.condition g g).symm]
  rfl

lemma wide (q : S.Pt Y) {r : D ⟶ X} {g : D ⟶ S.space q.probe}
    (sq : IsPullback r g f q.x) (a : A.BC f) (c : C.BC (double f)) (z : C.H n)
    (h : ((p.baseChange sq.w).wings n).Wide (C.pullH (diagMap sq.w) n z)) :
    ((p.over n).atPoint q).Wide ((C.edge (double f) n z).val q) := by
  refine Wings.Wide.of_iso _ _ (a.to q _ _ sq) (c.to q _ _ (double_base sq) n).1
    (fun _ _ => p.fiber_over q sq) ?_
  rwa [fiberTo_edge]

lemma bounded {m : ℕ} [NeZero m] (hk : A.Killed m)
    (a : A.BC f) (c : C.BC (double f)) (z : C.H n)
    (h : ∀ (q : S.Pt Y) {D : Spc} {r : D ⟶ X} {g : D ⟶ S.space q.probe}
      (sq : IsPullback r g f q.x),
      ((p.baseChange sq.w).wings n).Wide (C.pullH (diagMap sq.w) n z)) (i) :
    (A.image f i).LocBounded ∧ (n < i → (A.image f i).Blank) :=
  have e := fun q => p.wide q (pb.isPullback f q.x) a c z (h q (pb.isPullback ..))
  ⟨(p.over n).bounded e i (hk.image f i) (C.edge (double f) n z).property,
    fun t q => (e q).subsingleton t⟩

end DoublePair

lemma Beam.of_locBounded [S.Generic] {A : Sh S X} {f : X ⟶ Y}
    (h : ∀ q : S.Pt Y, q.Near fun u => ∀ i,
      let B := (A.pull (pb.fst f u)).image (pb.snd f u) i
      B.LocBounded ∧ (n < i → B.Blank)) :
    A.Beam f n := by
  intro i
  constructor
  · apply LocBounded.constructible
    intro q
    obtain ⟨_,u,hu,h,q,rfl⟩ := h q
    have b := A.base_of_chart f u _ _ (pb.isPullback ..) hu i
    obtain ⟨_,v,hv,l,p,rfl⟩ := (h i).1.quotient b.symm b.bijective_symm.surjective q
    exact ⟨_,_,S.comp hv hu,l,p,rfl⟩
  · intro hi q
    obtain ⟨_,u,hu,h,q,rfl⟩ := h q
    have := (h i).2 hi q
    exact (A.base_of_chart f u _ _ (pb.isPullback ..) hu i q).1.subsingleton

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
