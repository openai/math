module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicBasic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Image

/-! # Higher direct images of adic systems -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic

open CategoryTheory NumberTheory.Langlands.AG.Space

variable {ℓ : ℕ} {S : Site} {X Y X' Y' X'' Y'' U : Spc}
variable {A B C A' B' C' : Adic ℓ S X} {i j k : ℕ}

@[instance_reducible]
def image (A : Adic ℓ S X) (f : X ⟶ Y) (i : ℕ) : Adic ℓ S Y where
  obj n := (A.obj n).image f i
  step n := (A.step n).image f i
  killed n := (A.killed n).image f i

variable (f : X ⟶ Y)

def Hom.image (a : A.Hom B) (i) : (A.image f i).Hom (B.image f i) where
  app n := (a.app n).image f i
  comm n := by
    change ((B.step n).image f i).comp _ = Sh.Hom.comp _ ((A.step n).image f i)
    rw [← Sh.Hom.comp_image, ← Sh.Hom.comp_image, a.comm n]

lemma id_image (i) : A.id.image f i = (A.image f i).id :=
  Hom.ext (funext fun _ => Sh.id_image f i)

lemma Hom.comp_image (b : B.Hom C) (a : A.Hom B) (i) :
    (b.comp a).image f i = (b.image f i).comp (a.image f i) :=
  Hom.ext (funext fun n => Sh.Hom.comp_image f (b.app n) (a.app n) i)

lemma Hom.zero_image (i) : (0 : A.Hom B).image f i = 0 :=
  Hom.ext (funext fun _ => Sh.Hom.zero_image f i)

lemma Hom.add_image (a b : A.Hom B) (i) :
    (a+b).image f i = a.image f i + b.image f i :=
  Hom.ext (funext fun n => Sh.Hom.add_image f (a.app n) (b.app n) i)

lemma Hom.Bijective.image {a : A.Hom B} (ha : a.Bijective) (i) :
    (a.image f i).Bijective :=
  fun n => (ha n).image f i

def Pair.image (p : A.Pair B C) (d : i+j=k) :
    (A.image f i).Pair (B.image f j) (C.image f k) where
  app n := (p.app n).image f d
  comm n := (p.comm n).image f d

lemma Pair.Comm.image {p : A.Pair B C} {p' : A'.Pair B' C'}
    {a : A.Hom A'} {b : B.Hom B'} {c : C.Hom C'}
    (h : p.Comm p' a b c) (d : i+j=k) :
    (p.image f d).Comm (p'.image f d) (a.image f i) (b.image f j) (c.image f k) :=
  fun n => (h n).image f d

namespace SES

variable {a : A.Hom B} {b : B.Hom C} (s : SES a b)
include s

def δimage (i) : (C.image f i).Hom (A.image f (i+1)) where
  app n := (s n).δimage f i
  comm n := ((s (n+1)).image_naturality f (s n) (A.step n) (B.step n) (C.step n)
    (a.comm n).symm (b.comm n).symm i).symm

lemma image_injective : (a.image f 0).Injective :=
  fun n => (s n).image_injective f

lemma image_exact_middle (i) : Exact (a.image f i) (b.image f i) :=
  fun n => (s n).image_exact_middle f i

lemma image_exact_right (i) : Exact (b.image f i) (s.δimage f i) :=
  fun n => (s n).image_exact_right f i

lemma image_exact_left (i) : Exact (s.δimage f i) (a.image f (i+1)) :=
  fun n => (s n).image_exact_left f i

lemma image_naturality {a' : A'.Hom B'} {b' : B'.Hom C'} (s' : SES a' b')
    (l : A.Hom A') (m : B.Hom B') (n : C.Hom C')
    (ha : a'.comp l = m.comp a) (hb : b'.comp m = n.comp b) (i) :
    (s'.δimage f i).comp (n.image f i) =
      (l.image f (i+1)).comp (s.δimage f i) :=
  Hom.ext (funext fun k => (s k).image_naturality f (s' k) (l.app k) (m.app k) (n.app k)
    (congrArg (fun x => x.app k) ha) (congrArg (fun x => x.app k) hb) i)

end SES

variable (A)

def edge (i) : (A.H i).Hom (A.image f i).gamma where
  app n := (A.obj n).edge f i
  comm n := (A.step n).edge f i

def fiber (q : S.Pt Y) (i) :
    ((A.image f i).pt q).Hom ((A.pull (pb.fst f q.x)).H i) where
  app n := (A.obj n).fiber f q i
  comm n x := ((A.step n).fiber f q i x).symm

def BC := ∀ n, (A.obj n).BC f

def fiberTo (q : S.Pt Y) (p : U ⟶ X) (g : U ⟶ S.space q.probe)
    (e : p ≫ f = g ≫ q.x) (i) :
    ((A.image f i).pt q).Hom ((A.pull p).H i) :=
  ((A.pull (pb.fst f q.x)).pullH (pb.lift p g e) i).comp (A.fiber f q i)

lemma fiber_edge (q : S.Pt Y) (i) :
    (A.fiber f q i).comp (((A.image f i).gammaPt q).comp (A.edge f i)) =
      A.pullH (pb.fst f q.x) i :=
  Tower.Hom.ext (funext fun n => AddMonoidHom.ext ((A.obj n).fiber_edge f q i))

lemma fiberTo_edge (q : S.Pt Y) (p : U ⟶ X) (g : U ⟶ S.space q.probe)
    (e : p ≫ f = g ≫ q.x) (i) :
    (A.fiberTo f q p g e i).comp (((A.image f i).gammaPt q).comp (A.edge f i)) =
      A.pullH p i :=
  Tower.Hom.ext (funext fun n => AddMonoidHom.ext ((A.obj n).fiberTo_edge f q p g e i))

variable {A}

lemma BC.fiber {f : X ⟶ Y} (h : A.BC f) (q i) : (A.fiber f q i).Bijective :=
  fun n => h n q i

lemma BC.to {f : X ⟶ Y} (h : A.BC f) (q : S.Pt Y) (p : U ⟶ X) (g : U ⟶ S.space q.probe)
    (sq : IsPullback p g f q.x) (i) : (A.fiberTo f q p g sq.w i).Bijective :=
  fun n => (h n).to q p g sq i

lemma Hom.edge (a : A.Hom B) (i) :
    (a.image f i).gamma.comp (A.edge f i) = (B.edge f i).comp (a.H i) :=
  Tower.Hom.ext (funext fun n => AddMonoidHom.ext ((a.app n).edge f i))

lemma Pair.edge (p : A.Pair B C) (d : i+j=k) :
    (p.cup d).Comm (p.image f d).gamma (A.edge f i) (B.edge f j) (C.edge f k) :=
  fun n x y => ((p.app n).edge f d x y).symm

lemma SES.edge {a : A.Hom B} {b : B.Hom C} (s : SES a b) (i) :
    (s.δimage f i).gamma.comp (C.edge f i) = (A.edge f (i+1)).comp (s.δ i) :=
  Tower.Hom.ext (funext fun n => AddMonoidHom.ext ((s n).edge f i))

lemma Hom.fiber (a : A.Hom B) (q : S.Pt Y) (i) :
    (B.fiber f q i).comp ((a.image f i).pt q) =
      ((a.pull (pb.fst f q.x)).H i).comp (A.fiber f q i) :=
  Tower.Hom.ext (funext fun n => AddMonoidHom.ext ((a.app n).fiber f q i))

lemma Pair.fiber (p : A.Pair B C) (d : i+j=k) (q : S.Pt Y) :
    ((p.image f d).pt q).Comm ((p.pull (pb.fst f q.x)).cup d)
      (A.fiber f q i) (B.fiber f q j) (C.fiber f q k) :=
  fun n => (p.app n).fiber f d q

lemma SES.fiber {a : A.Hom B} {b : B.Hom C} (s : SES a b) (q : S.Pt Y) (i) :
    (A.fiber f q (i+1)).comp ((s.δimage f i).pt q) =
      ((s.pullSES (pb.fst f q.x)).δ i).comp (C.fiber f q i) :=
  Tower.Hom.ext (funext fun n => AddMonoidHom.ext ((s n).fiber f q i))

/-! ## Base change -/

variable (A) (u : Y' ⟶ Y) (v : X' ⟶ X) (g : X' ⟶ Y') (e : v ≫ f = g ≫ u)

def base (e : v ≫ f = g ≫ u) (i : ℕ) :
    ((A.image f i).pull u).Hom ((A.pull v).image g i) where
  app n := (A.obj n).base f u v g e i
  comm n := ((A.step n).base f u v g e i).symm

lemma base_id (i) : A.base f (𝟙 Y) (𝟙 X) f rfl i = (A.image f i).id :=
  Hom.ext (funext fun n => (A.obj n).base_id f i)

lemma base_base (t : Y'' ⟶ Y') (w : X'' ⟶ X') (h : X'' ⟶ Y'')
    (d : w ≫ g = h ≫ t) (i) :
    ((A.pull v).base g t w h d i).comp ((A.base f u v g e i).pull t) =
      A.base f (t ≫ u) (w ≫ v) h
        (by rw [Category.assoc, e, ← Category.assoc, d, Category.assoc]) i :=
  Hom.ext (funext fun n => (A.obj n).base_base f u v g e t w h d i)

lemma base_of_bc (sq : IsPullback v g f u)
    (h : A.BC f) (h' : (A.pull v).BC g) (i) : (A.base f u v g sq.w i).Bijective :=
  fun n => (A.obj n).base_of_bc f u v g sq (h n) (h' n) i

lemma base_of_chart (sq : IsPullback v g f u) (hu : S.Chart u) (i) :
    (A.base f u v g sq.w i).Bijective :=
  fun n => (A.obj n).base_of_chart f u v g sq hu i

lemma fiber_base (q : S.Pt Y') (i) :
    ((A.pull v).fiber g q i).comp ((A.base f u v g e i).pt q) =
      A.fiberTo f (q.map u) (pb.fst g q.x ≫ v) (pb.snd g q.x)
        (Coeff.baseSquare f u v g e q.x) i :=
  Tower.Hom.ext (funext fun n => AddMonoidHom.ext ((A.obj n).fiber_base f u v g e q i))

lemma base_edge (i) :
    (A.base f u v g e i).gamma.comp (((A.image f i).gammaPull u).comp (A.edge f i)) =
      ((A.pull v).edge g i).comp (A.pullH v i) :=
  Tower.Hom.ext (funext fun n => AddMonoidHom.ext ((A.obj n).base_edge f u v g e i))

variable {A}

lemma Hom.base (a : A.Hom B) (i) :
    (B.base f u v g e i).comp ((a.image f i).pull u) =
      ((a.pull v).image g i).comp (A.base f u v g e i) :=
  Hom.ext (funext fun n => (a.app n).base f u v g e i)

lemma Pair.base (p : A.Pair B C) (d : i+j=k) :
    ((p.image f d).pull u).Comm ((p.pull v).image g d)
      (A.base f u v g e i) (B.base f u v g e j) (C.base f u v g e k) :=
  fun n => (p.app n).base f u v g e d

lemma SES.base {a : A.Hom B} {b : B.Hom C} (s : SES a b) (i) :
    ((s.pullSES v).δimage g i).comp (C.base f u v g e i) =
      (A.base f u v g e (i+1)).comp ((s.δimage f i).pull u) :=
  Hom.ext (funext fun n => (s n).base f u v g e i)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Adic
