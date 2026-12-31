module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cohomology
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.FromCech

/-! # Čech on forms -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory

variable {R : Type} [CommRing R] {X Y : Spc}

def arrow (u : X ⟶ spec R) (f : Y ⟶ X) : Over.mk (f ≫ u) ⟶ Over.mk u :=
  Over.homMk f rfl

lemma arrow_induction {A : Over (spec R)}
    {motive : ∀ {B}, (B ⟶ A) → Prop}
    (step : ∀ {Y} (f : Y ⟶ A.left), motive (arrow A.hom f)) {B} (g : B ⟶ A) : motive g := by
  cases B with | mk Y _ v =>
    have w : g.left ≫ A.hom = v := Over.w g
    -- package g
    suffices ∀ (f : Y ⟶ A.left) (h : f ≫ A.hom = v),
        motive (B:=Over.mk v) (Over.homMk f h) from this g.left w
    intro f h
    clear w g
    subst v
    exact step f

def canvas (I : Band) (u : X ⟶ spec R) (P : Family X) : CoCx :=
  ((forms I R).pull u).cech P

namespace Canvas

variable (u : X ⟶ spec R) {P : Family X} {Q : Family Y} {f : Y ⟶ X}
  {I J L : Band}

def go (I : Band) (g : Q.Hom P f) : (canvas I u P).Hom (canvas I (f ≫ u) Q) :=
  ((forms I R).pull u).refine g

def zip (P : Family X) (l : J ≤ I) : (canvas I u P).Hom (canvas J u P) :=
  ((down R l).pull u).cech P

def times (P : Family X) (s : Sends I J L) :
    (canvas I u P).Pair (canvas J u P) (canvas L u P) :=
  ((product R s).pull u).cech P

variable (h : P.Cover zariski) (k : Q.Cover zariski)

def paint (I : Band) (h : P.Cover zariski) (n) :
    (canvas I u P).total.H n →+ H I (Over.mk u) n :=
  ((forms I R).pull u).fromCech h n

lemma lower_paint (l : J ≤ I) (n x) :
    lower l (Over.mk u) n (paint u I h n x) = paint u J h n ((zip u P l).total.H n x) :=
  ((down R l).pull u).fromCech h n x

lemma cup_paint (s : Sends I J L) {i j n} (e : i+j=n) (x y) :
    cup s _ e (paint u I h i x) (paint u J h j y) =
      paint u L h n ((times u P s).total.H e x y) :=
  (((product R s).pull u).fromCech h e x y).symm

lemma pull_raw (I : Band) (f : Y ⟶ X) (n x) :
    pull I (arrow u f) n x = ((forms I R).pull u).pullH zariski f n x :=
  congrArg (fun g => Cx.Hom.H g n x) (Raw.pull_linear _ f (u:=u) rfl)

lemma pull_paint (I : Band) (g : Q.Hom P f) (n x) :
    pull I (arrow u f) n (paint u I h n x) =
      paint (f ≫ u) I k n ((go u I g).total.H n x) :=
  (pull_raw ..).trans (((forms I R).pull u).pull_fromCech h k g n x)

end Canvas
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
