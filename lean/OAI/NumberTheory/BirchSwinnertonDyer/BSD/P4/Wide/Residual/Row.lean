module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Residual

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound
namespace BSD.P4.Wide.Residual
open Category Limits Preadditive

universe w u
variable {C : Type u} [Category.{w} C] [Preadditive C]
variable {V I : Type} [Nontrivial V]


/-- Rolled complex on Y with a marked summand X
(think degree 0, no outgoing differential). -/
structure Roll (X Y : C) where
  x : X ⟶ Y
  y : Y ⟶ X
  d : Y ⟶ Y
  xy : x ≫ y = 𝟙 X
  xd : x ≫ d = 0
  dd : d ≫ d = 0

namespace Roll

attribute [reassoc] xy xd dd

variable {X Y Z : C} (D : Roll X Y)

/-- A split resolution onto Z, quotient of the marked summand.
This gives the cokernel of `d ≫ y`, and the homology. -/
structure Aug (p : X ⟶ Z) where
  s : Z ⟶ X
  h : Y ⟶ Y
  sp : s ≫ p = 𝟙 _
  resolve : D.d ≫ h + h ≫ D.d + D.y ≫ p ≫ s ≫ D.x = 𝟙 _

end Roll

section
variable {X : Wide V C}

/-- Rolled row in Wide with two removal homotopies. -/
structure Row (r : Residual X) where
  Y : Wide V C
  frame : Y.Frame
  ceil : Y.ceil ≤ X.ceil
  D : Roll X Y
  x : D.x.Fits 1
  y : D.y.Fits 1
  d : D.d.Fits 1
  h : Bool → (Y ⟶ Y)
  fits (i) : (h i).Fits (r.fee i)
  tail (i) : h i ≫ D.y = 0
  resolve (i) : D.d ≫ h i + h i ≫ D.d + D.y ≫ r.J i ≫ D.x = 𝟙 _

/-! Strict band evaluation. -/

section
variable {Y Z : Wide V C} {f f' : X ⟶ Y} {g : Y ⟶ Z} {v : V}

abbrev here (hf : (f.localMap v).Fits 1) (k l) :
    (X.localData v).B k l ⟶ (Y.localData v).B k l :=
  (f.localMap v).app (hf.refl k) (hf.refl l)

omit [Nontrivial V] in
lemma here_congr (e : f = f') (hf : (f.localMap v).Fits 1) (k l) :
    here hf k l = here (f := f') (v := v) (e ▸ hf) k l := by subst f'; rfl

omit [Nontrivial V] in
lemma here_comp (hf : (f.localMap v).Fits 1) (hg : (g.localMap v).Fits 1) (k l) :
    here hf k l ≫ here hg k l = here (f := f ≫ g) (v := v) (hf.comp hg) k l :=
  Band.Hom.app_app ..

lemma here_add (hf : (f.localMap v).Fits 1) (hg : (f'.localMap v).Fits 1) (k l) :
    here hf k l + here hg k l = here (f := f + f') (v := v) (hf.add hg) k l :=
  (Band.Hom.app_add ..).symm

omit [Nontrivial V] in
lemma here_id (w : (Hom.localMap (𝟙 X) v).Fits 1) (k l) :
    here w k l = 𝟙 _ :=
  (Band.Hom.app_id _ le_rfl le_rfl).trans (BandData.tr_refl ..)

lemma here_zero (w : (Hom.localMap (0 : X ⟶ Y) v).Fits 1) (k l) :
    here w k l = 0 :=
  Band.Hom.app_zero ..

end

namespace Row

variable {r : Residual X} (R : Row r) {a : Pole V}

lemma high (ha : X.High a) : R.Y.High a := R.ceil.trans ha

/-- Rolled complex evaluated on sections. -/
def E (ha : X.High a) : Roll (X.E a) (R.Y.E a) where
  x := R.D.x.onE ha (R.high ha) (R.x.refl a)
  y := R.D.y.onE (R.high ha) ha (R.y.refl a)
  d := R.D.d.onE (R.high ha) (R.high ha) (R.d.refl a)
  xy := by
    rw [Hom.onE_onE, Hom.congr_onE R.D.xy, Hom.onE_id _ _ le_rfl, Data.inc_refl]
  xd := by rw [Hom.onE_onE, Hom.congr_onE R.D.xd, Hom.onE_zero]
  dd := by rw [Hom.onE_onE, Hom.congr_onE R.D.dd, Hom.onE_zero]

/-- Similarly, on bands. -/
def B (v k l) : Roll ((X.localData v).B k l) ((R.Y.localData v).B k l) where
  x := here (R.x v) k l
  y := here (R.y v) k l
  d := here (R.d v) k l
  xy := by rw [here_comp, here_congr R.D.xy, here_id]
  xd := by rw [here_comp, here_congr R.D.xd, here_zero]
  dd := by rw [here_comp, here_congr R.D.dd, here_zero]

end Row

/-- Actual quotient wide system (the endpoint) and
augmentation certificates. -/
structure Gybe {r : Residual X} (R : Row r) extends Endpoint r where
  ceil : obj.ceil = X.ceil
  floor : obj.floor = X.floor - r.s false
  epic_ceil : epic.ceil = X.ceil
  aug {a} (ha : X.High a) :
    (R.E ha).Aug (proj.onE ha (ceil.le.trans ha) (epic.fits.refl a))
  band (v k l) :
    (R.B v k l).Aug (here (epic.fits v) k l)

end

variable (T : TameSys C) (l : V → ℝ) (u : I → ℝ)

structure Roll.Tame {X Y : I → C} (D : ∀ i, Roll (X i) (Y i)) : Prop where
  x : T.GoodMap u (fun i => (D i).x)
  y : T.GoodMap u (fun i => (D i).y)
  d : T.GoodMap u (fun i => (D i).d)

structure Roll.Aug.Tame {X Y Z : I → C} {D : ∀ i, Roll (X i) (Y i)}
    {p : ∀ i, X i ⟶ Z i} (A : ∀ i, (D i).Aug (p i)) : Prop where
  roll : Roll.Tame T u D
  proj : T.GoodMap u p
  s : T.GoodMap u (fun i => (A i).s)
  h : T.GoodMap u (fun i => (A i).h)

variable {X : I → Wide V C} {r : ∀ i, Residual (X i)}

structure Row.Tame (R : ∀ i, Row (r i)) : Prop where
  residual : Residual.Tame T l u r
  frame : Frame.Tame T l u (fun i => (R i).frame)
  x : MapTame T l u (fun i => (R i).D.x)
  y : MapTame T l u (fun i => (R i).D.y)
  d : MapTame T l u (fun i => (R i).D.d)
  h (j : Bool) : MapTame T l u (fun i => (R i).h j)

variable {R : ∀ i, Row (r i)}

structure Gybe.Test (G : ∀ i, Gybe (R i)) : Prop where
  endpoint : Endpoint.Tame T l u (fun i => (G i).toEndpoint)
  aug {a} (ma : SmallPole l u a) (ha : ∀ i, (X i).High (a i)) :
    Roll.Aug.Tame T u (fun i => (G i).aug (ha i))
  band {v k k'} (m : Moderate u (l ∘ v)) (mk : Moderate u k) (mk' : Moderate u k') :
    Roll.Aug.Tame T u (fun i => (G i).band (v i) (k i) (k' i))

namespace Row.Tame
variable {T l u} (hR : Row.Tame T l u R)
include hR

lemma reindex {K : Type} (e : K → I) :
    Row.Tame T l (u ∘ e) (fun i => R (e i)) :=
  ⟨hR.residual.reindex e, hR.frame.reindex e, hR.x.reindex e, hR.y.reindex e,
    hR.d.reindex e, fun j => (hR.h j).reindex e⟩

lemma mono {u'} (e : Poly u' u) :
    Row.Tame T l u' R :=
  ⟨hR.residual.mono e, hR.frame.mono e, hR.x.mono e, hR.y.mono e,
    hR.d.mono e, fun j => (hR.h j).mono e⟩

lemma E {a} (ma : SmallPole l u a) (ha : ∀ i, (X i).High (a i)) :
    Roll.Tame T u (fun i => (R i).E (ha i)) :=
  let hy i := (R i).high (ha i)
  ⟨hR.x.here.onE ma ma ha hy (fun i => (R i).x.refl _),
    hR.y.here.onE ma ma hy ha (fun i => (R i).y.refl _),
    hR.d.here.onE ma ma hy hy (fun i => (R i).d.refl _)⟩

lemma B {v k k'} (mv : Moderate u (l ∘ v)) (mk : Moderate u k) (mk' : Moderate u k') :
    Roll.Tame T u (fun i => (R i).B (v i) (k i) (k' i)) :=
  ⟨(hR.x.here.localMap mv).app mk mk' mk mk' _ _,
    (hR.y.here.localMap mv).app mk mk' mk mk' _ _,
    (hR.d.here.localMap mv).app mk mk' mk mk' _ _⟩

end Row.Tame

structure Builder (V : Type) [Nontrivial V] (P : Pack C) where
  build {W : Wide V C} {q : Residual W} (D : Row q) : W.Frame → Gybe D
  test {S : TameSys C} [S.Law] [S.Packs P] {h : V → ℝ} {K : Type} {z : K → ℝ}
    {W : K → Wide V C} {q : ∀ i, Residual (W i)} {D : ∀ i, Row (q i)} {F} :
    Row.Tame S h z D → Frame.Tame S h z F → Gybe.Test S h z (fun i => build (D i) (F i))

end BSD.P4.Wide.Residual

end OAI.NumberTheory.BirchSwinnertonDyer
