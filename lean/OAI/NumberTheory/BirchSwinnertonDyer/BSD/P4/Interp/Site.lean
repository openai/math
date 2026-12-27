module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineBundle.Double
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Density
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Input geometry to the doubled-cover interpolation setup

An open U of a curve B over Qbar; two sections R and S giving a double
cover, branched in U; a tower of connected finite étale covers of U.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

abbrev DoubledBase := AlgebraicClosure ℚ

structure Site where
  B : Curve DoubledBase
  U : Sch DoubledBase
  j : U ⟶ B.toSch
  j_open : AlgebraicGeometry.IsOpenImmersion j.scheme.left

structure System (W : Site) where
  Y : ℕ+ → Sch DoubledBase
  map (n : ℕ+) : Y n ⟶ W.U
  finite (n : ℕ+) : AlgebraicGeometry.IsFinite (map n).scheme.left
  etale (n : ℕ+) : AlgebraicGeometry.Etale (map n).scheme.left
  connected (n : ℕ+) : ConnectedSpace (Y n).scheme.left
  down {m n : ℕ+} (h : (m : ℕ) ∣ n) : Y n ⟶ Y m
  down_map {m n : ℕ+} (h : (m : ℕ) ∣ n) : down h ≫ map m = map n


structure Pen (W : Site) where
  L : LineBundle W.B.toSch
  R : L.Section
  S : L.Section
  positive : 0 < L.degree
  simple_R (x : W.B.pts DoubledBase) : R.order x ≤ 1
  simple_S (x : W.B.pts DoubledBase) : S.order x ≤ 1
  zeros_R (x : W.B.pts DoubledBase) : R.app x = 0 → ∃ y, W.j.onPts _ y = x
  zeros_S (x : W.B.pts DoubledBase) : S.app x = 0 → ∃ y, W.j.onPts _ y = x
  disjoint (x : W.B.pts DoubledBase) : R.app x = 0 → S.app x ≠ 0

variable {W : Site}

structure Divisor (P : Pen W) (ι : Type) where
  U : P.L.Section
  pt : ι → W.U.pts DoubledBase
  inj : Function.Injective fun i => W.j.onPts DoubledBase (pt i)
  mult : ι → ℕ
  pos (i : ι) : 0 < mult i
  order (i : ι) : U.order (W.j.onPts _ (pt i)) = ↑(mult i)
  all (x : W.B.pts DoubledBase) : U.app x = 0 → ∃ i, W.j.onPts _ (pt i) = x
  nonzero (i : ι) : P.R.app (W.j.onPts _ (pt i)) ≠ 0

namespace Pen

variable (P : Pen W)

abbrev RS := P.R.mul P.S

/-- The double cover of B. -/
abbrev C : Sch DoubledBase := P.L.double P.RS

abbrev q : P.C ⟶ W.B.toSch := P.L.doubleProj P.RS

abbrev O : Sch DoubledBase := P.L.doublePull P.RS W.j

abbrev j : P.O ⟶ P.C := P.L.doubleMap P.RS W.j

abbrev forget : P.O ⟶ W.U := (P.L.pull W.j).doubleProj (P.RS.pull W.j)

abbrev flip : P.C ⟶ P.C := P.L.doubleFlip P.RS

variable {A : Type} [CommRing A] {f : DoubledBase →+* A}

abbrev Root (x : W.U.pt f) := P.L.Root P.RS (W.j.app f x)

abbrev mkO (x : W.U.pt f) (r : P.Root x) : P.O.pt f := ⟨x,r⟩

open Classical in
def index (c : P.C.pts DoubledBase) : ℕ :=
  if c.root.val = 0 then 2 else 1

end Pen

namespace Divisor

variable {P : Pen W} {ι : Type} (d : Divisor P ι)

abbrev center (i : ι) := W.j.onPts _ (d.pt i)

/-- Indexing the doubled table. -/
@[ext]
structure Both where
  base : ι
  root : P.Root (d.pt base)

abbrev point (i : d.Both) : P.O.pts DoubledBase := P.mkO _ i.root

abbrev image (i : d.Both) := P.j.onPts _ (d.point i)

end Divisor

/-- Doubled tower core, before converting to `Tower`. Also records that the level
scheme over the doubled open is exactly the pullback of the original level scheme. -/
structure DoubleTower (P : Pen W) (D : System W) where
  curve : P.C.IsCurve
  positive : 0 < (P.L.pull P.q).degree
  j_open : AlgebraicGeometry.IsOpenImmersion P.j.scheme.left
  order_pull (U : P.L.Section) (c : P.C.pts DoubledBase) :
    (U.pull P.q).order c = U.order c.point * P.index c
  X : ℕ+ → Curve DoubledBase
  p (n : ℕ+) : (X n).toSch ⟶ P.C
  pdeg (n : ℕ+) : 0 < (p n).curveDegree
  pfinite (n : ℕ+) (c : P.C.pts DoubledBase) : Finite {x // (p n).onPts _ x = c}
  pram (n : ℕ+) (o : P.O.pts DoubledBase) (x : (X n).pts DoubledBase) :
    (p n).onPts _ x = P.j.onPts _ o → (p n).ramification x = 1
  i (n : ℕ+) : (X n).Hom (X n)
  i_sq (n : ℕ+) : i n ≫ i n = 𝟙 _
  i_over (n : ℕ+) : i n ≫ p n ≫ P.q = p n ≫ P.q
  fixed_iff (n : ℕ+) (x : (X n).pts DoubledBase) :
    (i n).onPts _ x = x ↔ ((p n).onPts _ x).root.val = 0
  down {m n : ℕ+} (h : (m : ℕ) ∣ n) : (X n).Hom (X m)
  down_p {m n : ℕ+} (h : (m : ℕ) ∣ n) : down h ≫ p m = p n
  lift (n : ℕ+) {A : Type} [CommRing A] {f : DoubledBase →+* A}
    (o : P.O.pt f) (y : (D.Y n).pt f) (e : (D.map n).app f y = o.point) : (X n).pt f
  p_lift (n : ℕ+) {A : Type} [CommRing A] {f : DoubledBase →+* A}
    (o : P.O.pt f) (y : (D.Y n).pt f) (e : (D.map n).app f y = o.point) :
    (p n).app f (lift n o y e) = P.j.app f o
  lift_bijective (n : ℕ+) {A : Type} [CommRing A] {f : DoubledBase →+* A} (o : P.O.pt f) :
    Function.Bijective (fun y => ⟨lift n o y.1 y.2, p_lift n o y.1 y.2⟩ :
      {y // (D.map n).app f y = o.point} → {x // (p n).app f x = P.j.app f o})
  map_lift (n : ℕ+) {A B : Type} [CommRing A] [CommRing B]
    {f : DoubledBase →+* A} {g : DoubledBase →+* B} (k : A →+* B) (h : k.comp f = g)
    (o : P.O.pt f) (y : (D.Y n).pt f) (e : (D.map n).app f y = o.point) :
    (X n).map k h (lift n o y e) =
      lift n (P.O.map k h o) ((D.Y n).map k h y) (by rw [(D.map n).naturality, e]; rfl)
  down_lift {m n : ℕ+} (h : (m : ℕ) ∣ n) {A : Type} [CommRing A] {f : DoubledBase →+* A}
    (o : P.O.pt f) (y : (D.Y n).pt f) (e : (D.map n).app f y = o.point) :
    (down h).app f (lift n o y e) =
      lift m o ((D.down h).app f y) (by rw [← Sch.comp_app, D.down_map, e])
  i_lift (n : ℕ+) {A : Type} [CommRing A] {f : DoubledBase →+* A}
    (o : P.O.pt f) (y : (D.Y n).pt f) (e : (D.map n).app f y = o.point) :
    (i n).app f (lift n o y e) = lift n ⟨o.point, -o.root⟩ y e

namespace DoubleTower

variable {P : Pen W} {D : System W} (T : DoubleTower P D)

def liftEquiv (n : ℕ+) {A : Type} [CommRing A] {f : DoubledBase →+* A} (o : P.O.pt f) :
    {y // (D.map n).app f y = o.point} ≃ {x // (T.p n).app f x = P.j.app f o} :=
  Equiv.ofBijective _ (T.lift_bijective n o)

@[simp] theorem liftEquiv_apply (n : ℕ+) {A : Type} [CommRing A] {f : DoubledBase →+* A}
    (o : P.O.pt f) (y : {y // (D.map n).app f y = o.point}) :
    (T.liftEquiv n o y).1 = T.lift n o y.1 y.2 := rfl

end DoubleTower
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
