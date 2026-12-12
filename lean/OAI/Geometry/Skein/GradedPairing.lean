import OAI.CategoryTheory.BigradedDG.Morita.PairingComparison

/-!
The pairing of evaluations across a seam is bilinear and balanced, with graded left and right
actions.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped OAI.CategoryTheory.BigradedDG.Morita

namespace CategoryTheory.BigradedDG.Morita.ShiftedPairing

open PairingComparison

variable {U V X Y : Type} {A : IndexedCategory U} {B : IndexedCategory V} {C : IndexedCategory X}
  {D : IndexedCategory Y}
  {f : V → X} {F : QuasiFunctor B C f}

variable {t : ℤ} {P : Morita.Bimodule A C} {Q : Morita.Bimodule B D} {H : Morita.Bimodule A D}
  {r : RightAdjoint F} (b : ShiftedPairing t P r Q H)
variable {i i' : U} {n : V} {j j' : Y}

lemma pair_leftAction (a : A.cohomHom i i') (x : P.cohomology i (f n)) (y : Q.cohomology n j) :
    b.pair (a ▷ x) y = a ▷ b.pair x y := by
  rw [pair, ← barPairing_leftAction, shift_leftAction, Zigzag.leftAction]; rfl

lemma pair_rightAction (x : P.cohomology i (f n)) (y : Q.cohomology n j) (a : D.cohomHom j' j) :
    b.pair x (y ◁ a) = b.pair x y ◁ a := by
  rw [pair, ← barPairing_rightAction, ← barPairing_rightAction, shift_rightAction, Zigzag.rightAction]; rfl

private lemma shift_add (t : ℤ) (x y : H.cohomology i j) :
    H.shiftQClass t (x+y) = H.shiftQClass t x + H.shiftQClass t y := rfl

private lemma shift_smul (t : ℤ) (c : ℂ) (x : H.cohomology i j) :
    H.shiftQClass t (c • x) = c • H.shiftQClass t x := rfl

lemma pair_add_left (x x' : P.cohomology i (f n)) (y : Q.cohomology n j) :
    b.pair (x + x') y = b.pair x y + b.pair x' y := by
  unfold pair
  rw [map_add, LinearMap.add_apply, shift_add, map_add]

lemma pair_add_right (x : P.cohomology i (f n)) (y y' : Q.cohomology n j) :
    b.pair x (y + y') = b.pair x y + b.pair x y' := by
  unfold pair
  rw [map_add, map_add, shift_add, map_add]

lemma pair_smul_left (c : ℂ) (x : P.cohomology i (f n)) (y : Q.cohomology n j) :
    b.pair (c • x) y = c • b.pair x y := by
  unfold pair
  rw [map_smul, LinearMap.smul_apply, shift_smul, map_smul]

lemma pair_smul_right (c : ℂ) (x : P.cohomology i (f n)) (y : Q.cohomology n j) :
    b.pair x (c • y) = c • b.pair x y := by
  unfold pair
  rw [map_smul, map_smul, shift_smul, map_smul]

end CategoryTheory.BigradedDG.Morita.ShiftedPairing

namespace Geometry.Skein.EnhancedSewing.SewnModule

namespace Raw

variable {U V X Y : Type} {A : Morita.IndexedCategory U} {B : Morita.IndexedCategory V}
  {C : Morita.IndexedCategory X} {D : Morita.IndexedCategory Y}
  {f : V → X} {F : Morita.QuasiFunctor B C.op f}

variable {W W₁ W₂ : Type} {Z : Morita.IndexedCategory W} {Z₁ : Morita.IndexedCategory W₁}
  {Z₂ : Morita.IndexedCategory W₂}
  {P : Morita.LeftModule Z} {P₁ : Morita.LeftModule Z₁} {P₂ : Morita.LeftModule Z₂}
  {a : U × Y → W} {a₁ : U × X → W₁} {a₂ : V × Y → W₂}
  {g : Morita.QuasiFunctor (A ⊠ D) Z a} {g₁ : Morita.QuasiFunctor (A ⊠ C) Z₁ a₁}
    {g₂ : Morita.QuasiFunctor (B ⊠ D) Z₂ a₂}

variable {t : ℤ} {r : Morita.RightAdjoint F}
  (b : Morita.ShiftedPairing t (g₁.pullbackBimodule P₁) r (g₂.pullbackBimodule P₂)
      (g.pullbackBimodule P))
  {l l' : U} {m m' : V} {n n' : Y}
  {x : P₁.cohomology (a₁ (l, f m)) ()} {y : P₂.cohomology (a₂ (m, n)) ()} {i j k : Degree}

def merge (x : P₁.cohomology (a₁ (l, f m)) ()) (y : P₂.cohomology (a₂ (m, n)) ()) :
    P.cohomology (a (l, n)) () :=
  g.evalPullback P (b.pair (g₁.intoPullback P₁ x) (g₂.intoPullback P₂ y))

theorem left (x) (y) (h : A.cohomHom l l') :
    merge b (g₁.mapCohomology₂ h (C.one (f m)) ▷ x) y =
      g.mapCohomology₂ h (D.one n) ▷ merge b x y := by
  unfold merge
  rw [Morita.QuasiFunctor.intoPullback_leftAction, Morita.ShiftedPairing.pair_leftAction,
      Morita.QuasiFunctor.evalPullback_leftAction]

theorem right {h : D.cohomHom n n'} (hh : Morita.Homogeneous k h) (hx : Morita.Homogeneous i x)
    (hy : Morita.Homogeneous j y) :
    merge b x (g₂.mapCohomology₂ (B.one m) h ▷ y) =
      koszulSign k i • (g.mapCohomology₂ (A.one l) h ▷ merge b x y) := by
  have e : koszulSign k j * koszulSign k (i+j+(0, t)) = koszulSign k i := by
    rw [koszulSign_add,koszulSign_add,show koszulSign k (0,t) = 1 by simp [koszulSign],
      mul_one, mul_left_comm, koszulSign_sq, mul_one]
  unfold merge
  rw [Morita.QuasiFunctor.intoPullback_rightAction _ _ hh hy, Morita.ShiftedPairing.pair_smul_right,
      Morita.ShiftedPairing.pair_rightAction, map_smul,
    Morita.QuasiFunctor.evalPullback_rightAction _ _ hh (b.pair_degree ((g₁.intoPullback P₁).map_degree hx) ((g₂.intoPullback P₂).map_degree hy)),
    smul_smul, e]

theorem balance {h : C.cohomHom (f m) (f m')} (hh : Morita.Homogeneous k h)
    (hx : Morita.Homogeneous i x)
    (y : P₂.cohomology (a₂ (m', n)) ()) (q : B.cohomHom m' m) (e : Morita.opposite C h =
        F.mapCohomology q) :
    merge b (g₁.mapCohomology₂ (A.one l) h ▷ x) y =
      koszulSign k i • merge b x (g₂.mapCohomology₂ q (D.one n) ▷ y) := by
  unfold merge
  rw [Morita.QuasiFunctor.intoPullback_rightAction _ _ hh hx,
      Morita.QuasiFunctor.intoPullback_leftAction, Morita.ShiftedPairing.pair_smul_left, map_smul,
    e, Morita.ShiftedPairing.pair_turn]

end Raw

open Manifold.Gluing Manifold.Cutting
attribute [local irreducible] PhasedCategories.unrev

variable {b : OpenManifold 2} {YL YR Y : Manifold.Collars.OrientedManifold 3}
  {L M N : Manifold.Collars.OrientedBody b}
  {h : PhaseMode} {p : PhasedPoints h b} {R : PhasedCategories} {B : GluingAdjoints R}
  {s : CutTriple YL YR Y L M N} {H : Morita.LeftModule (R.closedCategory h YL)}
    {K : Morita.LeftModule (R.closedCategory h YR)}
  (J : SewnModule B s H K)
  {l l' : PhasedTangle (endAt L p)} {n n' : PhasedTangle (endAt N p)}
  {m m' : PhasedTangle (endAt M p)} {i j k : Degree}
  {x : H.cohomology (B.gluing.join s.left p l m) ()}
  {y : K.cohomology (B.gluing.join s.right p m.minus n) ()}

lemma gr_pairing (hx : Morita.Homogeneous i x) (hy : Morita.Homogeneous j y) :
    Morita.Homogeneous (i+j+(0, boundaryShift M p)) (J.pairing l n m x y) :=
  (B.gluing.glueMap ..).map_degree ((J.bridge p).pair_degree ((B.gluing.out ..).map_degree hx)
      ((B.gluing.out ..).map_degree hy))

variable (l n m) in
def pairingLinear :
    H.cohomology (B.gluing.join s.left p l m) () →ₗ[ℂ] K.cohomology
      (B.gluing.join s.right p m.minus n) () →ₗ[ℂ]
    J.paste.cohomology (B.gluing.join s.outside p l n) () where
  toFun x :=
    { toFun := J.pairing l n m x
      map_add' y y' := by unfold pairing; rw [map_add,Morita.ShiftedPairing.pair_add_right,map_add]
      map_smul' c y := by unfold pairing; rw [map_smul,Morita.ShiftedPairing.pair_smul_right,map_smul]; rfl }
  map_add' x x' := LinearMap.ext fun y => by
    change J.pairing l n m (x+x') y = J.pairing l n m x y + J.pairing l n m x' y
    unfold pairing
    rw [map_add, Morita.ShiftedPairing.pair_add_left, map_add]
  map_smul' c x := LinearMap.ext fun y => by
    change J.pairing l n m (c • x) y = c • J.pairing l n m x y
    unfold pairing
    rw [map_smul, Morita.ShiftedPairing.pair_smul_left, map_smul]

lemma pairing_left (x) (y) (a : (R.C (endAt L p)).cohomHom l l') :
    J.pairing l' n m ((B.gluing.gluingFunctor R s.left p).mapCohomology₂ a ((R.C _).one m) ▷ x) y =
      (B.gluing.gluingFunctor R s.outside p).mapCohomology₂ a ((R.C _).one n) ▷ J.pairing l n m x
        y :=
  Raw.left (J.bridge p) (m := m.minus) x y a

lemma pairing_right {a : (R.C (endAt N p)).cohomHom n n'}
    (ha : Morita.Homogeneous k a) (hx : Morita.Homogeneous i x) (hy : Morita.Homogeneous j y) :
    J.pairing l n' m x ((B.gluing.gluingFunctor R s.right p).mapCohomology₂
        ((R.C _).one m.minus) a ▷ y) =
      koszulSign k i • ((B.gluing.gluingFunctor R s.outside p).mapCohomology₂
          ((R.C _).one l) a ▷ J.pairing l n m x y) :=
  Raw.right (J.bridge p) (m := m.minus) ha hx hy

set_option maxHeartbeats 350000 in
lemma pairing_balance {a : (R.C (endAt M p)).cohomHom m m'}
    (ha : Morita.Homogeneous k a) (hx : Morita.Homogeneous i x) (y)
      (g : (R.C (endAt M p).minus).cohomHom m'.minus m.minus)
    (e : Morita.opposite _ a = (R.unrev (endAt M p)).mapCohomology g) :
    J.pairing l n m' ((B.gluing.gluingFunctor R s.left p).mapCohomology₂ ((R.C _).one l) a ▷ x) y =
      koszulSign k i • J.pairing l n m x ((B.gluing.gluingFunctor R s.right p).mapCohomology₂ g
          ((R.C _).one n) ▷ y) :=
  Raw.balance (J.bridge p) (m := m.minus) (m' := m'.minus) (l := l) (n := n)
    (h := a) ha hx y g e

end Geometry.Skein.EnhancedSewing.SewnModule

end

end OAI
