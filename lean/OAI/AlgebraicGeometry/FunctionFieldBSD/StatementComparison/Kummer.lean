module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Extension
public import OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.Adic

/-!
# Kummer tower dictionary
-/

@[expose] public section
noncomputable section
open CategoryTheory Opposite _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.ArithmeticGeometry.FunctionField
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.TateForDivisors
open StatementComparison.Et

variable {X Y : Scheme.{0}}

abbrev muOver (n : ℕ) (f : X ⟶ Y) : over f (Mu.mu n Y) (Mu.mu n X) :=
  (Mu.muMap n f).hom

open Limits

variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev lower (X : Scheme.{0}) (n : ℕ) :=
  Mu.lowerMu (pow_dvd_pow ℓ (Nat.le_succ n)) X

abbrev towerModel : TowerModel ℓ 2 where
  F X n := sh (Mu.mu (ℓ^n) X)
  lower X n := shMap (lower ℓ X n)
  coeff f n := shPull f (muOver (ℓ^n) f)
  tower X := Mu.tower ℓ X 2
  pull := Mu.pullTower ℓ 2
  iso X n := isoH (Mu.mu (ℓ^n) X) 2
  iso_lower X n := isoH_map (lower ℓ X n) 2
  iso_pull f n := isoH_pull f (muOver (ℓ^n) f) 2

lemma level_transition (X : Scheme.{0}) (n : ℕ) :
    shMap (lower ℓ X n) ≫ shMap (Mu.incl (ℓ^n) X) =
      ℓ • shMap (Mu.incl (ℓ^(n+1)) X) := by
  have h : ℓ^(n+1) / ℓ^n = ℓ :=
    (by rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos (Fact.out : ℓ.Prime).pos _)])
  rw [shMap_comp, lower, Mu.incl_lowerMu, h]
  rfl

abbrev unitArrow (f : X ⟶ Y) (p : X.GeomPt) :
    (Mu.units Y).stalk (p.push f) →+ (Mu.units X).stalk p :=
  (Mu.unitsMap f).app p

lemma unitMap_of_stalk (f : X ⟶ Y) (U : Y.Etale)
    (x : (sh (Mu.units X)).obj.obj (op ((baseChange f).obj U)))
    (y : (sh (Mu.units Y)).obj.obj (op U))
    (h : ∀ p t, stalk (Mu.units X) _ x p t = unitArrow f p
      (stalk (Mu.units Y) _ y (p.push f) (t.map (IsPullback.of_hasPullback _ _).toCommSq))) :
    ((gm X).sections _ x).toMul =
      unitMap (pullback.fst U.hom f) ((gm Y).sections U y).toMul := by
  obtain ⟨y, rfl⟩ := (unitSec U).surjective y
  let V := (baseChange f).obj U
  let s := unitMap (pullback.fst U.hom f) y.toMul
  have e : x = unitSec V (.ofMul s) :=
    stalk_ext (Mu.units X) V _ _ fun p t => (h p t).trans
      (congrArg (fun x : p.Oˣ => Additive.ofMul x) (Units.ext (t.germ_map
        (u := ((EtID.importChart X).obj V).hom) (v := ((EtID.importChart Y).obj U).hom)
        (IsPullback.of_hasPullback U.hom f).toCommSq y.toMul.val)))
  subst x
  exact (congrArg Additive.toMul ((unitSec V).symm_apply_apply (.ofMul s))).trans
    (congrArg (fun z => unitMap (pullback.fst U.hom f) (Additive.toMul z))
      ((unitSec U).symm_apply_apply y).symm)

lemma canonical (n : ℕ) (f : X ⟶ Y) (U : Y.Etale) (s) :
    ((gm X).sections _ ((shMap (Mu.incl n X)).hom.app _
        ((Et.invImage f).onSections (shPull f (muOver n f)) U s))).toMul =
      unitMap (pullback.fst U.hom f)
        ((gm Y).sections U ((shMap (Mu.incl n Y)).hom.app _ s)).toMul :=
  unitMap_of_stalk f U _ _ fun p t =>
    congrArg ((Mu.incl n X).app p) (stalk_shPull f (muOver n f) U s p t)

/-- Kummer tower, using positive extension-class normalization. -/
abbrev kummer : Kummer picard ℓ where
  toAdic := (towerModel ℓ).adic
  g := gm
  incl X n := shMap (Mu.incl (ℓ^n) X)
  zero X n := shMap_zero (Mu.exact_incl (ℓ^n) (X := X))
  mono X n := shMap_mono (Mu.incl_injective (ℓ^n) (X := X))
  kernel X n := shMap_exact (Mu.exact_incl (ℓ^n) (X := X))
  ses h n := shMap_ses (Mu.Good.pow h n).shortExact
  transition := level_transition ℓ
  canonical f n := canonical (ℓ^n) f
  picIso := picIso
  picIso_cl := picIso_cl
  c1 h := Mu.c1Z h
  c1_proj {X} h x n :=
    isoH_conn (Mu.Good.pow h n).shortExact 1 (Mu.lineClass X x)

end OAI.AlgebraicGeometry.FunctionFieldBSD.StatementComparison.TateForDivisors
