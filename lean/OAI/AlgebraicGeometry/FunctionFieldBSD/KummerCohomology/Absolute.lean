module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Adic
public import OAI.NumberTheory.Transcendence.Deep.Et.SchPairDescent
public import OAI.NumberTheory.Transcendence.Deep.Et.EtGen
public import OAI.NumberTheory.Transcendence.Deep.Et.GenHomotopy

/-!
# Absolute Frobenius, on stalks and cohomology
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

variable {X : Scheme.{0}} (p : ℕ) [Fact p.Prime] (h : (p : Γ(X, ⊤)) = 0) (n : ℕ)

local notation "τ" => EtSite.iterateFrobeniusTrans X p h n
local notation "F" => X.iterateFrobenius p h n

open OverPoint

/-- The canonical generization from x to its Frobenius pushforward. -/
abbrev absGen (x : X.GeomPt) : (EtSite X).Gen x (x.push F) := (τ).app x

lemma abs_mapO (x : X.GeomPt) (a : x.O) :
    x.mapO F ((absGen p h n x).onO a) = a ^ (p^n) := by
  obtain ⟨U,t,s,rfl⟩ := Lift.exists_germ a
  have w : CommSq (U.left.iterateFrobenius p (U.hom.natCast_zero p h) n) U.hom U.hom F :=
    ⟨(Scheme.iterateFrobenius_naturality ..).symm⟩
  have e : (absGen p h n x).on t = t.map w := by
    refine Lift.ext ?_
    exact (Site.Gen.ofField_on _ (by exact (Scheme.iterateFrobenius_naturality ..).symm) t).trans
      (Scheme.iterateFrobenius_naturality ..).symm
  rw [Site.Gen.onO_germ, e, Lift.germ_map, ← map_pow]
  rfl

lemma abs_units (x : X.GeomPt) (u : (units X).stalk x) :
    (unitsMap F).app x ((absGen p h n x).act (units X).sheets u) = p^n • u := by
  apply Additive.toMul.injective
  apply Units.ext
  have hw : (units X).sheets.Map (EtO X).sheets (fun _ v => (Additive.toMul v).val) :=
    fun _ _ hyv => hyv
  exact (congrArg (x.mapO F) ((absGen p h n x).act_map hw u).symm).trans (abs_mapO p h n x _)

lemma abs_mu (m : ℕ) (x : X.GeomPt) (u : (mu m X).stalk x) :
    (muMap m F).app x ((absGen p h n x).act (mu m X).sheets u) = p^n • u := by
  apply incl_injective
  rw [map_nsmul]
  change (unitsMap F).app x ((incl m X).app (x.push F) _) = _
  rw [← (absGen p h n x).act_map (incl m X).map u]
  exact abs_units ..

/-- Invariance of the induced map under changing the arrow along a
transformation of the base, compatible on stalks. -/
lemma H_eq_along {S T : Site} {A : AbSh S} {B : AbSh T}
    (u v : A.Arrow B) (e : v.base.Trans u.base)
    (he : ∀ x a, u.app x ((e.app x).act A.sheets a) = v.app x a)
    (i : ℤ) : u.H i = v.H i := by
  have t : (u.single 0).along e = v.single 0 := by
    refine (CxSh.Arrow.along_eq_iff (u := u.single 0) (u' := v.single 0) e).mpr fun x => ?_
    refine Cx.single.lift_ext fun a => ?_
    let w := AbSh.single.val 0 A 0
    exact (congrArg (u.app x) ((e.app x).act_map w.map a).symm).trans (he x _)
  change (u.single 0).rg.H i = (v.single 0).rg.H i
  rw [← t, CxSh.Arrow.along_rg_H]

private lemma H_eq_times {S : Site} {A : AbSh S} (u : A.Arrow A)
    (e : (Geom.id S).Trans u.base) (k : ℕ)
    (he : ∀ x a, u.app x ((e.app x).act A.sheets a) = k • a)
    (i : ℤ) (z : A.H i) : u.H i z = k • z := by
  rw [H_eq_along u (k • AbSh.Hom.id A).arrow e he, AbSh.Hom.arrow_H]
  have t := map_nsmul (AbSh.Hom.HAdd i) k (AbSh.Hom.id A)
  change (k • AbSh.Hom.id A).H i = k • (AbSh.Hom.id A).H i at t
  rw [t, AbSh.Hom.id_H]
  rfl

variable {m : ℕ} {i : ℤ}

lemma pullU_absolute (x : HU X i) : pullU i F x = p^n • x :=
  H_eq_times (unitsMap _) τ _ (abs_units p h n) i x

lemma pull_absolute (x : H m X i) : pull m i F x = p^n • x :=
  H_eq_times (muMap m _) τ _ (abs_mu p h n m) i x

variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma pullZ_absolute (x : HZ ℓ X i) : pullZ ℓ i F x = p^n • x :=
  Deep.ATower.Lim.ext fun _ => by
    rw [pullZ_val, pull_absolute, Deep.ATower.Lim.nsmul_apply]

lemma pullQ_absolute (x : HQ ℓ X i) : pullQ ℓ i F x = p^n • x := by
  obtain ⟨q,x,rfl⟩ := exists_smul_toQ x
  rw [map_smul, pullQ_toQ, pullZ_absolute, map_nsmul, smul_comm]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
