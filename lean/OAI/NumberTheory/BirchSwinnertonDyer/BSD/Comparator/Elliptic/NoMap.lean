module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Rigidity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Regular.Regular
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Speed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.CubicChart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField

/-!
# Nonisogeny

Comparison to `NoQMap` on Weierstrass equations: a rational map to the
second curve is the same thing as a function-field point. For these
smooth curves such a map extends; a nonconstant map gives a nonzero
homomorphism by centering, hence an isogeny. Conversely an isogeny
gives such a point. Thus the condition exactly expresses nonisogeny
(`nomap_iff`).
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic

open Common Cubic BSDSpec.Elliptic
open CategoryTheory

private theorem zero_of_generic (A B : GS ℚ) [AlgebraicGeometry.IsIntegral A.space.scheme.left] [B.IsAV]
    (h : ∀ y : B.pts A.space.ff, ∃ b : B.pt (.id ℚ),
      B.map (algebraMap ℚ A.space.ff) rfl b = y)
    (f : A ⟶ B) : f = 0 := by
  obtain ⟨b,e⟩ := h (f.app _ A.space.eta)
  let g : A.space ⟶ B.space := {
    app j _ := B.map j rfl b
    naturality := by
      intro S T _ _ j k i h x
      subst k
      exact (B.map_map j rfl i rfl b).symm }
  have eq : g = f.space := Sch.hom_ext_eta e
  apply GS.hom_ext
  intro S _ j x
  have val (y : A.pt j) : f.app j y = B.map j rfl b :=
    congrArg (fun k : A.space ⟶ B.space => k.app j y) eq.symm
  rw [val,← val 0, map_zero]
  rfl

private theorem frac {X : Sch ℚ} [AlgebraicGeometry.IsIntegral X.scheme.left]
    (c : X.AffChart) [Nontrivial c.S]
    (R : Type) [CommRing R] [IsDomain R] (e : c.S ≃+* R) :
    Nonempty (X.ff ≃+* FractionRing R) := by
  let := c.toFF.toAlgebra
  have := c.isFractionRing
  let i : X.ff ≃+* FractionRing R := IsFractionRing.ringEquivOfRingEquiv e
  exact ⟨i⟩

variable (E F : WeierstrassCurve ℚ)

private theorem ff_embed [E.IsElliptic] [AlgebraicGeometry.IsIntegral (grp E).space.scheme.left] :
    Nonempty ((grp E).space.ff ≃+* E.toAffine.FunctionField) := by
  let c : (grp E).space.AffChart := Plane.xy.chart E
  have : IsDomain c.S := Plane.xy_domain E
  let e : c.S ≃+* E.toAffine.CoordinateRing := RingEquiv.refl _
  exact frac c E.toAffine.CoordinateRing e

private theorem const_pt [F.IsElliptic] (h : NoQMap E F)
    {K : Type} [Field K] (j : ℚ →+* K) (i : K →+* E.toAffine.FunctionField)
    (P : (grp F).pt j) :
    ∃ b : (grp F).pt (.id ℚ), (grp F).map j rfl b = P := by
  rcases aff_or_zero F j P with ⟨x,y,e,rfl⟩ | rfl
  · have w := e.map i
    change (F.map (i.comp j)).toAffine.Equation _ _ at w
    have eq : i.comp j = algebraMap ℚ E.toAffine.FunctionField := Subsingleton.elim ..
    rw [eq] at w
    obtain ⟨⟨a,A⟩,⟨b,B⟩⟩ := h _ _ w
    rw [← eq] at A B
    have xeq : j a = x := i.injective A
    have yeq : j b = y := i.injective B
    subst x y
    exact ⟨aff F _ a b ((F.toAffine.map_equation j.injective _ _).mp e), map_aff ..⟩
  · exact ⟨0,map_zero _⟩

open AlgebraicGeometry in
theorem nomap_zero [E.IsElliptic] [F.IsElliptic]
    (h : NoQMap E F) (f : grp E ⟶ grp F) : f = 0 := by
  have := self_of_isIntegral_of_geometrically (f := (grp E).space.scheme.hom)
    GeometricallyIntegral.geometrically_isIntegral
  obtain ⟨i⟩ := ff_embed E
  exact zero_of_generic _ _ (const_pt E F h _ i) f


open AlgebraicGeometry Limits

private theorem valSmall (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsRegularRing R] (h : ringKrullDim R ≤ 1) : ValuationRing R := by
  rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp (IsRegularLocalRing.of_isRegularRing_of_isLocalRing R)] at h
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 6 2).mp (by exact_mod_cast h)

private theorem grows (X Y : Sch ℚ) [AlgebraicGeometry.IsIntegral X.scheme.left]
    [Smooth X.scheme.hom] [IsProper Y.scheme.hom]
    (d : topologicalKrullDim X.scheme.left ≤ 1) (y : Y.pts X.ff) :
    ∃ f : X ⟶ Y, f.onPts _ X.eta = y := by
  refine Sch.Rat.exists_hom (fun p => ?_)
  have : IsRegularRing (X.stalk p) := Regular.stalk ℚ X.scheme.hom p
  have : ValuationRing (X.stalk p) := valSmall (X.stalk p) (by
    change ringKrullDim (X.scheme.left.presheaf.stalk p) ≤ _
    rw [ ringKrullDim_stalk_eq_coheight]
    rw [Dimension.points] at d
    exact (Order.coheight_le_krullDim _).trans d)
  exact Y.map_surjective_valuation (X.stalkFF _).comp_algebraMap y

private def centered {A B : GS ℚ} (f : A.space ⟶ B.space) : A.space ⟶ B.space where
  app j (x : A.pt j) := (show B.pt j from f.app j x) - f.app j (0 : A.pt j)
  naturality := by
    intro S T _ _ j k i h x
    refine Eq.trans ?_ (map_sub (B.map i h) (show B.pt j from f.app j x) (f.app j (0 : A.pt j))).symm
    refine congrArg₂ (fun x y : B.pt k => x-y) (f.naturality ..) ?_
    exact ((congrArg (f.app k) (map_zero (A.map i h))).symm).trans (f.naturality ..)

private theorem const_of_no (A B : GS ℚ) [A.IsAV] [B.IsAV]
    [AlgebraicGeometry.IsIntegral A.space.scheme.left]
    (da : A.dim = 1) (db : B.dim = 1) (h : ¬ A.Isogenous B)
    (y : B.pts A.space.ff) :
    ∃ b : B.pt (.id ℚ), B.map (algebraMap ℚ A.space.ff) rfl b = y := by
  obtain ⟨f,rfl⟩ := grows A.space B.space (by rw [A.tdim_eq,da,Nat.cast_one]) y
  let u : A ⟶ B := GS.homOfZero (centered f) (sub_self _)
  have e : u = 0 := by
    by_contra ne
    exact h ⟨u,(u.finiteIsogeny_iff_surj.mpr
      ⟨u.surjective_one db.le ne,da.trans_le db.ge⟩).isIsogeny⟩
  refine ⟨f.app (.id ℚ) (0 : A.pt _), ?_⟩
  refine (f.naturality (algebraMap ℚ _) rfl (0 : A.pt (.id ℚ))).symm.trans ?_
  refine (congrArg (f.app (algebraMap ℚ A.space.ff)) (map_zero (A.map _ rfl))).trans ?_
  have z : u.app _ A.space.eta = 0 := by rw [e]; rfl
  exact (sub_eq_zero (G:=B.pts A.space.ff)).mp z |>.symm

variable [E.IsElliptic] [F.IsElliptic]

omit [E.IsElliptic] in
private theorem reverse {K : Type} [Field K] [Algebra ℚ K]
    (h : ∀ y : (grp F).pts K, ∃ b : (grp F).pt (.id ℚ),
      (grp F).map (algebraMap ℚ K) rfl b = y)
    (i : E.toAffine.FunctionField →+* K) : NoQMap E F := by
  intro x y w
  have eq : i.comp (algebraMap ℚ _) = algebraMap ℚ K := Subsingleton.elim ..
  have u := w.map i
  change (F.map (i.comp (algebraMap ℚ _))).toAffine.Equation _ _ at u
  rw [eq] at u
  obtain ⟨P,e⟩ := h (aff F _ _ _ u)
  rcases aff_or_zero F _ P with ⟨a,b,g,rfl⟩ | rfl
  · erw [map_aff, aff_eq_aff, ← eq] at e
    exact ⟨⟨a,i.injective e.1⟩, ⟨b,i.injective e.2⟩⟩
  · rw [map_zero] at e
    exact (aff_ne_zero _ _ _ _ e.symm).elim

private theorem nz (n : ℕ) (hn : 0 < n) : n • 𝟙 (grp E) ≠ 0 := by
  intro z
  have : n • (Y.dg E) = 0 := by
    apply GS.Lie.ext
    refine (map_nsmul (GS.Lie.valHom _) n (Y.dg E)).trans ?_
    change n • (Y.dg E).val = 0
    simpa using congrArg (fun u : grp E ⟶ grp E => u.app _ (Y.dg E).val) z
  rw [← Nat.cast_smul_eq_nsmul ℚ] at this
  exact Y.dg_ne E ((smul_eq_zero.mp this).resolve_left (by positivity))

theorem nomap_iff : NoQMap E F ↔ ¬ (grp E).Isogenous (grp F) := by
  constructor
  · rintro h ⟨u,n,pos,v,e,_⟩
    rw [nomap_zero E F h u, zero_comp] at e
    exact nz E n pos e.symm
  · intro h
    have := self_of_isIntegral_of_geometrically (f := (grp E).space.scheme.hom)
      GeometricallyIntegral.geometrically_isIntegral
    obtain ⟨i⟩ := ff_embed E
    exact reverse E F (const_of_no _ _ (Cubic.dim E) (Cubic.dim F) h) i.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic
