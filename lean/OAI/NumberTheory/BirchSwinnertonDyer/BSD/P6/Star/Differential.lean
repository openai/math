module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Elliptic.Speed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver

/-!
# Coordinate on the Lie algebra
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open Common Common.Cubic

open Comparator.Elliptic.Y WeierstrassCurve

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable (V : WeierstrassCurve R)

-- Smooth-locus version of Y.on_smul (same proof).
theorem on_smul_ds (a : R) : On (a • ds V).val.val (ε a) 0 := by
  rw [GS.Lie.smul_val, val_map]
  have t := (on_ds V).map (DualNum.scale a)
    (map_triangle V (DualNum.scale_comp_algebraMap a))
  rw [map_zero, show DualNum.scale a (ε 1) = ε a by ext <;> simp [ε]] at t
  exact t

open Plane in
theorem exists_smul_ds (v : (sm V).Lie) : ∃ a : R, a • ds V = v := by
  have eq : v.val.val.map (DualNum.proj R) rfl = Point.origin V := by
    exact (congr_arg (fun P => P.val) v.reduce_eq_zero).trans (val_zero _)
  have mem : (xz.chart V).contains v.val.val := by
    have nil : NilSurj (DualNum.proj R) := SplitSq.nilSurj_proj R R
    apply (xz.chart V).contains_of_nilSurj nil (a := .id R) rfl
    change (xz.chart V).contains (f := .id R) (v.val.val.map (DualNum.proj R) rfl)
    erw [eq]
    rw [xz.chart_contains]
    exact ((Point.coords_origin V).inChart_iff 1).mpr isUnit_one
  have hn : ∃ a b, On v.val.val a b := ⟨_,_,xz.coords_lift V mem⟩
  obtain ⟨a,b,c⟩ := hn
  have cm := c.map (DualNum.proj R) rfl
  rw [eq] at cm
  obtain ⟨ha,hb⟩ := cm.eq (origin V)
  change a.fst = 0 at ha
  change b.fst = 0 at hb
  have cub := congr_arg TrivSqZeroExt.snd c.cube
  have h : b.snd = 0 := by simpa [Point.factor,ha,hb,pow_succ] using cub
  refine ⟨a.snd,GS.Lie.ext (SmPoint.ext ((on_smul_ds V a.snd).unq ?_))⟩
  rw [show ε a.snd = a by ext <;> simp [ε,ha]]
  rw [show b = 0 by ext <;> simp [hb,h]] at c
  exact c

variable [V.IsElliptic]

private theorem exists_smul (v : (grp V).Lie) : ∃ a : R, a • dg V = v := by
  obtain ⟨w,rfl⟩ := (GS.lieEquiv (upgrade V)).surjective v
  obtain ⟨a,rfl⟩ := exists_smul_ds V w
  refine ⟨a, GS.Lie.ext ((on_smul V a).unq ?_)⟩
  change On ((upgrade V).hom.app _ (a • ds V).val) _ _
  rw [upgrade_hom]
  exact on_smul_ds V a

/-- Identify Lie by the differential of `t=-x/y`. -/
def dt : (grp V).Lie ≃ₗ[R] R :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (-dg V)) (by
    constructor
    · intro a b h
      change a • -dg V = b • -dg V at h
      rw [smul_neg, smul_neg, neg_inj] at h
      have c := on_smul V a
      rw [h] at c
      exact congr_arg TrivSqZeroExt.snd (c.eq (on_smul V b)).1
    · intro v
      obtain ⟨a,rfl⟩ := exists_smul V v
      exact ⟨-a,neg_smul_neg ..⟩)).symm

theorem dt_symm (a : R) : (dt V).symm a = (-a) • dg V := by
  rw [neg_smul, ← smul_neg]
  rfl

theorem on_dt (v : (grp V).Lie) : On v.val (ε (-dt V v)) 0 := by
  have := on_smul V (-dt V v)
  rwa [← dt_symm, LinearEquiv.symm_apply_apply] at this

theorem dt_dg : dt V (dg V) = -1 := by
  apply (dt V).symm.injective
  rw [LinearEquiv.symm_apply_apply, dt_symm]
  simp

theorem dt_bc (f : R →+* S) (v : (grp V).Lie) :
    dt (V.map f) ((grp V).lieBaseChange f v) = f (dt V v) := by
  obtain ⟨a,rfl⟩ := exists_smul V v
  rw [map_smulₛₗ, dg_bc]
  change dt (V.map f) (f a • dg (V.map f)) = _
  simp [dt_dg]

/-- Same identification over any algebra. -/
def dtOver (S : Type) [CommRing S] [Algebra R S] : (grp V).LieOver S ≃ₗ[S] S :=
  dt (V.map (algebraMap R S))

theorem dtOver_extend [Algebra R S] (v : (grp V).Lie) :
    dtOver V S ((grp V).lieExtend S v) = algebraMap R S (dt V v) :=
  dt_bc V _ v

theorem dt_map {f : R →+* S} {g : R →+* T} (i : S →+* T) (h : i.comp f = g) (v) :
    dt (V.map g) ((grp V).lieMap i h v) = i (dt (V.map f) v) := by
  subst g
  exact dt_bc (V.map f) i v

theorem dtOver_map [Algebra R S] [Algebra R T] (i : S →+* T) (h) (v : (grp V).LieOver S) :
    dtOver V T ((grp V).lieMap i h v) = i (dtOver V S v) :=
  dt_map V _ _ _

variable {V} {U : WeierstrassCurve R} [U.IsElliptic]

theorem dt_change (c : VariableChange R) (h : c • U = V) (v : (grp V).Lie) :
    dt U ((Change.hom c h).lie v) = (↑(c.u⁻¹) : R) * dt V v := by
  let i := algebraMap R (DualNumber R)
  have cm : c.map i • U.map i = V.map i := by
    rw [← h, map_variableChange]
  have fwd : On (Change.act (c.map i) cm v.val) (ε (-dt U ((Change.hom c h).lie v))) 0 :=
    on_dt U ((Change.hom c h).lie v)
  have cr := (Change.act_coords _ cm _ (on_dt V v)).cross fwd 0 1
  simp [Change.triple] at cr
  have e := congr_arg TrivSqZeroExt.snd cr
  simp [i,ε] at e
  apply (c.u.isUnit.pow 3).mul_left_cancel
  rw [← mul_assoc, pow_succ, mul_assoc _ (c.u:R) ↑(c.u⁻¹), Units.mul_inv, mul_one]
  simpa [pow_succ] using e.symm

/-- Variable change with only scaling. With `Change.iso`, induces the
isomorphism **from** the scaled equation **to** the original. -/
def scale (u : Rˣ) : VariableChange R := ⟨u,0,0,0⟩

@[simp] theorem map_scale (u : Rˣ) (f : R →+* S) :
    (scale u).map f = scale (Units.map f u) := by
  ext <;> simp [scale]

section
variable {K : Type} [Field K] (u : Rˣ) (h : scale u • U = V)

theorem xy_scale (f : R →+* K) (P : (grp V).pt f) :
    x ((Change.hom _ h).app f P) = f u ^ 2 * x P ∧
    y ((Change.hom _ h).app f P) = f u ^ 3 * y P := by
  rcases aff_or_zero V f P with ⟨_,_,_,rfl⟩|rfl
  · rw [Change.hom_aff]
    simp [Change.xNew, Change.yNew, scale]
  · simp

theorem t_scale (f : R →+* K) (P : (grp V).pt f) :
    t ((Change.hom _ h).app f P) = (f u)⁻¹ * t P := by
  have := (u.isUnit.map f).ne_zero
  rw [t, (xy_scale u h f P).1, (xy_scale u h f P).2, t]
  field_simp

end

open CategoryTheory
variable {f : R →+* S} {g : R →+* T}

/-- For variable changes between base-changed equations, viewing the
isomorphism as acting on base-changed groups. -/
def changeIso (c : VariableChange S) (h : c • U.map f = V.map f) :
    (grp V).bc f ≅ (grp U).bc f :=
  Change.iso c h

theorem bcMap_changeIso (c : VariableChange S) (h : c • U.map f = V.map f)
    (i : S →+* T) (hi : i.comp f = g) {b : VariableChange T} (hb : c.map i = b) (e) :
    (changeIso c h).hom.bcMap i hi = (changeIso b (f := g) e).hom := by
  subst g b
  exact Change.hom_bc c h i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
