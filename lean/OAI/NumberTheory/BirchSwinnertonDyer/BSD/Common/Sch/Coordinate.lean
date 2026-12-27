module
public import Mathlib.RingTheory.PowerSeries.Substitution
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArcEtale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Arc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineSpace

/-!
# Arc coordinates

On a scheme smooth of relative dimension one, we can locally choose
an étale coordinate. Arcs with given center are determined by the coordinate;
finite-order agreements are equivalent via the coordinate. We construct
parameter arcs normalized with respect to the coordinate.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.Common.Sch

open PowerSeries

variable {K : Type} [Field K] {X Y : Sch K}

local notation "A¹" k:max => GS.space (GS.Ga k)

/-- One-dimensional affine space as Ga. -/
def affineSpaceOneIso (K : Type) [Field K] :
    affineSpace K (Fin 1) ≅ (GS.Ga K).space where
  hom := { app := fun _ x => x 0, naturality := by intros; rfl }
  inv := { app := fun _ x _ => x, naturality := by intros; rfl }
  hom_inv_id := by
    ext _ _ _ x
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  inv_hom_id := by ext; rfl


lemma exists_ga_chart (X : Sch K) [SmoothOfRelativeDimension 1 X.scheme.hom]
    {S : Type} [CommRing S] [IsLocalRing S] {f : K →+* S} (x : X.pt f) :
    ∃ (c : X.AffChart) (q : spec c.a ⟶ A¹ K),
      c.contains x ∧ Etale q.scheme.left := by
  obtain ⟨c, v, hc, he⟩ := X.exists_etale_chart_dim 1 x
  refine ⟨c, c.toAffine v ≫ (affineSpaceOneIso K).hom, hc, ?_⟩
  rw [scheme_comp, Over.comp_left]
  have : IsIso (affineSpaceOneIso K).hom.scheme :=
    inferInstanceAs (IsIso ((toOver K).map (affineSpaceOneIso K).hom))
  have : IsIso (affineSpaceOneIso K).hom.scheme.left := inferInstanceAs
    (IsIso ((Over.forget _).map (affineSpaceOneIso K).hom.scheme))
  infer_instance

namespace NatHom

variable (f : X ⟶ Y) [Etale f.scheme.left]

/-- Lift arc centered at f(x) to one with center x. -/
def liftArc (x : X.pts K) (y : Y.Arc) (e : f.onPts _ x = Y.center y) : X.Arc :=
  (f.existsUnique_arc x y e).exists.choose

lemma center_liftArc (x : X.pts K) (y : Y.Arc) (e) :
    X.center (f.liftArc x y e) = x :=
  (f.existsUnique_arc x y e).exists.choose_spec.1

lemma app_liftArc (x : X.pts K) (y : Y.Arc) (e) :
    f.onPts _ (f.liftArc x y e) = y :=
  (f.existsUnique_arc x y e).exists.choose_spec.2


end NatHom

/-- Nondegenerate (nonzero tangent vector). -/
def RegularArc (X : Sch K) (c : X.Arc) : Prop :=
  ¬ X.ArcEq c (X.constArc (X.center c)) 2

lemma Param.regular {x : X.pts K} (p : X.Param x) : X.RegularArc p.arc := by
  rw [RegularArc, p.center]; exact p.nondeg

def RegularArc.param {c : X.Arc} (h : X.RegularArc c) {x : X.pts K}
    (e : X.center c = x) : X.Param x :=
  ⟨c, e, by rw [← e]; exact h⟩

namespace NatHom

variable (f : X ⟶ Y) [Etale f.scheme.left]

lemma arcEq_const_iff (c : X.Arc) (n : ℕ) :
    Y.ArcEq (f.onPts _ c) (Y.constArc (Y.center (f.onPts _ c))) n ↔
      X.ArcEq c (X.constArc (X.center c)) n := by
  rw [center_app, ← app_constArc]
  exact f.arcEq_iff (by rw [center_constArc]) n

lemma regularArc_iff (c : X.Arc) :
    Y.RegularArc (f.onPts _ c) ↔ X.RegularArc c :=
  not_congr (f.arcEq_const_iff c 2)

lemma arcOrder_app (c : X.Arc) : Y.arcOrder (f.onPts _ c) = X.arcOrder c := by
  simp only [arcOrder, f.arcEq_const_iff]

def mapParam {x : X.pts K} (p : X.Param x) : Y.Param (f.onPts _ x) :=
  ((f.regularArc_iff p.arc).mpr p.regular).param (by rw [center_app, p.center])


end NatHom

lemma arcEq_ga (c d : K⟦X⟧) (n : ℕ) :
    (A¹ K).ArcEq c d n ↔ n ≤ (c-d).order :=
  Ideal.Quotient.eq.trans <| Ideal.mem_span_singleton.trans <| X_pow_dvd_iff.trans
    ⟨nat_le_order _ _, fun h i hi => coeff_of_lt_order i ((Nat.cast_lt.mpr hi).trans_le h)⟩

lemma arcOrder_ga (c : K⟦X⟧) :
    (A¹ K).arcOrder c = (c - C c.constantCoeff).order := by
  unfold arcOrder
  change (⨆ n : ℕ, ⨆ _ : (A¹ K).ArcEq c (C c.constantCoeff) n, (n : ℕ∞)) = _
  simp_rw [arcEq_ga]
  apply le_antisymm
  · exact iSup_le fun _ => iSup_le fun h => h
  · exact ENat.forall_natCast_le_iff_le.mp (fun n h => le_iSup₂_of_le n h le_rfl)

lemma regularArc_ga (c : K⟦X⟧) :
    (A¹ K).RegularArc c ↔ c.coeff 1 ≠ 0 := by
  apply not_congr
  change (A¹ K).ArcEq c (C c.constantCoeff) 2 ↔ _
  rw [arcEq_ga]
  constructor
  · intro h
    simpa [coeff_C] using coeff_of_lt_order 1 ((Nat.cast_lt.mpr (by decide)).trans_le h)
  · intro h
    apply nat_le_order
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp
    · simp [h]


namespace NatHom

variable (q : X ⟶ A¹ K) [Etale q.scheme.left]

omit [Etale q.scheme.left] in
lemma center_linear (x : X.pts K) :
    q.onPts K x = (A¹ K).center (C (q.onPts K x) + PowerSeries.X) := by
  change (q.onPts K x : K) = constantCoeff _
  rw [map_add, constantCoeff_C, constantCoeff_X, add_zero]

/-- Param normalized to make q linear. -/
def linearParam (x : X.pts K) : X.Param x :=
  let y := q.liftArc x _ (q.center_linear x)
  RegularArc.param (c := y) (by
    apply (q.regularArc_iff _).mp
    rw [app_liftArc]
    have linear (r : K) : (A¹ K).RegularArc (C r + PowerSeries.X) :=
      (regularArc_ga _).mpr (by simp)
    exact linear (q.onPts K x))
    (q.center_liftArc x ..)

lemma app_linearParam (x : X.pts K) :
    q.onPts _ (q.linearParam x).arc = C (q.onPts K x) + PowerSeries.X :=
  q.app_liftArc _ _ (q.center_linear _)

end NatHom

lemma nonempty_param (X : Sch K) [SmoothOfRelativeDimension 1 X.scheme.hom]
    (x : X.pts K) : Nonempty (X.Param x) := by
  obtain ⟨c, q, hc, hq⟩ := X.exists_ga_chart x
  obtain ⟨y, rfl⟩ := (c.contains_iff_range _).mp hc
  exact ⟨c.hom.mapParam (q.linearParam y)⟩


/-- Same-base scalar substitution (univariate). -/
def changeVar {a : K⟦X⟧} (ha : HasSubst a) : K⟦X⟧ →ₐ[K] K⟦X⟧ := substAlgHom ha

lemma order_pos_substVar {a : K⟦X⟧} (ha : HasSubst a) : 1 ≤ a.order :=
  one_le_order_iff_constCoeff_eq_zero.mpr (IsNilpotent.eq_zero ha)

lemma order_changeVar {a : K⟦X⟧} (ha : HasSubst a) (f : K⟦X⟧) :
    (changeVar ha f).order = f.order * a.order := by
  by_cases hf : f = 0
  · rw [hf, map_zero, order_zero, ENat.top_mul
      (Order.one_le_iff_ne_zero.mp (order_pos_substVar ha))]
  have hu : IsUnit f.divXPowOrder := by
    rwa [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, Ne,
      constantCoeff_divXPowOrder_eq_zero_iff]
  have hX : changeVar ha PowerSeries.X = a := substAlgHom_X ha
  conv_lhs => rw [← X_pow_order_mul_divXPowOrder (f := f)]
  rw [map_mul, map_pow, hX, order_mul,
    _root_.PowerSeries.order_zero_of_isUnit (hu.map _), add_zero, order_pow, nsmul_eq_mul,
    _root_.ENat.natCast_toNat (order_eq_top.not.mpr hf)]

lemma changeVar_C {a : K⟦X⟧} (ha : HasSubst a) (b : K) :
    changeVar ha (C b) = C b := AlgHom.commutes _ _


lemma constantCoeff_changeVar {a : K⟦X⟧} (ha : HasSubst a) (f : K⟦X⟧) :
    constantCoeff (changeVar ha f) = constantCoeff f := by
  have : 1 ≤ (changeVar ha (f - C f.constantCoeff)).order := by
    rw [order_changeVar]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_order_iff_constCoeff_eq_zero.mpr (by simp)) (order_pos_substVar ha)
  rwa [one_le_order_iff_constCoeff_eq_zero, map_sub, changeVar_C, map_sub,
    constantCoeff_C, sub_eq_zero] at this

private lemma solve_zero {f g : K⟦X⟧} (hf : constantCoeff f = 0)
    (hu : IsUnit (f.coeff 1)) (hg : constantCoeff g = 0) :
    ∃! a : K⟦X⟧, ∃ ha : HasSubst a, changeVar ha f = g := by
  let : Invertible (f.coeff 1) := hu.invertible
  have hv : HasSubst f := .of_constantCoeff_zero hf
  have hw : HasSubst g := .of_constantCoeff_zero hg
  refine ⟨changeVar hw f.substInv, ⟨(HasSubst.substInv f).comp hw, ?_⟩, ?_⟩
  · unfold changeVar
    convert (substAlgHom_comp_substAlgHom_apply (HasSubst.substInv f) hw f).symm using 1
    rw [coe_substAlgHom, coe_substAlgHom, subst_substInv_right f hf, subst_X hw]
  · rintro b ⟨hb, h⟩
    unfold changeVar at *
    rw [coe_substAlgHom] at h ⊢
    rw [← h, ← subst_comp_subst_apply hv hb, subst_substInv_left f hf, subst_X hb]

lemma solve_regular {f g : K⟦X⟧} (hf : (A¹ K).RegularArc f)
    (h : constantCoeff f = constantCoeff g) :
    ∃! a : K⟦X⟧, ∃ ha : HasSubst a, changeVar ha f = g := by
  let c := f.constantCoeff
  have h₁ : constantCoeff (f - C c) = 0 := by simp [c]
  have h₂ : IsUnit ((f - C c).coeff 1) := by
    simpa using isUnit_iff_ne_zero.mpr ((regularArc_ga f).mp hf)
  have h₃ : constantCoeff (g - C c) = 0 := by simp [c,h]
  simpa only [map_sub, changeVar_C, sub_left_inj] using solve_zero h₁ h₂ h₃


/-- Substitute into an arc. -/
def substArc (X : Sch K) {a : K⟦X⟧} (ha : HasSubst a) : X.Arc → X.Arc :=
  X.mapPts (changeVar ha)

lemma center_substArc {a : K⟦X⟧} (ha : HasSubst a) (c : X.Arc) :
    X.center (X.substArc ha c) = X.center c := by
  unfold center substArc mapPts
  rw [X.map_map]
  exact X.map_congr (RingHom.ext (constantCoeff_changeVar ha)) _

lemma NatHom.app_substArc (q : X ⟶ Y) {a : K⟦X⟧} (ha : HasSubst a) (c : X.Arc) :
    q.onPts _ (X.substArc ha c) = Y.substArc ha (q.onPts _ c) :=
  q.naturality ..


lemma arcOrder_ga_pos (f : K⟦X⟧) : 1 ≤ (A¹ K).arcOrder f := by
  rw [arcOrder_ga, one_le_order_iff_constCoeff_eq_zero]
  simp

lemma arcOrder_ga_eq_one (f : K⟦X⟧) :
    (A¹ K).arcOrder f = 1 ↔ (A¹ K).RegularArc f := by
  change _ ↔ ¬ (A¹ K).ArcEq f (C f.constantCoeff) 2
  rw [arcEq_ga, ← arcOrder_ga, show ((2:ℕ) : ℕ∞) = 1+1 from rfl,
    ENat.add_one_le_iff (by decide), not_lt]
  exact ⟨le_of_eq, fun h => le_antisymm h (arcOrder_ga_pos f)⟩

lemma arcOrder_ga_subst {a : K⟦X⟧} (ha : HasSubst a) (c : K⟦X⟧) :
    (A¹ K).arcOrder ((A¹ K).substArc ha c) = (A¹ K).arcOrder c * a.order := by
  change (A¹ K).arcOrder (changeVar ha c) = _
  rw [arcOrder_ga, constantCoeff_changeVar, arcOrder_ga,
    ← order_changeVar ha, map_sub, changeVar_C]


variable [SmoothOfRelativeDimension 1 X.scheme.hom]

lemma arcOrder_pos (a : X.Arc) : 1 ≤ X.arcOrder a := by
  obtain ⟨c, q, hc, hq⟩ := X.exists_ga_chart a
  obtain ⟨α,rfl⟩ := (c.contains_iff_range _).mp hc
  rw [c.hom.arcOrder_app, ← q.arcOrder_app]
  exact arcOrder_ga_pos _


lemma arcOrder_eq_one (a : X.Arc) : X.arcOrder a = 1 ↔ X.RegularArc a := by
  obtain ⟨c, q, hc, hq⟩ := X.exists_ga_chart a
  obtain ⟨α,rfl⟩ := (c.contains_iff_range _).mp hc
  rw [c.hom.arcOrder_app, c.hom.regularArc_iff, ← q.arcOrder_app,
    ← q.regularArc_iff]
  exact arcOrder_ga_eq_one _

lemma Param.arcOrder {x : X.pts K} (p : X.Param x) :
    X.arcOrder p.arc = 1 := (arcOrder_eq_one _).mpr p.regular

lemma arcOrder_substArc {a : K⟦X⟧} (ha : HasSubst a) (x : X.Arc) :
    X.arcOrder (X.substArc ha x) = X.arcOrder x * a.order := by
  obtain ⟨c, q, hc, hq⟩ := X.exists_ga_chart x
  obtain ⟨α,rfl⟩ := (c.contains_iff_range _).mp hc
  rw [← c.hom.app_substArc, c.hom.arcOrder_app, c.hom.arcOrder_app,
    ← q.arcOrder_app, q.app_substArc, arcOrder_ga_subst, q.arcOrder_app]


lemma RegularArc.solve {α : X.Arc} (hr : X.RegularArc α) (β : X.Arc)
    (he : X.center α = X.center β) :
    ∃! a : K⟦X⟧, ∃ ha : HasSubst a, X.substArc ha α = β := by
  obtain ⟨c, q, hc, hq⟩ := X.exists_ga_chart α
  obtain ⟨x,rfl⟩ := (c.contains_iff_range _).mp hc
  rw [c.hom.center_app] at he
  obtain ⟨y,⟨hy,rfl⟩,_⟩ := c.hom.existsUnique_arc _ β he
  rw [c.hom.regularArc_iff, ← q.regularArc_iff] at hr
  have e : (A¹ K).center (q.onPts _ x) = (A¹ K).center (q.onPts _ y) := by
    rw [q.center_app, q.center_app, hy]
  obtain ⟨a,⟨ha,h⟩,uniq⟩ := solve_regular hr e
  refine ⟨a,⟨ha,?_⟩,fun b ⟨hb,hb'⟩ => uniq b ⟨hb,?_⟩⟩
  · rw [← c.hom.app_substArc]
    apply congrArg
    apply q.arc_ext (by rw [center_substArc, hy])
    rw [q.app_substArc]
    exact h
  · rw [← c.hom.app_substArc] at hb'
    change (A¹ K).substArc hb _ = _
    rw [← q.app_substArc]
    exact congrArg _ (c.hom.arc_ext (by rw [center_substArc, hy]) hb')

lemma Param.solve {x : X.pts K} (p : X.Param x) (c : X.Arc) (h : X.center c = x) :
    ∃! a : K⟦X⟧, ∃ ha : HasSubst a, X.substArc ha p.arc = c :=
  p.regular.solve c (p.center.trans h.symm)

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
