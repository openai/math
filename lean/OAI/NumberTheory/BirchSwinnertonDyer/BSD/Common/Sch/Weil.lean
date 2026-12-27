module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift

/-!
# Weil divisors on a smooth integral curve

The coefficients at rational points realize the Cartier group over an
algebraically closed field as finitely supported functions. Induction by
adding points.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BSD.Common


namespace Sch

variable {K : Type} [Field K] {X : Sch K}


theorem map_rational_support {F : Type} [Field F] {i : K →+* F}
    {x : X.pts K} {y : X.pt i} (h : X.support y = X.support x) :
    X.map i rfl x = y := by
  obtain ⟨s,e,a,b⟩ := exists_map_localPt_of_eq (x := x) rfl
  obtain ⟨t,g,u,v⟩ := exists_map_localPt_of_eq h
  have k : i.comp s = t := by
    ext z
    have hz : s (algebraMap K _ (s z) - z) = 0 :=
      (map_sub ..).trans (sub_eq_zero.mpr (DFunLike.congr_fun e _))
    rw [← not_ne_iff, ← isUnit_iff_ne_zero, isUnit_map_iff, ← isUnit_map_iff t,
      isUnit_iff_ne_zero, not_ne_iff, map_sub, sub_eq_zero] at hz
    exact (DFunLike.congr_fun g (s z)).symm.trans hz
  conv_lhs => arg 4; rw [← a]
  rw [map_map]
  exact (X.map_congr k _).trans u

theorem support_inj_rational :
    Function.Injective (X.support (f := algebraMap K K)) := by
  intro x y h
  exact (X.map_id x).symm.trans (map_rational_support h.symm)

namespace Cartier

variable [AlgebraicGeometry.IsIntegral X.scheme.left]

theorem generic_zero (D : X.Cartier) : D (genericPoint _) = 0 := by
  obtain ⟨f,h⟩ := eqn_surjective _ (D (genericPoint _))
  rw [← h, eqn_zero_iff_regular]
  exact ⟨X.stalkFF_generic.2 _, X.stalkFF_generic.2 _⟩

variable [SmoothOfRelativeDimension 1 X.scheme.hom] [QuasiCompact X.scheme.hom]

theorem support_finite (D : X.Cartier) : {p | D p ≠ 0}.Finite :=
  finite_of_closed (D.isOpen_eq 0).isClosed_compl
    (fun e => (e.ge (Set.mem_univ _)) D.generic_zero)

theorem exists_of_finite (d : ∀ p : X.scheme.left, Equation p)
    (h : {p | d p ≠ 0}.Finite) : ∃ D : X.Cartier, ∀ p, D p = d p := by
  refine ⟨.mk d ?_, fun _ => rfl⟩
  intro p
  obtain ⟨f,e⟩ := eqn_surjective _ (d p)
  let S := {q | eqn q f ≠ d q}
  have hS : S.Finite := (h.union (principal f).support_finite).subset (by
    intro q hq
    by_cases a : d q = 0
    · exact .inr (fun b => hq (b.trans a.symm))
    · exact .inl a)
  have c : IsClosed S := by
    rw [← Set.biUnion_of_singleton S]
    refine hS.isClosed_biUnion fun q hq => closed_of_ne_generic ?_
    rintro rfl
    obtain ⟨g,a⟩ := eqn_surjective _ (d (genericPoint _))
    exact hq ((principal f).generic_zero.trans ((principal g).generic_zero.symm.trans a))
  refine ⟨f, ?_⟩
  filter_upwards [c.isOpen_compl.mem_nhds (show p ∈ Sᶜ from fun l => l e)] with q hq
  exact of_not_not hq


theorem exists_point (x : X.pts K) :
    ∃ D : X.Cartier, D.coeff x = 1 ∧ ∀ p, p ≠ X.support x → D p = 0 := by
  classical
  obtain ⟨a,ha⟩ := (Equation.ord (X.support x)).surjective 1
  obtain ⟨D,h⟩ := exists_of_finite (Pi.single (X.support x) a)
    ((Set.finite_singleton (X.support x)).subset (fun p hp => of_not_not (fun l =>
      hp (Pi.single_eq_of_ne (show p ≠ X.support x from l) _))))
  exact ⟨D, by rw [coeff,h,Pi.single_eq_same];exact ha, fun p l => by rw [h,Pi.single_eq_of_ne l]⟩

def point (x : X.pts K) : X.Cartier := (exists_point x).choose

@[simp] theorem coeff_point_same (x : X.pts K) : (point x).coeff x = 1 :=
  (exists_point x).choose_spec.1

theorem point_apply_zero {x : X.pts K} {p} (h : p ≠ X.support x) :
    point x p = 0 :=
  (exists_point x).choose_spec.2 _ h

theorem coeff_point_of_ne {x y : X.pts K} (h : y ≠ x) :
    (point x).coeff y = 0 :=
  coeff_eq_zero.mpr (point_apply_zero (fun e => h (support_inj_rational e)))

theorem point_nonneg (x : X.pts K) : 0 ≤ point x := by
  intro p
  by_cases h : p = X.support x
  · subst p
    apply (OrderIsoClass.map_le_map_iff (Equation.ord _)).mp
    change (0 : X.Cartier).coeff x ≤ (point x).coeff x
    simp
  · rw [point_apply_zero h];exact le_rfl

def toWeil : X.Cartier →+ (X.pts K →₀ ℤ) where
  toFun D := .ofSupportFinite D.coeff
    ((D.support_finite.preimage support_inj_rational.injOn).subset
      (fun _ h => mt coeff_eq_zero.mpr h))
  map_zero' := Finsupp.ext fun _ => coeff_zero
  map_add' _ _ := Finsupp.ext fun _ => coeff_add _ _

@[simp] theorem toWeil_apply (D : X.Cartier) (x : X.pts K) :
    toWeil D x = D.coeff x := rfl

@[simp] theorem toWeil_point (x : X.pts K) :
    toWeil (point x) = Finsupp.single x 1 := by
  ext y
  by_cases h : y = x
  · subst y; simp
  · rw [toWeil_apply, coeff_point_of_ne h,Finsupp.single_eq_of_ne h]

@[simp] theorem coeff_nsmul (n : ℕ) (D : X.Cartier) (x : X.pts K) :
    (n • D).coeff x = n * D.coeff x := by
  rw [← toWeil_apply, map_nsmul, Finsupp.smul_apply,toWeil_apply,nsmul_eq_mul]

@[simp] theorem coeff_zsmul (n : ℤ) (D : X.Cartier) (x : X.pts K) :
    (n • D).coeff x = n * D.coeff x := by
  rw [← toWeil_apply, map_zsmul, Finsupp.smul_apply,toWeil_apply,zsmul_eq_mul,Int.cast_id]

theorem toWeil_surjective : Function.Surjective (toWeil (X := X)) := by
  intro d
  induction d using Finsupp.induction with
  | zero => exact ⟨0,map_zero _⟩
  | single_add x n d _ _ ih =>
    obtain ⟨D,rfl⟩ := ih
    refine ⟨n • point x + D, ?_⟩
    rw [map_add,map_zsmul,toWeil_point,Finsupp.smul_single]
    simp

/-- Degree by counting coefficients over an algebraically closed field. -/
def deg [IsAlgClosed K] (D : X.Cartier) : ℤ :=
  (toWeil D).sum fun _ i => i

end Cartier

variable [IsAlgClosed K] [AlgebraicGeometry.IsIntegral X.scheme.left]
  [SmoothOfRelativeDimension 1 X.scheme.hom]

theorem exists_support_nongeneric {p : X.scheme.left} (hp : p ≠ genericPoint _) :
    ∃ x : X.pts K, X.support x = p := by
  have := SmoothOfRelativeDimension.smooth 1 X.scheme.hom
  exact range_support.ge (closed_of_ne_generic hp)

theorem infinite_points_smooth : Infinite (X.pts K) := by
  have := SmoothOfRelativeDimension.smooth 1 X.scheme.hom
  apply not_finite_iff_infinite.mp
  intro fin
  have c : IsClosed (Set.range (X.support (f := algebraMap K K))) := by
    rw [Set.range_eq_iUnion]
    exact isClosed_iUnion_of_finite fun x => closed_of_ne_generic (support_ne_generic_curve x)
  obtain ⟨x,e⟩ := c.closure_eq.le (dense_support (genericPoint _))
  exact support_ne_generic_curve x e

namespace Cartier

theorem le_coeff {D E : X.Cartier} :
    D ≤ E ↔ ∀ x, D.coeff x ≤ E.coeff x := by
  refine ⟨fun h _ => coeff_mono h,fun h p => ?_⟩
  by_cases hp : p = genericPoint _
  · rw [hp,generic_zero,generic_zero]
  · obtain ⟨x,rfl⟩ := exists_support_nongeneric hp
    exact (OrderIsoClass.map_le_map_iff (Equation.ord _)).mp (h x)

theorem nonneg_coeff {D : X.Cartier} :
    0 ≤ D ↔ ∀ x, 0 ≤ D.coeff x := by
  simp only [le_coeff, coeff_zero]

theorem ext_coeff {D E : X.Cartier} (h : ∀ x, D.coeff x = E.coeff x) : D = E := by
  simp [le_antisymm_iff,le_coeff,h]

variable [QuasiCompact X.scheme.hom]

theorem toWeil_injective : Function.Injective (toWeil (X := X)) :=
  fun _ _ e => ext_coeff (fun x => DFunLike.congr_fun e x)

@[simp] theorem deg_zero : (0 : X.Cartier).deg = 0 := by simp [deg]

@[simp] theorem deg_add (D E : X.Cartier) :
    (D+E).deg = D.deg + E.deg := by
  classical
  rw [deg,map_add,Finsupp.sum_add_index (by simp) (by simp)]
  rfl

def degHom : X.Cartier →+ ℤ := ⟨⟨deg,deg_zero⟩,deg_add⟩

@[simp] theorem deg_neg (D : X.Cartier) : (-D).deg = -D.deg :=
  map_neg degHom _

@[simp] theorem deg_sub (D E : X.Cartier) : (D-E).deg = D.deg - E.deg :=
  map_sub degHom _ _

@[simp] theorem deg_nsmul (n : ℕ) (D : X.Cartier) :
    (n • D).deg = n * D.deg :=
  (map_nsmul degHom _ _).trans (nsmul_eq_mul ..)

@[simp] theorem deg_zsmul (n : ℤ) (D : X.Cartier) :
    (n • D).deg = n * D.deg :=
  map_zsmul degHom _ _

@[simp] theorem deg_point (x : X.pts K) :
    (point x).deg = 1 := by simp [deg]

theorem deg_nonneg {D : X.Cartier} (h : 0 ≤ D) : 0 ≤ D.deg :=
  Finsupp.sum_nonneg (fun _ _ => nonneg_coeff.mp h _)

theorem point_le {D : X.Cartier} (h : 0 ≤ D) {x} (k : 0 < D.coeff x) :
    point x ≤ D := by
  rw [le_coeff]
  intro y
  by_cases e : y = x
  · rw [e,coeff_point_same];omega
  · rw [coeff_point_of_ne e];exact nonneg_coeff.mp h _

theorem exists_point_le {D : X.Cartier} (h : 0 ≤ D) (hne : D ≠ 0) :
    ∃ x, point x ≤ D := by
  by_contra! a
  apply hne
  apply le_antisymm _ h
  rw [le_coeff]
  intro x; rw [coeff_zero]
  exact le_of_not_gt (fun k => a x (point_le h k))

theorem deg_mono {D E : X.Cartier} (h : D ≤ E) : D.deg ≤ E.deg := by
  simpa using deg_nonneg (sub_nonneg.mpr h)

theorem deg_pos {D : X.Cartier} (h : 0 < D) : 0 < D.deg := by
  obtain ⟨x,hx⟩ := exists_point_le h.le h.ne'
  exact lt_of_lt_of_le (by simp) (deg_mono hx)

theorem induction_nonneg {P : X.Cartier → Prop} {D : X.Cartier} (h : 0 ≤ D) (zero : P 0)
    (step : ∀ D x, 0 ≤ D → P D → P (D + point x)) : P D := by
  induction n : D.deg.toNat using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases e : D = 0
    · exact e ▸ zero
    obtain ⟨x,hx⟩ := exists_point_le h e
    have k := sub_nonneg.mpr hx
    simpa using step _ x k (ih _ (by
      have := deg_nonneg k
      rw [deg_sub,deg_point] at *
      omega) k rfl)

theorem induction_le {P : X.Cartier → Prop} {D E : X.Cartier} (h : D ≤ E) (base : P D)
    (step : ∀ A x, D ≤ A → P A → P (A + point x)) : P E := by
  rw [← add_sub_cancel D E]
  refine induction_nonneg (P := fun B => P (D+B)) (sub_nonneg.mpr h) (by simpa) ?_
  intro A x k l
  rw [← add_assoc]
  exact step _ _ (by simpa) l

theorem exists_ge (D E : X.Cartier) : ∃ A, D ≤ A ∧ E ≤ A := by
  obtain ⟨A,h⟩ := toWeil_surjective (toWeil D ⊔ toWeil E)
  exact ⟨A,le_coeff.mpr (show toWeil D ≤ toWeil A from h ▸ le_sup_left),
    le_coeff.mpr (show toWeil E ≤ toWeil A from h ▸ le_sup_right)⟩


theorem eventually_nonneg (D : X.Cartier) {H : X.Cartier} (h : 0 ≤ H)
    (k : ∀ x, H.coeff x = 0 → 0 ≤ D.coeff x) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ D + n • H := by
  have loc (x) : ∀ᶠ n : ℕ in atTop, 0 ≤ D.coeff x + n * H.coeff x := by
    rcases (nonneg_coeff.mp h x).eq_or_lt with e|l
    · simp [← e, k x e.symm]
    filter_upwards [eventually_ge_atTop (-D.coeff x).toNat] with n hn
    have := mul_le_mul_of_nonneg_left (show 1 ≤ H.coeff x by omega)
      (Int.natCast_nonneg n)
    omega
  have ev : ∀ᶠ n : ℕ in atTop, ∀ x ∈ (toWeil D).support, 0 ≤ D.coeff x + n * H.coeff x :=
    (eventually_all_finset _).mpr fun _ _ => loc _
  filter_upwards [ev] with n hn
  rw [nonneg_coeff]; intro x
  rw [coeff_add,coeff_nsmul]
  by_cases e : D.coeff x = 0
  · rw [e,zero_add]
    exact mul_nonneg (by positivity) (nonneg_coeff.mp h x)
  · exact hn x (by simpa)

end Cartier
end Sch
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
