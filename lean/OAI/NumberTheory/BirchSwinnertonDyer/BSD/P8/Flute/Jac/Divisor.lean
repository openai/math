module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Ample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Pics
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PowerSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LawsImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Immersion

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac

open Common CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] Sch.proper_curve Sch.integral_curve Sch.smooth_dim_curve

section DivisorPart

open Sch Cartier LineBundle

variable {K : Type} [Field K] {X : Sch K} [X.IsCurve]

@[expose] public section
/-- Degree on Pic. -/
def degreePic : X.Pics →+ ℤ :=
  AddMonoidHom.mk'
    (Quotient.lift LineBundle.degree (by rintro _ _ ⟨e⟩; exact e.degree_eq))
    (by
      rintro a b
      induction a using Pics.induction
      induction b using Pics.induction
      exact degree_mul ..)

abbrev pic0 (X : Sch K) [X.IsCurve] : AddSubgroup X.Pics := degreePic.ker

def jac (o x : X.pts K) : pic0 X :=
  ⟨(pointLine x).cl - (pointLine o).cl, by
    rw [pic0, AddMonoidHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr ((pointLine_degree x).trans (pointLine_degree o).symm)⟩

@[simp] theorem jac_self (o : X.pts K) : jac o o = 0 := Subtype.ext (sub_self _)

/-- Not attained shorter. -/
def Wide (o : X.pts K) (n : ℕ) (z : pic0 X) : Prop :=
  ∀ (m : ℕ), m + 1 = n → ∀ p : Fin m → X.pts K, (∑ i, jac o (p i)) ≠ z

end

variable {n : ℕ}

def dCl : X.Cartier →+ X.Pics :=
  AddMonoidHom.mk' (fun D => D.line.cl) (fun D E => (D.line_add E).some.cl.symm)

theorem onto_dCl : Function.Surjective (dCl (X := X)) := by
  intro a
  induction a using Pics.induction with
  | _ L =>
    let s : L.RFrame := Classical.ofNonempty
    exact ⟨L.div s, (cl_eq.mpr ((iso_line_iff _).mpr ⟨s, rfl⟩)).symm⟩

theorem dCl_eq (D E : X.Cartier) : dCl D = dCl E ↔ ∃ f, principal f + D = E :=
  cl_eq.trans (iso_iff ..)

def divT (p : Fin n → X.pts K) := ∑ i, point (p i)

theorem divT_nonneg (p : Fin n → X.pts K) : 0 ≤ divT p :=
  Finset.sum_nonneg (fun _ _ => point_nonneg _)

theorem dCl_divT (o : X.pts K) (p : Fin n → X.pts K) :
    dCl (divT p) = (((∑ i, jac o (p i)) : pic0 X) : X.Pics) + n • (pointLine o).cl := by
  simp [jac, divT, Finset.sum_sub_distrib, dCl, pointLine]

theorem perm_divT {p q : Fin n → X.pts K} (h : divT p = divT q) :
    ∃ e : Equiv.Perm (Fin n), q ∘ e = p := by
  classical
  refine ⟨.ofFiberEquiv (f := p) (g := q) (fun x => Fintype.equivOfCardEq ?_),
    funext (Equiv.ofFiberEquiv_map _)⟩
  rw [Fintype.card_subtype, Fintype.card_subtype]
  simpa only [divT, map_sum, toWeil_point, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_boole, Nat.cast_inj] using DFunLike.congr_fun (congrArg toWeil h) x

variable [IsAlgClosed K]

theorem degree_dCl (D : X.Cartier) : degreePic (dCl D) = D.deg :=
  (degree_eq_rational D.line).trans D.degree_line

theorem deg_divT (p : Fin n → X.pts K) : (divT p).deg = n := by
  show degHom (divT p) = _
  simp [divT, degHom]

theorem exists_tuple {D : X.Cartier} (h : 0 ≤ D) :
    ∃ (n : ℕ) (p : Fin n → X.pts K), divT p = D := by
  refine induction_nonneg (P := fun D => ∃ (n : ℕ) (p : Fin n → X.pts K), divT p = D)
    h ⟨0, Fin.elim0, by simp [divT]⟩ ?_
  rintro _ x _ ⟨m, q, rfl⟩
  exact ⟨m + 1, Fin.cons x q, by simp [divT, Fin.sum_univ_succ, add_comm]⟩

theorem ell_tuple (o : X.pts K) (z : pic0 X) (m : ℤ) {D : X.Cartier}
    (h : dCl D = z + m • (pointLine o).cl) :
    0 < D.ell ↔ ∃ n : ℕ, ↑n = m ∧ ∃ p : Fin n → X.pts K, ∑ i, jac o (p i) = z := by
  rw [ell_pos]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨n, p, hp⟩ := exists_tuple hf
    have e := ((dCl_eq D (divT p)).mpr ⟨f, hp.symm⟩).symm.trans h
    have en := congrArg degreePic e
    rw [degree_dCl, deg_divT, map_add, map_zsmul, show degreePic z.val = 0 from z.property,
      show degreePic (pointLine o).cl = 1 from pointLine_degree o, smul_eq_mul, mul_one,
      zero_add] at en
    subst m
    rw [dCl_divT o, natCast_zsmul, add_left_inj] at e
    exact ⟨n, rfl, p, Subtype.ext e⟩
  · rintro ⟨n, rfl, p, hp⟩
    obtain ⟨f, hf⟩ := (dCl_eq D (divT p)).mp (by rw [h, dCl_divT o, hp, natCast_zsmul])
    exact ⟨f, hf.symm ▸ divT_nonneg p⟩

theorem wide_iff (o : X.pts K) (z : pic0 X) {D : X.Cartier}
    (h : dCl D = z + (n - 1 : ℤ) • (pointLine o).cl) :
    Wide o n z ↔ D.ell ≤ 0 := by
  rw [← not_lt, ell_tuple o z _ h]
  simp only [Wide, not_exists, not_and]
  simp only [eq_sub_iff_add_eq, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, Nat.cast_inj]

public theorem onto (o : X.pts K) (hn : n = X.genus) (z : pic0 X) :
    ∃ p : Fin n → X.pts K, ∑ i, jac o (p i) = z := by
  obtain ⟨D, h⟩ := onto_dCl (z.val + (n : ℤ) • (pointLine o).cl)
  have hd := congrArg degreePic h
  rw [degree_dCl, map_add, map_zsmul, show degreePic z.val = 0 from z.property,
    show degreePic (pointLine o).cl = 1 from pointLine_degree o, smul_eq_mul, mul_one,
    zero_add] at hd
  have hpos : 0 < D.ell := by
    have := D.rr_lower
    rw [hd, hn, show g X = X.genus from genus_ac (.id K)] at this
    omega
  obtain ⟨m, hm, hp⟩ := (ell_tuple o z _ h).mp hpos
  obtain rfl := Int.ofNat_inj.mp hm
  exact hp

theorem uniq {D E : X.Cartier} (hD : 0 ≤ D) (hE : 0 ≤ E) (h : dCl D = dCl E)
    (h₁ : D.ell ≤ 1) : D = E := by
  obtain ⟨f, rfl⟩ := (dCl_eq ..).mp h
  have := D.finite_ac
  have e := Submodule.eq_of_le_of_finrank_le (sections_mono hD)
    (Int.ofNat_le.mp (h₁.trans_eq ell_zero.symm))
  rw [← val_mem_sections, ← e, val_mem_sections, add_zero] at hE
  rcases hE.eq_or_lt with e|e
  · rw [← e, zero_add]
  · exact ((deg_pos e).ne' (deg_principal f)).elim

public theorem wide_perm (o : X.pts K) {p q : Fin n → X.pts K}
    (he : ∑ i, jac o (p i) = ∑ i, jac o (q i))
    (hw : Wide o n (∑ i, jac o (p i))) :
    ∃ e : Equiv.Perm (Fin n), q ∘ e = p := by
  have k : (divT p - point o).ell ≤ 0 :=
    (wide_iff o _ ?_).mp hw
  · refine perm_divT (uniq (divT_nonneg _) (divT_nonneg _) (by
      rw [dCl_divT o, dCl_divT o, he]) ?_)
    rw [ell_step _ o]; split <;> omega
  · rw [map_sub, dCl_divT o, sub_smul, one_smul, natCast_zsmul, add_sub_assoc]
    rfl

theorem exists_jump (D : X.Cartier) (h : 0 < D.ell) : ∃ x, D.Jump x := by
  obtain ⟨f, hf⟩ := D.ell_pos.mp h
  have := infinite_points_smooth (X := X)
  obtain ⟨x, hx⟩ := (toWeil (principal f + D)).support.finite_toSet.exists_notMem
  exact ⟨x, f, hf, by simpa using hx⟩

public theorem exists_wide (o : X.pts K) (hn : n = X.genus) :
    ∃ z : pic0 X, Wide o n z := by
  obtain ⟨D, hD, -⟩ := g_spec (X := X)
  rw [deficiency, show g X = n from (genus_ac (.id K)).trans hn.symm] at hD
  induction h : D.ell.toNat using Nat.strong_induction_on generalizing D with
  | _ m ih =>
    by_cases hpos : 0 < D.ell
    · obtain ⟨x, hx⟩ := exists_jump D hpos
      have e := ell_step D x
      rw [_root_.ite_eq_left hx] at e
      exact ih _ (by omega) (D := D - point x) (by rw [deg_sub, deg_point]; omega) rfl
    refine ⟨⟨dCl D - (n - 1 : ℤ) • (pointLine o).cl, ?_⟩,
      (wide_iff _ _ (sub_add_cancel _ _).symm).mpr (not_lt.mp hpos)⟩
    rw [pic0, AddMonoidHom.mem_ker, map_sub, degree_dCl, map_zsmul,
      show degreePic (pointLine o).cl = 1 from pointLine_degree o, smul_eq_mul, mul_one]
    have := D.ell_nonneg
    omega

end DivisorPart

@[expose] public section PowersPart

open Sch

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

variable {K : Type} [Field K] (X : Sch K) [X.IsCurve]

-- Induction as in FP.powTuple.
private lemma properties (n : ℕ) :
    IsProper (X.powTuple n).scheme.hom ∧
    SmoothOfRelativeDimension n (X.powTuple n).scheme.hom ∧
    AlgebraicGeometry.IsIntegral (X.powTuple n).scheme.left := by
  induction n with
  | zero =>
    let u : X.powTuple 0 ⟶ Sch.trivial K := ⟨fun _ _ => ⟨⟩, by intros; rfl⟩
    have : IsIso u.scheme.left := (isIso_scheme_iff u).mpr ((isIso_iff_app _).mpr fun _ =>
      ⟨fun _ _ _ => funext (fun i => Fin.elim0 i), fun _ => ⟨fun i => Fin.elim0 i, rfl⟩⟩)
    have e : IsIso (X.powTuple 0).scheme.hom := by
      rw [← Over.w u.scheme]
      have : IsIso (Sch.trivial K).scheme.hom := trivial_isIso
      infer_instance
    exact ⟨inferInstance, inferInstance,
      .of_isIso (inv (X.powTuple 0).scheme.hom)⟩
  | succ n ih =>
    let Y := X.powTuple n
    let u : X.powTuple (n+1) ⟶ X.prod Y :=
      ⟨fun _ x => (x 0, fun i => x i.succ), by intros; rfl⟩
    have : IsIso u.scheme.left := (isIso_scheme_iff u).mpr
      ((isIso_iff_app _).mpr fun _ => (Fin.consEquiv _).symm.bijective)
    let p := u.scheme.left ≫ (prodSnd X Y).scheme.left
    have transport (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
        (h : P X.scheme.hom) : P p :=
      (P.cancel_left_of_respectsIso ..).mpr (prodSnd_prop _ h)
    have : IsProper p := transport _ inferInstance
    have : SmoothOfRelativeDimension 1 p := transport _ inferInstance
    have := SmoothOfRelativeDimension.smooth 1 p
    have : GeometricallyIntegral p := transport _ (geomIntegral_curve X)
    obtain ⟨_,_,_⟩ := ih
    have := LocallyOfFiniteType.isLocallyNoetherian Y.scheme.hom
    rw [show (X.powTuple (n+1)).scheme.hom = p ≫ Y.scheme.hom by simp [p]]
    exact ⟨inferInstance, by rw (occs := .pos [1]) [Nat.add_comm]; infer_instance,
      GeometricallyIntegral.isIntegral_of_isLocallyNoetherian p⟩

variable (n : ℕ)

scoped instance : IsProper (X.powTuple n).scheme.hom := (properties X n).1

scoped instance : SmoothOfRelativeDimension n (X.powTuple n).scheme.hom :=
  (properties X n).2.1

scoped instance : Smooth (X.powTuple n).scheme.hom :=
  SmoothOfRelativeDimension.smooth n _

scoped instance : AlgebraicGeometry.IsIntegral (X.powTuple n).scheme.left :=
  (properties X n).2.2

end PowersPart

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Jac
