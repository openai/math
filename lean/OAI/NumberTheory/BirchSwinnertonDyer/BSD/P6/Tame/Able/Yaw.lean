module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able.Eye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.CubicChart

/-!
# Divisor of an abscissa difference
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able

open Common CategoryTheory
open Filter hiding principal

open Sch Cartier

attribute [local instance] integral_curve proper_curve smooth_dim_curve
variable {K : Type} [Field K] {X : Sch K}

open Cubic

private lemma ordinate {W : WeierstrassCurve K} {x y z : K}
    (hy : (W.map (algebraMap K K)).toAffine.Equation x y)
    (hz : (W.map (algebraMap K K)).toAffine.Equation x z)
    (h : y ≠ z) {R : Type} [CommRing R] (j : K →+* R)
    {u : R} (hu : (W.map j).toAffine.Equation (j x) u) :
    (u - j y) * (u - j z) = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff] at hy hz hu
  have e : y + z + W.a₁ * x + W.a₃ = 0 := by
    apply (mul_eq_zero.mp (show (y-z) * _ = (0:K) from ?_)).resolve_left (sub_ne_zero.mpr h)
    linear_combination (norm := ring1!) hy - hz
  replace hy := congrArg j hy
  replace e := congrArg j e
  simp only [map_add,map_pow,map_mul,map_zero] at hy e
  linear_combination (norm := ring1!) hu - hy - (u - j y)*e

variable {W : WeierstrassCurve K} [W.IsElliptic]
variable (i : X ≅ space W)

section

variable {R S : Type} [CommRing R] [CommRing S]
variable {r : K →+* R} {s : K →+* S}

def At (P : X.pt r) (x y : R) : Prop :=
  ∃ h, i.hom.app r P = aff W r x y h

namespace At

variable {i} {P Q : X.pt r} {x y a b : R}

lemma map (j : R →+* S) (e : j.comp r = s) (h : At i P x y) :
    At i (X.map j e P) (j x) (j y) := by
  obtain ⟨_,h⟩ := h
  unfold At
  rw [i.hom.naturality,h]
  exact ⟨_,map_aff W j e ..⟩

lemma eq (h : At i P x y) (h' : At i Q x y) : P = Q :=
  (Sch.mono_iff_app _).mp (inferInstance : Mono i.hom) r (h.choose_spec.trans h'.choose_spec.symm)

lemma unique (h : At i P x y) (h' : At i P a b) : x = a ∧ y = b :=
  (aff_eq_aff _).mp (h.choose_spec.symm.trans h'.choose_spec)

lemma stalk {p : X.pts K} {u v : K} (h : At i p u v) :
    ∃ x y, At i (X.localPt (X.support p)) x y := by
  apply (Plane.xy_contains W _).mp
  rw [← (Plane.xy.chart W).contains_map_local_iff _ (down p) (down_comp p),
    ← i.hom.naturality, map_down]
  exact (Plane.xy_contains W _).mpr ⟨_,_,h⟩

end At
end

namespace At
variable {i}
variable {P Q : X.pts K}
variable {x y z : K}

lemma apart (h : At i P x y) (k : At i Q x z) (hne : P ≠ Q) : y ≠ z := by
  rintro rfl
  exact hne (h.eq k)

lemma only (h : At i P x y) (k : At i Q x z) (hne : P ≠ Q)
    {R : X.pts K} {w : K} (h' : At i R x w) :
    R = P ∨ R = Q := by
  obtain e | e := mul_eq_zero.mp
    (ordinate h.choose k.choose (h.apart k hne) (algebraMap K K) h'.choose)
  · have : w = y := sub_eq_zero.mp e
    exact .inl (h'.eq (this.symm ▸ h))
  · have : w = z := sub_eq_zero.mp e
    exact .inr (h'.eq (this.symm ▸ k))

lemma lower {u v : Port P}
    (h : At i (X.localPt (X.support P)) u v) :
    At i P (down P u) (down P v) := by
  simpa only [map_down] using h.map _ (down_comp P)

open IsLocalRing

/-- The abscissa difference in the local ring generates the maximal ideal. -/
lemma uniformizer [X.IsCurve]
    (h : At i P x y) (k : At i Q x z) (hne : P ≠ Q)
    {u v : Port P} (r : At i (X.localPt (X.support P)) u v) :
    Irreducible (u - algebraMap _ _ x) := by
  obtain ⟨dx,dy⟩ := (lower (P := P) r).unique h
  let a := algebraMap K (Port P)
  let j := Ideal.Quotient.mk (Ideal.span {u - a x})

  let b := j.comp a
  have ex : j u = b x := by
    rw [RingHom.comp_apply,←sub_eq_zero,←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have s := r.map j (show j.comp _ = b from rfl)
  rw [ex] at s
  have ey : j v = b y := by
    have hv : IsUnit (v - algebraMap _ _ z) := by
      rw [←isUnit_map_iff (down P),map_sub,dy,down_alg,isUnit_iff_ne_zero]
      exact sub_ne_zero.mpr (h.apart k hne)
    have ej : IsUnit (j v - b z) := by
      rw [RingHom.comp_apply,← map_sub]
      exact hv.map j
    rw [← sub_eq_zero,← ej.mul_left_inj,zero_mul]
    exact ordinate h.choose k.choose (h.apart k hne) b s.choose
  rw [ey] at s
  have ej : j = b.comp (down P) := by
    have e := s.eq (h.map b rfl)
    conv_rhs at e => arg 4;rw [← map_down (x := P)]
    rw [Sch.map_map] at e
    exact X.localPt_inj _ e
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  apply le_antisymm
  · intro t ht
    have hdt : down P t = 0 := by
      by_contra n
      exact ht ((isUnit_map_iff (down P) _).mp (isUnit_iff_ne_zero.mpr n))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change j _ = _
    rw [ej,RingHom.comp_apply,hdt,map_zero]
  · rw [Ideal.span_singleton_le_iff_mem]
    change ¬ IsUnit _
    rw [← isUnit_map_iff (down P),map_sub,dx,down_alg,sub_self]
    exact not_isUnit_zero

variable [X.IsCurve]

lemma higher {u v : Port P}
    (h : At i (X.localPt (X.support P)) u v) :
    At i X.eta (up P u) (up P v) := by
  rw [←X.map_stalkFF (X.support P)]
  exact h.map _ _

lemma cuts
    (h : At i P x y) (k : At i Q x z) (hne : P ≠ Q)
    {f : X.ffˣ} {u v : X.ff} (g : At i X.eta u v)
    (e : f.val = u - algebraMap _ _ x) :
    (principal f).coeff P = 1 := by
  obtain ⟨a,b,l⟩ := h.stalk
  have ha := ((higher (P := P) l).unique g).1
  apply Equation.ord_irreducible _ (h.uniformizer k hne l)
  change up P _ = _
  rw [e,map_sub,ha,(up P).commutes]

/-- Obtain the abscissa difference with its divisor and evaluations, in the case of two
distinct specified zeros and with `M` the remaining (point at infinity) location. -/
theorem pair [IsAlgClosed K]
    (h : At i P x y) (k : At i Q x z) (hne : P ≠ Q)
    (M : X.pts K) (all : ∀ r ≠ M, ∃ a b, At i r a b) :
    ∃ f : X.ffˣ,
      principal f = point P + point Q - (point M + point M) ∧
      ∀ (r : X.pts K) a b, At i r a b → Reads f r (a - x) := by
  obtain ⟨a,b,l⟩ := h.stalk
  let t := up P a - algebraMap _ _ x
  have nt : t ≠ 0 := by
    rw [show t = up P (a - algebraMap _ _ x) by rw [map_sub,(up P).commutes]]

    exact (map_ne_zero_iff _ (X.stalkFF_injective _)).mpr (h.uniformizer k hne l).ne_zero
  let f := Units.mk0 t nt
  have g := higher (P := P) l
  have ev (r u v) (hr : At i (r : X.pts K) u v) : Reads f r (u - x) := by
    obtain ⟨c,d,w⟩ := hr.stalk
    refine ⟨c - algebraMap _ _ x, ?_, ?_⟩
    · rw [map_sub,(up r).commutes,((higher (P := r) w).unique g).1]; rfl
    · rw [map_sub,down_alg,((lower (P := r) w).unique hr).1]
  refine ⟨f, ?_, ev⟩
  let D := principal f - (point P + point Q - (point M + point M))
  have s : D = D.coeff M • point M := by
    refine ext_coeff fun r => ?_
    rw [coeff_zsmul]
    by_cases hr : r = M
    · subst r; simp
    simp only [D,coeff_sub,coeff_add,coeff_point_of_ne hr,add_zero,sub_zero,mul_zero]
    by_cases hp : r = P
    · subst r
      simp [h.cuts k hne g (f := f) rfl, coeff_point_of_ne hne]
    by_cases hq : r = Q
    · subst r
      simp [k.cuts h hne.symm g (f := f) rfl, coeff_point_of_ne hp]
    obtain ⟨u,v,w⟩ := all r hr
    rw [coeff_point_of_ne hp,coeff_point_of_ne hq,add_zero,sub_zero,(ev r u v w).dry]
    exact sub_ne_zero.mpr (by rintro rfl; exact (h.only k hne w).elim hp hq)

  have d : D.deg = 0 := by simp [D,deg_principal]
  have : D.coeff M = 0 := by rwa [s,deg_zsmul,deg_point,mul_one] at d
  exact sub_eq_zero.mp (show D = 0 by rw [s,this,zero_smul])

end At

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able
