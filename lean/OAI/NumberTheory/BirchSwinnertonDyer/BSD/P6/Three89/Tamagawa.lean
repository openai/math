module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Minimal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.KillDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Odd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Existence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Congruence.Congruence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Compat
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89

open WeierstrassCurve IsLocalRing

namespace Smooth

section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
  (x y : R)

def px := W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)

def py := 2 * y + W.a₁ * x + W.a₃

lemma discr_zero {p : R} (h₆ : W.a₆ = 0)
    (h₃ : p ∣ W.a₃) (h₄ : p ∣ W.a₄) : p ^ 2 ∣ W.Δ := by
  have h₄' : p ∣ W.b₄ := by
    exact dvd_add (dvd_mul_of_dvd_right h₄ _) (dvd_mul_of_dvd_right h₃ _)
  have h₆' : p ^ 2 ∣ W.b₆ := by
    simpa only [b₆, h₆, mul_zero, add_zero] using pow_dvd_pow_of_dvd h₃ 2
  have h₈ : p ^ 2 ∣ W.b₈ := by
    rw [b₈, h₆, mul_zero, mul_zero, zero_add]
    refine dvd_sub (dvd_add (dvd_sub (dvd_zero _) ?_) ?_) (pow_dvd_pow_of_dvd h₄ 2)
    · rw [sq]; exact mul_dvd_mul (dvd_mul_of_dvd_right h₃ _) h₄
    · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h₃ 2) _
  exact dvd_add (dvd_sub (dvd_sub (dvd_mul_of_dvd_right h₈ _)
    (dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd h₄' 2).trans
      (pow_dvd_pow _ (by decide : 2 ≤ 3))) _))
    (dvd_mul_of_dvd_right (dvd_pow h₆' two_ne_zero) _))
    (dvd_mul_of_dvd_right h₆' _)

lemma discr {p : R} (h : W.toAffine.Equation x y) (hx : p ∣ px W x y)
    (hy : p ∣ py W x y) : p ^ 2 ∣ W.Δ := by
  let C : VariableChange R := ⟨1, x, 0, y⟩
  rw [show W.Δ = (C • W).Δ by simp [variableChange_Δ, C]]
  apply discr_zero
  · simp only [variableChange_a₆, C, inv_one, Units.val_one, one_pow, one_mul]
    rw [Affine.equation_iff] at h
    linear_combination -h
  · rwa [show (C • W).a₃ = py W x y by simp [C, variableChange_a₃, py]; ring]
  · rwa [show (C • W).a₄ = -(px W x y) by simp [C, variableChange_a₄, px]; ring, dvd_neg]
end

section
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CharZero R]

-- An integer with at most one factor p does not vanish mod p²
omit [IsDiscreteValuationRing R] [CharZero R] in
lemma ndiv {p : ℕ} (hp : p.Prime) (h : Irreducible (p : R)) (n : ℕ) (hn : p ≠ 2 ∨ n = 0) :
    ¬ (p : R) ^ 2 ∣ 389 * 2 ^ n := by
  intro hx
  have hc (q : ℕ) (hq : q.Prime) (hne : p ≠ q) : IsCoprime (p : R) (q : R) := by
    simpa using ((Nat.coprime_primes hp hq).mpr hne).isCoprime.map (Int.castRingHom R)
  have u : IsCoprime ((p : R)^2) (2^n) := by
    rcases hn with h2 | rfl
    · exact (show IsCoprime (p:R) 2 by simpa using hc 2 (by decide) h2).pow
    · exact ⟨0, 1, by simp⟩
  have hd := u.dvd_of_dvd_mul_right hx
  by_cases he : p = 389
  · subst p
    refine h.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left h.ne_zero).mp ?_))
    simpa only [mul_one, Nat.cast_ofNat, sq] using hd
  · apply h.not_isUnit
    apply (hc 389 (by decide +kernel) he).isUnit_of_dvd
    norm_num
    exact (dvd_pow_self _ two_ne_zero).trans hd

lemma gradient {p : ℕ} (hp : p.Prime) (h : Irreducible (p : R))
    (d : ℤ) (x y : R) (he : (model d R).toAffine.Equation x y) :
    IsUnit (px (model d R) x y) ∨ IsUnit (py (model d R) x y) := by
  by_contra! hx
  simp only [← notMem_maximalIdeal, not_not, h.maximalIdeal_eq, Ideal.mem_span_singleton] at hx
  have hd := discr _ _ _ he hx.1 hx.2
  rw [Δ_model] at hd
  split_ifs at hd with h₀ h₁
  · have : p = 2 := by_contra fun n => ndiv hp h 6 (.inl n) hd
    subst p d
    rw [Nat.cast_ofNat] at hx h
    change 2 ∣ (0 * y - (3 * x^2 + 2*(-2)*x + -8)) ∧ _ at hx
    obtain ⟨a, ha⟩ := hx.1
    apply h.not_isUnit
    have hu := odd₀ h (x := x) (y := y) (by
      rw [Affine.equation_iff] at he
      norm_num [model] at he
      linear_combination he)
    refine isUnit_of_dvd_unit ⟨4 + 2*x - x^2 - a, ?_⟩ (hu.pow 2)
    linear_combination -ha
  · have : p = 2 := by_contra fun n => ndiv hp h 12 (.inl n) hd
    subst p d
    rw [Nat.cast_ofNat] at hx h
    change 2 ∣ (0 * y - (3 * x^2 + 2*(-4)*x + -32)) ∧ _ at hx
    obtain ⟨a, ha⟩ := hx.1
    apply h.not_isUnit
    have hu := odd₁ h (x := x) (y := y) (by
      rw [Affine.equation_iff] at he
      norm_num [model] at he
      linear_combination he)
    refine isUnit_of_dvd_unit ⟨16 + 4*x - x^2 - a, ?_⟩ (hu.pow 2)
    linear_combination -ha
  · exact ndiv hp h 0 (.inr rfl) (by simpa using hd)

open Common Common.Cubic

omit [CharZero R] in
theorem regular_affine (W : WeierstrassCurve R) {x y : R}
    (he : W.toAffine.Equation x y)
    (h : IsUnit (W.a₁*y - (3*x^2 + 2*W.a₂*x + W.a₄)) ∨ IsUnit (2*y + W.a₁*x + W.a₃)) :
    (Point.affine x y he).Regular := by
  rw [← Point.regular_map_iff W (residue R) rfl, Point.map_affine, Point.regular_affine,
    WeierstrassCurve.Affine.nonsingular_iff']
  simp_rw [← residue_ne_zero_iff_isUnit, map_sub, map_add, map_mul, map_pow, map_ofNat] at h
  exact ⟨he.map _, h⟩

theorem clean {q : ℕ} (hq : q.Prime) (h : Irreducible (q : R)) (d : ℤ) (W : WeierstrassCurve R)
    (e : W = model d R) (p : Point W) : p.Regular := by
  rcases (p.map (residue R) rfl).cases_field with hr|hr
  · rw [← Point.regular_map_iff W (residue R) rfl, hr]
    exact Point.regular_origin _
  have c : (Plane.xy.chart W).contains (f := .id _) p := by
    rw [← (Plane.xy.chart W).contains_map_local_iff _ (residue R) rfl, Plane.chart_contains]
    exact (Point.inChart_iff _).mpr hr
  rw [Plane.chart_contains] at c
  obtain ⟨x, y, he, rfl⟩ := (Point.inChart_iff p).mp c
  subst W
  exact @regular_affine R _ _ _ (model d R) x y he (gradient hq h d _ _ he)

end

open Common Common.Cubic CategoryTheory

variable {R : Type} [CommRing R] (d : ℤ)

theorem onto
    (K : Type) [Field K] [Algebra R K] [IsDomain R] [IsFractionRing R K]
    (W : WeierstrassCurve R) (e : W = model d R)
    (N : GS R) [N.Separated] (u : sm W ⟶ N) (hu : IsIso (u.bc (algebraMap R K)))
    {D : Type} [CommRing D] [IsDomain D] [CharZero D] [IsDiscreteValuationRing D]
    {q : ℕ} (hq : q.Prime) (h : Irreducible (q : D)) (f : R →+* D) (hf : Function.Injective f) :
    Function.Surjective (u.app f) := by
  let i := algebraMap D (FractionRing D)
  have hi : Function.Injective i := IsFractionRing.injective ..
  let j : K →+* FractionRing D := IsFractionRing.lift (g := i.comp f) (hi.comp hf)
  have surj : Function.Surjective (u.app (i.comp f)) := by
    rw [show i.comp f = j.comp (algebraMap R K) by ext; simp [j]]
    exact ((GS.isIso_iff_app _).mp hu j).2
  intro y
  obtain ⟨x, hx⟩ := surj (N.map i rfl y)
  obtain ⟨p, hp⟩ := (space W).map_surjective_valuation (a := f) rfl x.val
  have hp' : Point.Regular p := clean hq h d _ (show W.map f = model d D by rw [e, map_model]) p
  refine ⟨⟨p, hp'⟩, N.map_injective_sep hi rfl ?_⟩
  rw [← hx, ← u.naturality]
  exact congrArg _ (Subtype.ext hp)

open Function

-- Reduction of sections to points of the special fibre.
lemma red [IsLocalRing R] (G : GS R) [G.IsSmooth]
    (π : R) [IsAdicComplete (Ideal.span {π}) R] (h : Ideal.span {π} = maximalIdeal R)
    {k : Type} [Field k] (f : R →+* k) (hf : Surjective f) :
    Surjective (G.map f rfl : G.pts R →+ G.pt f) := by
  have := IsLocalHom.of_surjective _ hf
  let g := ResidueField.lift f
  have hg : g.comp (residue R) = f := ResidueField.lift_comp_residue f
  have s : Surjective (g ∘ residue R) := by
    change Surjective (g.comp (residue R))
    rwa [hg]
  let e := RingEquiv.ofBijective g ⟨g.injective, s.of_comp⟩
  have he : e.symm.toRingHom.comp f = residue R := by
    rw [← hg, ← RingHom.comp_assoc]
    change (e.symm.toRingHom.comp e.toRingHom).comp _ = _
    ext
    exact e.symm_apply_apply _
  intro x
  obtain ⟨y, hy⟩ := Neron.Congruence.residue_surjective G π h (G.map _ he x)
  refine ⟨y, (G.map_congr hg.symm y (hj := by exact hg)).trans ?_⟩
  erw [← G.map_map _ rfl _ hg, hy, G.map_map]
  apply Eq.trans _ (G.map_id x)
  apply G.map_congr
  ext
  exact e.apply_symm_apply _

variable {p : ℕ} [Fact p.Prime]

lemma unique {k : Type} [Field k] [CharP k p] (f g : ℤ_[p] →+* k) : f = g := by
  ext x
  have h := PadicInt.sub_zmodRepr_mem x
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  obtain ⟨a, ha⟩ := h
  rw [sub_eq_iff_eq_add.mp ha]
  simp [CharP.cast_eq_zero]

lemma onto_special
    (W : WeierstrassCurve ℤ_[p]) (e : W = model d ℤ_[p])
    (N : GS ℤ_[p]) [N.Separated] [N.IsSmooth]
    (u : sm W ⟶ N) (hu : IsIso (u.bc (algebraMap ℤ_[p] ℚ_[p])))
    {k : Type} [Field k] [CharP k p] [IsAlgClosed k] (f : ℤ_[p] →+* k) :
    Surjective (u.app f) := by
  let j : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
  let i := (WittVector.map j).comp (WittVector.equiv p).symm.toRingHom
  have hi : Injective i :=
    (WittVector.map_injective j j.injective).comp (WittVector.equiv p).symm.injective
  let g : WittVector p k →+* k := WittVector.constantCoeff
  have hg : Surjective g := fun x => ⟨WittVector.teichmuller p x, rfl⟩
  have hp : Irreducible (p : WittVector p k) := WittVector.irreducible p
  rw [unique f (g.comp i)]
  intro x
  obtain ⟨y, hy⟩ := red (N.bc i) p hp.maximalIdeal_eq.symm g hg x
  have : CharZero (WittVector p k) :=
    ⟨fun _ _ h => Nat.cast_injective (hi (by simpa using h))⟩
  obtain ⟨z, rfl⟩ := onto d _ W e N u hu Fact.out hp i hi y
  exact ⟨(sm W).map g rfl z, (u.naturality ..).trans hy⟩

lemma connected
    (W : WeierstrassCurve ℤ_[p]) (e : W = model d ℤ_[p])
    (N : GS ℤ_[p]) [N.Separated] [N.IsSmooth]
    (u : sm W ⟶ N) (hu : IsIso (u.bc (algebraMap ℤ_[p] ℚ_[p]))) :
    (N.bc (residue ℤ_[p])).GeomConnected := by
  let v := u.bc (residue ℤ_[p])
  have : AlgebraicGeometry.Surjective v.scheme.left := by
    apply Sch.surjective_of_ac v.space
    intro k _ _ f
    have := CharP.of_ringHom_of_ne_zero (f.comp PadicInt.residueField.symm.toRingHom) p
      (Fact.out : p.Prime).ne_zero
    exact onto_special d W e N u hu (f.comp (residue ℤ_[p]))
  exact GS.GeomConnected.of_surj v

set_option backward.isDefEq.respectTransparency false in
lemma conn_local (V : WeierstrassCurve ℚ_[p]) [V.IsElliptic] (e : V = model d ℚ_[p]) :
    (ec V).toAV.special.GeomConnected := by
  let W := model d (LocalInt ℚ_[p])
  let i := algebraMap (LocalInt ℚ_[p]) ℚ_[p]
  have eq : V = W.map i := e.trans (map_model ..).symm
  clear e
  subst V
  let A := (ec (W.map i)).toAV
  obtain ⟨u, he⟩ := (A.localNeron_spec.ump_gs (sm W) inferInstance).2
    (upgrade (W.map i)).hom
  have : IsIso (u.bc i ≫ A.localNeron.generic) := by
    dsimp only at he
    rw [he]
    exact Iso.isIso_hom _
  have hu := IsIso.of_isIso_comp_right (u.bc i) A.localNeron.generic
  exact @connected d p _ W rfl A.localNeron.scheme
    (inferInstanceAs A.localNeron.scheme.Separated) (inferInstanceAs A.localNeron.scheme.IsSmooth)
    u hu

end Smooth

open Common

theorem connected (d : ℤ) (p : Nat.Primes) :
    ((C d).locAV (ratPlace p)).special.GeomConnected :=
  Smooth.conn_local d ((model d ℚ).map (algebraMap ℚ ℚ_[p])) (map_model ..)

public theorem kills (d : ℤ) : (C d).KillsComponents 1 := by
  intro p
  change ((C d).locAV (ratPlace p)).special.Kills 1
  have := connected d p
  exact GS.kills_of_geomConnected _

public theorem tamagawa (d : ℤ) (p : Nat.Primes) :
    (C d).tamagawa (ratPlace p) = 1 := by
  have := connected d p
  exact AddSubgroup.index_eq_one.mpr (AddMonoidHom.range_eq_top.mpr
    ((GS.isIso_iff_app _).mp (by infer_instance) _).2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89
