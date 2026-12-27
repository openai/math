module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.CubicChart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Addition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Closed

/-! # The good twist at two, and its formal parameter -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Dyad
open Common CategoryTheory Cubic IsLocalRing
open scoped LocalIntAlgebra

abbrev K := ℚ_[2]
abbrev O := LocalInt K

lemma span_two : Ideal.span {(2 : O)} = maximalIdeal O := by
  change Ideal.span {(2 : ℤ_[2])} = maximalIdeal ℤ_[2]
  simp [PadicInt.maximalIdeal_eq_span_p]

lemma two_m : 2 ∈ maximalIdeal O := by
  rw [← span_two]
  exact Ideal.subset_span rfl

def W : WeierstrassCurve O := ⟨0, -11, 1, -242, -333⟩

lemma killed (x : O) : residue O (2*x) = 0 :=
  (residue_eq_zero_iff _).mpr ((maximalIdeal O).mul_mem_right _ two_m)

instance : W.IsElliptic := by
  refine ⟨(residue_ne_zero_iff_isUnit _).mp ?_⟩
  have two : (2 : ResidueField O) = 0 := by simpa [map_ofNat] using killed 1
  suffices residue O W.Δ = 1 from this.trans_ne one_ne_zero
  rw [← WeierstrassCurve.map_Δ]
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, W, map_ofNat, two, show (4:ResidueField O) = 0 by linear_combination 2*two]
  linear_combination -14*two

abbrev E := grp W

variable {A : Type} [CommRing A] [Algebra O A]
variable {B : Type} [CommRing B] [Algebra O B]

local instance : IsNoetherianRing O := inferInstanceAs (IsNoetherianRing ℤ_[2])

lemma complete [Module.Finite O A] :
    IsAdicComplete (Ideal.span {(2 : A)}) A := by
  have : IsAdicComplete (maximalIdeal O) O :=
    inferInstanceAs (IsAdicComplete (maximalIdeal ℤ_[2]) ℤ_[2])
  have e := (IsAdicComplete.map_algebraMap_iff (S := A) ..).mpr
    (Neron.finite_complete (maximalIdeal O) A)
  simpa [← span_two, Ideal.map_span, map_ofNat] using e

variable [IsLocalRing A] [IsLocalRing B]

lemma mem_map [Module.Finite O B] (f : A →ₐ[O] B)
    {x} (hx : x ∈ maximalIdeal A) : f x ∈ maximalIdeal B := by
  have h : f.toRingHom.IsIntegral := RingHom.IsIntegral.tower_top (algebraMap O A) _ (by
    erw [f.comp_algebraMap]
    exact .of_finite (RingHom.finite_algebraMap.mpr inferInstance))
  exact (eq_maximalIdeal (_root_.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal
    _ h (maximalIdeal B))).ge hx

lemma two_mem [Module.Finite O A] : 2 ∈ maximalIdeal A := by
  simpa only [map_ofNat] using mem_map (Algebra.ofId O A) two_m

abbrev reduce : E.pts A →+ E.pt ((residue A).comp (algebraMap O A)) :=
  E.map _ rfl

local notation "Wa" => W.map (algebraMap O A)

/-- The point in the kernel of reduction with parameter t. -/
def Param (t : A) (p : E.pts A) :=
  t ∈ maximalIdeal A ∧ ∃ s ∈ maximalIdeal A, ∃ h,
    p = (Point.near (W := Wa) t s h : E.pts A)

namespace Param
variable {t u : A} {p q : E.pts A}

lemma zero : Param 0 (0 : E.pts A) :=
  ⟨Ideal.zero_mem _, _, Ideal.zero_mem _, _, Point.zero_eq_origin.trans (Point.near_zero _).symm⟩

lemma map [Module.Finite O B] (f : A →ₐ[O] B)
    (h : Param t p) : Param (f t) (E.mapPts f p) := by
  obtain ⟨ht, s, hs, e, rfl⟩ := h
  exact ⟨mem_map f ht, f s, mem_map f hs, _,
    Point.map_near _ (map_triangle W f.comp_algebraMap) _ _ _⟩

private lemma red_iff (t s : A) (h) :
    reduce (Point.near (W := W.map (algebraMap O A)) t s h : E.pts A) = 0 ↔
    t ∈ maximalIdeal A ∧ s ∈ maximalIdeal A := by
  change (Point.near _ _ h).map _ (map_triangle W rfl) = 0 ↔ _
  rw [Point.map_near, Point.zero_eq_origin, ← Point.near_zero, Point.near_eq_near,
    residue_eq_zero_iff, residue_eq_zero_iff]

lemma red (h : Param t p) : reduce p = 0 :=
  let ⟨ht, _, hs, _, hp⟩ := h
  hp ▸ (red_iff ..).mpr ⟨ht, hs⟩

lemma of_red (h : reduce p = 0) : ∃ t, Param t p := by
  obtain ⟨t, s, e, rfl⟩ := (xz_contains W p).mp (by
    rw [← (Plane.xz.chart W).contains_map_local_iff p (residue A) rfl]
    have e : (space W).map (residue A) rfl p = Point.origin _ :=
      h.trans Point.zero_eq_origin
    rw [e]
    exact Plane.xz_contains_origin ..)
  exact ⟨t, ((red_iff ..).mp h).1, s, ((red_iff ..).mp h).2, e, rfl⟩

lemma unique (h : Param t p) (k : Param u p) : t = u :=
  let ⟨_, _, _, _, h⟩ := h
  let ⟨_, _, _, _, k⟩ := k
  (Point.near_eq_near.mp (h.symm.trans k)).1

lemma add (h : Param t p) (k : Param u q) : ∃ v, Param v (p+q) :=
  of_red (by rw [map_add, h.red, k.red, add_zero])

private def slope (t s r : A) :=
  1 + (s+r) + 11*t^2 + 242*t*(s+r) + 333*(s^2+s*r+r^2)

omit [IsLocalRing A] in
private lemma slope_diff (t s r : A) :
    s*Point.factor Wa t s - r*Point.factor Wa t r = (s-r)*slope t s r := by
  simp [Point.factor, W, slope, map_ofNat]
  ring

lemma determines (h : Param t p) (k : Param t q) : p = q := by
  obtain ⟨ht, s, hs, e, rfl⟩ := h
  obtain ⟨-, r, hr, d, rfl⟩ := k
  have m : IsUnit (slope t s r) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simp [slope, (residue_eq_zero_iff _).mpr ht, (residue_eq_zero_iff _).mpr hs,
      (residue_eq_zero_iff _).mpr hr]
  refine Point.near_eq_near.mpr ⟨rfl, sub_eq_zero.mp (m.mul_left_inj.mp ?_)⟩
  rw [zero_mul, ← slope_diff, e, d, sub_self]

end Param

variable [Module.Finite O A]

omit [IsLocalRing A] in
lemma fixed (g : A → A) (h : ∀ x y, 2*(x-y) ∣ g x-g y) : ∃ x, g x = x := by
  let I := Ideal.span {(2:A)}
  have e (x y : A) (n : ℕ) :
      x ≡ y [SMOD (I ^ n • ⊤ : Ideal A)] ↔ 2^n ∣ x-y := by
    simp [SModEq.sub_mem, I, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  let xs := fun n => g^[n] 0
  have next n : xs (n+1) = g (xs n) := Function.iterate_succ_apply' ..
  have coh {m n : ℕ} (hm : m ≤ n) : 2^m ∣ xs m - xs n := by
    induction m generalizing n with
    | zero => simp
    | succ m ih =>
      cases n with
      | zero => omega
      | succ n =>
        rw [next, next, pow_succ']
        exact dvd_trans (mul_dvd_mul_left _ (ih (n := n) (by omega))) (h _ _)

  have : IsAdicComplete I A := complete
  obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := I) xs (fun le => (e ..).mpr (coh le))
  refine ⟨x, (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    refine SModEq.trans (y := xs (n+1)) ?_ (hx _)
    rw [e, next, pow_succ']
    exact dvd_trans (mul_dvd_mul_left _ ((e ..).mp (hx n).symm)) (h _ _)

/- Solve the chart via contraction in s/2 when 2 | t². -/
lemma form (t : A) (h : 2 ∣ t^2) : ∃ p, Param t p := by
  obtain ⟨b, hb⟩ := h
  let g z := b*t + z - z * Point.factor (W.map (algebraMap O A)) t (2*z)
  obtain ⟨z, hz⟩ := fixed g (by
    intro x y
    refine ⟨-((x+y) + 11*b + 242*t*(x+y) + 333*2*(x^2+x*y+y^2)), ?_⟩
    simp [g, Point.factor, W, map_ofNat, hb]
    ring)
  have e : 2*z * Point.factor (W.map (algebraMap O A)) t (2*z) = t^3 := by
    unfold g at hz; linear_combination -2*hz - t*hb
  have ht : t ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff]
    apply sq_eq_zero_iff.mp
    rw [← map_pow, hb, map_mul, (residue_eq_zero_iff 2).mpr two_mem, zero_mul]
  exact ⟨_, ht, 2*z, (maximalIdeal A).mul_mem_right _ two_mem, e, rfl⟩

section Flip
open WeierstrassCurve

private def flip : VariableChange O := ⟨-1, 0, 0, -1⟩

private lemma flip_ok : flip • W = W := by
  ext : 1 <;> simp [W, flip, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆] <;> ring

private lemma flip_field {L : Type} [Field L] (f : O →+* L) (p : E.pt f) :
    (Change.hom flip flip_ok).app f p = -p := by
  classical
  rcases aff_or_zero W f p with ⟨x, y, h, rfl⟩ | rfl
  · rw [Change.hom_aff]
    apply (ofPt W f).symm.injective
    rw [map_neg, ofPt_symm_aff, ofPt_symm_aff]
    unfold Affine.Point.mk
    rw [Affine.Point.neg_some]
    simp [Affine.negY, Change.xNew, Change.yNew, flip, W]
    ring
  · simp

open AlgebraicGeometry

omit [IsLocalRing A] [Module.Finite O A] in
private lemma flip_eq (p : E.pts A) :
    (Change.hom flip flip_ok).app _ p = -p := by
  have := (space_good W).1
  have : Smooth (space W).scheme.hom := SmoothOfRelativeDimension.smooth 1 _
  have := (space_good W).2
  have := domain_total (space W)
  let u := Change.morphism flip flip_ok
  let v : space W ⟶ space W :=
    ⟨fun f x => (Neg.neg (α := E.pt f) x),
      fun i h x => (map_neg (G := E.pt _) (H := E.pt _) (E.map i h) x).symm⟩
  have e : u = v := Sch.hom_ext_eta (flip_field _ _)
  exact congr($(e).app _ p)

omit [Module.Finite O A]

lemma tiny (t : A) (ht : t^3 = 0) :
    ∃ h, Param t (Point.near (W := W.map (algebraMap O A)) t 0 h : E.pts A) := by
  refine ⟨by rw [zero_mul, ht], ?_, 0, Ideal.zero_mem _, _, rfl⟩
  rw [← residue_eq_zero_iff]
  by_contra h
  apply pow_ne_zero 3 h
  rw [← map_pow, ht, map_zero]

lemma Param.neg {t : A} {p} (h : Param t p) (ht : t^3 = 0) :
    Param (-t) (-p) := by
  obtain ⟨a, ha⟩ := tiny t ht
  obtain ⟨b, hb⟩ := tiny (-t) (by linear_combination -ht)
  suffices -p = Point.near (-t) 0 b by rwa [this]
  rw [h.determines ha, ← flip_eq]
  apply Point.ext
  apply (Change.act_coords _ (Change.map_eq _ _ flip_ok) _ (Point.coords_near t 0 a)).unique
  convert (Point.coords_near _ _ b).smul (isUnit_one.neg) using 1
  ext i
  fin_cases i <;> simp [flip, Change.triple]
  ring
end Flip

lemma odd_special {k : Type} [Field k] (f : O →+* k) (e : (2:k) = 0)
    (p : E.pt f) (h : p+p = 0) : p = 0 := by
  rcases aff_or_zero W f p with ⟨x, y, t, rfl⟩ | h
  · have e' : (-1:k) = 1 := by linear_combination -e
    have h' := eq_neg_of_add_eq_zero_left h
    rw [← flip_field, Change.hom_aff, aff_eq_aff] at h'
    simp [Change.xNew, Change.yNew, flip, e'] at h'
  · exact h

lemma half_mod [Finite (ResidueField A)] (p : E.pts A) :
    ∃ q : E.pts A, reduce (p - (q+q)) = 0 := by
  let f := (residue A).comp (algebraMap O A)
  have : Finite (E.pt f) := by
    classical
    let (X : Type) [Finite X] : Finite (WithZero X) := inferInstanceAs (Finite (Option X))
    exact Finite.of_equiv _ ((W.map f).toAffine.nonsingularPointEquiv.symm.trans
      (ofPt W f).toEquiv)
  have e : (2 : ResidueField A) = 0 := by
    simpa [map_ofNat] using (residue_eq_zero_iff (2 : A)).mpr two_mem
  let G : AddSubgroup (E.pt f) := reduce.range
  have h : Function.Injective fun a : G => a+a := by
    intro a b h
    exact sub_eq_zero.mp (Subtype.ext (odd_special f e _ (congrArg Subtype.val
      ((add_sub_add_comm ..).symm.trans (sub_eq_zero.mpr h)))))
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective h ⟨_, p, rfl⟩
  obtain ⟨q, hq⟩ := a.property
  exact ⟨q, by rw [map_sub, map_add, hq]; exact sub_eq_zero.mpr (congrArg Subtype.val ha.symm)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Dyad
