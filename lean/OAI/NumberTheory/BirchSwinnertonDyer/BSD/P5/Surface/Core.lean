module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Basic
public import Mathlib.NumberTheory.NumberField.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface
open Common

section Form

variable {R S : Type} [CommRing R] [CommRing S]

def form (u v : R) : WeierstrassCurve R :=
  ⟨0, -(u+v), 0, u*v, 0⟩

variable (u v : R)

theorem map_form (i : R →+* S) :
    (form u v).map i = form (i u) (i v) := by
  simp [form, WeierstrassCurve.map]

theorem equation_form (x y : R) :
    (form u v).toAffine.Equation x y ↔ y^2 = x*(x-u)*(x-v) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [form]
  ring_nf

theorem delta_form :
    (form u v).Δ = 16*u^2*v^2*(u-v)^2 := by
  simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, form]
  ring

end Form

structure Roots (K : Type) [Field K] where
  W : WeierstrassCurve K
  u : K
  v : K
  form_eq : W = form u v
  u_ne : u ≠ 0
  v_ne : v ≠ 0
  apart : u ≠ v

namespace Roots

variable {K L : Type} [Field K] [Field L]
variable (r : Roots K)

theorem equation (x y : K) :
    r.W.toAffine.Equation x y ↔ y^2 = x*(x-r.u)*(x-r.v) := by
  rw [r.form_eq, equation_form]

theorem delta : r.W.Δ = 16*r.u^2*r.v^2*(r.u-r.v)^2 := by
  rw [r.form_eq, delta_form]

def map (i : K →+* L) : Roots L where
  W := r.W.map i
  u := i r.u
  v := i r.v
  form_eq := by rw [r.form_eq, map_form]
  u_ne := (map_ne_zero i).mpr r.u_ne
  v_ne := (map_ne_zero i).mpr r.v_ne
  apart := i.injective.ne r.apart

variable [CharZero K]

instance : r.W.IsElliptic := by
  refine ⟨?_⟩
  rw [delta, isUnit_iff_ne_zero]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) <| pow_ne_zero _ r.u_ne) <| pow_ne_zero _ r.v_ne)
    (pow_ne_zero _ <| sub_ne_zero.mpr r.apart)

/-- Elliptic curve from this Weierstrass curve. -/
@[instance_reducible] def E : EC K :=
  Cubic.ec r.W

theorem bc_E (i : K →+* L) [CharZero L] :
    r.E.toAV.bc i = (r.map i).E.toAV := rfl

omit [CharZero K] in
theorem map_equation (i : K →+* L) (x y : L) :
    (r.W.map i).toAffine.Equation x y ↔ y^2 = x*(x-i r.u)*(x-i r.v) :=
  (r.map i).equation x y


variable (i : K →+* L)

def T0 : r.E.pt i :=
  Cubic.aff r.W i 0 0 <| by rw [map_equation]; ring

def Tu : r.E.pt i :=
  Cubic.aff r.W i (i r.u) 0 <| by rw [map_equation]; ring

def Tv : r.E.pt i :=
  Cubic.aff r.W i (i r.v) 0 <| by rw [map_equation]; ring

variable {i} {M : Type} [Field M] {j : K →+* M}

theorem map_T0 (f : L →+* M) (h : f.comp i = j) :
    r.E.map f h (r.T0 i) = r.T0 j := by
  change (Cubic.grp r.W).map f h _ = _
  simp [T0]

theorem map_Tu (f : L →+* M) (h : f.comp i = j) :
    r.E.map f h (r.Tu i) = r.Tu j := by
  change (Cubic.grp r.W).map f h _ = _
  subst j
  simp [Tu]

theorem map_Tv (f : L →+* M) (h : f.comp i = j) :
    r.E.map f h (r.Tv i) = r.Tv j := by
  change (Cubic.grp r.W).map f h _ = _
  subst j
  simp [Tv]

variable (i) [CharZero L]

open WeierstrassCurve.Affine in
theorem two_aff (x y : L) (h) :
    2 • Cubic.aff r.W i x y h = 0 ↔ y = 0 := by
  classical
  rw [two_smul, add_eq_zero_iff_neg_eq,
    ← (Cubic.ofPt r.W i).symm.injective.eq_iff, map_neg, Cubic.ofPt_symm_aff]
  rw [Point.mk, Point.neg_some, Point.some.injEq]
  rw [r.form_eq, map_form]
  simp [negY, form, neg_eq_self]

theorem two (P : r.E.pt i) :
    2 • P = 0 ↔ P = 0 ∨ P = r.T0 i ∨ P = r.Tu i ∨ P = r.Tv i := by
  constructor
  · intro h
    rcases Cubic.aff_or_zero r.W i P with ⟨x, y, hxy, rfl⟩ | h'
    · obtain rfl : y = 0 := (r.two_aff ..).mp h
      have h' := ((r.map_equation ..).mp hxy).symm
      rw [zero_pow (by decide), mul_eq_zero, mul_eq_zero,
        sub_eq_zero, sub_eq_zero] at h'
      rcases h' with (rfl|rfl)|rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
    · exact .inl h'
  · rintro (rfl|rfl|rfl|rfl)
    · exact smul_zero _
    all_goals exact (r.two_aff ..).mpr rfl

theorem lift_two {j : K →+* M} (f : M →+* L) (h : f.comp j = i)
    [CharZero M] (P : r.E.pt i) (hP : 2 • P = 0) :
    ∃ Q : r.E.pt j, 2 • Q = 0 ∧ r.E.map f h Q = P := by
  rcases (r.two ..).mp hP with rfl|rfl|rfl|rfl
  · exact ⟨0, smul_zero _, map_zero _⟩
  · exact ⟨_, (r.two_aff ..).mpr rfl, map_T0 r f h⟩
  · exact ⟨_, (r.two_aff ..).mpr rfl, map_Tu r f h⟩
  · exact ⟨_, (r.two_aff ..).mpr rfl, map_Tv r f h⟩

theorem card_two :
    Nat.card {P : r.E.pt i // 2 • P = 0} = 4 := by
  classical
  let f : Finset ((Cubic.grp r.W).pt i) := {r.Tv i, r.Tu i, r.T0 i, 0}
  have hf : (fun P : r.E.pt i => 2 • P = 0) = (· ∈ f) := by
    funext P
    rw [two]; simp [f]; tauto
  rw [hf]
  change Nat.card ↥f = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  unfold f
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp [Tv, Tu, T0, i.injective.ne r.apart.symm, r.v_ne, r.u_ne]

end Roots

structure BaseField (K : Type) [Field K] [NumberField K] where
  b : K
  eqn : b ^ 2 = 1 - 2*b
  degree : Module.finrank ℚ K = 2

variable {K : Type} [Field K] [NumberField K] (s : BaseField K)

namespace BaseField

theorem b_ne_zero : s.b ≠ 0 := by
  intro h
  have := s.eqn
  rw [h] at this
  norm_num at this

theorem b_ne_one : s.b ≠ 1 := by
  intro h
  have := s.eqn
  rw [h] at this
  norm_num at this

def er : Roots K :=
  ⟨form 1 s.b, 1, s.b, rfl, one_ne_zero, s.b_ne_zero, Ne.symm s.b_ne_one⟩

def dr : Roots K :=
  ⟨form s.b (s.b^2), s.b, s.b^2, rfl, s.b_ne_zero, pow_ne_zero _ s.b_ne_zero, fun h =>
    s.b_ne_one (mul_left_cancel₀ s.b_ne_zero (by rw [mul_one, ← pow_two, ← h]))⟩

def emr (M : Type) [Field M] [Algebra K M] : Roots M :=
  s.er.map (algebraMap K M)

abbrev E : EC K := s.er.E

abbrev D : EC K := s.dr.E

abbrev EM (M : Type) [Field M] [Algebra K M] [CharZero M] : EC M :=
  (s.emr M).E

end BaseField

structure Intersection (s : BaseField K) (M : Type) [Field M] [Algebra K M] where
  α : M
  eqn : α*(α-1)*(α-algebraMap K M s.b) = (algebraMap K M s.b)^4
  degree : Module.finrank K M = 3

variable {s} {M : Type} [Field M] [Algebra K M]

def Intersection.P (t : Intersection s M) : s.E.pts M :=
  Cubic.aff s.er.W (algebraMap K M) t.α ((algebraMap K M s.b)^2) <| by
    rw [s.er.map_equation]; change _ = _ * (_ - algebraMap _ _ 1) * (_ - algebraMap _ _ s.b)
    rw [map_one, t.eqn]; ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Surface
