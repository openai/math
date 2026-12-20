module

public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Along
import OAI.NumberTheory.BSD.RADCOM.C13.RatConvex
import Mathlib.Algebra.Polynomial.Roots

/-!
# Extrapolation from midpoint identities

`sample_interp`: Given an upper domain (closed under positive rational steps along
a finite frame of vectors), produce finitely many nodes and polynomials. For **any**
function midpoint-affine in those directions, summing these polynomials with weights
the function values at the nodes gives a polynomial interpolating the function
and depending only on the given domain projection.

No openness or convexity condition. Frame can be redundant.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul

variable {X Y : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

namespace Poly

/-- Dependence via a linear map (constant on its fibers). -/
@[expose] def Depends (p : Poly X) (L : X →L[ℝ] Y) : Prop :=
  ∀ ⦃x y⦄, L x = L y → p x = p y

variable {p q : Poly X} {L : X →L[ℝ] Y}

namespace Depends

theorem algebraMap (r : ℝ) : (algebraMap _ _ r : Poly X).Depends L := by
  intro x y _
  simp

theorem zero : (0 : Poly X).Depends L := by intro x y _; simp
theorem one : (1 : Poly X).Depends L := by intro x y _; simp

theorem add (h : p.Depends L) (k : q.Depends L) : (p + q).Depends L := by
  intro x y e
  simp [h e, k e]

theorem neg (h : p.Depends L) : (-p).Depends L := by
  intro x y e
  simp [h e]

theorem sub (h : p.Depends L) (k : q.Depends L) : (p - q).Depends L := by
  intro x y e
  simp [h e, k e]

theorem mul (h : p.Depends L) (k : q.Depends L) : (p * q).Depends L := by
  intro x y e
  simp [h e, k e]

theorem smul (h : p.Depends L) (r : ℝ) : (r • p).Depends L := by
  intro x y e
  simp [h e]

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Poly X}
    (h : ∀ i ∈ s, (f i).Depends L) : (∑ i ∈ s, f i).Depends L := by
  intro x y e
  rw [sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun i hi => h i hi e

theorem prod {ι : Type*} {s : Finset ι} {f : ι → Poly X}
    (h : ∀ i ∈ s, (f i).Depends L) : (∏ i ∈ s, f i).Depends L := by
  intro x y e
  rw [prod_apply, prod_apply]
  exact Finset.prod_congr rfl fun i hi => h i hi e

theorem op (h : p.Depends L) (A : DiffOp X) : (A • p).Depends L := by
  intro x y e
  have hs : shift x p = shift y p := by
    ext
    rw [shift_apply, shift_apply]
    exact h (by rw [map_add, map_add, e])
  rw [← zero_add x, ← zero_add y, ← shift_apply, ← shift_apply, ← smul_shift, ← smul_shift, hs]

theorem shift (h : p.Depends L) (x : X) : (shift x p).Depends L := by
  intro y z e
  rw [shift_apply, shift_apply]
  exact h (by rw [map_add, map_add, e])

theorem d_eq (h : p.Depends L) {x y : X} (e : L x = L y) : d x • p = d y • p := by
  rw [← sub_eq_zero, ← sub_smul, ← map_sub, d_eq_zero_iff]
  intro z
  exact h (by rw [map_add, map_sub, e, sub_self, add_zero])

theorem along (h : p.Depends L) {x y : X} (e : L x = L y) (hy : p.Along y) : p.Along x := by
  rw [Along, pow_two, mul_smul, h.d_eq e, (h.op _).d_eq e, ← mul_smul, ← pow_two, hy.sq]

end Depends

theorem depends_aff (L : X →L[ℝ] Y) (y : Y) (p : Poly Y) : (aff L y p).Depends L := by
  intro x z e
  rw [aff_apply, aff_apply, e]

theorem depends_comp (L : X →L[ℝ] Y) (p : Poly Y) : (comp L p).Depends L := by
  rw [comp_eq_aff]
  exact depends_aff ..

end Poly

/-- Closed under positive rational increments along v. -/
@[expose] def RayUpper (D : Set X) (v : X) : Prop :=
  ∀ ⦃x⦄, x ∈ D → ∀ ⦃t : ℚ⦄, 0 ≤ t → x + (t : ℝ) • v ∈ D

variable {D : Set X}

theorem RayUpper.add {v x : X} (h : RayUpper D v) (hx : x ∈ D) : x + v ∈ D := by
  simpa using h hx zero_le_one

theorem RayUpper.nat {v x : X} (h : RayUpper D v) (hx : x ∈ D) (n : ℕ) :
    x + (n : ℝ) • v ∈ D := by
  simpa using h hx (Nat.cast_nonneg n)

namespace Poly

variable {ι : Type*} {p q : Poly X}

/-- Equality on D propagates along any finite linear combination of upper rays. -/
theorem eval_eq_of_eqOn_ray_sum {s : Finset ι} {v : ι → X}
    (hu : ∀ i ∈ s, RayUpper D (v i))
    (h : Set.EqOn p q D)
    {x : X} (hx : x ∈ D) (t : ι → ℝ) :
    p (x + ∑ i ∈ s, t i • v i) = q (x + ∑ i ∈ s, t i • v i) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simpa using h hx
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← add_assoc, add_right_comm x,
      ← eval_line, ← eval_line]
    congr 1
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨n, rfl⟩
    rw [Set.mem_ofPred_eq, eval_line, eval_line, add_right_comm x]
    exact ih (fun j hj => hu _ (Finset.mem_insert_of_mem hj))
      ((hu i (Finset.mem_insert_self ..)).nat hx n)

/-- Uniqueness on an upper domain. -/
theorem ext_ray [Fintype ι] (hne : D.Nonempty) {P : X →L[ℝ] X}
    (hP : ∀ x, P (P x) = P x)
    {v : ι → X}
    (hu : ∀ i, RayUpper D (v i))
    (hspan : ∀ x, ∃ t : ι → ℝ, P x = ∑ i, t i • v i)
    (hp : p.Depends P) (hq : q.Depends P)
    (h : Set.EqOn p q D) : p = q := by
  obtain ⟨x0, hx0⟩ := hne
  ext x
  have e : P x = P (x0 + P (x - x0)) := by
    rw [map_add, hP, map_sub, add_sub_cancel]
  obtain ⟨t, ht⟩ := hspan (x - x0)
  rw [hp e, hq e, ht]
  exact eval_eq_of_eqOn_ray_sum (fun i _ => hu i) h hx0 _

end Poly

/-- Midpoint affinity condition in ray direction v. -/
@[expose] def RayMid (D : Set X) (f : X → ℝ) (v : X) : Prop :=
  ∀ ⦃x⦄, x ∈ D → ∀ ⦃t : ℚ⦄, 0 < t →
    f (x + (t : ℝ) • v) + f (x + (t : ℝ) • v) =
      f x + f (x + (t : ℝ) • v + (t : ℝ) • v)

theorem RayMid.eval_add {f : X → ℝ} {v : X}
    (h : RayMid D f v) (hu : RayUpper D v) {x : X} (hx : x ∈ D)
    {t : ℝ} (ht : ∃ r : ℚ, t = (r : ℝ)) (hy : x + t • v ∈ D) :
    f (x + t • v) = f x * (1 - t) + f (x + v) * t := by
  obtain ⟨r, rfl⟩ := ht
  let g := fun s : ℚ => f (x + (s : ℝ) • v)
  have hm : MidAffine (min 0 r) g := by
    intro s u hs hpos
    have hd : x + (s : ℝ) • v ∈ D := by
      rcases min_le_iff.mp hs with hs | hs
      · exact hu hx hs
      · have := hu hy (sub_nonneg.mpr hs)
        rwa [Rat.cast_sub, add_assoc, ← add_smul, add_sub_cancel] at this
    simpa only [g, Rat.cast_add, add_smul, ← add_assoc] using h hd hpos
  have hh := hm.eq_zero (min_le_left ..) (min_le_right ..)
  simp only [g, Rat.cast_zero, Rat.cast_one, zero_smul, add_zero, one_smul] at hh
  rw [hh]
  ring

theorem Poly.Along.rayMid {p : Poly X} {v : X} (h : p.Along v) (D : Set X) :
    RayMid D p v := by
  intro x _ t _
  rw [add_assoc, ← add_smul, h.eval_add_smul, h.eval_add_smul]
  ring

private theorem sample_aux {ι : Type*} {s : Finset ι} {v : ι → X}
    (hu : ∀ i ∈ s, RayUpper D (v i))
    (c : ι → Poly X) :
    ∃ (J : Type) (_ : Fintype J) (a : J → X) (w : J → Poly X),
    (∀ x ∈ D, ∀ j, x + a j ∈ D) ∧
    ∀ (f : X → ℝ), (∀ i ∈ s, RayMid D f (v i)) →
    ∀ z, (∀ i ∈ s, ∃ r : ℚ, c i z = (r : ℝ)) →
    ∀ x ∈ D, x + (∑ i ∈ s, c i z • v i) ∈ D →
      f (x + ∑ i ∈ s, c i z • v i) = ∑ j, f (x + a j) * w j z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Unit, inferInstance, fun _ => 0, fun _ => 1, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨J, hJ, a, w, ha, ih⟩ := ih fun j hj => hu _ (Finset.mem_insert_of_mem hj)
    have hui := hu i (Finset.mem_insert_self ..)
    refine ⟨J ⊕ J, inferInstance,
      Sum.elim a (fun j => v i + a j),
      Sum.elim (fun j => w j * (1 - c i)) (fun j => w j * c i),
      ?_, ?_⟩
    · rintro x hx (j | j)
      · exact ha x hx j
      · simpa [add_assoc] using ha _ (hui.add hx) j
    intro f hf z hz x hx hy
    specialize ih f (fun j hj => hf _ (Finset.mem_insert_of_mem hj)) z
      (fun j hj => hz _ (Finset.mem_insert_of_mem hj))
    have hfi := hf i (Finset.mem_insert_self ..)
    have hzi := hz i (Finset.mem_insert_self ..)
    rw [Finset.sum_insert hi, ← add_assoc] at hy ⊢
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Poly.mul_apply, Poly.one_apply, Poly.sub_apply]
    obtain ⟨r, hr⟩ := hzi
    rcases le_total 0 r with hpos | hneg
    · -- Move base forward, interpolate there
      have hxx : x + c i z • v i ∈ D := by rw [hr]; exact hui hx hpos
      rw [ih _ hxx hy, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hh := ha _ hxx j
      rw [add_right_comm] at hh ⊢
      rw [hfi.eval_add hui (ha _ hx j) ⟨r, hr⟩ hh, add_right_comm x (a j) (v i), add_assoc]
      ring
    · -- Move target forward, interpolate back
      rw [add_right_comm] at hy ⊢
      have hy₀ := hui hy (neg_nonneg.mpr hneg)
      rw [Rat.cast_neg, ← hr, neg_smul, add_neg_cancel_right] at hy₀
      have hy₁ := hui.add hy₀
      rw [add_right_comm] at hy₁
      rw [hfi.eval_add hui hy₀ ⟨r, hr⟩ hy, ih _ hx hy₀, add_right_comm,
        ih _ (hui.add hx) hy₁]
      simp only [Finset.sum_mul, add_assoc, mul_assoc]

open Poly

/-- Interpolation weights for a domain with a frame and rational coordinates.

Use `Poly.ext_ray` for uniqueness if P is idempotent and the frame spans its range. -/
theorem sample_interp {ι : Type*} [Fintype ι] (hne : D.Nonempty)
    {P : X →L[ℝ] X} (hP : ∀ x ∈ D, P x = x)
    {v : ι → X}
    (hu : ∀ i, RayUpper D (v i))
    (c : ι → X →L[ℝ] ℝ)
    (hspan : ∀ x ∈ D, x = ∑ i, c i x • v i)
    (hrat : ∀ x ∈ D, ∀ i, ∃ r : ℚ, c i x = (r : ℝ)) :
    ∃ (J : Type) (_ : Fintype J) (a : J → X) (w : J → Poly X),
    (∀ j, a j ∈ D) ∧ (∀ j, (w j).Depends P) ∧
    ∀ f : X → ℝ, (∀ i, RayMid D f (v i)) →
      Set.EqOn (∑ j, f (a j) • w j : Poly X) f D := by
  obtain ⟨J, hJ, a, w, ha, hw⟩ :=
    sample_aux (s := Finset.univ) (fun i _ => hu i) (fun i => lin (c i))
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨J, hJ, fun j => x₀ + a j, fun j => aff P (-x₀) (w j),
    ha x₀ hx₀, fun j => depends_aff .., ?_⟩
  intro f hf x hx
  have hs : x₀ + (∑ i, lin (c i) (-x₀ + x) • v i) = x := by
    simp only [lin_apply, map_add, map_neg, add_smul, neg_smul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← hspan x₀ hx₀, ← hspan x hx, add_neg_cancel_left]
  simp only [Poly.sum_apply, Poly.smul_apply, aff_apply, hP x hx]
  rw [← hw f (fun i _ => hf i) (-x₀ + x) _ x₀ hx₀ (by rwa [hs]), hs]
  intro i _
  obtain ⟨s, hs⟩ := hrat x₀ hx₀ i
  obtain ⟨r, hr⟩ := hrat x hx i
  exact ⟨-s + r, by simp [hs, hr]⟩

theorem RayMid.along {v : X} {f : X → ℝ}
    (h : RayMid D f v) (hu : RayUpper D v)
    {p : Poly X} {L : X →L[ℝ] Y}
    (hp : p.Depends L) (he : Set.EqOn p f D)
    (hext : ∀ p q : Poly X, p.Depends L → q.Depends L → Set.EqOn p q D → p = q) :
    p.Along v := by
  have hh : shift v (shift v p) - shift v p = shift v p - p := by
    apply hext _ _ (((hp.shift v).shift v).sub (hp.shift v)) ((hp.shift v).sub hp)
    intro x hx
    rw [Poly.sub_apply, Poly.sub_apply, shift_apply, shift_apply, shift_apply,
      he hx, he (hu.add hx), he (hu.add (hu.add hx)), sub_eq_sub_iff_add_eq_add,
      add_comm _ (f x)]
    simpa using (h hx zero_lt_one).symm
  exact along_iff.mpr fun x => by simpa using DFunLike.congr_fun hh x

end OAI.NumberTheory.BSD.RADCOM.Eul
