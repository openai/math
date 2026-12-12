module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FormalTransport

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Compatibility of rational specialization with arithmetic
-/

open PowerSeries
open scoped Polynomial

variable {K L : Type} [Field K] [Field L] {Y : Type*}
namespace RationalSpecialization

variable {σ : K →+* L} {z : Y → L} {f g : K⟦X⟧} {b d : Y → L}

lemma pull (h : RationalSpecialization σ z f b) {Z : Type*} (e : Z → Y) :
    RationalSpecialization σ (z ∘ e) f (b ∘ e) := by
  obtain ⟨p,q,hq,hf,hb⟩ := h
  exact ⟨p,q,hq,hf,fun x => hb _⟩

lemma poly (p : K[X]) :
    RationalSpecialization σ z p (fun y => p.eval₂ σ (z y)) :=
  ⟨p,1,by simp,by simp,by simp⟩

lemma s : RationalSpecialization σ z X z := by
  simpa using poly (σ := σ) (z := z) Polynomial.X

lemma constant (a : K) : RationalSpecialization σ z (C a) (fun _ => σ a) := by
  simpa using poly (σ := σ) (z := z) (Polynomial.C a)

lemma zero : RationalSpecialization σ z 0 (fun _ => 0) := by
  simpa using constant (σ := σ) (z := z) 0

lemma one : RationalSpecialization σ z 1 (fun _ => 1) := by
  simpa using constant (σ := σ) (z := z) 1

lemma neg (h : RationalSpecialization σ z f b) : RationalSpecialization σ z (-f) (fun y => -b y) := by
  obtain ⟨p,q,hq,hf,hb⟩ := h
  exact ⟨-p,q,hq, by simp [hf], fun y => ⟨(hb y).1, by simp [(hb y).2]⟩⟩

lemma mul (h : RationalSpecialization σ z f b) (k : RationalSpecialization σ z g d) :
    RationalSpecialization σ z (f*g) (fun y => b y * d y) := by
  obtain ⟨p,q,hq,hf,hb⟩ := h
  obtain ⟨t,r,hr,hg,hd⟩ := k
  refine ⟨p*t,q*r, Polynomial.eval_mul.trans_ne (mul_ne_zero hq hr), ?_, ?_⟩
  · rw [Polynomial.coe_mul, Polynomial.coe_mul, mul_mul_mul_comm, hf, hg]
  · intro y
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_mul, mul_mul_mul_comm, (hb y).2, (hd y).2]
    exact ⟨mul_ne_zero (hb y).1 (hd y).1,rfl⟩

lemma add (h : RationalSpecialization σ z f b) (k : RationalSpecialization σ z g d) :
    RationalSpecialization σ z (f+g) (fun y => b y + d y) := by
  obtain ⟨p,q,hq,hf,hb⟩ := h
  obtain ⟨t,r,hr,hg,hd⟩ := k
  refine ⟨p*r+t*q,q*r, Polynomial.eval_mul.trans_ne (mul_ne_zero hq hr), ?_, ?_⟩
  · rw [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, ← hf, ← hg]
    ring
  · intro y
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul]
    exact ⟨mul_ne_zero (hb y).1 (hd y).1, by rw [← (hb y).2, ← (hd y).2]; ring⟩

lemma sub (h : RationalSpecialization σ z f b) (k : RationalSpecialization σ z g d) :
    RationalSpecialization σ z (f-g) (fun y => b y - d y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma initial (h : RationalSpecialization σ z f b) {y} (hy : z y = 0) :
    σ (constantCoeff f) = b y := by
  obtain ⟨p,q,_,hf,hb⟩ := h
  specialize hb y
  rw [hy, Polynomial.eval₂_at_zero, Polynomial.eval₂_at_zero] at hb
  apply mul_left_cancel₀ hb.1
  rw [hb.2, ← map_mul, ← Polynomial.constantCoeff_coe (φ := p),
    ← Polynomial.constantCoeff_coe (φ := q), ← map_mul, hf]

lemma of_inverse (h : RationalSpecialization σ z f b) (e : f*g = 1) (m : ∀ y, b y * d y = 1) :
    RationalSpecialization σ z g d := by
  obtain ⟨p,q,hq,hf,hb⟩ := h
  refine ⟨q,p,?_,?_,?_⟩
  · rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.constantCoeff_coe,
      ← hf,map_mul, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    exact mul_ne_zero hq ((isUnit_iff_exists_inv.mpr ⟨g,e⟩).map constantCoeff).ne_zero
  · rw [← hf,mul_assoc,e,mul_one]
  · intro y
    rw [← (hb y).2,mul_assoc,m,mul_one]
    exact ⟨mul_ne_zero (hb y).1 (left_ne_zero_of_mul_eq_one (m y)),rfl⟩

lemma vanishes (h : RationalSpecialization σ z f b) (hz : (Set.range z).Infinite) (hzero : ∀ y, b y = 0) :
    f = 0 := by
  obtain ⟨p,q,hq,hf,hb⟩ := h
  have ep : p.map σ = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (hz.mono ?_)
    rintro _ ⟨y,rfl⟩
    change Polynomial.eval _ _ = 0
    rw [Polynomial.eval_map, ← (hb y).2, hzero, mul_zero]
  rw [Polynomial.map_eq_zero] at ep
  rw [ep, Polynomial.coe_zero] at hf
  refine (mul_eq_zero.mp hf).resolve_left ?_
  intro e
  apply hq
  rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.constantCoeff_coe,e,map_zero]

lemma eq (h : RationalSpecialization σ z f b) (k : RationalSpecialization σ z g d)
    (hz : (Set.range z).Infinite) (he : ∀ y, b y = d y) :
    f = g := sub_eq_zero.mp ((h.sub k).vanishes hz (fun y => sub_eq_zero.mpr (he y)))

lemma rescale {a : K} (h : RationalSpecialization σ (fun y => σ a * z y) f b) :
    RationalSpecialization σ z (PowerSeries.rescale a f) b := by
  obtain ⟨p,q,hq,hf,hb⟩ := h
  let t := Polynomial.C a * Polynomial.X
  have eq' : (PowerSeries.rescale a).comp C = C := RingHom.ext fun _ => by
    ext i; cases i <;> simp [RingHom.comp_apply, coeff_rescale, coeff_C]
  have eq (p : K[X]) : PowerSeries.rescale a p = p.comp t := by
    rw [← Polynomial.eval₂_C_X_eq_coe, ← Polynomial.eval₂_C_X_eq_coe,
      Polynomial.hom_eval₂, Polynomial.eval₂_comp, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X, eq', rescale_X]
  refine ⟨p.comp t,q.comp t, by simpa [Polynomial.eval_comp,t] using hq, ?_, ?_⟩
  · rw [← eq, ← eq, ← map_mul, hf]
  · simpa only [t, Polynomial.eval₂_comp, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X]

lemma sum {i : Type*} {F : i → K⟦X⟧} {B : i → Y → L} (h : ∀ j, RationalSpecialization σ z (F j) (B j))
    (s : Finset i) :
    RationalSpecialization σ z (∑ j ∈ s, F j) (fun y => ∑ j ∈ s, B j y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact zero
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih
