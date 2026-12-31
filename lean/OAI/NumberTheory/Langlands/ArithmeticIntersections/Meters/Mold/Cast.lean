module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rail
import OAI.ArithmeticGeometry.Langlands.RectangleRegularity
import OAI.NumberTheory.Langlands.Digit.DA.Cyclic

/-!
# Casting a capacity model as an additive rail
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit Measurements
namespace Mold

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p

lemma factor {U V W : Type*} [AddCommGroup U] [Module A U]
    [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    (f : U →ₗ[A] V) (g : U →ₗ[A] W)
    (hf : Function.Surjective f) (hk : ∀ x, f x = 0 → g x = 0) :
    ∃ h : V →ₗ[A] W, ∀ x, h (f x) = g x := by
  choose s hs using fun y => hf y
  have h (x) : g (s (f x)) = g x := by
    rw [← sub_eq_zero, ← map_sub]
    exact hk _ (by rw [map_sub,hs,sub_self])
  exact ⟨{ toFun := fun y => g (s y)
           map_add' := by
            rintro y z
            obtain ⟨x,rfl⟩ := hf y
            obtain ⟨w,rfl⟩ := hf z
            rw [← map_add,h,h,h,map_add]
           map_smul' := by
            rintro a y
            obtain ⟨x,rfl⟩ := hf y
            rw [← map_smul,h,h,map_smul]; rfl }, h⟩

lemma repair {k j : ℕ} {a : ℚ} {y : A}
    (h : (p : A)^k * y ∈ boxRect p j a) :
    ∃ y' : A, y - y' ∈ boxRect p j a ∧ (p : A)^j ∣ (p : A)^k * y' := by
  rcases le_total j k with lt | gt
  · exact ⟨y, by simp, dvd_mul_of_dvd_left (pow_dvd_pow _ lt) _⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le gt
  have mem := (boxRect_mul_pow_mem p k n a y).mp h
  obtain ⟨r,s,rfl⟩ := Ideal.mem_span_pair.mp mem
  refine ⟨(p : A)^n * r, ?_,by rw [pow_add,← mul_assoc]; exact dvd_mul_right _ _⟩
  convert Ideal.mul_mem_left _ s (boxRect_bracket p (k+n) a) using 1
  ring

variable {D : Type} [AddCommGroup D] {X : Type} [Finite X]

/-- Presentation of a free digit group in coordinates modulo a `p`-power. -/
structure Casting (q : (X → A) →ₗ[A] DA p D) (k : ℕ) : Prop where
  onto : Function.Surjective q
  ker z : q z = 0 ↔ ∃ z', z = (p : A)^k • z'

open Measurements.Reading

variable {q : (X → AinfC p) →ₗ[AinfC p] DA p D} {k : ℕ} {a : ℚ}

lemma pin (bq : Casting q k) (j : ℕ) (y : X → A)
    (h : ∀ z, q z = 0 → z ∈ (digit j y).ball ((a : ℝ) * Real.log p)) :
    ∃ r : Row p D, ∀ (z : X → A) (d : ℝ), d ≤ (a : ℝ) * Real.log p →
      (z ∈ (digit j y).ball d ↔ inc p _ (r.f (q z)) ∈ shift d (std p _)) := by
  classical
  have hz (x : X) := (mem_digit_rat a).mp
    (h _ ((bq.ker _).mpr ⟨Pi.single x 1,rfl⟩))
  simp only [map_smul, combine_single, one_smul] at hz
  choose y' err kills using fun x => repair (hz x)
  let lin := (DA.ofCoeff p j).comp (combine p y')
  have e : (p : A)^k • lin = 0 := by
    apply linear_ext
    intro x
    simp only [LinearMap.smul_apply,lin, LinearMap.comp_apply, combine_single,
      one_smul,LinearMap.zero_apply]
    rw [← map_smul, DA.ofCoeff_eq_zero]
    exact kills x
  have he (z) (h : q z = 0) : lin z = 0 := by
    obtain ⟨u,rfl⟩ := (bq.ker _).mp h
    rw [map_smul,← LinearMap.smul_apply,e,LinearMap.zero_apply]
  obtain ⟨f,hf⟩ := factor q lin bq.onto he
  refine ⟨⟨j,f,0⟩, fun z d hd => ?_⟩
  change _ ↔ inc p _ (f (q z)) ∈ shift d (std p _)
  rw [hf,show lin z = DA.ofCoeff p j (combine p y' z) from rfl,cyclic_ball,
    mem_digit]
  have hdiff : combine p y z - combine p y' z ∈ Measurements.Reading.slice p ((p : A)^j) d := by
    apply slice_anti _ _ hd
    rw [slice_digit,combine_apply,combine_apply]
    let := Fintype.ofFinite X
    rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun x _ => by rw [← smul_sub]; exact Ideal.mul_mem_left _ _ (err x)
  constructor
  · exact fun hy => by simpa using (Measurements.Reading.slice p _ _).sub_mem hy hdiff
  · exact fun hy => by simpa using (Measurements.Reading.slice p _ _).add_mem hdiff hy

lemma castModel (bq : Casting q k) {r : Measurements.Reading p X} (hr : r.Valid)
    (h : ∀ z, q z = 0 → z ∈ r.ball ((a : ℝ) * Real.log p)) :
    ∃ rs : List (Row p D), ∀ (z : X → A) (d : ℝ), d ≤ (a : ℝ) * Real.log p →
      (inc p _ (q z) ∈ imageAt rs d ↔ z ∈ r.ball d) := by
  obtain ⟨ι, _, j, y, eq⟩ := hr.model' ((a : ℝ) * Real.log p)
  choose v hv using fun i => pin bq (j i) (y i) (a := a) (by
    intro z hz
    have hm := h z hz
    rw [eq _ le_rfl] at hm
    exact (Submodule.mem_iInf _).mp hm i)
  let := Fintype.ofFinite ι
  refine ⟨Finset.univ.toList.map v, fun z d hd => ?_⟩
  have hz : inc p _ (q z) ∈ std p _ := ⟨_,rfl⟩
  rw [imageAt,Sweep.field_eq,eq _ hd]
  simp only [Submodule.mem_inf,Submodule.mem_iInf,Row.lat,Submodule.mem_comap,
    locMap_inc,hz,true_and]
  constructor
  · intro hm i
    exact (hv i z d hd).mpr (hm (v i) (List.mem_map.mpr ⟨i,by simp,rfl⟩))
  · intro hm b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact (hv i z d hd).mp (hm i)

end Mold
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

