module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.RingTheory.PowerSeries.Binomial

/-!
# Basic cyclotomic power series operations

Use `open scoped PowerSeries.WithPiTopology`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand

open Function
open scoped PowerSeries.WithPiTopology
variable (p : Nat.Primes)

@[expose] public section

abbrev red (i : ℕ) : ℤ_[p.val] →+* ZMod (p.val ^ i) :=
  PadicInt.toZModPow i

abbrev ρ (i : ℕ) : ℤ_[p.val]ˣ →* (ZMod (p.val ^ i))ˣ :=
  Units.map (red p i).toMonoidHom

variable {i j : ℕ}

@[simp] lemma val_ρ (x) : (ρ p i x).val = red p i x.val := rfl

@[simp] lemma cast_red (h : i ≤ j) (x) :
    ZMod.castHom (pow_dvd_pow p.val h) _ (red p j x) = red p i x :=
  PadicInt.cast_toZModPow _ _ h x

lemma red_eq_iff (x y) : red p i x = red p i y ↔
    dist x y ≤ (p.val : ℝ) ^ (-(i : ℤ)) := by
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,
    RingHom.mem_ker,map_sub,sub_eq_zero]

lemma continuous_red (i) : Continuous (red p i) := by
  refine continuous_iff_continuousAt.mpr fun x => continuousAt_const (y:=red p i x) |>.congr ?_
  have := p.prop.pos
  filter_upwards [Metric.closedBall_mem_nhds x (show 0 < (p.val : ℝ) ^ (-(i : ℤ)) by exact zpow_pos (Nat.cast_pos.mpr this) _)] with _ h
  exact ((red_eq_iff ..).mpr h).symm

lemma continuous_ρ (i) : Continuous (ρ p i) :=
  Units.continuous_map (continuous_red p i)

lemma red_surjective (i) : Surjective (red p i) := fun x =>
  ⟨x.val,by simp⟩

lemma unit_red (hi : i ≠ 0) (x) : IsUnit (red p i x) ↔ IsUnit x := by
  have : Fact (1 < p.val ^ i) := ⟨one_lt_pow₀ p.prop.one_lt hi⟩
  let := IsLocalHom.of_surjective _ (red_surjective p i)
  exact isUnit_map_iff _ _

lemma surj_ρ (i) : Surjective (ρ p i) := by
  intro y
  by_cases h : i = 0
  · have : Subsingleton (ZMod (p.val ^ i)) := by rw [h,pow_zero]; infer_instance
    exact ⟨1,Units.ext (Subsingleton.elim ..)⟩
  obtain ⟨x,hx⟩ := red_surjective p i y.val
  obtain ⟨u,rfl⟩ := (unit_red p h x).mp (by rw [hx]; exact y.isUnit)
  exact ⟨u,Units.ext hx⟩

lemma red_basis (x) : (nhds x).HasBasis (fun _ => True)
    (fun i => {y | red p i y = red p i x}) := by
  refine ⟨fun _ => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨r,pos,s⟩ := Metric.mem_nhds_iff.mp h
    obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one pos
      (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr p.prop.one_lt))
    rw [inv_pow,← zpow_natCast,← zpow_neg] at hi
    exact ⟨i,trivial,fun _ k => s (((red_eq_iff ..).mp k).trans_lt hi)⟩
  · rintro ⟨i,_,h⟩
    exact Filter.mem_of_superset
      ((continuous_red p i).continuousAt.preimage_mem_nhds (((isOpen_discrete _).mem_nhds (Set.mem_singleton _)))) h

lemma linearTopology : IsLinearTopology ℤ_[p.val] ℤ_[p.val] := by
  refine ⟨⟨fun _ => ⟨fun h => ?_, fun ⟨_,u,v⟩ => Filter.mem_of_superset u v⟩⟩⟩
  obtain ⟨i,_,k⟩ := (red_basis p 0).mem_iff.mp h
  have m := (red_basis p 0).mem_of_mem (i:=i) trivial
  simp only [map_zero] at k m
  exact ⟨RingHom.ker (red p i),m,k⟩

lemma small {x} (h : red p 1 x = 0) : PowerSeries.HasEval x := by
  have b := (red_eq_iff p (i:=1) x 0).mp (by rw [h,map_zero])
  simp at b
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [norm_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (b.trans_lt
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr p.prop.one_lt)))

abbrev Λ := PowerSeries ℤ_[p.val]

end

open PowerSeries

public section

section
variable {x} (h : red p 1 x = 0)

noncomputable def near : Λ p →+* ℤ_[p.val] := by
  letI := linearTopology p
  exact eval₂Hom (φ:=RingHom.id _) continuous_id (small p h)

lemma coe_near : ⇑(near p h) = eval₂ (RingHom.id _) x :=
  letI := linearTopology p
  coe_eval₂Hom (φ:=RingHom.id _) continuous_id (small p h)

@[simp] lemma near_X : near p h X = x := by rw [coe_near,eval₂_X]
@[simp] lemma near_C (a) : near p h (C a) = a := by rw [coe_near,eval₂_C]; rfl

lemma continuous_near : Continuous (near p h) := by
  let := linearTopology p
  rw [coe_near]
  exact continuous_eval₂ continuous_id (small p h)
end

open Multiplicative

noncomputable def groupLike : Multiplicative ℤ_[p.val] →* (Λ p)ˣ :=
  MonoidHom.toHomUnits {
    toFun x := binomialSeries _ (toAdd x)
    map_one' := binomialSeries_zero
    map_mul' _ _ := binomialSeries_add _ _
  }

lemma groupLike_nat (n : ℕ) :
    (groupLike p (ofAdd (n : ℤ_[p.val]))).val = (1+X)^n :=
  binomialSeries_nat (R:=ℤ_[p.val]) n

@[simp] lemma groupLike_one :
    (groupLike p (ofAdd 1)).val = 1+X := by
  simpa using groupLike_nat p 1

lemma continuous_groupLike : Continuous (groupLike p) := by
  have h (n) : Continuous fun x => coeff n (groupLike p x).val := by
    change Continuous fun x : ℤ_[p.val] => coeff n (binomialSeries ℤ_[p.val] x)
    simp only [binomialSeries_coeff, smul_eq_mul, mul_one]
    exact (mahler n).continuous
  have hv : Continuous (Units.val ∘ groupLike p) := by
    change Continuous (fun x => (groupLike p x).val : _ → (Unit →₀ ℕ) → ℤ_[p.val])
    refine continuous_pi (fun k => ?_)
    rw [show k = Finsupp.single () (k ()) from by ext; simp]
    exact h _
  refine Units.continuous_iff.mpr ⟨hv,?_⟩
  simp only [← map_inv]
  exact hv.comp continuous_inv

lemma compact : CompactSpace (Λ p) :=
  inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → ℤ_[p.val]))

lemma groupLike_dvd (x y : ℤ_[p.val]) :
    (groupLike p (ofAdd x)).val - 1 ∣ (groupLike p (ofAdd (y*x))).val - 1 := by
  let := compact p
  let u := (groupLike p (ofAdd x)).val
  induction y using PadicInt.denseRange_natCast.induction_on with
  | hp =>
    have H := (isCompact_range (continuous_const (y:=u-1) |>.mul continuous_id)).isClosed
    have h : IsClosed {a | u - 1 ∣ a} := by
      simpa only [Set.range, eq_comm, Pi.mul_apply, id_eq, dvd_def] using H
    have q : Continuous (fun b : ℤ_[p.val] => ofAdd (b*x)) :=
      (show Continuous (fun b : ℤ_[p.val] => b*x) by fun_prop)
    exact h.preimage (((Units.continuous_iff.mp (continuous_groupLike p)).1.comp q).sub
      (continuous_const (y:=1)))
  | ih n =>
    rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
    simpa using sub_dvd_pow_sub_pow u 1 n

variable {R : Type*} [CommRing R] {j : ℕ}

lemma groupLike_mod (f : Λ p →+* R) {x y}
    (h : red p j x = red p j y)
    (k : f (1+X) ^ (p.val ^ j) = 1) :
    f (groupLike p (ofAdd x)).val = f (groupLike p (ofAdd y)).val := by
  obtain ⟨a,e⟩ : (p.val : ℤ_[p.val]) ^ j ∣ x-y := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,
      RingHom.mem_ker,map_sub]
    exact sub_eq_zero.mpr h

  have d := map_dvd f (groupLike_dvd p (p.val ^ j : ℕ) a)
  rw [groupLike_nat,map_sub,map_one,map_pow,k,sub_self,zero_dvd_iff,map_sub,map_one,
    sub_eq_zero] at d
  rw [sub_eq_iff_eq_add.mp e,ofAdd_add,map_mul,Units.val_mul,map_mul,
    mul_comm _ a,← Nat.cast_pow,d,one_mul]

lemma groupLike_eval (f : Λ p →+* R)
    (k : f (1+X) ^ (p.val ^ j) = 1) (x) :
    f (groupLike p (ofAdd x)).val =
      f (1+X) ^ (red p j x).val := by
  rw [← map_pow,← groupLike_nat]
  exact groupLike_mod p f (by simp) k

@[simp] lemma groupLike_constant (x) :
    constantCoeff (groupLike p x).val = 1 :=
  binomialSeries_constantCoeff ..

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand
