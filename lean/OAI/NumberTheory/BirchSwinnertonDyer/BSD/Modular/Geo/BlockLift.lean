module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskSoft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Eval
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Lifting through reduction in complete blocks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Filter IsLocalRing Set
open scoped Topology

variable {q : Nat.Primes}

/-- Strictly decreasing through relative-TB levels (or stabilizing at zero). -/
lemma RelTB.fall {S : Set (Cp q)} (h : RelTB S) (u : ℕ → ℝ)
    (hu : ∀ i, u i ∈ norm '' S)
    (hs : ∀ i, u (i+1) < u i ∨ (u (i+1) = 0 ∧ u i = 0)) :
    Tendsto u atTop (𝓝 0) := by
  have hm : Antitone u :=
    antitone_nat_of_succ_le fun i => (hs i).elim le_of_lt (by rintro ⟨a,b⟩; rw [a,b])
  refine tendsto_order.2 ⟨fun _ hx => .of_forall fun i => ?_,fun t ht => ?_⟩
  · obtain ⟨x,_,e⟩ := hu i
    exact hx.trans_le ((norm_nonneg x).trans_eq e)
  suffices ∃ i, u i < t by
    obtain ⟨i,hi⟩ := this
    exact (eventually_ge_atTop i).mono fun _ h => (hm h).trans_lt hi
  by_contra! he
  have f : (range u).Finite := (h.finite_levels ht).subset (by
    rintro _ ⟨i,rfl⟩; exact ⟨hu _,he _⟩)
  obtain ⟨_,⟨i,rfl⟩,hmin⟩ := Set.exists_min_image _ id f (range_nonempty _)
  exact (hs i).elim (not_lt.mpr (hmin _ (mem_range_self (i+1))))
    (fun g => (ht.trans_le (he i)).ne g.2.symm)

lemma NA.sum_block {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    {T : Subring R} (hT : IsComplete (T : Set R))
    {f : ℕ → R} (hf : ∀ n, f n ∈ T) (h : Tendsto f atTop (𝓝 0)) :
    ∃ x ∈ T, HasSum f x := by
  have : CompleteSpace T := hT.completeSpace_coe
  have hs : Summable (fun n => (⟨f n,hf n⟩ : T)) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop,tendsto_subtype_rng]
    exact h
  obtain ⟨x,hx⟩ := hs
  exact ⟨x,x.property,hx.map T.subtype continuous_subtype_val⟩

variable {R : Type} [NormedCommRing R] [IsLocalRing R] [Algebra (ballCp q) R]

/-- A block with a height (stronger than soft norm), homogeneous with respect to
scalar multiplication. There is a scalar of absolute value equal to the height,
by which we may divide. Result stays in the ring (not necessarily the block). -/
structure Block (s : Soft q R) (I : Island q) where
  T : Subring R
  complete : IsComplete (T : Set R)
  const {d : ballCp q} (h : d ∈ I.T) : algebraMap _ _ d ∈ T
  const_le (d : ballCp q) : ‖algebraMap _ R d‖ ≤ ‖d‖
  height : R → ℝ
  scale (a : ballCp q) (y : R) : height (algebraMap _ _ a * y) = ‖a‖ * height y
  divide {y : R} (h : y ∈ T) : ∃ d ∈ I.T, ‖d‖ = height y ∧ algebraMap _ _ d ∣ y

namespace Block

variable {s : Soft q R} {I : Island q} (b : Block s I)
variable {ι : Type} [Fintype ι]

include b in
lemma cont : Continuous (algebraMap (ballCp q) R) :=
  (AddMonoidHomClass.lipschitz_of_bound _ (C := 1) (fun a => by simpa using b.const_le a)).continuous

lemma level {y : R} (hy : y ∈ b.T) :
    b.height y ∈ norm '' (Subtype.val '' (I.T : Set (ballCp q))) :=
  let ⟨_,hd,e,_⟩ := b.divide hy
  ⟨_,⟨_,hd,rfl⟩,e⟩

lemma bound {y : R} (hy : y ∈ b.T) : ‖y‖ ≤ b.height y :=
  let ⟨_,_,e,h⟩ := b.divide hy
  (s.dvd h).trans ((b.const_le _).trans_eq e)

/-- Spanning mod f after reduction, with coefficients lifted into the block. -/
structure Covers (f : R) (r : ι → R) : Prop where
  base : f ∈ b.T
  mem i : r i ∈ b.T
  approx (y : R) : ∃ (a : ι → ballCp q), (∀ i, a i ∈ I.T) ∧ ∃ z ∈ b.T,
    b.height (y - ((∑ i, algebraMap _ _ (a i) * r i) + f * z)) < 1

variable {b} {f : R} {r : ι → R}

private lemma step (h : b.Covers f r) (y : b.T) :
    ∃ (z : b.T) (a : ι → ballCp q) (w : R),
      y.val - z.val = (∑ i, algebraMap _ _ (a i) * r i) + f * w ∧
      (b.height z < b.height y ∨ b.height z = 0 ∧ b.height y = 0) ∧
      (∀ i, a i ∈ I.T) ∧ (∀ i, ‖a i‖ ≤ b.height y) ∧
      w ∈ b.T ∧ ‖w‖ ≤ b.height y := by
  obtain ⟨d,hd,de,v,ve⟩ := b.divide y.property
  obtain ⟨a,ha,w,hw,hv⟩ := h.approx v
  let d' := algebraMap _ R d
  let t := (∑ i, algebraMap _ R (d * a i) * r i) + f * (d' * w)
  have ht : t ∈ b.T :=
    b.T.add_mem (b.T.sum_mem fun i _ => b.T.mul_mem (b.const (I.T.mul_mem hd (ha i))) (h.mem i))
      (b.T.mul_mem h.base (b.T.mul_mem (b.const hd) hw))
  refine ⟨⟨y.val - t, b.T.sub_mem y.property ht⟩,fun i => d * a i, d' * w,
    sub_sub_cancel _ _, ?_, fun i => I.T.mul_mem hd (ha i), fun i => ?_,
    b.T.mul_mem (b.const hd) hw, (s.mul_le_left ..).trans ((b.const_le _).trans_eq de)⟩
  · have e : y.val - t = d' * (v - ((∑ i, algebraMap _ _ (a i) * r i) + f*w)) := by
      rw [ve, mul_sub, mul_add, Finset.mul_sum,mul_left_comm d' f]
      simp only [t,d',map_mul,mul_assoc]
    dsimp only
    rw [← de,e,b.scale]
    rcases (norm_nonneg d).eq_or_lt with h0 | hp
    · simp [← h0]
    exact .inl (mul_lt_of_lt_one_right hp hv)
  · exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (a i).property).trans_eq de)

variable [IsUltrametricDist R]

lemma Covers.span_mod (h : b.Covers f r) (y : R) (hy : y ∈ b.T) :
    ∃ a : ι → ballCp q, (∀ i, a i ∈ I.T) ∧ ∃ z ∈ b.T,
    y = (∑ i, algebraMap _ _ (a i) * r i) + f * z := by
  choose next c w he hh cm cl wm wl using step h
  let v (n : ℕ) := next^[n] ⟨y,hy⟩
  have vs (n : ℕ) : v (n+1) = next (v n) := Function.iterate_succ_apply' ..
  have lim := I.relTB.fall (fun n => b.height (v n)) (fun n => b.level (v n).property)
    (fun n => by rw [vs]; exact hh _)
  choose a am ah using fun i => NA.sum_block I.complete (fun n => cm (v n) i)
    (squeeze_zero_norm (fun n => cl (v n) i) lim)
  obtain ⟨z,zm,zh⟩ := NA.sum_block b.complete (fun n => wm (v n))
    (squeeze_zero_norm (fun n => wl (v n)) lim)
  have s1 : HasSum (fun n => ∑ i, algebraMap _ _ (c (v n) i) * r i)
      (∑ i, algebraMap _ _ (a i) * r i) :=
    hasSum_sum (fun i _ => ((ah i).map _ b.cont).mul_right _)
  refine ⟨a,am,z,zm,tendsto_nhds_unique ?_ (s1.add (zh.mul_left f)).tendsto_sum_nat⟩
  have vlim := squeeze_zero_norm (fun n => b.bound (v n).property) lim
  have := (tendsto_const_nhds (x := (v 0).val)).sub vlim
  rw [sub_zero] at this
  refine this.congr fun n => ?_
  rw [← Finset.sum_range_sub' (fun n => (v n).val)]
  exact Finset.sum_congr rfl (fun i _ => by rw [vs,he])

lemma Covers.span [HasDiskEval q R] (g : maximalIdeal R) (h : b.Covers g.val r)
    (y : R) (hy : y ∈ b.T) :
    ∃ a : ι → DiskPos q, y = ∑ i, DiskPos.eval g (a i) * r i := by
  choose c cm next nm e using fun y : b.T => h.span_mod y y.property
  let step (x : b.T) : b.T := ⟨_,nm x⟩
  let v (n : ℕ) := step^[n] ⟨y,hy⟩
  let a (i : ι) := DiskPos.mk (fun n => c (v n) i) (I.rel fun n => cm _ _)
  let err (n : ℕ) := g.val ^ n * (v n).val
  have hlim : Tendsto err atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (s.mul_le_left ..).trans (s.pow ..))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (s.small g))
  have s1 := hasSum_sum (s := Finset.univ) (fun i _ => (s.hasSum g (a i)).mul_right (r i))
  refine ⟨a,tendsto_nhds_unique ?_ s1.tendsto_sum_nat⟩
  have := (tendsto_const_nhds (x := err 0)).sub hlim
  rw [sub_zero] at this
  have e0 : err 0 = y := by simp [err,v]
  rw [← e0]
  refine this.congr fun n => ?_
  rw [← Finset.sum_range_sub']
  refine Finset.sum_congr rfl fun k _ => ?_
  have vs : (v (k+1)).val = next (v k) :=
    congrArg Subtype.val (Function.iterate_succ_apply' step k _)
  simp only [a,err,DiskPos.coeff_mk]
  rw [vs, e (v k),pow_succ,mul_assoc,mul_add,add_sub_cancel_right,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by rw [← mul_assoc,mul_comm (g.val ^ k)])

end Block

namespace PS

open PowerSeries

variable {k : Type*} [Field k] {f : k⟦X⟧}

lemma assoc (hf : f ≠ 0) : Associated (X ^ f.order.toNat) f :=
  ⟨(isUnit_divided_by_X_pow_order hf).unit,X_pow_order_mul_divXPowOrder⟩

lemma divide (hf : f ≠ 0) (g : k⟦X⟧) :
    ∃ a : Fin f.order.toNat → k, ∃ z, g = (∑ i, C (a i) * X ^ i.val) + f*z := by
  let a (i : Fin f.order.toNat) := coeff i.val g
  suffices f ∣ g - ∑ i, C (a i) * X ^ i.val by
    obtain ⟨z,e⟩ := this
    exact ⟨a,z,by rw [← e,add_sub_cancel]⟩
  rw [← (assoc hf).dvd_iff_dvd_left,X_pow_dvd_iff]
  intro n hn
  rw [map_sub,map_sum,Finset.sum_eq_single_of_mem (⟨n,hn⟩ : Fin f.order.toNat) (Finset.mem_univ _)]
  · simp [a]
  · intro i _ h
    rw [coeff_C_mul_X_pow,_root_.ite_eq_right (Ne.symm fun e => h (Fin.ext e))]

end PS

lemma Island.lift (I : Island q) (a : kq q) :
    ∃ c ∈ I.T, redHom _ c = a :=
  let ⟨b,h⟩ := unred_surjective q a
  ⟨_,I.unram b,h⟩

namespace DiskPos

open Soft

def block (I : Island q) : Block (Soft.disk q) I where
  T := I.D
  complete := disk_complete I
  const := I.D_constant
  const_le a := (disk_const a).le
  height f := ‖algebraMap _ (Disk q) f‖
  scale a y := by rw [map_mul,toDisk_algebraMap,norm_mul,norm_algebraMap']; rfl
  divide {y} h :=
    let ⟨i,t,e,_,hc⟩ := normalize y
    ⟨_,I.mem_D.mp h i,hc,t,e.symm⟩

private lemma cover {f : DiskPos q} (hf : side f ≠ 0) (I : Island q) (hi : f ∈ I.D) :
    (block I).Covers f (fun i : Fin (side f).order.toNat => X ^ i.val) where
  base := hi
  mem _ := I.D.pow_mem I.D_X _
  approx y := by
    obtain ⟨a,z,e⟩ := PS.divide hf (side y)
    choose c hc cr using fun i => I.lift (a i)
    obtain ⟨w,hw,wr⟩ := I.D_lift z
    refine ⟨c,hc,w,hw,side_zero.mp ?_⟩
    simpa only [map_sub,map_add,map_sum,map_mul,map_pow,side_algebraMap,side_X,cr,wr,sub_eq_zero]

lemma divide {f : DiskPos q} (hf : side f ≠ 0) (y : DiskPos q) :
    ∃ a : Fin (side f).order.toNat → ballCp q, ∃ z,
      y = (∑ i, algebraMap _ _ (a i) * X ^ i.val) + f*z := by
  obtain ⟨I,h,g⟩ := ((Island.eventually_D f).and (Island.eventually_D y)).exists
  obtain ⟨a,_,z,_,e⟩ := (cover hf I h).span_mod y g
  exact ⟨a,z,e⟩

lemma span (f : maximalIdeal (DiskPos q)) (hf : side f.val ≠ 0) (y : DiskPos q) :
    ∃ a : Fin (side f.val).order.toNat → DiskPos q, y = ∑ i, eval f (a i) * X ^ i.val := by
  obtain ⟨I,h,g⟩ := ((Island.eventually_D f.val).and (Island.eventually_D y)).exists
  have := (Soft.disk q).hasEval
  exact (cover hf I h).span f y g

end DiskPos
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
