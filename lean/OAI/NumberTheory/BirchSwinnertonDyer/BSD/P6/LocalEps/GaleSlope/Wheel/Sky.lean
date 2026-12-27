module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Wheel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.JoinInv

/-!
# The Join from a Fan

Invertibility: isolate one Fourier layer in one summand from the span,
then apply the potential crystalline spanning property and Fourier inversion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}

variable {V : CRep ℚ_[p] (Gp p)} [Module.Finite ℚ_[p] V] [IsModuleTopology ℚ_[p] V]
variable {m : ℕ} [NeZero m]

namespace Wheel

variable {P : Fan V m} {K : Base p} (R : Wheel P K)
variable (b : Coord V)

private def target : Submodule (JoinRing K) (Sky m b → JoinRing K) :=
  Submodule.span _ (Set.range (R.matrix b).col)

private lemma has_burst (j : P.ι) (x : (P.l j).Stack) :
    R.burst b j x ∈ R.target b := by
  rw [← (P.l j).cloud.sum_repr x, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨c,e⟩ := burst_snow R b j ((P.l j).cloud.repr x i)
  rw [e, ← Leaf.thaw_basis]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,i⟩, rfl⟩)

private def layer (i : Fin m) :
    (b.ι → JoinRing K) →ₗ[JoinRing K] Sky m b → JoinRing K where
  toFun x l := (R.z l.1 : K) ^ i.val • x l.2
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' c x := funext fun l => smul_comm ((R.z l.1 : K)^i.val) c (x l.2)


private lemma has_layer_leaf (i : Fin m) (j : P.ι) (x : (P.l j).D) :
    R.layer b i (glass b K x) ∈ R.target b := by
  have e : R.burst b j (Pi.single i x) = (R.t j : K) ^ i.val • R.layer b i (glass b K x) := by
    funext l
    rw [burst_apply, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, amp, mul_pow, mul_comm, mul_smul]
      rfl
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, Submodule.coe_zero, map_zero, Pi.zero_apply, smul_zero]
    · simp
  have h := has_burst R b j (Pi.single i x)
  rw [e] at h
  simpa only [inv_smul_smul₀ (pow_ne_zero _ (R.t j).ne_zero)] using
    (R.target b).smul_of_tower_mem (((R.t j : K) ^ i.val)⁻¹) h

private lemma has_layer_air (i : Fin m) (x : Air p V) :
    R.layer b i (glass b K x) ∈ R.target b := by
  have hx : x ∈ ⨆ j, (P.l j).D := by rw [P.decmp.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction (motive := fun x => R.layer b i (glass b K x) ∈ R.target b)
    _ hx ?_ ?_ ?_
  · intro j x hx; exact has_layer_leaf R b i j ⟨x,hx⟩
  · rw [map_zero, map_zero]; exact Submodule.zero_mem _
  · intro x y hx hy; rw [map_add, map_add]; exact Submodule.add_mem _ hx hy

private lemma has_layer (h : IsPCris p V) (i : Fin m) (j : b.ι) :
    R.layer b i (Pi.single j 1) ∈ R.target b := by
  have le : Submodule.span (JoinRing K) (Set.range (glass b K)) ≤
      (R.target b).comap (R.layer b i) := Submodule.span_le.mpr (by
    rintro _ ⟨x,rfl⟩; exact has_layer_air R b i x)
  exact le (glass_span b K h j)

omit [IsModuleTopology ℚ_[p] V] [NeZero m] in
private lemma fourier (k l : Fin m) :
    (∑ i : Fin m, ((R.z k : K)⁻¹ * (R.z l : K)) ^ i.val) = if l = k then (m : K) else 0 := by
  split
  next h => subst k; simp
  next h =>
    have ne : (R.z k : K)⁻¹ * (R.z l : K) ≠ 1 := by
      rw [mul_comm, ← div_eq_mul_inv, Ne, div_eq_one_iff_eq (R.z k).ne_zero]
      exact fun e => h (R.z_inj (Units.ext e))
    rw [Fin.sum_univ_eq_sum_range (fun n => _ ^ n), geom_sum_eq ne,
      mul_pow, inv_pow, z_pow, z_pow, inv_one, one_mul, sub_self, zero_div]

private lemma spans (h : IsPCris p V) (k : Fin m) (a : b.ι) :
    Pi.single ⟨k,a⟩ 1 ∈ R.target b := by
  have e : (∑ i : Fin m,
      (R.z k : K)⁻¹ ^ i.val • R.layer b i (Pi.single a 1)) =
      (m : K) • (Pi.single ⟨k,a⟩ 1 : Sky m b → JoinRing K) := by
    ext ⟨l,c⟩
    rw [Finset.sum_apply]
    change (∑ i : Fin m, (R.z k : K)⁻¹ ^ i.val •
      (R.z l : K) ^ i.val • (Pi.single a 1 : b.ι → JoinRing K) c) = _
    simp_rw [← mul_smul, ← mul_pow]
    rw [← Finset.sum_smul, fourier, Pi.smul_apply]
    by_cases hl : l = k
    · subst l; simp [Pi.single_apply]
    · simp [Pi.single_apply, hl]
  have ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [← inv_smul_smul₀ ne (Pi.single _ _), ← e]
  exact (R.target b).smul_of_tower_mem _ (Submodule.sum_mem _ fun i _ =>
    (R.target b).smul_of_tower_mem _ (has_layer R b h i a))

theorem join (h : IsPCris p V)
    (hd : finrank (Snow p) (Air p V) = finrank ℚ_[p] V) :
    Nonempty (JoinMat (R.rawSide b) R.clearSide) := by
  refine join_of_span (R.matrix b) (matrix_join R b) ?_ (fun i => spans R b h i.1 i.2)
  let B := P.decmp.collectedBasis fun j => finBasis (Snow p) (P.l j).D
  change Fintype.card (Σ j, (P.l j).ix) = Fintype.card (Sky m b)
  rw [Fintype.card_sigma, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← finrank_eq_card_basis b.b, ← hd, finrank_eq_card_basis B,
    Fintype.card_sigma, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.card_fin, Fintype.card_fin, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
