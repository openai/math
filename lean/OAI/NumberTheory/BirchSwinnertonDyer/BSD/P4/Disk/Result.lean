module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.IntegralCase

/-!
# The arbitrary pair case
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge

namespace BSD.P4.Disk

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Pairs

omit [DecidableEq ι] in
private lemma clear_matrix (M : Matrix ι ι (BDR p)) :
    ∃ k : ℕ, (plus p (BDRPlus.t p ^ k) • M).Descends (plus p) := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (BDRPlus p)) (fun z : ι × ι => M z.1 z.2)
  obtain ⟨k,hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (nonZeroDivisors.coe_ne_zero b) (BDRPlus.irreducible_t p)
  have hm : (plus p (b : BDRPlus p) • M).Descends (plus p) := by
    refine .of_entry fun i j => ?_
    rw [Matrix.smul_apply,smul_eq_mul]
    unfold plus; rw [← Algebra.smul_def]; exact hb (i,j)
  obtain ⟨c,e⟩ := hk.dvd
  refine ⟨k,?_⟩
  rw [e,mul_comm,map_mul,← smul_smul]; exact hm.smul ⟨_,rfl⟩

private lemma of_integral (M : MIso ι ι (BDR p)) (h : M.val.Descends (plus p)) :
    ∃ B, Evaluated M B := by
  obtain ⟨w,k⟩ := clear_matrix M.inv
  apply integralCase (w := w)
  constructor
  · rwa [MIso.inv_one,Matrix.one_mul]
  · rwa [MIso.val_one,Matrix.mul_one]

private lemma rescale {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (u v : Sˣ) (a b : R) (hu : f a = u) (hv : f b = v)
    (hab : Associated b a) {A M : MIso ι ι S}
    (h : A.SameLattice f (MIso.scalar ι u * M)) :
    ((MIso.scalar ι v).symm * A).SameLattice f M := by
  obtain ⟨c,hc⟩ := hab
  have e : u = v * Units.map f c := Units.ext (by rw [Units.val_mul,← hv,← hu,← hc,map_mul]; rfl)
  refine (h.mul_left _).trans ?_
  rw [e,MIso.scalar_mul,MIso.mul_assoc,MIso.symm_mul_mul,MIso.scalar_comm,← MIso.map_scalar]
  exact (MIso.SameLattice.of_mul M (.of_map ..)).symm

/-- Evaluated snippet of the pairs theorem. -/
theorem pair_theorem (M : MIso ι ι (BDR p)) : ∃ B, Evaluated M B := by
  obtain ⟨k,hk⟩ := clear_matrix M.val
  obtain ⟨u,hu⟩ : IsUnit (plus p (BDRPlus.t p ^ k)) := by
    rw [map_pow]; exact (isUnit_iff_ne_zero.mpr (BDR.t_ne_zero p)).pow _
  obtain ⟨A,h⟩ := of_integral (MIso.scalar ι u * M)
    (by rw [MIso.val_mul,MIso.val_scalar,Matrix.smul_mul,Matrix.one_mul,hu]; exact hk)
  obtain ⟨v,hv⟩ := (Mer.isUnit_d p 0).pow k
  have e (i) : plus p ((legPlus p i (AInf.d p 0)) ^ k) = ↑(Units.map (Mer.eval p i).toMonoidHom v) := by
    change _ = Mer.eval p i v
    rw [hv,map_pow,map_pow,Mer.eval_of]
  refine ⟨(MIso.scalar ι v).symm * A,h.etale.scale k v (by rw [hv,map_pow]),?_,?_⟩
  · obtain ⟨y,hy⟩ := (Mer.isUnit_xi p 0).pow k
    have f : Units.map (Mer.phi p 1) v = y * v := by
      apply Units.ext
      change Mer.phi p 1 v = _
      rw [Units.val_mul,hy,hv,map_pow,Mer.phi_of,zpow_one,AInf.phi_d,
        ← mul_pow,← map_mul,mul_comm (AInf.xi ..), AInf.d_mul_xi]
    rw [MIso.map_mul,MIso.map_symm,MIso.map_scalar,f,MIso.scalar_mul,
      MIso.symm_mul,MIso.symm_symm,MIso.symm_mul,MIso.mul_assoc,MIso.mul_assoc,
      MIso.mul_symm_mul,MIso.symm_scalar,MIso.scalar_comm,← MIso.mul_assoc,← MIso.scalar_comm,
      ← MIso.symm_scalar]
    exact h.frobenius.scale k y (by rw [hy,map_pow])
  · have z := h.deRham
    rw [MIso.map_map,Mer.eval_comp_phi] at z ⊢
    rw [MIso.map_mul,MIso.map_symm,MIso.map_scalar]
    exact rescale _ u _ _ _ hu.symm (e _) (legPlus_d_assoc p (by decide)).pow_pow z

end Pairs

/-- Pair-to-frame: impose an arbitrary lattice at every leg below j,
keeping the standard lattice elsewhere. -/
theorem pair_frame (M : MIso ι ι (BDR p)) (j : ℤ) :
    ∃ B : MIso ι ι (Mer p),
      (∀ i < j, (B.map (Mer.eval p i)).SameLattice (algebraMap (BDRPlus p) (BDR p)) M) ∧
      (∀ i ≥ j, (B.map (Mer.eval p i)).Descends (algebraMap (BDRPlus p) (BDR p))) := by
  obtain ⟨A,h⟩ := Pairs.pair_theorem M
  refine ⟨A.map (Mer.phi p j),?_,?_⟩
  · intro i hi
    rw [MIso.map_map,Mer.eval_comp_phi]; exact h.low _ (sub_neg.mpr hi)
  · intro i hi
    rw [MIso.map_map,Mer.eval_comp_phi]; exact h.high _ (sub_nonneg.mpr hi)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
