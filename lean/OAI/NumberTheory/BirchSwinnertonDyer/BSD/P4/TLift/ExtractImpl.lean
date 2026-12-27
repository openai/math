module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sonde
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Eye
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalDisc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ArchBasis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfBasic

/-!
# Scalar extraction: the lattice argument
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TLift
open _root_.CategoryTheory CategoryTheory P2 Log P3.Vol

section lattice

variable {P : Probe} [P.Saturated] {X : Lat P}

/-- Entropy price of a scalar division forces positive-volume identity arrows
to be primitive. -/
private theorem bezout {I : Type*} [Fintype I]
    (hx : 0 < X.dim)
    (g : I → (X ⟶ X)) (hg : ∀ i, (g i).Integral)
    (a : I → ℤ) (ha : ∑ i, a i • g i = 𝟙 X) :
    ∃ b : I → ℤ, ∑ i, a i * b i = 1 := by
  have no (n : ℕ) (hn : 1 < n) (h : ∀ i, (n : ℤ) ∣ a i) : False := by
    choose k hk using h
    have fac : (n : ℚ) • (∑ i, k i • g i) = 𝟙 X := by
      rw [Nat.cast_smul_eq_nsmul, Finset.smul_sum, ← ha]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hk i, mul_smul, natCast_zsmul]
    have hi : ((n : ℚ)⁻¹ • 𝟙 X).Integral := by
      rw [← fac, inv_smul_smul₀ (by positivity : (n : ℚ) ≠ 0)]
      exact Lat.integral_sum fun i _ => (hg i).zsmul _
    exact (ENNReal.ofReal_pos.mpr (mul_pos hx (Real.log_pos
      (by exact_mod_cast hn : (1:ℝ)<n)))).ne'
      ((Lat.D_inv_natCast X n (by omega)).symm.trans hi.denom_eq_zero)
  obtain ⟨b,hb⟩ := Finset.gcd_eq_sum_mul .univ a
  refine ⟨b, hb.symm.trans ?_⟩
  have hd : ∀ i, Finset.univ.gcd a ∣ a i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have nn : 0 ≤ Finset.univ.gcd a := by
    rw [← Finset.normalize_gcd, ← Int.abs_eq_normalize]
    exact abs_nonneg _
  generalize Finset.univ.gcd a = d at *
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le nn
  rcases n with _ | n
  · exact (no 2 (by decide) (fun i => dvd_trans (by simp) (hd i))).elim
  rcases n with _ | n
  · rfl
  · exact (no _ (by omega) hd).elim

private theorem lat_extract (hx : 0 < X.dim)
    (f : X ⟶ X) (hf : f.Integral) :
    ∃ z : ℤ, ∀ m : ℕ, 0 < m → ∀ k : ℤ,
      ((m : ℚ)⁻¹ • (f - k • 𝟙 X)).denom = 0 →
        Int.ModEq m z k := by
  let family : Bool → (X ⟶ X)
    | false => 𝟙 X
    | true => f
  obtain ⟨n, g, hg, _, gen⟩ := Lat.arch_basis family (by
    rintro (_|_)
    · exact Lat.integral_id _
    · exact hf)
  obtain ⟨a,ha⟩ := gen false
  obtain ⟨c,hc⟩ := gen true
  obtain ⟨b,hb⟩ := bezout hx g hg.integral a ha
  refine ⟨∑ i, c i * b i, fun m hm k h => ?_⟩
  have he : m • ((m : ℚ)⁻¹ • (f - k • 𝟙 X)) =
      ∑ i, (c i - k * a i) • g i := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity : (m : ℚ) ≠ 0)]
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      ha, hc]; rfl
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, ← mul_one k, ← hb, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum (fun i _ => ?_)
  rw [← mul_assoc, ← sub_mul]
  exact dvd_mul_of_dvd_left
    (hg.pure _ ((Lat.Hom.integral_iff_denom _).mpr h) _ hm _ he i) _

end lattice


section change

variable {α I : Type}
    {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I} {i : α}
    {X : Obj (House R b B)} {v : Raw R.A}

/-- Change presentation from the house to the evaluated matrix over A.
A zero on a sensor test implies zero on the prime-power eye of that matrix. -/
private theorem eye_zero
    (r : RepBy ((Obj.change (VP.eval i)).obj X) v)
    (p : Nat.Primes) (n : ℕ) (f : X ⟶ X)
    (h : (Obj.change (Sonde.mk i p n : Sonde R b B).change).map f = 0) :
    (R.eye p n).map (r.send r ((Obj.change (VP.eval i)).map f)) = 0 := by
  let s := (Sonde.mk i p n : Sonde R b B)
  let F := Raw.baseChange (R.reduce (p.val ^ n))
  have e : (Obj.change F).map ((Obj.change (VP.eval i)).map f) = 0 := by
    change (Obj.change (RawOver.forget s.sense.support)).map ((Obj.change s.change).map f) = 0
    rw [h, Functor.map_zero]
  have e' : F.map (r.send r ((Obj.change (VP.eval i)).map f)) = 0 := by
    rw [← RepBy.change_send, e, RepBy.send_zero]
  exact (congrArg (Raw.evaluate _).map e').trans (Functor.map_zero ..)

public theorem extract
    (r : RepBy ((Obj.change (VP.eval i)).obj X) v)
    (hpos : 0 < R.rankA.raw (𝟙 v)) (f : X ⟶ X) :
    ∃ z : ℤ, ∀ (p : Nat.Primes) (n : ℕ) (k : ℤ),
      (Obj.change (Sonde.mk i p n : Sonde R b B).change).map f = k • 𝟙 _ →
        Int.ModEq ((p.val ^ n : ℕ) : ℤ) z k := by
  rw [R.rankA_raw, CategoryTheory.Functor.map_id, Lat.rank_id] at hpos
  obtain ⟨z,hz⟩ := lat_extract hpos _
    (R.integral_evalLat (r.send r ((Obj.change (VP.eval i)).map f)))
  refine ⟨z,fun p n k h => hz _ (pow_pos p.prop.pos _) _ ?_⟩
  have e := eye_zero r p n (f - k • 𝟙 X) (by
    rw [Functor.map_sub, Functor.map_zsmul, CategoryTheory.Functor.map_id, h, sub_self])
  have q : r.send r (k • 𝟙 _) = k • 𝟙 v :=
    (map_zsmul (r.equiv r) _ _).trans (congrArg (k • ·) r.send_id)
  have d := (R.erk_eval_denom _ _).symm.trans
    ((SharedCat.erk_eq_zero _).mpr e)
  rw [Functor.map_sub, Functor.map_zsmul, CategoryTheory.Functor.map_id, RepBy.send_sub, q,
    Functor.map_sub, Functor.map_zsmul, CategoryTheory.Functor.map_id] at d
  exact d

end change
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TLift
