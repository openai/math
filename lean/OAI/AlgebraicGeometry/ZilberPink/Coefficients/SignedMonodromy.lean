module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.FiniteRamification
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.AffineMeridian

/-!
# Full matrix algebra

For the clean coefficient. Square the meridian about c to get
a pair flip. A conjugate and the meridian about 0 recover a
single block projector in the span.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Clean.Data

variable (D : Data)

open FlagGeneration.CurveDetection CocycleAction EtaleBasis

section

open Polynomial

lemma multiplicity (t b : ℂ) (h : D.f t = b) (t0 : t ≠ 0) :
    (D.p b).rootMultiplicity t = if t = D.d then 2 else 1 := by
  let g : ℂ[X] := X ^ (D.N - 2) * C (D.N : ℂ)
  have ne : ¬g.IsRoot t := by
    change g.eval t ≠ 0
    unfold g
    rw [eval_mul, eval_pow, eval_X, eval_C]
    exact mul_ne_zero (pow_ne_zero _ t0) D.N_ne
  have e : derivative (D.p b) = g * (X - C (D.d : ℂ)) := by
    unfold g
    rw [derivative_p, f', mul_assoc, mul_sub (C _), ← C_mul, D.Nd]
    simp
  have v := (D.isRoot _ _).mpr h
  have p := (rootMultiplicity_pos (D.monic _).ne_zero).mpr v
  have a := derivative_rootMultiplicity_of_root v
  rw [e, rootMultiplicity_mul (e ▸ D.derivative_ne b), rootMultiplicity_eq_zero ne,
    zero_add, rootMultiplicity_X_sub_C] at a
  by_cases u : t = D.d
  · rw [ite_eq_left u] at a ⊢; omega
  · rw [ite_eq_right u] at a ⊢; omega

lemma multiplicity_zero : 1 < (D.p (0 : ℂ)).rootMultiplicity 0 := by
  have v := derivative_rootMultiplicity_of_root ((D.isRoot (0:ℂ) 0).mpr D.f_zero)
  have z : (derivative (D.p (0 : ℂ))).IsRoot 0 := by
    have := D.large
    rw [IsRoot, eval_derivative_p, f', zero_pow (by omega), zero_mul]
  have p := (rootMultiplicity_pos (D.derivative_ne _)).mpr z
  omega

lemma multiplicity_one : (D.p (0 : ℂ)).rootMultiplicity 1 = 1 := by
  rw [D.multiplicity _ _ D.f_one one_ne_zero, ite_eq_right (by exact_mod_cast D.d_bounds.2.ne')]

end

open Filter in
lemma packet (b : ℂ) (h : D.Bad b) :
    ∃ M : GL D.n ℂ, M.val ∈ algebra D.U.toArithmeticSystem ∧ ∃ r, D.Roots b r ∧ D.Negative M r := by
  obtain ⟨a,M,m,e⟩ := plain_meridian D.base D.U.toArithmeticSystem (fun w => b + w)
    (((avoid_q b 0).and (avoid_q b D.c)).mono fun z k => (good_iff _ _ _).mpr k)
    (Eventually.of_forall fun _ => (continuous_const.add continuous_q).continuousAt)
  have mem : M.val ∈ algebra D.U.toArithmeticSystem := by
    obtain ⟨z,d,t⟩ := m.period.exists
    rw [← t]
    exact mc_mem _ d
  change ∀ᶠ z in high, coord (a z) = b + q z at e
  refine ⟨M,mem,D.finite_packet a M m b h ?_ ⟨_,one_ne_zero,?_⟩⟩
  · have t := (tendsto_q.mono_right nhdsWithin_le_nhds).const_add b
    rw [add_zero] at t
    exact t.congr' (e.mono fun _ k => k.symm)
  · apply tendsto_const_nhds.congr'
    filter_upwards [e] with z hz
    simp [hz,q_ne]

variable {D} in
lemma Negative.single {M r} (h : D.Negative M r) (i) (e : D.cycleLength r i = 1) :
    proj Unit ℂ i * M.val = -(proj Unit ℂ i) := by
  simpa [e] using h.power i

lemma projectorPair : ∃ a b, a ≠ b ∧ blockProj Unit a + blockProj Unit b ∈ algebra D.U.toArithmeticSystem := by
  obtain ⟨M,mem,r,R,n⟩ := D.packet _ (Or.inr rfl)
  have card : Set.ncard {i | r i = D.d} = 2 := by
    rw [R.card, D.multiplicity _ _ D.f_d (by exact_mod_cast D.d_bounds.1.ne'), ite_eq_left rfl]
  obtain ⟨a,b,ne,eq⟩ := Set.ncard_eq_two.mp card
  have p : (2⁻¹ : ℂ) • (1 - M.val^2) = blockProj Unit a + blockProj Unit b := by
    refine proj_ext (fun i => ?_)
    have nz : r i ≠ 0 :=
      fun z => (show (D.c:ℂ) ≠ 0 by exact_mod_cast D.c_neg.ne)
        ((R.root i).symm.trans (by rw [z,D.f_zero]))
    have s := (R.size i).trans (D.multiplicity _ _ (R.root i) nz)
    have iff : r i = D.d ↔ i = a ∨ i = b := Set.ext_iff.mp eq i
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_add, proj_blockProj,
      proj_blockProj]
    split at s
    · rename_i h
      have w := n.power i
      rw [s] at w
      rw [w, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
      rcases iff.mp h with rfl|rfl <;> simp [ne,Ne.symm ne]
    · rename_i h
      obtain ⟨u,v⟩ := not_or.mp (mt iff.mpr h)
      rw [ite_eq_right u, ite_eq_right v, sq, ← Matrix.mul_assoc, n.single i s, Matrix.neg_mul,
        n.single i s]
      simp
  exact ⟨a,b,ne,p ▸ (algebra D.U.toArithmeticSystem).smul_mem
    (sub_mem (one_mem _) (pow_mem mem 2)) _⟩

lemma conjProj {s t} (e : D.H.loc s = D.H.loc t)
    {a b} (d : D.J.loc (D.g.sheetLift a s) = D.J.loc (D.g.sheetLift b t)) :
    mc D.U.toArithmeticSystem e * blockProj Unit a * mc D.U.toArithmeticSystem e.symm = blockProj Unit b := by
  have c : mc D.U.toArithmeticSystem e * blockProj Unit a = blockProj Unit b * mc D.U.toArithmeticSystem e := by
    change mc (D.g.arithmeticSystem D.W.toArithmeticSystem) e * _ = _ * mc (D.g.arithmeticSystem D.W.toArithmeticSystem) e
    rw [blockProj, blockProj, Matrix.mul_assoc (proj Unit ℂ b)ᵀ,
      ← Matrix.mul_assoc (mc _ e), D.g.col _ e d, D.g.row _ e d, Matrix.mul_assoc]
  rw [c, Matrix.mul_assoc, mc, mc, ← Matrix.map_mul, ← Units.val_mul,
    ← ArithmeticSystem.shift_trans]
  simp

lemma projectorPairAt (k : D.I) :
    ∃ l, k ≠ l ∧ blockProj Unit k + blockProj Unit l ∈ algebra D.U.toArithmeticSystem := by
  obtain ⟨a,b,ne,h⟩ := D.projectorPair
  let s := D.H.zero
  obtain ⟨t,x⟩ := D.g.sheetLift_onto k (D.g.sheetLift a s)
  have e : D.H.loc s = D.H.loc t := by
    rw [← D.g.sheetLift_over a s, ← x, D.g.sheetLift_over]
  obtain ⟨l,y⟩ := D.g.sheetLift_surj t _ ((D.g.sheetLift_over b s).trans e)
  refine ⟨l,by rintro rfl; exact ne (D.g.sheetLift_inj s ((congrArg D.J.loc x.symm).trans y)), ?_⟩
  have m := mul_mem (mul_mem (mc_mem _ e) h) (mc_mem _ e.symm)
  rwa [mul_add, add_mul, D.conjProj e (congrArg D.J.loc x.symm), D.conjProj e y.symm] at m

lemma rich : Rich D.U.toArithmeticSystem := by
  obtain ⟨M,mem,r,R,n⟩ := D.packet _ (Or.inl rfl)
  obtain ⟨k,ek⟩ := Set.ncard_eq_one.mp ((R.card 1).trans D.multiplicity_one)
  have iff (i) : r i = 1 ↔ i = k := Set.ext_iff.mp ek i
  obtain ⟨l,ne,p⟩ := D.projectorPairAt k
  have one : D.cycleLength r k = 1 := by rw [R.size, (iff k).mpr rfl, D.multiplicity_one]
  have not_one := mt (iff l).mp (Ne.symm ne)
  have many : 1 < D.cycleLength r l := by
    have z : r l = 0 := by
      by_contra nz
      exact (mul_ne_zero (pow_ne_zero _ nz) (sub_ne_zero.mpr not_one)) (R.root l)
    rw [R.size, z]
    exact D.multiplicity_zero
  obtain ⟨j,e,u,s,w⟩ := n.moves l many
  have v : j ≠ k := fun a => not_one (e.symm.trans ((iff j).mpr a))
  have z : (blockProj Unit k + blockProj Unit l) * M.val *
      (blockProj Unit k + blockProj Unit l) = -blockProj Unit k := by
    refine proj_ext (fun i => ?_)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_add (proj Unit ℂ i),
      Matrix.mul_neg, proj_blockProj, proj_blockProj]
    by_cases a : i = k
    · subst i
      rw [ite_eq_left rfl, ite_eq_right ne, add_zero, n.single k one, Matrix.neg_mul, Matrix.mul_add,
        proj_blockProj, proj_blockProj, ite_eq_left rfl, ite_eq_right ne, add_zero]
    rw [ite_eq_right a, zero_add]
    split
    · rename_i b
      subst i
      rw [w, Matrix.smul_mul, Matrix.mul_add, proj_blockProj, proj_blockProj,
        ite_eq_right v, ite_eq_right u]
      simp
    · simp
  have h := neg_mem (mul_mem (mul_mem p mem) p)
  rw [z, neg_neg] at h
  exact D.g.rich_of_proj _ D.W_rich h

end Clean.Data
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
