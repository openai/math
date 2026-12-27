module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Phase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Bearings.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Pos

/-!
# Proof of `Four` from our triple and the two leading coefficients.

This includes the specialization of the phase relations theorem.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Bearings
attribute [local instance] qAlg

variable {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n)

variable (E : EC ℚ)

theorem hasSum_twist (hp : χ.IsPrimitive) (hc : n.Coprime E.conductor)
    (s : ℂ) (hs : 3/2 < s.re) :
    HasSum (fun m : ℕ => χ m * E.an m / (m:ℂ)^s)
      ((E.twistEuler 1 (Representation.line χ.geo)).L (s-1)) := by
  refine Bearings.hasSum_twist χ E hp (fun p h => plain_ec E ((E.degree_two p).mpr ?_)) _ hs
  exact p.property.coprime_iff_not_dvd.mp (hc.of_dvd_left h)

variable {E U V : EC ℚ} {v h : ℝ}

structure Prices (U V : EC ℚ) (v h : ℝ) : Prop where
  period : 0 < v
  height : 0 < h
  value : U.entireL 1 = (Real.sqrt 2:ℂ) * v
  jet : V.entireL 1 = 0 ∧ deriv V.entireL 1 = (v:ℂ) * h


private abbrev eleven : Nat.Primes := ⟨11,by decide⟩

private def dial : Dial eleven 5 where
  ψ := psi 1
  large := by decide
  exactOrder := by
    have e : psi 1 ^ 5 = 1 := by
      ext a
      have h := a.ne_zero
      rw [MulChar.pow_apply_coe, psi_eq _ h, z_five, MulChar.one_apply (isUnit_iff_ne_zero.mpr h)]
    exact orderOf_eq_prime e (psi_ne (by decide))

private lemma twist (j : Five) : dial.twist j = psi j := by
  change psi 1 ^ j.val = _
  ext a
  have h := a.ne_zero
  rw [MulChar.pow_apply_coe, psi_eq _ h, psi_eq _ h, z_pow, ZMod.natCast_zmod_val, one_mul]

section

variable (ι : H →ₐ[ℚ] AlgebraicClosure ℚ)

private lemma cut : dial.Cut ι := by
  ext g
  change GalAbs.quotient ι g = 1 ↔ (psi 1).geo g = 1
  rw [← geo, show (1:Five).val=1 from rfl,pow_one,← omega_inj.eq_iff,map_one]

private lemma rep_eq (j) : rep ι j = Representation.line (psi j).geo := by
  ext g
  simpa [rep] using geo ι j g

private lemma simple {f L : ℂ → ℂ} (c : Continues f L) (z : f 1 = 0) (nz : deriv f 1 ≠ 0) :
    lead L = deriv f 1 := by
  have a : Differentiable ℂ (fun s => f (s+1)) := c.1.comp (differentiable_id.add_const 1)
  have b : Bearings.Continues (fun s => f (s+1)) L :=
    ⟨fun s _ => (a.analyticAt s).meromorphicAt, fun s hs => by
        simpa using c.2 (s+1) (by simp; linarith)⟩
  rw [b.simple (a.analyticAt _) (by simpa) (by simpa [deriv_comp_add_const]),
    deriv_comp_add_const, zero_add]

private theorem elliptic_phase (good : V.degree eleven = 2)
    {F : Five → ℂ → ℂ} {t : ℝ} (pos : 0 < t)
    (con : ∀ j, Continues (F j) ((V.traceKernel H).twistEuler 1 (rep ι j)).L)
    (jet : ∀ j, j ≠ 0 → F j 1 = 0 ∧ deriv (F j) 1 = t * d j) :
    Phase (fun j => deriv (F j) 1) := by
  have : NumberField H := {}
  have c := phase_relations_good V dial good
  have e j (hj : j ≠ 0) : arc (deriv (F j) 1).arg = -dial.bearings V.toAV j := by
    obtain ⟨z,s⟩ := jet j hj
    have nz : deriv (F j) 1 ≠ 0 := s.symm ▸ mul_ne_zero (by exact_mod_cast pos.ne') (d_ne hj)
    rw [← (c.trace (cut ι)).2, Dial.bearings, theta, twisted, twist, ← rep_eq ι, simple (con j) z nz]
    rfl
  refine phase pos (fun j hj => (jet j hj).2) ?_
  intro a b f h
  have h' : (a:ℚ) • (deriv (F 1) 1).arg + (b:ℚ) • (deriv (F 2) 1).arg + (f:ℚ) • Real.pi = (0:ℝ) := by
    simpa only [Rat.smul_def,Rat.cast_intCast] using h
  have r := congrArg arc h'
  rw [map_add,map_add,map_smul,map_smul,
    map_smul,map_zero, arc_pi, e _ (by decide), e _ (by decide), smul_neg,smul_neg, smul_zero,
    add_zero,← neg_add_rev,neg_eq_zero] at r
  have t := Fintype.linearIndependent_iff.mp c.five ![(a:ℚ),b] (by
    simpa [Fin.sum_univ_two] using (add_comm _ _).trans r)
  obtain rfl : a = 0 := by simpa using t 0
  obtain rfl : b = 0 := by simpa using t 1
  simpa [Real.pi_pos.ne'] using h

private theorem prod [NumberField H] (B : AV ℚ) (j : Fin 5) (s : ℂ) (hs : 1/2 < s.re) :
    ((B.traceKernel H).twistEuler 1 (rep ι j)).L s =
      ∏ k : {k : Fin 5 // k ≠ j}, (B.twistEuler 1 (rep ι k.val)).L s :=
  Rational.traceKernel_L B ι omega omega_inj finrank_H j hs

end

variable (p : Prices U V v h)
include p

theorem Triple.values (t : Triple E U V) (ι : H →ₐ[ℚ] AlgebraicClosure ℚ) (j) :
    ∃ f, Continues f (V.twistEuler 1 (rep ι j)).L ∧
      f 1 = (if j=0 then 0 else c j * v) ∧
      (j=0 → deriv f 1 = (v:ℂ) * h) ∧ (j ≠ 0 → f 1 ≠ 0) := by
  rcases eq_or_ne j 0 with rfl|hj
  · have e : rep ι 0 = Representation.trivial ℂ _ ℂ := by
      ext g
      simp [rep]
    rw [e, AV.twistEuler_one_trivial, _root_.ite_eq_left rfl]
    exact ⟨_,⟨V.entireL_differentiable, fun _ => V.entireL_eq_L⟩,p.jet.1,
      fun _ => p.jet.2, by simp⟩
  rw [rep_eq, _root_.ite_eq_right hj]
  refine ⟨_, ⟨V.differentiable_hue _, fun s hs => ?_⟩,t.central p.value hj,
    by simp [hj], fun _ => (t.calibration hj).2⟩
  exact (V.hasSum_hue _ hs).unique (hasSum_twist _ V (psi_primitive hj)
    ((by decide : Nat.Prime 11).coprime_iff_not_dvd.mpr t.eleven) _ hs)

theorem Triple.four_price (t : Triple E U V) (ι : H →ₐ[ℚ] AlgebraicClosure ℚ) :
    Four ι (V.traceKernel H) v h := by
  have : NumberField H := {}
  choose F con value der ne using t.values p ι
  have non (i) (hi : i ≠ 0) : F i 1 = c i * v := by simp [value,hi]
  have jet (i) := @jets F v h (fun j => (con j).1)
    (by simp [value]) (der 0 rfl) non ne i
  have b (j) : Continues (product F j) ((V.traceKernel H).twistEuler 1 (rep ι j)).L := by
    refine ⟨Differentiable.fun_finsetProd (fun k _ => (con k).1), fun s hs => ?_⟩
    refine Eq.trans ?_ (prod ι V.toAV j (s-1) (by simp; linarith)).symm
    rw [product,Finset.prod_subtype _ (p := fun i => i ≠ j) (by simp)]
    exact Finset.prod_congr rfl fun k _ => (con k.val).2 s hs
  refine ⟨product F,b,jet,?_,elliptic_phase ι ((V.degree_two _).mpr t.eleven)
    (scale_pos p.period p.height) b jet⟩
  rw [product]
  refine (Finset.prod_congr rfl (fun i hi => non i (Finset.mem_erase.mp hi).1)).trans ?_
  rw [Finset.prod_mul_distrib,prod_c,Finset.prod_const]
  rfl

theorem Prices.hasLead : HasLead V.euler.L 1 ((v:ℂ) * h) := by
  rw [← Nat.cast_one]
  refine ((V.hasLead_entireL_iff ..).mpr ?_).congr fun z hz => ?_
  · rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (V.entireL_differentiable.analyticAt _)]
    simp [p.jet.1, p.jet.2, p.period.ne', p.height.ne']
  · rw [V.entireL_eq_L (by simp; linarith), AV.L, add_sub_cancel_left]

theorem Triple.over_price [NumberField H] [Places H] (t : Triple E U V) :
    HasLead (V.bc (algebraMap ℚ H)).euler.L 1 (80/121 * (v:ℂ)^5 * h) := by
  obtain ⟨ι⟩ := embedding
  exact (t.four_price p ι).over_lead p.period p.hasLead

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic
