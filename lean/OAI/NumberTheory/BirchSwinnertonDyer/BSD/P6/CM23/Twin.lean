module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Ranks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Center
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Beta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Reduction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Center

/-!
The two curves' ingredients before the quotient comparison.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

open Common _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open scoped Real

abbrev X := E 34
abbrev Y := E 4658

open CategoryTheory in
theorem geo : Nonempty (X.toGS.bc (algebraMap ℚ (AlgebraicClosure ℚ)) ≅
    Y.toGS.bc (algebraMap ℚ (AlgebraicClosure ℚ))) := by
  obtain ⟨u,h⟩ := IsAlgClosed.exists_pow_nat_eq (137:AlgebraicClosure ℚ) (by decide : 0 < 2)
  exact ⟨twistIso _ _ u (by rw [show 4=2*2 by decide, pow_mul,h]; norm_num)⟩

theorem Pattern.tam {d : ℕ} [NeZero d] {S : Finset Nat.Primes} (s : Pattern d S)
    (p : Nat.Primes) :
    (E d).tamagawa (ratPlace p) = if p.val ∣ d then 4 else 1 := by
  rw [tamagawa s.sf]
  split_ifs with h e <;> try rfl
  exact (h ((s.bad p).mpr (Or.inl e))).elim

private theorem Pattern.total {d : ℕ} [NeZero d] {S : Finset Nat.Primes} (s : Pattern d S) :
    ∏ᶠ v, (E d).tamagawa v = 4 ^ (S.card + 1) := by
  let t : Nat.Primes := ⟨2,Nat.prime_two⟩
  have bad (p : Nat.Primes) : p.val ∣ d ↔ p ∈ insert t S := by
    rw [s.bad p, Finset.mem_insert]
    exact or_congr ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩ Iff.rfl
  rw [total_tamagawa d s.sf (insert t S)]
  · have n : t ∉ S := fun h => s.odd h rfl
    rw [← Finset.card_insert_of_notMem n, ← Finset.prod_const]
    exact Finset.prod_congr rfl (fun p hp => _root_.ite_eq_left ((bad p).mpr hp))
  · intro p hp
    apply (bad p).mp
    rw [p.prop.dvd_mul] at hp
    exact hp.elim (fun h => dvd_trans h ((s.bad t).mpr (Or.inl rfl))) id

private theorem period_scale {d : ℕ} [NeZero d] (s : Squarefree d) :
    (E d).period = (E 1).period / √(d:ℝ) := by
  rw [(period_beta (minimal d s)).2, (period_beta (minimal 1 squarefree_one)).2]
  simp

theorem group_t (r : Y.rank = 0) : Nat.card (Y.pts ℚ) = 4 := by
  obtain ⟨_,h⟩ := Y.exists_isMWBasis_of_rank r
  refine Eq.trans ?_ (tors_count shape_t.sf)
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv (p := (· ∈ Submodule.torsion ℤ (Y.pts ℚ)))
    (fun x => (Submodule.Quotient.mk_eq_zero _).mp (h.basis.ext_elem fun i => Fin.elim0 i)))).symm

theorem reg_e : X.regulator = (gram pq).det := X.regulator_eq_det basis.1

theorem B_t (r : Y.rank = 0) :
    Y.B = Y.period * 4 * Nat.card Y.Sha := by
  obtain ⟨_,h⟩ := Y.exists_isMWBasis_of_rank r
  have tot : ∏ᶠ v, Y.tamagawa v = 64 := shape_t.total.trans (by decide)
  rw [AV.B, Y.regulator_eq_det h, Matrix.det_isEmpty, Y.dual_torsCount, tot]
  rw [show Y.torsCount = 4 from tors_count shape_t.sf]
  push_cast
  ring

theorem B_e :
    X.B = X.period * X.regulator * Nat.card X.Sha := by
  have tot : ∏ᶠ v, X.tamagawa v = 16 := shape_e.total.trans (by decide)
  rw [AV.B, X.dual_torsCount, tot]
  rw [show X.torsCount = 4 from tors_count shape_e.sf]
  push_cast
  ring

theorem period_e : X.period = Real.Gamma (1/4)^2 / √(68*π) := by
  rw [X,(period_beta (minimal 34 shape_e.sf)).2, div_div,
    show 68*π = 2*π*34 by ring, Real.sqrt_mul (by positivity)]
  simp

theorem period_t : Y.period = X.period / √137 := by
  rw [Y, X, period_scale shape_t.sf, period_scale shape_e.sf, div_div,
    Nat.cast_ofNat,Nat.cast_ofNat, show (4658:ℝ) = 34*137 by norm_num, Real.sqrt_mul (by positivity)]

theorem lower_e : 2/3 < X.period := by
  apply lt_trans _ (period_beta (minimal 34 shape_e.sf)).1
  rw [Nat.cast_ofNat, lt_div_iff₀ (by positivity)]
  have : √34 < 6 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  linarith

/-- Signed central calculation for T. -/
theorem center_t : Y.entireL 1 = 64 * Y.period := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (show √4658 ≠ 0 by positivity))
  rw [Y, level_value_t.2, CAL.L.center, period_scale shape_t.sf]
  rw [Nat.cast_ofNat, Complex.ofReal_div]
  field_simp
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23
