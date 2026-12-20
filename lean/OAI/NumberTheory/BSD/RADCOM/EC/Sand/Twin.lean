module
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Mist
import OAI.NumberTheory.BSD.RADCOM.HMat.Complex
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Card

/-!
# The twin map for a residual frame
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sand
open AG AG.Space C04.Raster Curve
open QMat (ofInt)
open scoped Quaternion

abbrev Chart := C04.Raster.Frame

variable {E : Curve} {g : ℕ} {r : Chart g}

/-- Integral companion giving scalar composition in both directions. -/
structure Twin (r : Chart g) where
  d : ℕ
  mat : QMat (Fin g) (Fin g)
  valid : r.Valid
  int : mat.EntriesIn qInt
  pos : 0 < d
  sq : d^2 = r.b
  left : mat * r.φ = d • 1
  right : r.φ * mat = d • 1

private lemma phi_ofInt (hr : r.Valid) : ofInt (ints r.φ) = r.φ :=
  QMat.ext fun i j => ints_cast hr.int i j

private lemma vol (hr : r.Valid) : (ints r.φ).det.natAbs ^ 2 = r.b := by
  have e := QMat.vol_ofInt (ints r.φ)
  rw [phi_ofInt hr, hr.vol] at e
  apply (Nat.cast_injective (R := ℝ))
  simp [e]

private lemma phi_pos (hr : r.Valid) : 0 < (ints r.φ).det.natAbs :=
  Nat.pos_of_ne_zero fun e => hr.bpos.ne' (by rw [←vol hr, e]; simp)

lemma twin (hr : r.Valid) : Nonempty (Twin r) := by
  let P := ints r.φ
  let J := P.det.sign • P.adjugate
  have e (n : ℕ) : ofInt (n • (1 : Matrix (Fin g) (Fin g) ℤ)) = n • 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, succ_nsmul, QMat.ofInt_add, ih, QMat.ofInt_one]
  refine ⟨⟨_,ofInt J,hr,fun i j => mem_qInt.mpr ⟨_,rfl⟩, phi_pos hr, vol hr, ?_, ?_⟩⟩
  · nth_rw 1 [←phi_ofInt hr]
    rw [←QMat.ofInt_mul]
    change ofInt ((P.det.sign • P.adjugate) * P) = _
    rw [smul_mul_assoc, Matrix.adjugate_mul, smul_smul, Int.sign_mul_self, natCast_zsmul, e]
  · nth_rw 1 [←phi_ofInt hr]
    rw [←QMat.ofInt_mul]
    change ofInt (P * (P.det.sign • P.adjugate)) = _
    rw [mul_smul_comm, Matrix.mul_adjugate, smul_smul, Int.sign_mul_self, natCast_zsmul, e]

lemma kernel_sites (E : Curve) (hr : r.Valid) :
    ∃ p : Fin r.b → Fin g → Site E, Function.Injective p ∧ ∀ j, act r.φ (p j) = 0 := by
  have ht (n : ℤ) (hn : n ≠ 0) :
      Nat.card {x : Site E // n • x = 0} = n.natAbs ^ 2 := by
    have : NeZero n.natAbs := ⟨(Int.natAbs_pos.mpr hn).ne'⟩
    rw [← E.nat_card_grid]
    apply Nat.card_congr
    exact (Equiv.refl _).subtypeEquiv (fun x => by
      rw [mem_grid]
      cases n <;> simp [negSucc_zsmul])
  let X := {p : Fin g → Site E // ∀ i, act r.φ p i = 0}
  have e : Nat.card X = r.b :=
    (card_integer_matrix_ker ht (ints r.φ) (Int.natAbs_pos.mp (phi_pos hr))).trans (vol hr)
  have : Finite X := (Nat.card_pos_iff.mp (show 0 < Nat.card X by rw [e]; exact hr.bpos)).2
  let f : Fin r.b ≃ X := (Finite.equivFinOfCardEq e).symm
  exact ⟨_, Subtype.val_injective.comp f.injective, fun j => funext (f j).property⟩

variable {G : Type*} [AddCommGroup G]

lemma act_nat {ι κ : Type} [Fintype κ] {A : QMat ι κ} (h : A.EntriesIn qInt)
    (n : ℕ) (x : κ → G) :
    act (n • A) x = n • act A x := by
  simpa using act_zsmul h (n : ℤ) x

namespace Twin

variable (J : Twin r)

lemma act_scale (z : Fin g → G) :
    act r.φ (act J.mat z) = J.d • z := by
  rw [←act_mul J.valid.int J.int, J.right, act_nat (QMat.entriesIn_one _), act_one]

lemma width_scale :
    r.φ.sq.pull J.mat = r.b • 1 := by
  rw [←QMat.sq_mul, J.right, ←J.sq, ←HMat.one_pull, width_pull_nsmul, HMat.pull_one]

lemma width_scale_left :
    J.mat.sq.pull r.φ = r.b • 1 := by
  rw [←QMat.sq_mul, J.left, ←J.sq, ←HMat.one_pull, width_pull_nsmul, HMat.pull_one]

end Twin
end OAI.NumberTheory.BSD.RADCOM.Sand
