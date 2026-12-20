module
public import OAI.NumberTheory.BSD.C02.LA.Scale
public import OAI.NumberTheory.BSD.C02.Tent.Bud
public import OAI.NumberTheory.BSD.C02.Compare.Path
public import OAI.NumberTheory.BSD.C02.Charge.Run

set_option autoImplicit false

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02

abbrev Duo.staff (B : Bench) (A : HeckeWeil.Ent.Reg B.size.ent) :
    Duo B (B.grid.label A) :=
  Duo.ofNotes B fun v => Note.staff v.val.1 (letter A) 1

abbrev Duo.X (B : Bench) {T : Target B.F B.size} (b : Bud T) (N : Modulus) :
    Duo B (B.grid.label (T.lab N)) :=
  Duo.ofNotes B fun v => b.X N v.val

structure Album.Covers [Timbre] {B : Bench} (P : Album B) (R : Run B) : Prop where
  staff (A) :
    (Duo.staff B A).Realized R → P.plays (Duo.staff B A) 0
  X (T : Target B.F B.size) (b : Bud T)
      (hb : b.Displays (fun c => Cart.run c))
      (N : Modulus)
      (hN : ∀ v : B.V, Bud.Room T N v.val)
      (hw : T.B.h * Real.log 2 < N.w) :
    (Duo.X B b N).Realized R → P.plays (Duo.X B b N) (T.price B.C N.w)

namespace Target
variable {K : NF} {s : Scale}

theorem price_nonneg (T : Target K s) {C w : ℝ} (hC : 0 ≤ C) (hw : 0 ≤ w) :
    0 ≤ T.price C w :=
  mul_nonneg (mul_nonneg T.X.mult_nonneg T.B.M_pos.le) <|
    add_nonneg hw <| mul_nonneg T.B.pos.le <| mul_nonneg hC <|
      add_nonneg T.F.R_nonneg T.B.band.log_pos.le

set_option backward.isDefEq.respectTransparency false in
theorem exists_room (T : Target K s) (S : Finset K.Pl) (w : ℝ) :
    ∃ N : Modulus, w < N.w ∧ ∀ v ∈ S, Bud.Room T N v := by
  classical
  induction S using Finset.induction with
  | empty =>
    obtain ⟨k,h⟩ := exists_nat_gt (w / Real.log 2)
    rw [div_lt_iff₀ (Real.log_pos (by norm_num))] at h
    refine ⟨Modulus.digit ⟨2, Nat.prime_two⟩ k, ?_, by simp⟩
    simpa using h
  | @insert v S _ IH =>
    obtain ⟨N,hw,hN⟩ := IH
    obtain ⟨k,hk⟩ := exists_nat_gt T.B.h
    refine ⟨N * Modulus.digit v.1 k,
      hw.trans_le (le_add_of_nonneg_right (Modulus.digit v.1 k).w_nonneg), ?_⟩
    intro x hx n
    rcases Finset.mem_insert.mp hx with rfl | h
    · rw [Modulus.mul_val, Modulus.digit_val]
      apply dvd_mul_of_dvd_right
      apply pow_dvd_pow
      exact Nat.ceil_le.mpr (by push_cast; gcongr)
    · exact dvd_mul_of_dvd_left (hN _ h n) _

end Target
end OAI.NumberTheory.BSD.C02
