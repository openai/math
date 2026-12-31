module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Scalar

/-!
# Low and high polynomials capture jumps

Integral divisibility in Light.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Local BKF

namespace Panel

section
variable {R S : Type} [Ring R] [Ring S] (p : ℕ)

def deepPoly (z : R) (l : List ℕ) := (l.map fun i : ℕ => z - (p:R)*i).prod
def highPoly (z : R) (l : List ℕ) := (l.map fun i => z ^ i - p).prod

lemma map_deepPoly (f : R →+* S) (z : R) (l : List ℕ) :
    f (deepPoly p z l) = deepPoly p (f z) l := by
  simp [deepPoly, map_list_prod, Function.comp_def]

lemma map_highPoly (f : R →+* S) (z : R) (l : List ℕ) :
    f (highPoly p z l) = highPoly p (f z) l := by
  simp [highPoly, map_list_prod, Function.comp_def]
end

variable {p : ℕ} [Fact p.Prime] (d : Panel p)

lemma bass_ok (w) : ∀ c ∈ d.bass w, ∃ j : ℕ, c = p ^ j := by
  intro c hc
  obtain ⟨i,-,hi⟩ := List.mem_flatMap.mp hc
  exact ⟨_, (List.mem_replicate.mp hi).2⟩

lemma treble_ok (w) : ∀ c ∈ d.treble w, 2 ≤ c := by
  intro c hc
  obtain ⟨i,-,hi⟩ := List.mem_flatMap.mp hc
  obtain ⟨-,rfl⟩ := List.mem_replicate.mp hi
  rw [pow_succ]
  exact (Fact.out : p.Prime).two_le.trans
    (Nat.le_mul_of_pos_left _ (pow_pos (Fact.out : p.Prime).pos _))

lemma flat_nonzero (p : ℕ) [Fact p.Prime] : Tilt.pFlat p ≠ 0 := by
  intro e
  exact z_ne_zero p (by rw [z,e]; simp)

lemma tone_ne_zero (x) : d.tone x ≠ 0 :=
  pow_ne_zero _ (flat_nonzero p)

lemma tone_tv (x) : tv (d.tone x) = (p : ℝ) ^ (d.u x-1) := by
  have := d.pos x
  change tv (Tilt.pFlat p ^ (p ^ (d.u x-1).toNat)) = _
  rw [tv_pow (flat_nonzero p),tv_pFlat,mul_one,Nat.cast_pow,← zpow_natCast,
      Int.toNat_of_nonneg (by omega)]

lemma beat_eq (x) : d.beatZ x = phi p (d.u x-1) (z p) := by
  have := d.pos x
  rw [beatZ,Light.lift_apply,tone,Steps.map_apply,map_pow,← z,← phi_nat_z,
      Int.toNat_of_nonneg (by omega)]

lemma scale_bound (x) : d.b x ≤ d.scale :=
  Int.toNat_le.mp (le_ciSup (d.b.map Int.toNat).step.finite_range.bddAbove x)

variable (p)

lemma bass_factor (u : ℤ) (i : ℕ) :
    ξ p (u - 1 - i) ∣ phi p (u-1) (z p) - (p:AinfC p) * (p ^ (p^i-1) : ℕ) := by
  have hi : 1 ≤ p^i := pow_pos (Fact.out : p.Prime).pos _
  have z_eq : phi p (u-1-i) (z p) ^ p^i = phi p (u-1) (z p) := by
    rw [← map_pow,← phi_nat_z,← phi_add,sub_add_cancel]
  rw [Nat.cast_pow,← pow_succ',Nat.sub_add_cancel hi,← z_eq]
  exact sub_dvd_pow_sub_pow ..

lemma treble_factor (u : ℤ) (i : ℕ) :
    ξ p (u+i) ∣ phi p (u-1) (z p) ^ p^(i+1) - p := by
  rw [← map_pow,← phi_nat_z,← phi_add,show u-1 + ↑(i+1 : ℕ) = u+i by omega]
  exact dvd_rfl

lemma bass_chain (u : ℤ) (n w : ℕ) :
    jump p ↑(u-n) u ^ w ∣ deepPoly p (phi p (u-1) (z p))
      ((List.range n).flatMap fun i => List.replicate w (p ^ (p^i - 1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have dv : jump p ↑(u-(n+1 : ℕ)) ↑(u-n) ∣ ξ p (u-1-n) := by
      rw [show u - ↑(n+1 : ℕ) = u-1-n by omega,
          show u - ↑n = u-1-n+1 by omega]
      exact (jump_assoc_succ ..).dvd
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,
        deepPoly,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate]
    have le : u - ↑(n+1 : ℕ) ≤ u-n := by omega
    rw [← jump_mul_jump p (WithBot.coe_le_coe.mpr le)
        (WithBot.coe_le_coe.mpr (by omega)),mul_pow,mul_comm]
    exact mul_dvd_mul ih (pow_dvd_pow_of_dvd (dvd_trans dv (bass_factor ..)) _)

lemma treble_chain (u : ℤ) (n w : ℕ) :
    jump p u ↑(u+n) ^ w ∣ highPoly p (phi p (u-1) (z p))
      ((List.range n).flatMap fun i => List.replicate w (p ^ (i+1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,
        highPoly,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,
        show u + ↑(n+1 : ℕ) = u+n+1 by omega]
    have le : u ≤ u+n := by omega
    rw [← jump_mul_jump p (WithBot.coe_le_coe.mpr le)
        (WithBot.coe_le_coe.mpr (by omega)),mul_pow]
    exact mul_dvd_mul ih (pow_dvd_pow_of_dvd
      (dvd_trans (jump_assoc_succ p (u+n)).dvd (treble_factor ..)) _)

variable {p}

abbrev stepJump (l u : IndexFn p) : Light p := l.map₂ u (fun a b => jump p a b)

lemma bass_dvd (w : ℕ) :
    stepJump d.l d.u ^ w ∣ deepPoly p d.beatZ (d.bass w) :=
  Steps.dvd_iff.mpr fun x => by
    change jump p (d.l x) (d.u x) ^ w ∣ Steps.eval x (deepPoly ..)
    rw [map_deepPoly, show Steps.eval x d.beatZ = _ from d.beat_eq x]
    have le : d.u x - d.scale ≤ d.l x :=
      (sub_nonpos.mpr ((d.ub x).trans (d.scale_bound x))).trans (d.lo x)
    refine dvd_trans (pow_dvd_pow_of_dvd ?_ _) (bass_chain p (d.u x) d.scale w)
    rw [← jump_mul_jump p (WithBot.coe_le_coe.mpr le) (WithBot.coe_le_coe.mpr (d.lu x))]
    exact dvd_mul_left _ _

lemma treble_dvd (w : ℕ) :
    stepJump d.u d.b ^ w ∣ highPoly p d.beatZ (d.treble w) :=
  Steps.dvd_iff.mpr fun x => by
    change jump p (d.u x) (d.b x) ^ w ∣ Steps.eval x (highPoly ..)
    rw [map_highPoly, show Steps.eval x d.beatZ = _ from d.beat_eq x]
    have le : d.b x ≤ d.u x + d.scale := by
      have := d.scale_bound x
      have := d.pos x
      omega
    refine dvd_trans (pow_dvd_pow_of_dvd ?_ _) (treble_chain p (d.u x) d.scale w)
    rw [← jump_mul_jump p (WithBot.coe_le_coe.mpr (d.ub x)) (WithBot.coe_le_coe.mpr le)]
    exact dvd_mul_right _ _

end Panel

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
