module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Herm.Positive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TwoBasis
import Mathlib.Tactic.Module

/-!
# Kähler linear algebra and Hodge types

Lefschetz has type (1,1), so Λ has type (-1,-1) (use the sl₂ centralizer
lemma with an angular weight measuring type difference). Thus W sends
(p,q) to (n-q,n-p), which implies orthogonality of Hodge types for the
Hodge pairing.

Also: primitive polarization formula.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Blade VK
open Complex (I)
open Module (End finrank)
open scoped ComplexConjugate ComplexOrder

variable {E : Type} [AddCommGroup E] [Module ℝ E]
variable (J : Turn E)
variable {p q : ℤ} {a b : Blade E}

namespace Turn

lemma invariant_iff_both :
    Deg 2 a ∧ pull J.i a = a ↔ J.Both 1 1 a := by
  refine ⟨?_, fun ha ↦ ⟨ha.degree, by simp [J.pull_i ha]⟩⟩
  rintro ⟨hd, hi⟩
  apply J.bi.both_of_left _ hd
  suffices h : ∀ p : ℤ, p ≠ 1 → J.left p a = 0 by
    apply J.leftTint.part_ext
    intro p
    rw [J.leftTint.part_part]
    split
    · subst p; rfl
    · exact (h p ‹_›).symm
  intro p hp
  have hb := J.bi.of_total hd p
  have he := J.pull_i hb
  rw [J.respects_self.pull_left, hi] at he
  by_contra hz
  have hp0 : ¬p < 0 := fun h ↦ hz (hb.left.eq_zero_of_neg h)
  have hp2 : ¬2-p < 0 := fun h ↦ hz (hb.right.eq_zero_of_neg h)
  have hI : I ^ (p - (2-p)) = -1 := by
    rcases show p = 0 ∨ p = 2 by omega with rfl|rfl <;> norm_num
  rw [hI, neg_one_smul] at he
  apply smul_ne_zero (by norm_num : (2:ℂ) ≠ 0) hz
  rw [two_smul]
  exact add_eq_zero_iff_eq_neg.mpr he

lemma tau_both (ha : J.Both p q a) :
    J.tau a = I^(p-q) • bar a := by
  have hi := J.pull_i (J.bar_both ha)
  have hh : J.i.comp (-J.i) = LinearMap.id := LinearMap.ext fun _ ↦ by simp
  calc
    J.tau a = pull (-J.i) (bar a) := J.tau_apply _
    _ = pull (-J.i) (I^(p-q) • pull J.i (bar a)) := by
      rw [hi, smul_smul, ← zpow_add₀ Complex.I_ne_zero, sub_add_sub_cancel, sub_self,
        zpow_zero, one_smul]
    _ = _ := by rw [map_smul, pull_pull, hh, pull_id]

lemma both_tau (ha : J.Both p q a) : J.Both q p (J.tau a) := by
  rw [J.tau_both ha]
  exact (J.bar_both ha).smul _

lemma rev_left (p) (a) : rev (J.left p a) = J.left p (rev a) := by
  apply J.bi.map_left
  intro p q a ha
  rw [rev_deg ha.degree]
  exact ha.left.smul _

/-- Angular weight p-q on (p,q). -/
@[expose] def angle : End ℂ (Blade E) :=
  (2:ℂ) • J.leftTint.weight - total.weight

lemma angle_both (ha : J.Both p q a) : J.angle a = (p-(q:ℂ)) • a := by
  rw [angle, LinearMap.sub_apply, LinearMap.smul_apply,
    total.weight_deg ha.degree, J.leftTint.weight_deg ha.left]
  push_cast
  module

lemma both_of_angle (hd : Deg (p+q) a)
    (ha : J.angle a = (p-(q:ℂ)) • a) : J.Both p q a := by
  apply J.bi.both_of_left _ hd
  rw [angle, LinearMap.sub_apply, LinearMap.smul_apply, total.weight_deg hd,
    sub_eq_iff_eq_add, Int.cast_add] at ha
  apply J.leftTint.deg_iff_weight.mpr
  apply smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0)
  dsimp only
  rw [ha]
  module

lemma level_angle : level * J.angle = J.angle * level := by
  apply LinearMap.ext
  intro a
  induction a using J.bi.induction with
  | both p q x hx =>
    rw [End.mul_apply, End.mul_apply, level_deg hx.degree, map_smul,
      J.angle_both hx, map_smul, level_deg hx.degree, smul_comm]
  | add _ _ h k => rw [map_add, map_add, h, k]

end Turn

namespace Herm

variable {J} (g : Herm J)

lemma both_omega : J.Both 1 1 g.ω := J.invariant_iff_both.mp ⟨g.deg, g.invariant⟩

lemma both_L (ha : J.Both p q a) : J.Both (p+1) (q+1) (g.L a) := by
  rw [L_apply]
  exact (g.both_omega.mul ha).congr (add_comm ..) (add_comm ..)

lemma L_angle : g.L * J.angle = J.angle * g.L := by
  apply LinearMap.ext
  intro a
  induction a using J.bi.induction with
  | both p q x hx =>
    rw [End.mul_apply, End.mul_apply, J.angle_both hx,
      J.angle_both (g.both_L hx), map_smul]
    simp
  | add _ _ h k => rw [map_add, map_add, h, k]

variable [FiniteDimensional ℝ E]

lemma lam_angle : g.lam * J.angle = J.angle * g.lam :=
  g.triple.centralizes _ g.L_angle J.level_angle

lemma angle_W (a) : J.angle (g.W a) = g.W (J.angle a) :=
  natural_weyl g.triple.nil_e g.triple.nil_f g.triple.nil_e g.triple.nil_f
    J.angle (fun x ↦ DFunLike.congr_fun g.L_angle.symm x)
    (fun x ↦ DFunLike.congr_fun g.lam_angle.symm x) a

lemma both_lam (ha : J.Both p q a) : J.Both (p-1) (q-1) (g.lam a) := by
  apply J.both_of_angle ((g.deg_lam ha.degree).congr (by omega))
  rw [← End.mul_apply, ← g.lam_angle, End.mul_apply, J.angle_both ha, map_smul]
  push_cast
  congr 1
  ring

lemma both_W (ha : J.Both p q a) : J.Both (half E-q) (half E-p) (g.W a) := by
  have hd : 2 * half E = finrank ℝ E := J.twice
  apply J.both_of_angle ((g.deg_W ha.degree).congr (by omega))
  rw [g.angle_W, J.angle_both ha, map_smul]
  push_cast
  congr 1
  ring

lemma lam_left (p a) : g.lam (J.left p a) = J.left (p-1) (g.lam a) :=
  J.bi.map_left_shift J.leftTint g.lam (-1) (fun _ _ _ h ↦ (g.both_lam h).left) p a

lemma through_left (ha : J.Left p a) : J.Left (half E-p) (g.W (J.tau a)) := by
  refine J.bi.induction_left (P := fun x ↦ J.Left (half E-p) (g.W (J.tau x))) ?_ ?_ ha
  · exact fun _ _ h ↦ (g.both_W (J.both_tau h)).left
  · intro _ _ _ _ h k
    rw [map_add, map_add]
    exact h.add k

lemma h_zero_left_of_ne (ha : J.Left p a) (hb : J.Left q b) (hne : p ≠ q) :
    g.h a b = 0 := by
  have hr : J.Left p (rev a) := by
    rw [← ha.eq, J.rev_left]
    exact J.leftTint.deg_part ..
  have h := hr.mul (g.through_left hb)
  rw [← pair_zero_iff, pair, ← h.eq, J.top_part_left, _root_.ite_eq_right]
  unfold half
  omega

lemma h_left (p a b) : g.h (J.left p a) b = g.h a (J.left p b) :=
  g.h_part_aux J.leftTint (fun _ _ _ _ ↦ g.h_zero_left_of_ne) p a b

lemma h_right (q a b) : g.h (J.right q a) b = g.h a (J.right q b) := by
  apply (starRingEnd ℂ).injective
  rw [← h_bar, ← h_bar, J.bar_right, J.bar_right, h_left]

lemma h_left_le (p a) : g.h (J.left p a) (J.left p a) ≤ g.h a a := by
  apply g.h_le_of_proj
  rw [← h_left g _ _ a, (J.leftTint.deg_part p a).eq]

lemma W_middle (ha : Deg (half E) a) (hp : g.L a = 0) : g.W a = a := by
  rw [W, g.triple.primitive 0]
  · simp
  · rw [level_deg ha, Int.cast_natCast, sub_self]; simp
  · simpa using hp

/-- Middle primitive polarization identity at a point. -/
lemma pair_middle (ha : Deg (half E) a) (hb : J.Both p q b)
    (hd : p+q = half E) (hp : g.L b = 0) :
    g.pair a b = (revSign (half E) * I^(p-q)) • (a * bar b) := by
  have hd' : (half E : ℤ) + half E = finrank ℝ E := by
    rw [← two_mul]
    exact_mod_cast J.twice
  rw [pair, rev_deg ha, ← tau_W,
    W_middle _ (hb.degree.congr hd) hp, J.tau_both hb,
    smul_mul_assoc, mul_smul_comm, smul_smul, map_smul]
  rw [((ha.mul (deg_bar (hb.degree.congr hd))).congr hd').eq]

private lemma revSign_eq (k : ℤ) : revSign k = I^(k * (k-1)) := by
  rw [revSign, ← (show I^(2:ℤ) = -1 from Complex.I_sq), ← zpow_mul,
    Int.mul_ediv_cancel']
  rw [mul_comm]
  simpa using Int.two_dvd_mul_add_one (k-1)

lemma pair_even (ha : Deg (half E) a) (hb : J.Both p q b)
    (hd : p+q = half E) (he : Even (half E)) (hp : g.L b = 0) :
    g.pair a b = (-1:ℂ)^p • (a * bar b) := by
  rw [g.pair_middle ha hb hd hp, revSign_eq, ← zpow_add₀ Complex.I_ne_zero]
  obtain ⟨m,hm⟩ := he
  have hw : (half E:ℤ) = 2*m := by rw [hm, Nat.cast_add, two_mul]
  have hq : q = 2 * (m:ℤ) - p := by omega
  have h : (half E:ℤ)*(half E-1)+(p-q) = 4*((m:ℤ)^2-m)+2*p := by rw [hq,hw]; ring
  rw [h, zpow_add₀ Complex.I_ne_zero, zpow_mul,
    show I^(4:ℤ) = 1 from Complex.I_pow_four, one_zpow, one_mul, zpow_mul,
    show I^(2:ℤ) = -1 from Complex.I_sq]

lemma L_top_left (ha : J.Left (half E) a) : g.L a = 0 := by
  rw [L_apply, ← (g.both_omega.left.mul ha).eq]
  exact J.left_of_lt (by unfold half; omega) _

lemma pair_top (ha : J.Both (half E) 0 a) (hb : J.Both (half E) 0 b) :
    g.pair a b = I^(half E ^ 2) • (a * bar b) := by
  rw [g.pair_middle (ha.degree.congr (add_zero _)) hb (add_zero _) (g.L_top_left hb.left),
    revSign_eq, sub_zero, ← zpow_add₀ Complex.I_ne_zero]
  have h : (half E:ℤ)*(half E-1)+half E = (↑(half E ^ 2):ℤ) := by rw [Nat.cast_pow]; ring
  rw [h, zpow_natCast]

/-- Lowering commutator expression for the adjoint of multiplication
by an antiholomorphic covector. -/
lemma erase_red {l} (hl : J.Red l) (a) :
    g.erase l a = I • (g.lam (bar (of l) * a) - bar (of l) * g.lam a) := by
  have ht : J.tau (I • bar (of l)) = of l := by
    rw [J.tau_smul, J.tau_both (J.bar_both hl.both), bar_bar,
      smul_smul, sub_zero, zpow_one, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [g.erase_eq_comm l _ ht, smul_mul_assoc, smul_mul_assoc, map_smul, smul_sub]

end Herm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
