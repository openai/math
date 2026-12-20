module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Star
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal
public import OAI.NumberTheory.BSD.RADCOM.HMat.Schur
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Existence of fresh query settings

Given legal X and any link z, we can always adjoin a fresh anchor,
ask there, with covariance block augmented by z and arbitrary
sufficiently large diagonal.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Filter

variable {I J : Type} {P : Pins I}

namespace Pins
variable [Finite I] {X : HMat I}

theorem floor_map_inl [Finite J] (h : P.base.PosDef) :
    (P.map (.inl : I ↪ I ⊕ J)).floor = P.floor.block 0 1 := by
  rw [floor_map_formula P _ h]
  change 1 + (P.floor - 1).pull (QMat.select Sum.inl) = _
  hmat

theorem Legal.aug (hx : P.Legal X) (z : QCol I) (d : ℝ) :
    (P.map .inl).Legal (X.aug z d) ↔ 1 + (X - P.floor)⁻¹.quad z < d := by
  have hp := hx.base_pos
  rw [legal_iff, and_iff_right (base_map_pos P _ hp), floor_map_inl hp,
    HMat.aug, HMat.sub_block, sub_zero, ← HMat.scalar_one, ← HMat.scalar_sub,
    ← HMat.aug, HMat.posDef_aug_iff, and_iff_right hx.margin]
  simp only [lt_sub_iff_add_lt']

theorem Legal.eventually_aug (hx : P.Legal X) (z : QCol I) :
    ∀ᶠ d in atTop, (P.map .inl).Legal (X.aug z d) := by
  simp only [hx.aug]
  exact eventually_gt_atTop _

end Pins

theorem PinEmb.Fresh.free [Fintype I] [Fintype J] {P' : Pins J}
    {e : PinEmb P P'} {q : J → Signal} (h : e.Fresh q) : e.Free :=
  e.free_of_surjective h.surj

namespace Ind

/-- Query a new anchor with unit mixed. -/
def probe (I : Type) {b : ℝ} (hb : 0 ≤ b) (h : ℝ) : Ind (I ⊕ Unit) where
  ask := Sum.elim (fun _ => 0) (fun _ => .std 1)
  b := b
  h := max b h
  nonneg := hb
  fits := le_max_left _ _

variable [Fintype I] {b : ℝ} (hb : 0 ≤ b) (h : ℝ)

theorem fresh_probe (P : Pins I) :
    (P.mapEmb .inl).Fresh (probe I hb h).ask :=
  ⟨Function.surjective_id, fun _ => rfl⟩

theorem col_probe :
    (probe I hb h).col = QMat.unitCol (.inr ()) := by
  classical
  apply QMat.ext
  rintro (i|⟨⟩) ⟨⟩
  · change Signal.q 0 = _
    simp [QMat.unitCol_apply]
  · change Signal.q (.std 1) = _
    simp [QMat.unitCol_apply]

end Ind

namespace Kit
variable (s : Kit) [Fintype I]

omit [Fintype I] in
theorem M_aug (X : HMat I) (z : QCol I) (d : ℝ) :
    s.M (X.aug z d) (QMat.unitCol (.inr ())) = s.a * d := by
  rw [M, HMat.quad_unitCol]
  rfl


theorem exists_fresh {X} (hx : P.Legal X) (z : QCol I) (t h : ℝ) :
    ∃ (J : Type) (_ : Fintype J) (Q : Pins J) (e : PinEmb P Q) (v : Ind J) (X' : HMat J),
      e.Fresh v.ask ∧ Q.Legal X' ∧ X'.select e.anc = X ∧
      QMat.select e.anc * (X'.mat * v.col) = z ∧ v.b = s.M X' v.col + t ∧ h ≤ v.h := by
  obtain ⟨d, hd, hb⟩ := ((hx.eventually_aug z).and (eventually_ge_atTop (-t / s.a))).exists
  have hb' : 0 ≤ s.a * d + t := by
    rw [← sub_neg_eq_add, sub_nonneg, mul_comm]
    exact (div_le_iff₀ (by exact_mod_cast s.pos : (0 : ℝ) < s.a)).mp hb
  refine ⟨I ⊕ Unit, inferInstance, _, P.mapEmb .inl, .probe I hb' h, _, Ind.fresh_probe .., hd,
    ?_, ?_, ?_, le_max_right _ _⟩
  · change (X.aug z d).select Sum.inl = X
    hmat
  · rw [Ind.col_probe]
    change QMat.select Sum.inl * ((X.aug z d).mat * QMat.unitCol (Sum.inr ())) = z
    hmat
  · rw [Ind.col_probe, M_aug]
    rfl

end Kit
end OAI.NumberTheory.BSD.RADCOM.C10
