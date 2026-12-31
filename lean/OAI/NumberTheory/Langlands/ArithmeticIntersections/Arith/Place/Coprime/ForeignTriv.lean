module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Central
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LineCoherence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime

/-!
Canonical trivialization of w-shifts on v-local objects if v,w coprime.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac


variable {R : Arith} {v w : R.Place} {X Y : R.C}

namespace Coprime
variable (h : v.Coprime w) (hx : v.IsLocal X) {a b c : ℝ}
include h hx

theorem foreign_trans_iso (hab : a ≤ b) : (w.trans a b X).IsIso := by
  have he : (w.trans a b X).Epic :=
    (w.proj_exact hab X).epic_iff.mpr ((h.reduce hx a b).eq_to _)
  have := hx.isTorsion
  have hh := R.deg_exact ⟨(w.trans a b X).ker.incl_monic, (w.trans a b X).exact_ker, he⟩
  rw [w.deg_shift, w.deg_shift, IsTorsion.rk_eq, zero_mul, zero_mul, add_zero] at hh
  exact (Mor.monic_iff_ker.mpr (R.eq_bot_of_deg_eq_zero (by simpa using hh.symm))).isIso he

private theorem existence (a : ℝ) :
    ∃ e : IsoA (w.shift a X) X, ∀ d, d ≤ a → d ≤ 0 →
      w.trans d a X ≫ₐ e.hom = w.trans d 0 X ≫ₐ (w.shiftUnit X).hom := by
  let m := min a 0
  have ha : m ≤ a := min_le_left ..
  have hz : m ≤ 0 := min_le_right ..
  let i := (h.foreign_trans_iso hx ha).iso
  refine ⟨i.symm.trans ((h.foreign_trans_iso hx hz).iso.trans (w.shiftUnit X)),
    fun d hd hd' => ?_⟩
  have hl : d ≤ m := le_min hd hd'
  rw [← w.trans_seq_trans hl ha, Mor.seq_assoc]
  change _ ≫ₐ i.hom ≫ₐ i.inv ≫ₐ _ = _
  rw [raₐ% i.hom_inv, ← w.trans_seq_trans hl hz, Mor.seq_assoc]
  rfl

-- Depends on proofs as arguments.
def foreign (h : v.Coprime w) (hx : v.IsLocal X) (a : ℝ) : IsoA (w.shift a X) X :=
  (existence h hx a).choose

private theorem spec {d : ℝ} (ha : d ≤ a) (hz : d ≤ 0) :
    w.trans d a X ≫ₐ (h.foreign hx a).hom =
      w.trans d 0 X ≫ₐ (w.shiftUnit X).hom :=
  (existence h hx a).choose_spec _ ha hz

theorem trans_foreign (hab : a ≤ b) :
    w.trans a b X ≫ₐ (h.foreign hx b).hom = (h.foreign hx a).hom := by
  have ha := min_le_left a 0
  have hz := min_le_right a 0
  apply (h.foreign_trans_iso hx ha).epic.cancel.mp
  rw [raₐ% (w.trans_seq_trans ha hab), spec _ _ (ha.trans hab) hz, spec _ _ ha hz]

theorem foreign_zero :
    (h.foreign hx 0).hom = (w.shiftUnit X).hom := by
  simpa using spec h hx (a := 0) le_rfl le_rfl

theorem foreign_nat (hy : v.IsLocal Y) (a : ℝ) (f : Mor X Y) :
    (w.shift a).map f ≫ₐ (h.foreign hy a).hom = (h.foreign hx a).hom ≫ₐ f := by
  have ha := min_le_left a 0
  have hz := min_le_right a 0
  apply (h.foreign_trans_iso hx ha).epic.cancel.mp
  rw [← raₐ% w.trans_nat, spec h hy ha hz, raₐ% w.trans_nat,
    raₐ% (spec h hx ha hz), w.shiftUnit_nat]

theorem foreign_tensor (hy : v.IsLocal (Y ⊗ₒ X)) (a : ℝ) :
    (h.foreign hy a).hom = (tAssoc _ _ _).hom ≫ₐ Y ◁ₐ (h.foreign hx a).hom := by
  have ha := min_le_left a 0
  have hz := min_le_right a 0
  apply (h.foreign_trans_iso hy ha).epic.cancel.mp
  erw [spec h hy ha hz, raₐ% w.trans_tensor, ← wl_seq, spec h hx ha hz,
    w.shiftUnit_tensor, raₐ% w.trans_tensor, ← wl_seq]

theorem foreign_mul (hab : a + b = c) :
    (w.shiftMul hab X).hom ≫ₐ (h.foreign hx c).hom =
      (w.shift b).map (h.foreign hx a).hom ≫ₐ (h.foreign hx b).hom := by
  subst c
  let P (x : ℝ) :=
    (w.shiftMul (rfl : x+b = _) X).hom ≫ₐ (h.foreign hx (x+b)).hom =
      (w.shift b).map (h.foreign hx x).hom ≫ₐ (h.foreign hx b).hom
  have same {x y} (le : x ≤ y) : P y ↔ P x := by
    unfold P
    rw [← ((w.shift b).map_isIso (h.foreign_trans_iso hx le)).epic.cancel,
      raₐ% (w.shift_trans rfl rfl le), h.trans_foreign hx (add_le_add_left le _),
      ← Mor.seq_assoc ((w.shift b).map _), ← AF.map_seq, h.trans_foreign hx le]
  apply (same (min_le_left a 0)).mpr
  apply (same (min_le_right a 0)).mp
  suffices hv : ∀ z (hz : 0+b=z),
      (w.shiftMul hz X).hom ≫ₐ (h.foreign hx z).hom =
      (w.shift b).map (h.foreign hx 0).hom ≫ₐ (h.foreign hx b).hom from hv _ rfl
  intro z hz
  have he : z = b := hz.symm.trans (zero_add b)
  cases he
  rw [w.shiftMul_zero_add, foreign_zero]

end Coprime
