module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Basic

/-!
# Jet-triangular families

If sections (or raw functions) have distinct vanishing orders with
unit leading jets, vanishing of a linear combination means vanishing
of all low-order coefficients. In that case compute the next jet by
the corresponding coefficient.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

variable {E : Curve} {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
  {ι : Type*} {P : E.Proj A} {s : ι → (E.X A).Fn} {ord : ι → ℕ}

structure JetTri (E : Curve) {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
    (P : E.Proj A) (s : ι → (E.X A).Fn) (ord : ι → ℕ) : Prop where
  inj : Function.Injective ord
  van (i : ι) : E.Van P (ord i) (s i)
  unit (i : ι) : IsUnit (E.jet P (ord i) (s i))

namespace JetTri

variable [Fintype ι] (h : E.JetTri P s ord) {c : ι → A} {r : ℕ}
include h

private theorem jet_sum_aux (i : ι) (hc : ∀ j, ord j < ord i → c j = 0) :
    E.jet P (ord i) (∑ j, c j • s j) = c i * E.jet P (ord i) (s i) := by
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, smul_eq_mul]
  · intro j _ hji
    rcases lt_or_gt_of_ne (h.inj.ne hji) with hlt|hgt
    · rw [hc j hlt, zero_smul, map_zero]
    · rw [map_smul, (h.van j).jet_zero hgt, smul_zero]
  · simp

theorem van_sum_iff :
    E.Van P r (∑ i, c i • s i) ↔ ∀ i, ord i < r → c i = 0 := by
  constructor
  · intro hv
    induction r with
    | zero => simp
    | succ r ih =>
      have hlt := ih (hv.mono (Nat.le_succ r))
      intro i hi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with he|hl
      · subst r
        apply (h.unit i).mul_right_cancel
        rw [zero_mul, ← h.jet_sum_aux i hlt]
        exact hv.jet_zero hi
      · exact hlt i hl
  · intro hc
    rw [van_iff]
    intro j hj
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases lt_or_ge (ord i) r with hi|hi
    · rw [hc i hi,zero_smul,map_zero]
    · rw [map_smul, (h.van i).jet_zero (hj.trans_le hi), smul_zero]

theorem jet_of_van_sum (i : ι) (hv : E.Van P (ord i) (∑ j, c j • s j)) :
    E.jet P (ord i) (∑ j, c j • s j) = c i * E.jet P (ord i) (s i) :=
  h.jet_sum_aux i (h.van_sum_iff.mp hv)

theorem linearIndependent : LinearIndependent A s := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hv : E.Van P (ord i + 1) (∑ j, c j • s j) := by rw [hc]; exact van_zero
  exact h.van_sum_iff.mp hv i (Nat.lt_succ_self _)

end JetTri
end OAI.NumberTheory.BSD.RADCOM.Curve
