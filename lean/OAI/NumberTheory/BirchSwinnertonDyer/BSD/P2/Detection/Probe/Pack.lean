module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Probe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Bands
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Probe
open SharedCat H

variable {A : Arith} [Shifts A] [Good A] (r : Probe) {T : Tape A} [T.Good]
variable {b : ℝ} {U : Cut (T.obj b)}

private lemma stretch (hu : Clear U) (n : ℕ) {P : Pole} (hp : 0 ≤ P) :
    ∃ Q : Pole, 0 ≤ Q ∧ Q.width = r.vol n ∧ P ⊓ Q = 0 ∧
      size (T.cut b Q ⊔ U) = size (r.K T b n ⊔ U) := by
  let B := r.B n
  have h := (T.orbit_kernel b (B.pulse_nonneg r.F r.g) (B.atLevel_pulse ..)).sup
    (T.orbit_clear r.F hu)
  obtain ⟨s,_,hs⟩ := P.exists_timeBound
  let z : TimeAxis := ⟨s - B.x,1⟩
  have e := h.size z
  rw [FreqBox.right_pulse,T.kernel_pulse,T.kernel_pulse] at e
  refine ⟨_, FreqBox.pole_nonneg _ _, ?_, ?_, e⟩
  · rw [FreqBox.width_pole_single, FreqBox.trans_μ,r.vol_eq]
    rfl
  · refine le_antisymm ?_ (le_inf hp (FreqBox.pole_nonneg _ _))
    rintro (v|y)
    · exact le_trans inf_le_right ((FreqBox.isAnchor_pole _ _ v).le)
    · by_cases hy : P (.inr y) = 0
      · exact le_trans inf_le_left hy.le
      refine le_trans inf_le_right ?_
      have ht : y.t < (B.trans z.t).x := by
        simpa [z] using (le_abs_self _).trans_lt (hs y hy)
      rw [FreqBox.pole_single_inr, _root_.ite_eq_right (fun h => ht.not_ge h.1.1)]
      rfl

lemma pack (hu : Clear U) (n k : ℕ) (hk : k * r.vol n ≤ b) :
    k * dirDist ⊤ (r.K T b n ⊔ U) ≤ dirDist ⊤ U := by
  suffices ∃ P : Pole, 0 ≤ P ∧ P.width = k * r.vol n ∧
      k * dirDist ⊤ (r.K T b n ⊔ U) ≤ dirDist ⊤ (T.cut b P ⊔ U) by
    obtain ⟨P,_,_,h⟩ := this
    exact h.trans (dirDist_mono le_rfl le_sup_right)
  induction k with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hk
    obtain ⟨P,hp,w,h⟩ := ih ((le_add_of_nonneg_right (r.vol_pos n).le).trans hk)
    obtain ⟨Q,hq,d,disj,e⟩ := r.stretch hu n hp
    refine ⟨P ⊔ Q,hp.trans le_sup_left,?_,?_⟩
    · rw [← zero_add (P ⊔ Q), ← disj, inf_add_sup, Pole.width_add, w, d,
        Nat.cast_succ,add_mul,one_mul]
    rw [Nat.cast_succ,add_mul,one_mul,T.cut_sup b hp hq]
    refine (add_le_add h le_rfl).trans (le_trans ?_
      (dirDist_mono le_rfl (le_inf (sup_le_sup inf_le_left le_rfl)
        (sup_le_sup inf_le_right le_rfl))))
    have i := size_inf_add_size_sup (T.cut b P ⊔ U) (T.cut b Q ⊔ U)
    rw [sup_sup_sup_comm,T.sup_cut_disjoint hp hq disj (by rwa [w,d]),top_sup_eq,e] at i
    simp only [dirDist_top_left]
    linarith only [i]


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Detection.Probe
