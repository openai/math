module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Energy
public import OAI.NumberTheory.BSD.RADCOM.Mix.Defs
import OAI.NumberTheory.BSD.RADCOM.HMat.ElimOrder

/-!
# Variational formulas for energy

We record practical bounds for energies of mixed frames.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix.Frame

open scoped RealInnerProductSpace

variable {a : ℕ} {b : Frame a} {Q P : HMat ℕ}

theorem OK.inner_gram_eq (hq : b.OK Q) (hm : b.mark = ∅) {G : HMat ℕ}
    (hg : ∀ i ∈ b.aux, ∀ j ∈ b.aux, (G i j).re = (b.gram i j).re) :
    ⟪Q,b.gram⟫ = ⟪Q,G⟫ := by
  have h : Q.On b.aux := by simpa only [axes, hm, Finset.empty_union] using hq.on
  rw [← HMat.inner_mat, ← HMat.inner_mat Q G,
      QMat.inner_eq_sum h.rows h.cols, QMat.inner_eq_sum h.rows h.cols]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have e := hq.allowed.mem i j
  rw [color_aux hi] at e
  obtain ⟨x,hx⟩ := mem_qRat.mp e
  specialize hg i hi j hj
  rw [← hx]
  simp [Quaternion.inner_def, hg]

theorem inner_gram_eq_tr (b : Frame a) (Q : HMat ℕ) :
    ⟪Q,b.gram⟫ = (Q.pull b.incidence).tr := by
  rw [HMat.inner_eq_tr, gram, HMat.mat_cov, ← QMat.mul_assoc, QMat.tr_mul_comm,
    ← QMat.mul_assoc]
  rfl

theorem OK.elimOn_on (hq : b.OK Q) : (Q.elimOn b.mark).On b.aux :=
  hq.pd.elimOn_on hq.on

/-- Any lower bound for the width supported on auxiliary variables
provides a lower bound for the energy. -/
theorem OK.le_energy (hq : b.OK Q) (hp : P.On b.aux) (hle : P ≤ Q) :
    ⟪P,b.gram⟫ ≤ b.energy Q := by
  rw [energy, inner_gram_eq_tr, inner_gram_eq_tr]
  exact HMat.tr_mono (HMat.pull_mono _ (hq.pd.le_elimOn hp hq.valid.disj hle))

/-- Any choice of marker variables provides an upper bound for the energy. -/
theorem OK.energy_le (hq : b.OK Q) {X : QMat ℕ (Fin a × Fin 4)}
    (hx : ∀ i ∈ b.aux, ∀ j, X i j = b.incidence i j) :
    b.energy Q ≤ (Q.pull X).tr := by
  rw [energy, inner_gram_eq_tr, ← hq.elimOn_on.pull_congr hx]
  exact HMat.tr_mono (HMat.pull_mono _ hq.pd.elimOn_le)

theorem OK.energy_attains (hq : b.OK Q) :
    ∃ X : QMat ℕ (Fin a × Fin 4), (∀ i ∈ b.aux, ∀ j, X i j = b.incidence i j) ∧
      b.energy Q = (Q.pull X).tr := by
  obtain ⟨X,hx,he⟩ := hq.pd.elimOn_attains b.incidence
  exact ⟨X, fun i hi => hx i (Finset.disjoint_left.mp hq.valid.disj.symm hi),
    by rw [energy, inner_gram_eq_tr, he]⟩

theorem OK.energy_mono (hq : b.OK Q) (hp : b.OK P) (hle : Q ≤ P) :
    b.energy Q ≤ b.energy P :=
  hp.le_energy hq.elimOn_on (hq.pd.elimOn_le.trans hle)

theorem OK.energy_add_aux (hq : b.OK Q) (hp : P.On b.aux) :
    b.energy (Q + P) = b.energy Q + ⟪P,b.gram⟫ := by
  rw [energy, energy, HMat.elimOn_add_of_disjoint Q hp hq.valid.disj, inner_add_left]

theorem OK.energy_mark (hq : b.OK Q) (hm : Q.On b.mark) : b.energy Q = 0 := by
  rw [energy, hq.pd.elimOn_eq_zero hm, inner_zero_left]

theorem energy_aux (h : b.mark = ∅) (Q : HMat ℕ) : b.energy Q = ⟪Q,b.gram⟫ := by
  rw [energy, h, HMat.elimOn_empty]

end OAI.NumberTheory.BSD.RADCOM.Mix.Frame
