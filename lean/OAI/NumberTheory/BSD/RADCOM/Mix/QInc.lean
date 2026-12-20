module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Incidence
import OAI.NumberTheory.BSD.RADCOM.HMat.Support

/-!
# Quaternionic incidence

Packs each quartet of real directions into a single quaternionic one.
The real part of the Gram matrix is unchanged; see also
`Frame.OK.inner_gram_eq` (in `Variation`) for using the latter.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mix.Frame

variable {a : ℕ} (b : Frame a)

/-- Quaternionic version of `incidence`. -/
def qinc : QMat ℕ (Fin a) :=
  b.incidence * QMat.ofMatrix (Matrix.of fun (p : Fin a × Fin 4) t =>
    if p.1 = t then qb p.2 else 0)

theorem qinc_μ {l : Lane a} (h : l ∈ b.slots) (j t) :
    b.qinc (μ l j) t = if l.1 = t then qb j else 0 := by
  rw [qinc, ← QMat.unitRow_mul_apply _ _ (), ← QMat.mul_assoc,
    unitRow_mul_incidence _ h, QMat.unitRow_mul_apply]
  rfl

theorem rows_qinc : b.qinc.Rows b.aux :=
  b.rows_incidence.mul _

theorem cov_qinc_on : b.qinc.cov.On b.aux :=
  b.rows_qinc.cov

theorem cov_qinc_μ_μ {l l' : Lane a} (h : l ∈ b.slots) (h' : l' ∈ b.slots) (j j') :
    b.qinc.cov (μ l j) (μ l' j') =
      if l.1 = l'.1 then qb j * star (qb j') else 0 := by
  change (b.qinc * b.qinc.adj) _ _ = _
  simp [QMat.mul_apply_fintype, b.qinc_μ h, b.qinc_μ h',
    apply_ite (star : _ → _)]

theorem re_cov_qinc (i j : ℕ) :
    (b.qinc.cov i j).re = (b.gram i j).re := by
  by_cases hi : i ∈ b.aux
  · by_cases hj : j ∈ b.aux
    · obtain ⟨l,h,j,rfl⟩ := mem_μsupp.mp hi
      obtain ⟨l',h',j',rfl⟩ := mem_μsupp.mp hj
      rw [b.gram_apply_μ_μ h h', b.cov_qinc_μ_μ h h']
      by_cases he : l.1 = l'.1
      · rw [ite_eq_left he, ← Quaternion.inner_def, qb.inner_eq_ite]
        by_cases e : j = j' <;> simp [he, e]
      · simp [he]
    rw [b.gram_on.cols.eq_zero hj, b.cov_qinc_on.cols.eq_zero hj]
  rw [b.gram_on.rows.eq_zero hi, b.cov_qinc_on.rows.eq_zero hi]

theorem qinc_congr {c : Frame a} (h : b ≤ c) {i} (hi : i ∈ b.aux) (t) :
    c.qinc i t = b.qinc i t := by
  obtain ⟨l,hl,_,rfl⟩ := mem_μsupp.mp hi
  rw [b.qinc_μ hl, c.qinc_μ (h.2 hl)]

theorem qinc_sup {c : Frame a} (h : Disjoint b.slots c.slots) :
    (b ⊔ c).qinc = b.qinc + c.qinc := by
  simp only [qinc, incidence, slots_sup, Finset.sum_union h, QMat.add_mul]

theorem Apart.qinc_sup {b c : Frame a} (h : b.Apart c) :
    (b ⊔ c).qinc = b.qinc + c.qinc := b.qinc_sup h.slots

end OAI.NumberTheory.BSD.RADCOM.Mix.Frame
