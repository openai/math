module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Defs

/-!
# Paying for the vertical axis with five incident rows

We have four pair-edge families indexed by a common piece-index type.
A fine tile gives four indices; we verify the QPays condition using
the five-edge quaternion solution with those labels.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open scoped Quaternion
open Sheet MeasureTheory Filter

open RankVar

abbrev Edge (k : ℕ) := Option (Fin 4 × Fin k)
abbrev BoxIx (k : ℕ) := (Fin k × Fin k) × (Fin k × Fin k)

variable {k : ℕ} {a p : ℤ}

def BoxIx.idx (i : BoxIx k) : Fin 4 → Fin k := ![i.1.1,i.1.2,i.2.1,i.2.2]

lemma BoxIx.idx_injective : Function.Injective (BoxIx.idx (k := k)) := by
  intro _ _ h
  exact Prod.ext (Prod.ext (congrFun h 0) (congrFun h 1))
    (Prod.ext (congrFun h 2) (congrFun h 3))

def incident (i : BoxIx k) : Option (Fin 4) ↪ Edge k where
  toFun := Option.map (fun j => (j, i.idx j))
  inj' := by rintro (_|_) (_|_) <;> simp; tauto

def starEdges (i : BoxIx k) : Finset (Edge k) := Finset.univ.map (incident i)

lemma pairLabel {S : Finset ℕ} {y z : ℕ} (hy : y ∈ S) (hz : z ∈ S) {q} (hq : q ∈ qRatH) :
    Label S (pairRow y z q) :=
  Label.sub (.axis hy) ((Label.axis hz).mul hq)

private lemma zapply (a : ℤ) (r : QRow ℕ) (i : ℕ) :
    (a • r) () i = (a : ℍ) * r () i := by
  rw [← Int.cast_smul_eq_zsmul ℝ, QMat.smul_apply, Int.cast_smul_eq_zsmul, zsmul_eq_mul]

lemma tripleLabel {S : Finset ℕ} {u v w : ℕ} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) :
    Label S (tripleRow a p u v w) := by
  rw [tripleRow, ← sub_neg_eq_add, ← neg_smul]
  have hz (j : ℤ) (n : ℕ) (hn : n ∈ S) : Label S (j • QMat.unitRow n) := by
    have eq : j • QMat.unitRow n = QMat.scalar (j : ℍ) * QMat.unitRow n := by
      apply QMat.ext; rintro ⟨⟩ i; rw [zapply, QMat.scalar_mul_apply]
    rw [eq]
    exact (Label.axis hn).mul (intCast_mem _ _)
  exact ((Label.axis hu).sub (hz _ _ hv)).sub (hz _ _ hw)

namespace Axes

variable (x : Axes)

def beam (j : Fin 4) (q : ℍ) : QRow ℕ :=
  pairRow (head j x.y x.w) (tail j x.z0 x.z1 x.z2) q

def bar (a p : ℤ) : QRow ℕ := tripleRow a p x.z0 x.z1 x.z2

def row (a p : ℤ) (q : Fin 4 → Fin k → ℍ) : Edge k → QRow ℕ
| none => x.bar a p
| some (j,l) => x.beam j (q j l)

variable {q : Fin 4 → Fin k → ℍ}

theorem label (hq : ∀ j l, q j l ∈ qRatH) (e : Edge k) :
    Label x.supp (x.row a p q e) := by
  rcases e with _|⟨j,l⟩
  · exact tripleLabel (by simp [supp]) (by simp [supp]) (by simp [supp])
  · apply pairLabel _ _ (hq j l) <;> fin_cases j <;> simp [head, tail, supp]

private lemma row_apply (i : BoxIx k) (j : Option (Fin 4)) (n : ℕ) :
    let val (u) := QMat.unitRow u () n
    x.row a p q (incident i j) () n =
      forms a p (fun j => q j (i.idx j)) (val x.y) (val x.w)
        (val x.z0) (val x.z1) (val x.z2) j := by
  rcases j with _|j
  · simp only [incident, Function.Embedding.coeFn_mk, Option.map_none, row,
      bar, tripleRow, QMat.add_apply, QMat.sub_apply, zapply, forms]
  · simp only [incident, Function.Embedding.coeFn_mk, Option.map_some, row,
      beam, pairRow, QMat.sub_apply, QMat.scalar_mul_apply, forms]
    fin_cases j <;> rfl

theorem pays {i : BoxIx k} {b}
    (hf : Fits a p (fun j => q j (i.idx j)) b) :
    QPays (QMat.unitRow x.y) (x.row a p q) (starEdges i) b := by
  obtain ⟨c,hc,h⟩ := hf
  let C : Edge k → ℍ := c ∘ Option.map Prod.fst
  have hC (j) : C (incident i j) = c j := by cases j <;> rfl
  refine ⟨C, ?_, by simpa only [starEdges, Finset.sum_map, hC] using hc⟩
  apply QMat.ext
  rintro ⟨⟩ n
  simp only [starEdges, Finset.sum_map, hC, QMat.sum_apply, QMat.scalar_mul_apply, row_apply]
  exact h ..

end Axes
end OAI.NumberTheory.BSD.RADCOM.Braid
