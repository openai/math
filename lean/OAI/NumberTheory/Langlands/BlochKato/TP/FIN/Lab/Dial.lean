module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Play

/-!
# Leg dial

Single matrix D decodes all the low legs at once. A dial packages that decoder with
the modification step it reads. Over any module, full readings zero iff in step image.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


variable {ι R V : Type*}

structure Dial (ι R : Type*) where
  X : R
  up : Matrix ι ι R
  dn : Matrix ι ι R
  D : Matrix ι ι R
  /-- Approximate decoding inverse. -/
  J : Matrix ι ι R
  /-- Lift of required diagonal. -/
  L : Matrix ι ι R

namespace Dial

variable [CommRing R] [Fintype ι] [DecidableEq ι] [AddCommGroup V]

structure Ok (d : Dial ι R) (w : ℕ) (e : ι → ℕ) : Prop where
  up_dn : d.up * d.dn = d.X ^ w • 1
  dn_up : d.dn * d.up = d.X ^ w • 1
  DJ : ∀ i j, d.X ^ w ∣ (d.D * d.J - 1) i j
  JD : ∀ i j, d.X ^ w ∣ (d.J * d.D - 1) i j
  forward : ∀ i j, d.X ^ e i ∣ (d.D * d.up) i j
  lift : ∀ i j, d.X ^ w ∣ (d.D * d.up * d.L - Matrix.diagonal (fun k => d.X ^ e k)) i j

variable {d : Dial ι R} {w : ℕ} {e : ι → ℕ}
variable (a : Act R V)

lemma Ok.JD_mem (h : d.Ok w e) (x : ι → V) :
    mv a d.J (mv a d.D x) - x ∈ ran (col (a (d.X ^ w))) := by
  convert col_range.mpr (fun i => row_mem a _ x i (h.JD i)) using 1
  rw [mv_sub,mv_one,mv_mul]

lemma Ok.read_iff (h : d.Ok w e) (x : ι → V) :
    (∀ i, mv a d.D x i ∈ ran (a (d.X ^ e i))) ↔ x ∈ ran (mv a d.up) := by
  refine ⟨fun cond => ?_, ?_⟩
  · choose b eb using fun i => AddMonoidHom.mem_range.mp (cond i)
    let y := mv a d.up (mv a d.L b)
    have first : mv a d.D (y - x) ∈ ran (col (a (d.X ^ w))) := by
      apply col_range.mpr
      intro i
      have := row_mem a _ b i (h.lift i)
      rw [mv_sub,mv_mul,mv_mul,Pi.sub_apply,mv_diag,eb] at this
      rw [map_sub]
      exact this
    have both : y - x ∈ ran (col (a (d.X ^ w))) := by
      convert sub_mem (mv_mem a d.J first) (h.JD_mem a (y-x)) using 1
      rw [sub_sub_cancel]
    obtain ⟨c,ec⟩ := both
    exact ⟨mv a d.L b - mv a d.dn c, by
      rw [map_sub, ← mv_mul _ _ _ c, h.up_dn, mv_smul,mv_one,ec]
      exact sub_sub_cancel y x⟩
  · rintro ⟨b,rfl⟩ i
    rw [← mv_mul]
    exact row_mem a _ b i (h.forward i)

end Dial

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
