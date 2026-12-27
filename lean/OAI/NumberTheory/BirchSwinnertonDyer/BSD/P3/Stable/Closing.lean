module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Cap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Series
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Absolute.Dark.Dark


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Common Raw P4 SharedCat _root_.CategoryTheory CategoryTheory Limits
open scoped Formal.Lengths

variable (C : Context) {S : Finset Nat.Primes}
  {M : FRep (GalS ℚ S)} {p : Nat.Primes}

lemma discs (h : PrimaryAt p M) : Discs C M where
  adm := h.admissible
  disc hq := by
    apply discAt_test
    intro D i
    obtain ⟨J,j⟩ := exists_room C (i+1)
    exact ⟨J, j.wide,
      Absolute.disc D (j.lower (by omega)) (ne_of_mem_of_not_mem h.mem hq).symm
        (rational.discDial hq) M h.primary⟩

lemma on_local (h : PrimaryAt p M) :
    ∃ v, ∀ i, LaurentOK C M v i := by
  obtain ⟨q,ne⟩ := exists_ne p
  let v := Place.finite (ratPlace q)
  use v
  intro i D
  obtain ⟨J,j⟩ := exists_room C (i+1)
  have : QuasiIsoAt (((rational S).L M v).evalC .f D J) i := by
    exact Absolute.Dark.laur D j.live (by have := j.ten; omega)
      (by have := j.le; omega) (v := ratPlace q) ne
      ((rational S).locDial _) M h.primary
  exact ⟨J, j.wide, covers_epi _⟩

lemma quiet (h : PrimaryAt p M) (k : ℤ) (hk : 3 ≤ k) : score C M k = 0 := by
  obtain ⟨_,l⟩ := on_local C h
  exact (discs C h).silent hk (l _)

variable {C} in
private lemma defect_eq {J : Finset ℝ} (D : Sheet C) (j : Room C J 0)
    (h : PrimaryAt p M) {i : ℤ} (hi : i ≤ 2) :
    defect D J M i = score C M i := by
  rw [defect,score,Sheet.nlen,Sheet.nlen,
    (extra_scale D M (j.low (by omega)).wide).2,
    (loss_adm D h.admissible (j.low (by omega)).wide).2,
    mul_div_cancel_right₀ _ D.volume_pos.ne', mul_div_cancel_right₀ _ D.volume_pos.ne']

public theorem output_proven : Output C where
  finite D _ _ j M _ _ := fin_compact D M j.wide
  high D _ _ j M h i := by
    refine epi_of_extra D M j.wide ?_
    rw [← score_eq C h.admissible i]
    exact quiet C h _ i
  stable D E _ _ j j' s M h i _ hi := by
    obtain ⟨_,g⟩ := (discs C h).enlarge s
    rw [defect_eq D j h hi, defect_eq E j' (h.inflate s) hi, g.same]
  euler D _ j M h := by
    rw [defect_eq D j h (show 0 ≤ 2 by decide),
      defect_eq D j h (show 1 ≤ 2 by decide), defect_eq D j h le_rfl]
    exact (discs C h).entire.score_euler h.admissible (quiet C h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
