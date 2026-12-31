module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading.Slice
public import OAI.ArithmeticGeometry.Langlands.PairIntersectionFormula
import OAI.ArithmeticGeometry.Langlands.AinfAnnihilatorBound

/-!
# Reading a slice of a word

Word-smallness and duality model it by finitely many rows up to any cap.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime]
variable {T : Type} [CommRing T] [Algebra (AinfC p) T] {x : T} {n : ℕ}
local notation "R" => AinfC p

lemma sliceSize_word (hx : BoxWord p x n) : SliceSize p x n := by
  intro r
  rcases le_total 0 r with hr|hr
  · rw [← boxLen_quotient, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact (hx.intersection hr).length_en
  rw [boxSlice_of_nonpos _ _ hr, Submodule.restrictScalars_top, boxOut_zero le_rfl,
    ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (Rat.cast_nonpos.mpr hr)
      (boxLog_pos p).le), mul_zero]

lemma torsion_word (hx : BoxWord p x n) (r : ℚ) :
    Torsion p ((boxSlice p x r).restrictScalars R) := by
  obtain ⟨k,s,b⟩ := (hx.small r).bound
  refine ⟨k,fun z => ?_⟩
  let Q := (boxSlice p x r).restrictScalars R
  rw [← Submodule.Quotient.mk_eq_zero Q, Submodule.Quotient.mk_smul]
  exact b.pow _

variable {X : Type} [Finite X]

private lemma capped (hx : BoxWord p x n) (y : X → T) (r : ℚ) :
    ∃ (ι : Type) (_ : Finite ι) (k : ℕ) (t : ι → X → R), ∀ z,
      combine p y z ∈ boxSlice p x r ↔ ∀ i, combine p (t i) z ∈ boxRect p k r := by
  classical
  let Q := (boxSlice p x r).restrictScalars R
  have h : BoxSmall p (T ⧸ Q) := hx.small r
  obtain ⟨k,s,b⟩ := h.bound
  have b' : BoxBound p (T ⧸ Q) k r := by
    refine ⟨b.pow, fun z => ?_⟩
    obtain ⟨u,rfl⟩ := Q.mkQ_surjective z
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (boxSlice_scale p x r)
  obtain ⟨m,f,hf⟩ := h.embed b'
  let U : Submodule R R := boxRect p k r
  let g (i : Fin m) : (X → R) →ₗ[R] (R ⧸ U) :=
    (((LinearMap.proj i).comp f).comp Q.mkQ).comp (combine p y)
  choose t ht using fun i j => U.mkQ_surjective (g i (Pi.single j 1))
  refine ⟨Fin m,inferInstance,k,t,fun z => ?_⟩
  have hg (i) : g i = U.mkQ.comp (combine p (t i)) := by
    apply linear_ext
    intro j; symm; rw [LinearMap.comp_apply, combine_single, one_smul, ht]
  rw [show combine p y z ∈ boxSlice p x r ↔ Q.mkQ (combine p y z) = 0
      from (Submodule.Quotient.mk_eq_zero Q).symm,
    ← (map_eq_zero_iff f hf), funext_iff]
  change (∀ i, g i z = 0) ↔ _
  simp_rw [hg,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

lemma valid_word (hx : BoxWord p x n) (y : X → T) : (sliced (p := p) x y n).Valid := by
  refine valid_sliced _ _ _ (Nat.cast_nonneg _) (sliceSize_word hx) fun a _ => ?_
  obtain ⟨ι,_,k,t,h⟩ := capped hx y a
  refine ⟨ι,inferInstance,k,t,fun z b hb hba => ?_⟩
  have hd := sub_nonneg.mpr hba
  rw [← hx.scale_mul_mem hd hb, boxScale, ← Algebra.smul_def, ← map_smul,
    sub_add_cancel,h]
  refine forall_congr' fun i => ?_
  rw [map_smul,smul_eq_mul]
  simpa only [sub_add_cancel] using boxRect_mul_bracket_mem p k hd hb (combine p (t i) z)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reading
