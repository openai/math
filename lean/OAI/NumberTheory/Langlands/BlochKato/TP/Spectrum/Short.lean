module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Cost
public import OAI.NumberTheory.Langlands.BlochKato.TP.BandBasic

/-!
# Short packets in a scalar algebra
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum

open ED

variable {R : Type} [CommRing R] [Algebra K0 R]
variable (A : Spectrum R)

/-- Frequency support through a positive bound.
For zero (degenerate) use just the scalars; this avoids endpoint questions
about continuity of spectral cuts, and gives a multiplicative filtration
assuming the scalars are static. -/
def short (b : ℝ) : AddSubgroup R :=
  if hb : 0 < b then A.part (.upto b hb)
  else (algebraMap K0 R).toAddMonoidHom.range

lemma mem_short {b : ℝ} (hb : 0 < b) (x : R) :
    x ∈ A.short b ↔ A.Below b x := by
  rw [short, dite_eq_left hb, A.mem_part_upto]

lemma mem_short_zero (x : R) :
    x ∈ A.short 0 ↔ ∃ a, algebraMap K0 R a = x := by
  rw [short, dite_eq_right (lt_irrefl _)]
  rfl

lemma scalar_short_zero (x : K0) : algebraMap K0 R x ∈ A.short 0 :=
  (A.mem_short_zero _).mpr ⟨x, rfl⟩

lemma cost_short (scalar : ∀ x, A.Static (algebraMap K0 R x)) :
    Cap.Cost A.short where
  scalar := A.scalar_short_zero
  mono {a b} ha hab x hx := by
    rcases hab.eq_or_lt with rfl | hab
    · exact hx
    have hb := ha.trans_lt hab
    rw [A.mem_short hb]
    rcases ha.eq_or_lt with rfl | ha
    · obtain ⟨x, rfl⟩ := (A.mem_short_zero _).mp hx
      exact (scalar x).below hb
    · exact ((A.mem_short ha _).mp hx).mono hab.le
  mul {a b} ha hb x y hx hy := by
    rcases ha.eq_or_lt with rfl | ha <;> rcases hb.eq_or_lt with rfl | hb
    · obtain ⟨x, rfl⟩ := (A.mem_short_zero _).mp hx
      obtain ⟨y, rfl⟩ := (A.mem_short_zero _).mp hy
      rw [zero_add, ← map_mul]
      exact A.scalar_short_zero _
    · obtain ⟨x, rfl⟩ := (A.mem_short_zero _).mp hx
      rw [zero_add, A.mem_short hb, Below, scalar, ((A.mem_short hb _).mp hy).eq]
    · obtain ⟨y, rfl⟩ := (A.mem_short_zero _).mp hy
      rw [add_zero, mul_comm, A.mem_short ha, Below, scalar, ((A.mem_short ha _).mp hx).eq]
    · rw [A.mem_short (add_pos ha hb)]
      exact ((A.mem_short ha _).mp hx).mul ((A.mem_short hb _).mp hy)

lemma map_short (f : R →ₐ[K0] R) (hf : ∀ b x, A.cut b (f x) = f (A.cut b x))
    {b : ℝ} {x} (hx : x ∈ A.short b) : f x ∈ A.short b := by
  by_cases h : 0 < b
  · rw [A.mem_short h, Below, hf, ((A.mem_short h _).mp hx).eq]
  · rw [short, dite_eq_right h] at *
    change ∃ y, algebraMap K0 R y = x at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, (f.commutes _).symm⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum
