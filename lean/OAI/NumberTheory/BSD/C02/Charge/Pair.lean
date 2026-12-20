module

public import OAI.NumberTheory.RankCircuits.Over

/-! Complementary factors and rectangular coordinates, in arbitrary rings. -/

public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02

open RankCircuits
open scoped NumberField

variable {R : Type*} [CommRing R]

private lemma split {a u x : R} : x ∈ Ideal.span {a,u} ↔ ∃ y, u ∣ x - a * y := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨r,s,rfl⟩
    exact ⟨r,s,by ring⟩
  · rintro ⟨r,s,h⟩
    exact ⟨r,s,by linear_combination -h⟩

variable {K : Type} [Field K] {ι : Type} [Finite ι]

/-- Complementary-factor cancellation converting branch membership to
rectangle rows, over any ring where the rectangle side k is regular mod u. -/
theorem mem_pair_rect_iff (b : Module.Basis ι ℤ (𝓞 K))
    {a c : Over K R} {u k : R}
    (h : Over.ofL K u ∣ a*c - Over.ofL K k)
    (reg : ∀ y, u ∣ k * y → u ∣ y) (x : Over K R) :
    x ∈ Ideal.span {a, Over.ofL K u} ↔
      ∀ i, Over.coord b i (c*x) ∈ Ideal.span {k,u} := by
  simp only [split]
  constructor
  · rintro ⟨y,hy⟩ i
    have hz : Over.ofL K u ∣ c*x - Over.ofL K k * y := by
      calc
        _ ∣ c * (x - a*y) + (a*c - Over.ofL K k)*y :=
          dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left h _)
        _ = _ := by ring
    exact ⟨Over.coord b i y, by simpa using (Over.ofL_dvd b _ _).mp hz i⟩
  · intro hi
    choose f hf using hi
    obtain ⟨y,hy⟩ := Over.surj b f
    have hz : Over.ofL K u ∣ c*x - Over.ofL K k * y :=
      (Over.ofL_dvd b _ _).mpr (fun i => by simpa [hy] using hf i)
    have hz' : Over.ofL K u ∣ Over.ofL K k * (x - a*y) := by
      calc
        _ ∣ a*(c*x - Over.ofL K k*y) - (a*c - Over.ofL K k)*x :=
          dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_left h _)
        _ = _ := by ring
    refine ⟨y, (Over.ofL_dvd b _ _).mpr (fun i => reg _ ?_)⟩
    rw [← Over.coord_ofL_mul]
    exact (Over.ofL_dvd b _ _).mp hz' i

end OAI.NumberTheory.BSD.C02
