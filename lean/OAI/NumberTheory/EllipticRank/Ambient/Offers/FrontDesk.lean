module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Advert
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Almanac

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Advert
variable {z : Playhouse} [z.OffBook] {f : Advert z}
variable (h : f.Fit)
include h

omit [z.OffBook] in
theorem Fit.nominal :
    (∀ p : ℙᵖ(P.Path), 0 ≤ ℙᵖ(f.span p) ∧ ℙᵖ(f.span p) ≤ z.master) := by
  have hz : 0 ≤ z.master := sq_nonneg _
  have x := h.range
  have y := And.intro h.span.1 h.span.2.1
  pstd with hz x y
  rintro (i|j)
  · exact x i
  · simp only [Flyer.span,Scenery.format]
    split
    · exact y
    · exact ⟨le_rfl,hz⟩

theorem Fit.widths (a : ℙᵖ(P.Lane)) :
    |ℙᵖ(f.widths a)| ≤ (z.n : ℝˢ)^2 ∧
      ℙᵖ(f.widths a) ≤ z.n * (z.widthTape - z.trim) := by
  obtain ⟨p,e⟩ : ∃ p : ℙᵖ(P.Path), ℙᵖ(f.widths a) =
      z.n * (ℙᵖ(f.span p) - 2*z.fold) := by
    pstd
    obtain ⟨p,i,rfl⟩ := P.lane a
    exact ⟨p,f.widths_walk p i⟩
  trop only [e,h.nominal p,z.facts.1,z.facts.2.1,z.tape,z.weather]

omit [z.OffBook] in
theorem Fit.logs :
    |hlog f.s.a| ≤ (z.n : ℝˢ)^2 ∧ |hlog f.s.b| ≤ (z.n : ℝˢ)^2 := by
  have a := f.s.a_pos
  have b := f.s.b_pos
  have facts : f.s.b ≤ (z.n : ℝˢ)^2 ∧ f.s.a⁻¹ ≤ (z.n : ℝˢ)^2 := by
    trop only [h.span,z.facts.1,z.facts.2.1]
  have l := f.s.lt
  constructor <;> rw [abs_le] <;> constructor <;>
    lcash only [a,b,facts,l]

theorem Fit.box : ℙᵖ(f.Box) := by
  have g := h.logs
  have u := h.widths
  have m : (f.s.m z.n : ℝˢ) ≤ (z.n : ℝˢ)^2 := by
    trop only [h.span,z.facts.1,z.facts.2.1,f.s.m_bounds z.n]
  have p (j) : NF.total (f.A j) < (z.n : ℝˢ)^2 := by
    have l := h.price j
    unfold Params.priceB at l
    trop only [l,z.facts.1,z.facts.2.1]
  pstd with g u m p
  exact ⟨fun i => (u i).1,g.1,g.2,m,p⟩

end Advert

end OAI.NumberTheory.EllipticRank.Casting
