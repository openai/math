module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Dues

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
variable {z : Playhouse} (f : Advert z)

@[internal] def boxOffice : ℝˢ := ℙᵖ(f.boxOffice)

@[internal] def slop :=
  z.high.overhead + 100 * hlog (4 + (z.high.overhead + z.n*f.y) +
    2 * (1*(z.n*f.s.t+1)))

variable {f}

lemma Fit.slop (h : f.Fit) : Ceiling.Tiny (f.slop / z.n) := by
  let x := 4 + (z.high.overhead + z.n*f.y) + 2 * (1*(z.n*f.s.t+1))
  have a : 1 ≤ x ∧ x ≤ (z.n : ℝˢ)^2 := by
    unfold x; trop only [h.span.1,h.normal.1,h.normal.2.1,z.upper.2.2,z.nv]
  have b : 0 ≤ hlog x ∧ hlog x ≤ 2*hlog z.n := by
    constructor <;> lcash only [a,z.np]
  change Ceiling.Tiny ((z.high.overhead + 100 * hlog x) / z.n)
  rw [z.facts.2.1] at b
  trop only [b,z.upper.2.2,z.facts.2.1]

lemma Fit.house (h : f.Fit) (y : f.s.mu ≤ f.y) :
    f.boxOffice / z.n =ₐ[Ceiling.v] f.earn := by
  have e : f.boxOffice = z.n * f.total + hcard z.Pod * 2 +
      (max 0 (z.n * f.y - z.n*f.s.mu) + f.slop) := by
    pstd
    rw [Finset.mul_sum]
    rfl
  rw [e,max_eq_right (sub_nonneg.mpr (mul_le_mul_of_nonneg_left y z.np.le))]
  simp only [add_div, sub_div,mul_div_cancel_left₀ _ z.np.ne']
  trop only [h.slop,z.pods,z.nv]

end Advert

end OAI.NumberTheory.EllipticRank.Casting
