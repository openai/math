module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Balcony

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Playhouse
variable (z : Playhouse)

lemma unit_par (w) : z.rods * w / z.par = w / z.n := by
  pstd
  exact mul_div_mul_left _ _ P.rods_pos.ne'

lemma unit_rent (w) : z.rods * w / z.rent = w / (z.n : ℝˢ)^2 := by
  pstd
  rw [Scenery.rent,Scenery.par,mul_assoc,pow_two,mul_div_mul_left _ _ P.rods_pos.ne']

lemma rent_pos : 0 < z.rent := by
  have a := z.np
  pstd with a
  exact mul_pos (mul_pos P.rods_pos a) a

lemma upper :
    1 ≤ z.bar ∧ StageSize.R.Mod z.bar ∧
    0 ≤ z.high.overhead ∧ Ceiling.Mod z.high.overhead := by
  trop only [z.facts.1,z.high.overhead_mod]

lemma disc : 0 ≤ z.k.rd ∧ StageSize.R.Mod z.k.rd := by
  trop only [z.size.rd]

end Playhouse

namespace Advert
variable {z : Playhouse} (f : Advert z)

@[internal] def vsum : ℝˢ := ℙᵖ(∑ j, f.u j)
@[internal] def vo : ℝˢ := ℙᵖ(f.v)

variable [z.OffBook]

lemma units :
    f.vsum / z.n =ₐ[Ceiling.v] f.total ∧
    f.vo / z.n =ₐ[Ceiling.v] f.y := by
  have p := z.np
  have a : f.vsum / z.n = f.total - hcard z.Pod * (2*z.fold) := by
    pstd with p
    rw [Finset.sum_div]
    simp only [Flyer.u,Scenery.raw,mul_div_cancel_left₀ _ p.ne',Finset.sum_sub_distrib]
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card]
    congr
  have b : f.vo / z.n = f.y - 2*z.fold := by
    pstd with p; exact mul_div_cancel_left₀ _ p.ne'
  trop only [a,b,z.pods,z.weather.1,z.weather.2.2.1]

variable {f}

omit [z.OffBook] in
lemma Fit.regional (h : f.Fit) :
    f.s.Mod StageSize.R ∧ StageSize.R.Mod f.y := by
  trop only [h.span,z.upper.2.1]

omit [z.OffBook] in
lemma Fit.normal (h : f.Fit) :
    f.s.Mod Ceiling ∧ Ceiling.Mod f.y ∧ Ceiling.Mod f.total ∧ Ceiling.Mod f.earn := by
  trop only [h.regional,h.earnings]

end Advert

end OAI.NumberTheory.EllipticRank.Casting
