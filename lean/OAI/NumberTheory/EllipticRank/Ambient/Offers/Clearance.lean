module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Masks
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.HouseFull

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

@[internal] def AllClear := ℙᵖ(f.room 1 f.y)

@[internal,trop_unfold] def cash := f.y*f.s.nu + z.coeff*f.s.self

variable {f} in
lemma Fit.cash (fit : f.Fit) : StageSize.R.Mod f.cash := by
  trop only [fit.regional,z.coefficient]

@[internal] def Saves (p : HPrime) (r : ℝˢ) :=
  ℙᵖ(f.cash p r)

/-- Voucher savings totalling `d`, with width and divisibility conditions.
Uses `Flyer.cash`, not `Advert.cash` (the cash budget). -/
@[internal] def Discount (d : ℝˢ) :=
  ℙᵖ(∃ save : Nat.Primes → ℝ,
    (∀ p ∈ P.primes, f.cash p (save p)) ∧
      d = ∑ p ∈ P.primes, save p)

variable [z.OffBook] {f}

theorem direct [PrismAPI] (fit : f.Fit) (a : f.clear) (y : 1 ≤ f.y) :
    f.Stock f.earn f.cash := by
  have b : f.Backed (z.rods * (f.vsum + (f.vo - z.tax f.s 1)))
      (z.rods * z.due f.s f.vo 0) := by
    have g := z.score
    have m := z.order_pos f.s
    have n := z.wax.1
    have v : 0 ≤ f.vo := by trop only [y,f.units.2,z.np]
    pstd with g m n v a
    have := g.laws
    exact f.direct_back g.packets m n a v
  refine stock fit b fit.normal.2.2.2 (by trop only [fit.cash]) ?_ ?_
  · rw [z.unit_par,add_div,sub_div]
    trop only [f.units,z.tax_value f.s fit.normal.1 (D := 1) (by trop)]
  · rw [z.unit_rent, cash]
    simpa only [mul_zero,add_zero] using
      (z.due_value f.s fit.normal.1 (d := 0) (by trop) fit.normal.2.1 f.units.2).le

lemma Fit.adjust (fit : f.Fit) (y : f.s.mu ≤ f.y) :
    Ceiling.Tiny (HFinset.card z.primes *
      ((2*z.bar*z.n)*(f.boxOffice - f.entry)) / (z.n : ℝˢ)^2) := by
  have n := z.np
  have c : Ceiling.Mod (HFinset.card z.primes : ℝˢ) :=
    by
      have : Ceiling.Light z.primes := z.sound.light_raw .high
      exact Ceiling.light_mod _
  rw [show HFinset.card z.primes *
      ((2*z.bar*z.n)*(f.boxOffice - f.entry)) / (z.n : ℝˢ)^2 =
      HFinset.card z.primes * (2*z.bar*(f.boxOffice/z.n - f.entry/z.n)) by
        field_simp]
  trop only [fit.house y,fit.entry,c,z.upper.2.1]

theorem clearance [PrismAPI] (fit : f.Fit) (y : f.s.mu ≤ f.y)
    (dyad : z.high.Dyad f.s) (room : f.AllClear)
    {d} (cp : f.Discount d)
    (full : f.s.t*f.s.nu*(z.k.rd/2) ≤ₐ[Ceiling.v] d) :
    f.Stock f.earn f.cash := by
  have b : f.Backed (z.rods * f.entry)
      (z.rods * (f.due f.y + HFinset.card z.primes *
        ((2*z.bar*z.n)*(f.boxOffice - f.entry))) - d*z.rent) := by
    have g := z.score
    have m := z.order_pos f.s
    have n := z.wax.1
    have x (j) := (fit.range j).1
    have y := fit.span.1
    have h : 0 ≤ 2*z.bar*z.n := by trop only [z.upper.1,z.np]
    pstd with g m n room x y h cp
    have := g.laws
    have := g.harvest
    obtain ⟨save,b,rfl⟩ := cp
    exact f.rebate_back g.packets m n room x y h b
  refine stock fit b fit.normal.2.2.2 (by trop only [fit.cash]) ?_ ?_
  · rw [z.unit_par]; exact fit.entry.symm.le
  · rw [sub_div,z.unit_rent,mul_div_cancel_right₀ _ z.rent_pos.ne',add_div]
    have e := fit.due fit.normal.2.1
    rw [fare,f.exact_factor dyad,one_mul] at e
    trop only [full,e,fit.adjust y]

end Advert

end OAI.NumberTheory.EllipticRank.Casting
