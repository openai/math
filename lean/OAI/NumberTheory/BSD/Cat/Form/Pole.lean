module

public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.Cat.Form.PoleDefs
import OAI.NumberTheory.BSD.Cat.Form.BundleChart
import OAI.NumberTheory.BSD.Cat.Form.ChartCancel
import OAI.NumberTheory.BSD.C03.Strict

/-!
# Pole rules in AC

Operation, image, and cancellation estimates from the graph rules for charts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function
open scoped ENNReal

namespace OAI.NumberTheory.BSD.AC.Bundle

variable {A : AC} {B D E B' D' : A.Bundle}
variable {f g : B.fiber ⟶ₒ D.fiber} {h : D.fiber ⟶ₒ E.fiber}
variable {e : B.fiber ≅ₒ D.fiber}
variable {X X' : B.Cut} {Y : D.Cut} {k l : ℝ}

/-! ## Images -/

namespace Rational

variable (hf : B.Rational D f)
include hf

lemma good_map (hx : B.Good X) : D.Good (f.map X) :=
  hf.chart.reg_map hx

lemma good_comap (hy : D.Good Y) : B.Good (f.comap Y) :=
  hf.chart.reg_comap hy

lemma good_map_iff (hi : Injective f) : D.Good (f.map X) ↔ B.Good X :=
  ⟨fun h => by simpa only [Obj.Hom.comap_map_of_injective hi] using hf.good_comap h,
   hf.good_map⟩

lemma good_ker : B.Good f.ker := hf.chart.reg_ker
lemma good_range : D.Good f.range := hf.chart.reg_range

lemma good_graphOn_iff : (B ×ᵦ D).Good (f.graphOn X) ↔ B.Good X := by
  simpa only [chart_paired, chart_d, reg_D] using hf.chart.reg_graphOn_iff (U := X)

lemma poleOn_top : B.poleOn D f ⊤ = (B.pole D f).toReal := by
  simpa only [chart_poleOn, chart_pole] using hf.chart.poleOn_top

lemma poleOn_nonneg (hx : B.Good X) : 0 ≤ B.poleOn D f X := by
  simpa only [chart_poleOn] using hf.chart.poleOn_nonneg hx

lemma poleOn_mono (hx : B.Good X) (hx' : B.Good X') (hle : X ≤ X') :
    B.poleOn D f X ≤ B.poleOn D f X' := by
  simpa only [chart_poleOn] using hf.chart.poleOn_mono hx hx' hle

lemma rebate (hx : B.Good X) (hy : D.Good Y) :
    B.price X - B.poleOn D f X + D.price Y ≤
      B.price (X ⊓ f.comap Y) - B.poleOn D f (X ⊓ f.comap Y) + D.price (Y ⊔ f.map X) := by
  simpa only [chart_poleOn, chart_d, d_D] using hf.chart.rebate hx hy

end Rational

namespace Paid

variable (hf : B.Paid D f k)
include hf

lemma good_map (hx : B.Good X) : D.Good (f.map X) :=
  hf.rational.good_map hx

lemma poleOn_le (hx : B.Good X) : B.poleOn D f X ≤ k := by
  simpa only [chart_poleOn] using hf.chart.poleOn_le hx

lemma rebate_deg (X : B.Cut) (Y : D.Cut) :
    B.deg X + D.deg Y ≤ B.deg (X ⊓ f.comap Y) + D.deg (Y ⊔ f.map X) + k :=
  hf.chart.rebate_extd X Y

lemma map_deg (X : B.Cut) :
    B.deg X ≤ B.deg (X ⊓ f.ker) + D.deg (f.map X) + k :=
  hf.chart.map_extd X

lemma map_price (hx : B.Good X) :
    B.price X ≤ B.price (X ⊓ f.ker) + D.price (f.map X) + k := by
  simpa only [hx.deg_eq, (hx.inf hf.rational.good_ker).deg_eq, (hf.good_map hx).deg_eq,
    ← WithBot.coe_add, WithBot.coe_le_coe] using hf.map_deg X

lemma deg_le_map (hker : X ⊓ f.ker = ⊥) :
    B.deg X ≤ D.deg (f.map X) + k := by
  simpa [hker] using hf.map_deg X

lemma deg_le_map_of_injective (hi : Injective f) (X : B.Cut) :
    B.deg X ≤ D.deg (f.map X) + k :=
  hf.deg_le_map (by simp [Obj.Hom.ker_eq_bot.mpr hi])

lemma price_le_map (hker : X ⊓ f.ker = ⊥) (hx : B.Good X) :
    B.price X ≤ D.price (f.map X) + k := by
  simpa [hker] using hf.map_price hx

lemma price_le_map_of_injective (hi : Injective f) (X : B.Cut) :
    B.price X ≤ D.price (f.map X) + k := by
  by_cases hx : B.Good X
  · exact hf.price_le_map (by simp [Obj.Hom.ker_eq_bot.mpr hi]) hx
  · rw [B.price_of_not_good hx,
        D.price_of_not_good ((hf.rational.good_map_iff hi).not.mpr hx), zero_add]
    exact hf.nonneg

lemma mass_le (hi : Bijective f) :
    B.mass ≤ D.mass + k := by
  simpa [Obj.Hom.range_eq_top.mpr hi.2] using hf.price_le_map_of_injective hi.1 ⊤

end Paid

/-! ## Operations -/

lemma Paid.congr (hf : B.Paid D f k) (he : f = g) : B.Paid D g k := he ▸ hf

lemma Paid.comp (hh : D.Paid E h k) (hf : B.Paid D f l) :
    B.Paid E (h.comp f) (k + l) :=
  (chart_paid ..).mp (hh.chart.comp hf.chart)

lemma Paid.comp_integral (hh : D.Paid E h k) (hf : B.Integral D f) :
    B.Paid E (h.comp f) k := by
  simpa only [add_zero] using hh.comp hf.paid

lemma Integral.comp_paid (hh : D.Integral E h) (hf : B.Paid D f k) :
    B.Paid E (h.comp f) k := by
  simpa only [zero_add] using hh.paid.comp hf

lemma Paid.neg (hf : B.Paid D f k) : B.Paid D (-f) k :=
  (chart_paid ..).mp hf.chart.neg

lemma Paid.add (hf : B.Paid D f k) (hg : B.Paid D g l) :
    B.Paid D (f + g) (k + l) :=
  (chart_paid ..).mp (hf.chart.add hg.chart)

lemma Paid.sub (hf : B.Paid D f k) (hg : B.Paid D g l) :
    B.Paid D (f - g) (k + l) :=
  (chart_paid ..).mp (hf.chart.sub hg.chart)

lemma Paid.add_integral (hf : B.Paid D f k) (hg : B.Integral D g) :
    B.Paid D (f + g) k :=
  (chart_paid ..).mp (hf.chart.add_integral hg.chart)

lemma Paid.zsmul (hf : B.Paid D f k) (n : ℤ) : B.Paid D (n • f) k :=
  (chart_paid ..).mp (hf.chart.zsmul n)

lemma Paid.nsmul (hf : B.Paid D f k) (n : ℕ) : B.Paid D (n • f) k :=
  (chart_paid ..).mp (hf.chart.nsmul n)

lemma Paid.prod {g : B.fiber ⟶ₒ E.fiber}
    (hf : B.Paid D f k) (hg : B.Paid E g l) :
    B.Paid (D ×ᵦ E) (f.prod g) (k + l) := by
  have t := hf.chart.lift hg.chart
  rw [Palette.lift, refl_pairIso] at t
  exact (chart_paid ..).mp t

lemma Paid.desc {g : E.fiber ⟶ₒ D.fiber}
    (hf : B.Paid D f k) (hg : E.Paid D g l) :
    (B ×ᵦ E).Paid D (f.desc g) (k + l) :=
  (chart_paid ..).mp (hf.chart.desc hg.chart)

lemma Paid.prodMap {g : B'.fiber ⟶ₒ D'.fiber}
    (hf : B.Paid D f k) (hg : B'.Paid D' g l) :
    (B ×ᵦ B').Paid (D ×ᵦ D') (f.prodMap g) (k + l) := by
  have t := hf.chart.pairMap hg.chart
  rw [Palette.pairMap, refl_pairIso] at t
  exact (chart_paid ..).mp t

lemma paid_sum {ι : Type*} {s : Finset ι}
    {f : ι → (B.fiber ⟶ₒ D.fiber)} {w : ι → ℝ}
    (h : ∀ i ∈ s, B.Paid D (f i) (w i)) :
    B.Paid D (∑ i ∈ s, f i) (∑ i ∈ s, w i) :=
  (chart_paid ..).mp (Chart.paid_sum fun i hi => (h i hi).chart)

lemma Rational.congr (hf : B.Rational D f) (he : f = g) : B.Rational D g := he ▸ hf

lemma Rational.comp (hh : D.Rational E h) (hf : B.Rational D f) :
    B.Rational E (h.comp f) :=
  (hh.paid.comp hf.paid).rational

lemma Rational.neg (hf : B.Rational D f) : B.Rational D (-f) :=
  hf.paid.neg.rational

lemma Rational.add (hf : B.Rational D f) (hg : B.Rational D g) :
    B.Rational D (f + g) :=
  (hf.paid.add hg.paid).rational

lemma Rational.sub (hf : B.Rational D f) (hg : B.Rational D g) :
    B.Rational D (f - g) :=
  (hf.paid.sub hg.paid).rational

lemma Rational.prod {g : B.fiber ⟶ₒ E.fiber}
    (hf : B.Rational D f) (hg : B.Rational E g) :
    B.Rational (D ×ᵦ E) (f.prod g) :=
  (hf.paid.prod hg.paid).rational

lemma Rational.desc {g : E.fiber ⟶ₒ D.fiber}
    (hf : B.Rational D f) (hg : E.Rational D g) :
    (B ×ᵦ E).Rational D (f.desc g) :=
  (hf.paid.desc hg.paid).rational

lemma Rational.prodMap {g : B'.fiber ⟶ₒ D'.fiber}
    (hf : B.Rational D f) (hg : B'.Rational D' g) :
    (B ×ᵦ B').Rational (D ×ᵦ D') (f.prodMap g) :=
  (hf.paid.prodMap hg.paid).rational

lemma rational_sum {ι : Type*} {s : Finset ι} {f : ι → (B.fiber ⟶ₒ D.fiber)}
    (h : ∀ i ∈ s, B.Rational D (f i)) :
    B.Rational D (∑ i ∈ s, f i) :=
  (chart_rational ..).mp (Chart.rational_sum fun i hi => (h i hi).chart)

/-! ## ENNReal poles -/

lemma pole_le_pole {f' : B'.fiber ⟶ₒ D'.fiber}
    (h : ∀ k, B'.Paid D' f' k → B.Paid D f k) :
    B.pole D f ≤ B'.pole D' f' := by
  rw [← chart_pole, ← chart_pole]
  refine Chart.pole_le_pole ?_
  simpa only [chart_paid]

lemma pole_eq_pole {f' : B'.fiber ⟶ₒ D'.fiber}
    (h : ∀ k, B.Paid D f k ↔ B'.Paid D' f' k) :
    B.pole D f = B'.pole D' f' :=
  le_antisymm (pole_le_pole (fun k => (h k).mpr)) (pole_le_pole (fun k => (h k).mp))

lemma Rational.pole_symm (he : B.Rational D e.hom) :
    (D.pole B e.symm.hom).toReal = (B.pole D e.hom).toReal + (D.mass - B.mass) := by
  simpa only [chart_pole, chart_d, d_D, price_top] using he.chart.pole_symm

section
variable (B D E : A.Bundle)

@[simp] lemma rational_id : B.Rational B B.fiber.id := (Integral.id B).rational
@[simp] lemma rational_zero : B.Rational D 0 := (Integral.zero B D).rational
@[simp] lemma pole_id : B.pole B B.fiber.id = 0 := (Integral.id B).pole_eq_zero
@[simp] lemma pole_zero : B.pole D 0 = 0 := (Integral.zero B D).pole_eq_zero

lemma pole_comp_le (g : D.fiber ⟶ₒ E.fiber) (f : B.fiber ⟶ₒ D.fiber) :
    B.pole E (g.comp f) ≤ D.pole E g + B.pole D f := by
  simpa only [chart_pole] using A.chart.pole_comp_le B D E g f

@[simp] lemma pole_neg (f : B.fiber ⟶ₒ D.fiber) :
    B.pole D (-f) = B.pole D f := by
  simpa only [chart_pole] using A.chart.pole_neg B D f

lemma pole_add_le (f g : B.fiber ⟶ₒ D.fiber) :
    B.pole D (f + g) ≤ B.pole D f + B.pole D g := by
  simpa only [chart_pole] using A.chart.pole_add_le B D f g

lemma pole_sub_le (f g : B.fiber ⟶ₒ D.fiber) :
    B.pole D (f - g) ≤ B.pole D f + B.pole D g := by
  simpa only [chart_pole] using A.chart.pole_sub_le B D f g

end

lemma pole_prodMap (B B' D D' : A.Bundle) (f : B.fiber ⟶ₒ D.fiber) (g : B'.fiber ⟶ₒ D'.fiber) :
    (B ×ᵦ B').pole (D ×ᵦ D') (f.prodMap g) = B.pole D f + B'.pole D' g := by
  have h := A.chart.pole_pairMap B B' D D' f g
  rw [chart_pole, chart_pole, chart_pole, Palette.pairMap, refl_pairIso] at h
  exact h

/-! ## Cancellation and subquotient bounds -/

lemma Hom.paid_comp (i : D ⟶ᵦ E) (hi : i.IsStrict) (hin : Injective i.obj) :
    B.Paid E (i.fiber.comp f) k ↔ B.Paid D f k := by
  rw [← chart_paid, ← chart_paid]
  exact (i.satMono hi hin).paid_comp

lemma Hom.paid_comp_right (q : B ⟶ᵦ D) (hq : Surjective q.obj) :
    B.Paid E (h.comp q.fiber) k ↔ D.Paid E h k := by
  rw [← chart_paid, ← chart_paid]
  exact (q.strictEpi hq).paid_comp

lemma Hom.pole_comp (i : D ⟶ᵦ E) (hi : i.IsStrict) (hin : Injective i.obj) :
    B.pole E (i.fiber.comp f) = B.pole D f :=
  pole_eq_pole (fun _ => i.paid_comp hi hin)

lemma Hom.pole_comp_right (q : B ⟶ᵦ D) (hq : Surjective q.obj) :
    B.pole E (h.comp q.fiber) = D.pole E h :=
  pole_eq_pole (fun _ => q.paid_comp_right hq)

lemma Paid.subobject {f' : B'.fiber ⟶ₒ D'.fiber} (hf : B.Paid D f k)
    (i : B' ⟶ᵦ B) (j : D' ⟶ᵦ D) (hj : j.IsStrict) (hin : Injective j.obj)
    (he : f.comp i.fiber = j.fiber.comp f') :
    B'.Paid D' f' k := by
  rw [← j.paid_comp hj hin, ← he]
  exact hf.comp_integral i.integral

lemma Paid.quotient {f' : B'.fiber ⟶ₒ D'.fiber} (hf : B.Paid D f k)
    (p : B ⟶ᵦ B') (q : D ⟶ᵦ D') (hp : Surjective p.obj)
    (he : f'.comp p.fiber = q.fiber.comp f) :
    B'.Paid D' f' k := by
  rw [← p.paid_comp_right hp, he]
  exact q.integral.comp_paid hf

end OAI.NumberTheory.BSD.AC.Bundle
