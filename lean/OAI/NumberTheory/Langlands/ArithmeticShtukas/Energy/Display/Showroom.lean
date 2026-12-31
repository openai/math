module

public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Tail
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.SbFactor

/-! Coefficient exactness puts bounds on cone costs, in particular on strip mass. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy

open scoped Ac
open CategoryTheory

variable {A : Ac.{0}} [Abel A] [Measured A] {C : TriCat.{0}}

structure Display (P : Price C) (L : AF A C.ac) (k : ℝ) : Prop where
  short {X Y Z : A} {f : Mor X Y} {g : Mor Y Z} : ShortExactA f g →
    C.tri (L.map f).untri (L.map g).untri
  narrow (X) : P.Icc (-1 / 8) (1 / 8) (C.unpack (L X))
  mass (X) : P.mass (C.unpack (L X)) ≤ k * len A X
  nn : 0 ≤ k

namespace Display

variable {P : Price C} {L : AF A C.ac} {k : ℝ} {X Y : A} {B : C}

local notation "L*" f:max => Mor.untri (AF.map L f)

theorem cost (h : Display P L k) (e : Mor X X) :
    P.cost (L* e) ≤ 2 * k * (len A X - (len A).rk e) := by
  conv_lhs => rw [← e.factor_incl, AF.map_seq, Mor.untri_seq]
  refine (P.cost_comp_le ..).trans ?_
  rw [P.cost_eq' (h.short e.short_factor), P.cost_eq (h.short e.range.short)]
  refine (add_le_add (h.mass _) (h.mass _)).trans ?_
  rw [← mul_add, mul_comm 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h.nn
  linarith! [(len A).ker_add_rk e, (len A).add e.range.short]

private theorem skip {V X Y : C} {a b : ℝ} (t : C.ext V X Y) (hv : P.High b V)
    (le : a ≤ b) : P.mass (P.piece a b X) ≤ P.mass (P.upper a Y) := by
  obtain ⟨_, tx, ty⟩ := t.assoc' (P.cut b Y).ext
  have cut : P.IsCut b _ X _ := ⟨P.high_ext ty hv (P.upper_high ..), P.lower_low .., tx⟩
  rw [← P.mass_iso (P.upper_lower a b X).some,
    P.mass_iso (P.upper_iso a cut.lower.some).some,
    P.mass_iso (P.upper_lower a b Y).some,
    P.mass_split (P.cut_upper le Y)]
  exact le_add_of_nonneg_left (P.mass_nonneg _)

theorem strip (h : Display P L k) (f : Mor X Y)
    (g : C.unpack (L Y) ⟶ B) (low : P.Low (1 / 8) B)
    {a b : ℝ} (lo : 1 / 4 ≤ a) (le : a ≤ b) (hi : b < 7 / 8) :
    P.mass (P.piece a b (C.coneObj ((L* f) ≫ g))) ≤
      8 * (k * (len A).rk f) := by
  conv_lhs => rw [← f.factor_incl, AF.map_seq, Mor.untri_seq, Category.assoc]
  let u := (L* f.factor)
  have h₁ := (h.short f.short_factor).susp (C.coneObj_tri u).choose_spec
  have high : P.High b (C.coneObj u) :=
    P.high_shift h₁ ((h.narrow _).1 (show b - 1 < _ by linarith)) (by linarith)
  refine (skip (C.coneObj_oct u _) high le).trans ?_
  obtain ⟨_, s⟩ := C.exists_susp (C.unpack (L f.range.obj))
  refine (P.mass_upper_triangle a (δ := 1 / 8) (by norm_num)
    ((C.coneObj_ext _).rot s)).trans ?_
  have hz := P.upper_zero (P.low_mono low (show _ ≤ a - 1 / 8 by linarith))
  rw [show tailConst (1 / 8) = 8 by norm_num [tailConst],
    P.mass_of_isZero hz, zero_add]
  refine mul_le_mul_of_nonneg_left ((P.mass_upper_le ..).trans ?_) (by norm_num)
  rw [P.mass_susp s]
  exact h.mass _

end Display
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy
