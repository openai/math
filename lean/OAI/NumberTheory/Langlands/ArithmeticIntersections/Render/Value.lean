module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescentDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Render.Rank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Cylinder tests for the original wires

Use the full bundle category (integral maps) as wires.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Render

open CategoryTheory.Langlands

open scoped Ac

open Arith
variable (R : Arith)

abbrev origin := R.wireOver (TFun.id R.B)

variable {R} {X Y : R.B}

theorem mass_origin (X : R.B) :
    (origin R).mass X = (R.asBundle X).rank :=
  (len R.G).sb_top (R.gen X)

private theorem mul_hom (X Y : R.B) :
    (((TFun.id R.B).seq R.genT).mul X Y).hom = aid (R.gen (X ⊗ₒ Y)) := by
  change aid _ ≫ₐ R.gen.map (aid (X ⊗ₒ Y)) = _
  rw [Mor.aid_seq, AF.map_aid]

theorem cyl_origin (Y) (p : (origin R).pred X) :
    (origin R).ten.cyl Y p = (tRight (R.gen Y)).sub p := by
  refine (TFun.wireSys_cyl ((TFun.id _).seq R.genT) p Y).trans ?_
  rw [mul_hom]
  exact Mor.aid_push _

theorem lcyl_origin (X) (q : (origin R).pred Y) :
    (origin R).ten.lcyl X q = (tLeft (R.gen X)).sub q := by
  refine (TFun.wireSys_lcyl ((TFun.id _).seq R.genT) X q).trans ?_
  rw [mul_hom]
  exact Mor.aid_push _

private theorem swap_gen (X Y : R.B) :
    R.gen.map (tSwapRight X Y Y).hom = (spectatorSwap (R.gen X) (R.gen Y) (R.gen Y)).hom := by
  rw [spectatorSwap, IsoA.trans_hom, IsoA.trans_hom, IsoA.tensor_hom,
    IsoA.symm_hom, IsoA.refl_hom, ← Mor.seq_assoc, ← tSwapRight_assoc,
    Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid,
    tSwapRight_hom, tSwapRight_hom, AF.map_seq, AF.map_seq,
    gen_map_tMap, gen_map_tBraid_hom, AF.map_aid, gen_map_tAssoc_hom, gen_map_tBraid_hom]
  rfl

theorem descend_origin (cuts : R.DescendsCuts)
    (neutral : (R.asBundle Y).Neutral) (mass : (R.asBundle Y).rank = 1)
    (p : (origin R).pred (X ⊗ₒ Y))
    (h : (origin R).map (tSwapRight X Y Y).hom ((origin R).ten.cyl Y p) =
      (origin R).ten.cyl Y p) : ∃ q, p = (origin R).ten.cyl Y q := by
  rw [cyl_origin] at h
  change (R.gen.map _).push _ = _ at h
  rw [swap_gen] at h
  obtain ⟨q,hq⟩ := cuts (R.gen X) (R.asBundle Y) neutral (mass ▸ zero_lt_one) p h
  exact ⟨q,(cyl_origin Y q |>.trans hq).symm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Render

end
end

/-!
## Numerator tariffs

Use the ordinary degree on the numerator; denominator will always have rank
one. Here also the comparison on cylinders at rational cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Render

open scoped Ac

open Arith
variable {R : Arith}

def tariff [R.Coherent] (P : R.B) : Degree ((origin R).pred P) :=
  (R.asBundle P).degree

theorem reframe [R.Coherent] {P Q : R.B} (e : IsoA P Q) (p) :
    tariff Q ((origin R).map e.hom p) = tariff P p := by
  change (R.asBundle Q).d ((R.gen.iso e).hom.push p) = (R.asBundle P).d p
  rw [← Bundle.d_form, ← Bundle.d_form]
  change (R.genForm Q).d _ = (R.genForm P).d p
  rw [← R.reframe_gen_iso e, Form.d_reframe_push]

theorem tensor_price [R.Coherent] (P Q : R.B) (p) (hp : tariff P p ≠ ⊥) :
    tariff (P ⊗ₒ Q) ((origin R).ten.cyl Q p) =
      tariff P p * (↑(rk (⊤ : (origin R).pred Q)) : EReal) + tariff Q ⊤ * (↑(rk p) : EReal) := by
  have hx := Bundle.d_ne_bot (A := R.asBundle P) |>.mp hp
  have hy := Bundle.d_ne_bot (A := R.asBundle Q) |>.mp (tariff Q).top_ne_bot
  rw [cyl_origin, ← Sb.tensor_top]
  exact Bundle.d_tensor hx hy

variable [R.Coherent] {D : Ac.{0}} (r : Render (origin R) D)

def value (X : D) : Degree (r.system.pred X) where
  toFun p := tariff (r.num X) (r.eval X p)
  bot := (tariff (r.num X)).bot
  top_ne_bot := (tariff (r.num X)).top_ne_bot
  bounded := by obtain ⟨c,h⟩ := (tariff (r.num X)).bounded; exact ⟨c, fun _ => h _⟩
  supermod p q := (tariff (r.num X)).supermod (r.eval X p) (r.eval X q)
  usc := (tariff (r.num X)).usc.comp (r.isometry X).continuous

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Render
