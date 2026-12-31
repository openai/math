module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Render.Value
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirror
public import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ExchangeSum

/-!
# Sharpness of the retention test

Use the mirror construction as in exact descent.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Render

open scoped Ac

open Arith Arith.Mirror
variable {R : Arith} {D : Ac.{0}} {X Y : D}
  (r : Render (origin R) D)

@[expose] def Unbiased : Prop := ∀ X, (R.asBundle (r.den X)).Neutral

private theorem one (X) : (R.asBundle (r.den X)).rank = 1 :=
  (mass_origin _).symm.trans (r.mass X)

variable [R.Coherent]

/-- Compare with all cuts on the numerator. -/
@[expose] def panel (X) : Panel (r.value X) (tariff (r.num X)) where
  emb := {
    toFun := r.eval X
    map_sup' := fun _ _ => rfl
    map_inf' := fun _ _ => rfl
    map_top' := rfl
    map_bot' := rfl
    scale := 1
    scale_nonneg := zero_le_one
    rk_apply' _ := by rw [one_mul]; rfl
  }
  scale := rfl
  cost _ := rfl

variable [Input R] {r}

namespace Unbiased

variable (h : r.Unbiased)
include h

/-- Bonuses from retained cuts give the same profits on the whole numerator:
the retention test uses two *sharp* maps. -/
theorem sharp (X) : (r.panel X).Sharp := by
  let e := r.castIso (.refl X)
  let A := R.asBundle (r.num X)
  let B := A.tensor (R.asBundle (r.den X))
  have a := sharp_pad A (h X) (r.one X)
  apply (r.panel X).sharp_of_eq
    (a.trans (sharp_via (A := B) (B := B) (R.gen.iso e) (R.reframe_gen_iso e))) a
  intro y
  change y ∈ Set.range (r.eval X) ↔ _
  rw [r.range_eval, Set.mem_ofPred, cyl_origin]
  rfl

theorem cost_pad (X) (A) (p) :
    tariff (A ⊗ₒ r.den X) ((origin R).ten.cyl (r.den X) p) = tariff A p := by
  rw [cyl_origin]
  exact Input.cost (R.asBundle A) (R.asBundle (r.den X)) (h X) (r.one X) p

/-- Use a crossing and the unchanged price on cylinders. -/
theorem iso (e : IsoA X Y) (p) :
    r.value Y (r.system.map e.hom p) = r.value X p := by
  change tariff (r.num Y) (r.map _ _).val = _
  erw [← h.cost_pad X, ← r.cross_map]
  exact (reframe (r.castIso e) _).trans (h.cost_pad Y _ _)

theorem price {t} (x : r.View t X) (p) :
    tariff x.panel (x.cut p) = r.value X p :=
  h.iso x.link _

open bip

omit h [Input R] in
private theorem prod (A B : R.B) (p q) :
    tariff (bip A B) ((origin R).prod p q) = tariff A p + tariff B q := by
  change tariff (bip A B)
    ((R.gen.map fst).pull p ⊓ (R.gen.map snd).pull q) = _
  rw [R.gen_map_fst, R.gen_map_snd]
  exact Bundle.d_prod (R.asBundle A) (R.asBundle B) p q

/-- Use pictured cuts for a joint view. -/
theorem sum (p) (q) :
    r.value (bip X Y) (r.system.prod p q) = r.value X p + r.value Y q := by
  obtain ⟨_,⟨x⟩,⟨y⟩,⟨w⟩,_⟩ := r.views X Y (bip X Y) X
  erw [← h.price w, ← h.price x, ← h.price y,
    ← reframe (x.sumIso y w), ← prod]
  congr 1
  symm
  rw [← pre_iff]
  change _ = w.cut (r.pre fst p ⊓ r.pre snd q)
  erw [w.inf, w.inverse x, w.inverse y, RawPP.prod, (origin R).pre_inf,
    ← (origin R).pre_seq, ← (origin R).pre_seq, x.projL, x.projR]

end Unbiased

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Render
