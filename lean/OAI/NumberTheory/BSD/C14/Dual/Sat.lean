module

public import OAI.NumberTheory.BSD.C03.Sat
public import OAI.NumberTheory.BSD.C14.Dual.Basic

/-!
# Rational cuts and fee
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Bundle
open HeckeWeil.AR ShaFiniteness Stage Obj OrderDual Function
open scoped HeckeWeil.AR.DualLen

variable {A : AC} (B : A.Bundle)

/-! ### Rational cuts -/

@[simp] theorem dgood_bot : B.DGood ⊥ := B.good_top

@[simp] theorem dgood_top : B.DGood ⊤ := B.good_bot

variable {B} {X Y : B.DCut} {D : A.Bundle}

theorem DGood.inf (h : B.DGood X) (k : B.DGood Y) : B.DGood (X ⊓ Y) :=
  h.good.sup k.good

theorem DGood.sup (h : B.DGood X) (k : B.DGood Y) : B.DGood (X ⊔ Y) :=
  h.good.inf k.good

theorem DGood.dmap (h : B.DGood X) (f : D ⟶ᵦ B) : D.DGood (f.fiber.dmap X) :=
  h.good.comap f

theorem DGood.dcomap (h : B.DGood X) (f : B ⟶ᵦ D) : D.DGood (f.fiber.dcomap X) :=
  h.good.map f

@[simp] theorem Hom.dgood_dker (f : B ⟶ᵦ D) : D.DGood f.fiber.dker :=
  f.good_range

@[simp] theorem Hom.dgood_drange (f : B ⟶ᵦ D) : B.DGood f.fiber.drange :=
  f.good_ker

variable (B)

theorem dgood_finset_sup {ι : Type*} {s : Finset ι} {x : ι → B.DCut}
    (h : ∀ i ∈ s, B.DGood (x i)) : B.DGood (s.sup x) :=
  Finset.sup_induction B.dgood_bot (fun _ h _ k => h.sup k) h

theorem dgood_finset_inf {ι : Type*} {s : Finset ι} {x : ι → B.DCut}
    (h : ∀ i ∈ s, B.DGood (x i)) : B.DGood (s.inf x) :=
  Finset.inf_induction B.dgood_top (fun _ h _ k => h.inf k) h

theorem dgood_iSup {ι : Type*} [Finite ι] {x : ι → B.DCut}
    (h : ∀ i, B.DGood (x i)) : B.DGood (⨆ i, x i) := by
  let := Fintype.ofFinite ι
  simpa [Finset.sup_eq_iSup] using B.dgood_finset_sup (s := Finset.univ) fun i _ => h i

theorem dgood_iInf {ι : Type*} [Finite ι] {x : ι → B.DCut}
    (h : ∀ i, B.DGood (x i)) : B.DGood (⨅ i, x i) := by
  let := Fintype.ofFinite ι
  simpa [Finset.inf_eq_iInf] using B.dgood_finset_inf (s := Finset.univ) fun i _ => h i

/-! ### Fee -/

@[simp] theorem fee_bot : B.fee ⊥ = 0 := by simp [fee]

@[simp] theorem fee_top : B.fee ⊤ = B.mass := by simp [fee]

theorem fee_submod (hx : B.DGood X) (hy : B.DGood Y) :
    B.fee (X ⊓ Y) + B.fee (X ⊔ Y) ≤ B.fee X + B.fee Y := by
  simp only [fee, ofDual_inf, ofDual_sup, sub_add_sub_comm]
  exact sub_le_sub_left (B.price_super hx.good hy.good) _

theorem fee_bdd : ∃ m, ∀ U, m ≤ B.fee U := by
  obtain ⟨c,hc⟩ := B.price_bdd
  exact ⟨B.mass - c, fun U => sub_le_sub_left (hc (ofDual U)) _⟩

@[simp] theorem cost_bot : B.cost ⊥ = 0 := by simp [cost]

@[simp] theorem cost_top : B.cost ⊤ = B.mass := by simp [cost]

theorem cost_submod (X Y : B.DCut) :
    B.cost (X ⊓ Y) + B.cost (X ⊔ Y) ≤ B.cost X + B.cost Y := by
  by_cases hx : B.DGood X
  · by_cases hy : B.DGood Y
    · rw [(hx.inf hy).cost_eq, (hx.sup hy).cost_eq, hx.cost_eq, hy.cost_eq,
        ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
      exact B.fee_submod hx hy
    · simp [(B.cost_eq_top Y).mpr hy]
  · simp [(B.cost_eq_top X).mpr hx]

theorem cost_bdd : ∃ m : ℝ, ∀ U, ↑m ≤ B.cost U := by
  obtain ⟨m,hm⟩ := B.fee_bdd
  exact ⟨m, fun U => by
    by_cases hu : B.DGood U
    · rw [hu.cost_eq]
      exact WithTop.coe_le_coe.mpr (hm U)
    · simp [(B.cost_eq_top U).mpr hu]⟩

theorem cost_closed (z : ℝ) : IsClosed {U | B.cost U ≤ z} := by
  simp only [cost_le_iff]
  exact B.deg_closed _

end OAI.NumberTheory.BSD.AC.Bundle
