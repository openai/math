module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TidePush
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TideSum
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys.Preserves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.PushTame

/-!
# Tameness of cutoff systems after changing categories
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

universe v u₀
open CategoryTheory BSD.Bound Wide

variable {V : Type} [Nontrivial V] {v : V}
variable {C : Type u₀} [Category.{v} C] [Preadditive C]


universe w u₁
variable {D : Type u₁} [Category.{w} D] [Preadditive D]
variable {I : Type} {u : I → ℝ} {T : TameSys C} {S : TameSys D} {h : V → ℝ}

variable (F : C ⥤ D) [F.Additive]

open CategoryTheory.Preadditive in
theorem map_diag_iso (P : Pack C) [Finite I] {X Y : I → C}
    (f : ∀ i, X i ⟶ Y i) (g : ∀ i, IsIso (F.map (f i))) :
    IsIso (F.map (P.diag f)) := by
  let := Fintype.ofFinite I
  refine ⟨∑ i, F.map (P.π Y i) ≫ inv (F.map (f i)) ≫ F.map (P.ι X i), ?_, ?_⟩
  · rw [comp_sum, ← F.map_id, ← P.total, F.map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← F.map_comp_assoc, P.diag_π, F.map_comp_assoc, IsIso.hom_inv_id_assoc, F.map_comp]
  · rw [sum_comp, ← F.map_id, ← P.total, F.map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Category.assoc]
    rw [← F.map_comp, P.ι_diag, F.map_comp, IsIso.inv_hom_id_assoc, F.map_comp]

theorem Tide.Regular.sum_push (P : Pack C) [Finite I] (X : I → Tide V C)
    (H : ∀ i, ((X i).push F).Regular) :
    ((Tide.sum P X).push F).Regular := by
  intro q r hqr v k l
  rw [push_alphaBand, sum_alphaBand]
  exact map_diag_iso F P _ (fun i => by simpa only [push_alphaBand] using H i hqr v k l)

namespace XTide
variable {X : I → XTide v C}

theorem Width.push (hx : Width u X) : Width u (fun i => (X i).push F) := hx

theorem Tight.push (hx : Tight u X) : Tight u (fun i => (X i).push F) :=
  ⟨hx.ceil, hx.floor⟩

variable {F} (p : T.Preserves S F) [S.Law]
include p

theorem Tame.test_push (hx : Tame T h u X) :
    Test S h u (fun i => (X i).push F) where
  frame mq := (hx.here.frame mq).push p
  inc mq mr hqr := (hx.here.inc mq mr hqr).push p _ _
    (hx.frame mq) (hx.frame mr) (Fee.Tame.one h u).here (fun i => (X i).fits _)
  basis := hx.here.basis.push p
  beta mq := (hx.here.beta mq).push p _ _
    ((hx.frame mq).band (.const ..)) hx.basis (Toll.Tame.one u).here (fun i => (X i).port.fits _)
  inv mq mk ml len :=
    (p.map (hx.here.basis.obj.B mk ml)
      (((hx.here.frame mq).obj.band (.const ..)).B mk ml)
      (hx.here.inv mq mk ml len)).congr (fun i => IsIso.eq_inv_of_hom_inv_id (by
        simp))

theorem Tame.push (hx : Tame T h u X) :
    Tame S h u (fun i => (X i).push F) :=
  fun _ _ r e => ((hx.reindex r).mono e).test_push p

end XTide
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
