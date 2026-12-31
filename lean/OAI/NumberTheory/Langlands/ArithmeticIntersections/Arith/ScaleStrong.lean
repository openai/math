module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleFull

/-!
# Strong maps and EC under fixed scaling
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open scoped NNReal

variable {R S : Arith} (c : {x : ℝ // 0 < x})

theorem undo_scale (R : Arith) : (R.scale c).scale c⁻¹ = R := by
  cases R
  unfold scale
  congr 1
  funext X
  exact inv_mul_cancel_left₀ c.property.ne' _

def scaleTiltList {α : Type} (J : List (ℝ≥0 × α)) : List (ℝ≥0 × α) :=
  J.map fun p => (scaleNN c * p.1, p.2)

theorem scaleTiltList_surjective {α : Type} : Function.Surjective (scaleTiltList (α := α) c) := by
  intro J
  refine ⟨scaleTiltList c⁻¹ J, ?_⟩
  rw [scaleTiltList, scaleTiltList, List.map_map]
  nth_rw 2 [← List.map_id J]
  refine List.map_congr_left fun ⟨a, b⟩ _ => Prod.ext ?_ rfl
  exact NNReal.eq (mul_inv_cancel_left₀ c.property.ne' _)

theorem Bundle.scaleTiltList_tiltSup (A : R.Bundle) (J : List (ℝ≥0 × A.Cut)) (t : ℝ) :
    (A.scale c).tiltSup (scaleTiltList c J) (c * t) = scaleE c (A.tiltSup J t) := by
  rw [tiltSup, tiltSup, OrderIso.map_iSup]
  refine iSup_congr fun U => ?_
  erw [A.scale_d, scaleE_apply, scaleTiltList, List.map_map]
  have nn := EReal.coe_nonneg.mpr c.property.le
  rw [EReal.mul_sub_of_nonneg_of_ne_top nn (by simp),
    EReal.left_distrib_of_nonneg_of_ne_top nn (by simp),
    ← EReal.coe_mul, ← EReal.coe_mul, ← List.sum_map_mul_left]
  simp only [Function.comp_def, NNReal.coe_mul, mul_assoc]
  rfl

@[instance_reducible]
def Map.scale (m : Map R S) : Map (R.scale c) (S.scale c) where
  c := m.c
  g := m.g
  fiber := m.fiber
  exactC := m.exactC
  exactG := m.exactG
  isBundle := fun {X} h => ⟨(@AddMap.isBundle _ _ m.toAddMap X ⟨h.detectInto⟩).detectInto⟩
  tc := m.tc
  tg := m.tg
  fiber_mul := m.fiber_mul
  fiber_unit := m.fiber_unit
  rank_eq := m.rank_eq
  deg_eq := fun X => congrArg ((c : ℝ) * ·) (m.deg_eq X)

@[instance_reducible]
def Map.unscale {c} (m : Map (R.scale c) (S.scale c)) : Map R S where
  c := m.c
  g := m.g
  fiber := m.fiber
  exactC := m.exactC
  exactG := m.exactG
  isBundle := fun {X} h => ⟨(@AddMap.isBundle _ _ m.toAddMap X ⟨h.detectInto⟩).detectInto⟩
  tc := m.tc
  tg := m.tg
  fiber_mul := m.fiber_mul
  fiber_unit := m.fiber_unit
  rank_eq := m.rank_eq
  deg_eq := fun X => mul_left_cancel₀ c.property.ne' (m.deg_eq X)

private theorem scaleTiltList_comm {α β : Type} (J : List (ℝ≥0 × α)) (f : α → β) :
    (scaleTiltList c J).map (fun p => (p.1, f p.2)) =
      scaleTiltList c (J.map fun p => (p.1, f p.2)) := by
  rw [scaleTiltList, scaleTiltList, List.map_map, List.map_map]
  rfl

theorem Map.scale_strong_iff (m : Map R S) : (m.scale c).Strong ↔ m.Strong := by
  have h (A : R.Bundle) (J : List (ℝ≥0 × A.Cut)) (t : ℝ) :
      (((m.scale c).bundle (A.scale c)).tiltSup
        ((scaleTiltList c J).map fun p => (p.1, (m.scale c).g.sub p.2)) (c * t) =
        (A.scale c).tiltSup (scaleTiltList c J) (c * t)) ↔
      (m.bundle A).tiltSup (J.map fun p => (p.1, m.g.sub p.2)) t = A.tiltSup J t := by
    rw [A.scaleTiltList_tiltSup, ← (scaleE c).injective.eq_iff (a := (m.bundle A).tiltSup _ _),
      ← (m.bundle A).scaleTiltList_tiltSup]
    exact Iff.of_eq (congrArg (fun js => ((m.bundle A).scale c).tiltSup js (c * t) = _)
      (scaleTiltList_comm c J m.g.sub))
  refine ⟨fun s A J t => (h A J t).mp (s ..), fun s A J x => ?_⟩
  obtain ⟨J, rfl⟩ := scaleTiltList_surjective c J
  rw [← mul_div_cancel₀ x c.property.ne']
  exact (h A.unscale J _).mpr (s ..)

theorem Map.Strong.scale {m : Map R S} (h : m.Strong) : (m.scale c).Strong :=
  (m.scale_strong_iff c).mpr h

variable {m : Map R S} {θ Λ : Cardinal.{0}}

@[instance_reducible]
def Return.scale (r : Return m) : Return (m.scale c) where
  toMap := r.toMap.scale c
  strong := r.strong.scale c
  backC := r.backC
  backG := r.backG

open Filter

def ReturnFilter.scale (f : ReturnFilter m θ) : ReturnFilter (m.scale c) θ where
  l := f.l.map (Return.scale c)
  neBot := by infer_instance
  inter := by infer_instance
  isoC X := eventually_map.mpr (f.isoC X)
  isoG X := eventually_map.mpr (f.isoG X)
  naturalC g := eventually_map.mpr (f.naturalC g)
  naturalG g := eventually_map.mpr (f.naturalG g)
  mulC X Y := eventually_map.mpr (f.mulC X Y)
  mulG X Y := eventually_map.mpr (f.mulG X Y)
  unitC := eventually_map.mpr f.unitC
  unitG := eventually_map.mpr f.unitG
  fiber X := eventually_map.mpr (f.fiber X)

theorem EC.scale (e : EC R Λ) : EC (R.scale c) Λ := by
  have := e.full
  have := e.trimmed
  refine ⟨inferInstance, inferInstance, ⟨e.size.1, e.size.2⟩, e.large, ?_⟩
  intro S
  obtain ⟨T, rfl⟩ : ∃ T : Arith, T.scale c = S :=
    ⟨_, by simpa using undo_scale c⁻¹ S⟩
  intro f n hn t s
  have : Full T := undo_scale c T ▸ inferInstanceAs (Full _)
  have : Trimmed T := undo_scale c T ▸ inferInstanceAs (Trimmed _)
  obtain ⟨w⟩ := e.returns n.unscale ((n.unscale.scale_strong_iff c).mp hn)
    inferInstance ⟨s.1, s.2⟩
  exact ⟨w.scale c⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
