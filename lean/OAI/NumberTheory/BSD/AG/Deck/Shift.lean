module
public import OAI.NumberTheory.BSD.AG.Metric.PointDefs
public import OAI.NumberTheory.BSD.AG.Stage.Defs
import OAI.NumberTheory.BSD.AG.Curve.Coord

/-!
# Shift on ordinary stages

Translation by a tuple of points defined over the ambient field. This
will be used to define the deck action on sections of sufficiently
divisible line bundles. Here we establish the key fact that shift by
a torsion tuple is absorbed by multiplication.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.stage

set_option autoImplicit false
open RankCircuits.EC (Geo Pt)
open ShaFiniteness (Amb Defined)

variable (E : Geo) (F : Amb) (J : Scope) (T : Axis → Pt)

/-- Shift the ordinary stage by the tuple `T`, where each `T i` is a
point of the corresponding curve defined over `F`. -/
@[expose] def shift : Hom (stage E F false J) (stage E F false J) :=
  (base E F false J).pair (snd E F false J + show Hom _ (power E false J) from Hom.pi fun i =>
    (test (Curve.ofPtAt (i.val.color.geo E) F (T i.val))).comp (base E F false J))

variable {R : LR}

@[simp] theorem base_comp_shift :
    (base E F false J).comp (shift E F J T) = base E F false J := rfl

@[simp] theorem shift_fst (x : stage E F false J R) :
    (shift E F J T x).1 = x.1 := rfl

theorem isOver_shift : (shift E F J T).IsOver F := fun _ => rfl

theorem shift_snd (x : stage E F false J R) (i : ↥J) :
    (shift E F J T x).2 i = (show Curve (i.val.color.geo E) R from x.2 i) + (Curve (i.val.color.geo E)).map x.1
      (Curve.ofPtAt _ F (T i.val)) := rfl

theorem coord_shift {i : Axis} (hi : i ∈ J) (x : stage E F false J R) :
    coord E F false J i (shift E F J T x) =
      coord E F false J i x + (Curve (i.color.geo E)).map x.1 (Curve.ofPtAt _ F (T i)) := by
  have h (y : stage E F false J R) : coord E F false J i y = y.2 ⟨i,hi⟩ :=
    power.coord_false_apply y.2 hi
  rw [h, h]
  exact shift_snd ..

variable {E F T J}

private theorem ofPtAt_zero (E : Geo) (F : Amb) : Curve.ofPtAt E F 0 = 0 := by
  rw [Curve.ofPtAt_def ((Defined E F).zero_mem)]
  exact map_zero _

private theorem ofPtAt_add {s t : Pt} (hs : s ∈ Defined E F) (ht : t ∈ Defined E F) :
    Curve.ofPtAt E F (s + t) = Curve.ofPtAt E F s + Curve.ofPtAt E F t := by
  rw [Curve.ofPtAt_def ((Defined E F).add_mem hs ht), Curve.ofPtAt_def hs, Curve.ofPtAt_def ht]
  exact map_add _ (⟨s,hs⟩ : Defined E F) ⟨t,ht⟩

private theorem ofPtAt_neg (E : Geo) (F : Amb) (s : Pt) :
    Curve.ofPtAt E F (-s) = -Curve.ofPtAt E F s := by
  by_cases h : s ∈ Defined E F
  · rw [Curve.ofPtAt_def ((Defined E F).neg_mem h), Curve.ofPtAt_def h]
    exact map_neg _ (⟨s,h⟩ : Defined E F)
  · simp [Curve.ofPtAt, h]

@[simp] theorem shift_zero (E : Geo) (F : Amb) (J : Scope) :
    shift E F J 0 = Hom.id _ :=
  Hom.ext _ _ fun _ => Prod.ext rfl (funext fun _ => by simp [shift_snd, ofPtAt_zero])

theorem shift_congr (E : Geo) (F : Amb) {T' : Axis → Pt} (h : ∀ i ∈ J, T i = T' i) :
    shift E F J T = shift E F J T' :=
  Hom.ext _ _ fun _ => Prod.ext rfl (funext fun i => by rw [shift_snd, shift_snd, h _ i.property])

theorem shift_comp {T' : Axis → Pt}
    (h : ∀ i ∈ J, T i ∈ Defined (i.color.geo E) F)
    (h' : ∀ i ∈ J, T' i ∈ Defined (i.color.geo E) F) :
    (shift E F J T').comp (shift E F J T) = shift E F J (T + T') := by
  refine Hom.ext _ _ fun _ => Prod.ext rfl (funext fun i => ?_)
  rw [Hom.comp_apply, shift_snd, shift_snd, shift_snd, shift_fst, Pi.add_apply,
    ofPtAt_add (h _ i.property) (h' _ i.property), Space.map_add, add_assoc]

variable (E F J T)

@[simp] theorem shift_neg_comp :
    (shift E F J (-T)).comp (shift E F J T) = Hom.id _ := by
  refine Hom.ext _ _ fun _ => Prod.ext rfl (funext fun _ => ?_)
  simp [shift_snd, ofPtAt_neg]

@[simp] theorem shift_comp_neg :
    (shift E F J T).comp (shift E F J (-T)) = Hom.id _ := by
  simpa using shift_neg_comp E F J (-T)

theorem isIso_shift : (shift E F J T).IsIso :=
  ⟨_, shift_neg_comp E F J T, shift_comp_neg E F J T⟩

private theorem ofPtAt_torsion {s : Pt} {k : ℤ} (h : k • s = 0) :
    k • Curve.ofPtAt E F s = 0 := by
  by_cases hs : s ∈ Defined E F
  · have h' : k • (⟨s,hs⟩ : Defined E F) = 0 := Subtype.ext h
    rw [Curve.ofPtAt_def hs, ← map_zsmul, h', map_zero]
  · simp [Curve.ofPtAt, hs]

variable {T}

theorem mul_comp_shift_local {k : ℤ} (h : ∀ i ∈ J, k • T i = 0) :
    (mul E F false J k).comp (shift E F J T) = mul E F false J k := by
  refine Hom.ext _ _ fun x => Prod.ext rfl (funext fun i => ?_)
  change k • (shift E F J T x).2 i = k • x.2 i
  rw [shift_snd, smul_add, ← Space.map_zsmul, ofPtAt_torsion _ F (h _ i.property),
    Space.map_zero, add_zero]

theorem mul_comp_shift {k : ℕ} (h : k • T = 0) :
    (mul E F false J k).comp (shift E F J T) = mul E F false J k :=
  mul_comp_shift_local E F J (fun i _ => by simpa using congrFun h i)

end OAI.NumberTheory.BSD.AG.stage
