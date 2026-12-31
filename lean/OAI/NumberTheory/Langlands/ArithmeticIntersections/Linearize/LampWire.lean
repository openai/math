module

public import OAI.NumberTheory.Langlands.LampPP
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.RowCyl
public import OAI.NumberTheory.Langlands.LMS.Recognition

/-!
# Lamps modify functorially under cylinder operations

This yields the generic wire system of a pure cone LMS.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize

open Geometry.Langlands

open scoped Ac

variable {C : Ac.{0}} [Tensor C] [Rows C] {G : LMS C} [∀ A, LampOK (G A)]

namespace LampPP

variable (L : LampPP G)

def cyl (A B : Row C) : BoundedLatticeHom (L.P.pred A.obj) (L.P.pred (A * B).obj) where
  toFun p := L.cut _ (G.lampCylHom A B ((L.cut A).symm p))
  map_top' := by rw [map_top, map_top, map_top]
  map_bot' := by rw [map_bot, map_bot, map_bot]
  map_inf' p q := by rw [map_inf, map_inf, map_inf]
  map_sup' p q := by rw [map_sup, map_sup, map_sup]

theorem cyl_cut {A} (B : Row C) (a : Lamp (G A)) :
    L.cyl A B (L.cut _ a) = L.cut _ (G.lampCyl B a) :=
  congrArg (fun t => L.cut _ (G.lampCyl B t)) ((L.cut A).symm_apply_apply a)

variable [Rows.Regular C]

def rowCyl : RowCyl L.P.toPP where
  cyl A B := L.cyl A B
  top A B := map_top _
  bot A B := map_bot _
  sup A B := map_sup _
  inf A B := map_inf _
  iso {A B D E} e f p := by
    obtain ⟨a, rfl⟩ := (L.cut A).surjective p
    erw [cyl_cut, ← L.cut_act (e.mul f), ← L.cut_act e, cyl_cut]
    apply congrArg (L.cut (D * E)); apply Lamp.ext
    simp only [LMS.val_lampAct, LMS.val_lampCyl, G.act_mul, G.act_zero]
  sum_left A D B p q := by
    obtain ⟨a, rfl⟩ := (L.cut A).surjective p
    obtain ⟨b, rfl⟩ := (L.cut D).surjective q
    erw [← L.cut_sum (A.same D), cyl_cut, cyl_cut, cyl_cut,
      ← L.cut_act (.sumMul (A.same D) B), ← L.cut_sum ((A * B).same _)]
    exact congrArg (L.cut _) (Lamp.ext (G.act_sumMul ..))
  sum_right A B D p := by
    obtain ⟨a, rfl⟩ := (L.cut A).surjective p
    erw [cyl_cut, cyl_cut, cyl_cut, ← L.cut_act (.mulSum A (B.same D)),
      ← L.cut_sum ((A * B).same _)]
    have h := G.act_mulSum (B.same D) a.val 0 0
    rw [G.sum_zero_zero] at h
    exact congrArg (L.cut _) (Lamp.ext h)
  assoc A B D p := by
    obtain ⟨a, rfl⟩ := (L.cut A).surjective p
    erw [L.cyl_cut B a, cyl_cut, cyl_cut, ← L.cut_act (.mulAssoc A B D)]
    have h := G.act_mulAssoc a.val (0 : G B) (0 : G D)
    rw [G.mul_zero_zero] at h
    exact congrArg (L.cut _) (Lamp.ext h)
  unit A p := by
    obtain ⟨a, rfl⟩ := (L.cut A).surjective p
    erw [cyl_cut, ← L.cut_act (.mulOne A)]
    exact congrArg (L.cut _) (Lamp.ext (G.act_mulOne _))

omit [Rows.Regular C] in
theorem mass (A : Row C) : rk (⊤ : L.P.pred A.obj) = A.dim := by
  rw [← map_top (L.cut A), L.rk_cut, G.rk_lamp_top, mul_one]

omit [Rows.Regular C] in
theorem rk_zero {X} (h : IsZeroA X) (p : L.P.pred X) : rk p = 0 :=
  (congrArg rk (RowCyl.pred_unique L.P.toPP h p ⊥)).trans L.P.len.bot

theorem tensorPP_cyl {A} (B : Row C) (a : Lamp (G A)) :
    L.rowCyl.tensorPP.cyl B.obj (L.cut _ a) = L.cut _ (G.lampCyl B a) :=
  (L.rowCyl.tensorPP_cyl ..).trans (L.cyl_cut B a)

theorem rk_cyl (X Y : C) (p : L.P.pred X) :
    rk (L.rowCyl.tensorPP.cyl Y p) = rk p * rk (⊤ : L.P.pred Y) := by
  cases X using wireCases
  · rw [L.rk_zero (zeroTensor ‹_› Y), L.rk_zero ‹_› p, zero_mul]
  cases Y using wireCases
  · rw [L.rk_zero (tensorZero _ ‹_›), L.rk_zero ‹_› ⊤, mul_zero]
  rename_i A B
  obtain ⟨a, rfl⟩ := (L.cut A).surjective p
  erw [L.mass, L.tensorPP_cyl B a, L.rk_cut, L.rk_cut,
    G.rk_lampCyl, Row.dim_mul]
  ring

@[instance_reducible] def wire : WireSys C where
  toRankPP := L.P
  ten := L.rowCyl.tensorPP
  len_unit := (L.mass 1).trans (Row.dim_one)
  len_cyl _ _ p := L.rk_cyl _ _ p

def atlas : Atlas G L.wire where
  cut {A} := L.cut A
  rk_cut := L.rk_cut
  cut_top _ := map_top _
  cut_bot _ := map_bot _
  cut_sup := map_sup _
  cut_inf := map_inf _
  cut_act := L.cut_act
  cut_sum := L.cut_sum
  cut_cyl B a := (L.tensorPP_cyl B a).symm

theorem onto : L.atlas.Onto := fun _ => (L.cut _).surjective

instance : L.wire.Complete where
  completeSpace X := by
    cases X using wireCases
    · rename_i X h
      let : Subsingleton (L.wire.pred X) := ⟨RowCyl.pred_unique L.P.toPP h⟩
      infer_instance
    · exact L.onto.complete _

variable [∀ A, Recognized (G A)] [G.Pure]

instance : L.wire.Independent where
  rect {X Y} p q := by
    cases X using wireCases
    · exact (L.rk_zero (zeroTensor ‹_› Y) _).trans (mul_eq_zero_of_left (L.rk_zero ‹_› p) _).symm
    cases Y using wireCases
    · exact (L.rk_zero (tensorZero _ ‹_›) _).trans (mul_eq_zero_of_right _ (L.rk_zero ‹_› q)).symm
    rename_i A B
    obtain ⟨a, rfl⟩ := L.onto A p
    obtain ⟨b, rfl⟩ := L.onto B q
    rw [← L.atlas.cut_rect, L.atlas.rk_cut, L.atlas.rk_cut, L.atlas.rk_cut, G.rk_lamp_rect,
      Row.dim_mul]
    ring

end LampPP

open Arrows

theorem atlas_exists [Scene.IndicatorTheorem] [LMS.SceneTheory] [Rows.Regular C]
    (G : LMS C) [G.Cone] [G.Pure] [∀ A, LampOK (G A)] [∀ A, Recognized (G A)] :
    ∃ W : WireSys C, W.Complete ∧ W.Independent ∧ ∃ T : Atlas G W, T.Onto := by
  obtain ⟨L⟩ := BuildLampPP.nonempty G
  exact ⟨L.wire, inferInstance, inferInstance, L.atlas, L.onto⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize
