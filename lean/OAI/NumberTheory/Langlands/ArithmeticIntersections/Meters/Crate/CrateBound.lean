module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Crate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.FormalLat

/-!
# Cost bound on connectors between old ports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith
open scoped Ac

variable {R : Arith} (v : R.Place) [v.Central] {A B : R.Bundle}

namespace Crate

variable {v}

abbrev P (c : Crate v A) := v.atL c.port.inB

def thread (c : Crate v A) (d : Crate v B) (f : Mor (v.atL A.inB) (v.atL B.inB)) :
    Mor c.P d.P := c.g.hom ≫ₐ f ≫ₐ d.g.inv

def connector (c d : Crate v A) : Mor c.P d.P := c.g.hom ≫ₐ d.g.inv

lemma thread_aid (c d : Crate v A) : c.thread d (aid _) = c.connector d := by
  simp [thread, connector]

set_option backward.isDefEq.respectTransparency.types false in
lemma bound_thread (c : Crate v A) (d : Crate v B)
    (f : Mor (v.atL A.inB) (v.atL B.inB)) (t : ℝ) :
    v.HasBound (c.thread d f) t ↔
      BF.Sends (v.bounded.map f) (v.formalLat A c.x) (v.formalLat B (shift d.x t)) := by
  change _ ↔ BF.Sends _ _ (v.formalLat B (d.x.move t))
  rw [v.formalLat_move, ← c.act, ← d.act, ← BF.act_move, BF.sends_act_cod, BF.sends_act_dom,
    ← BF.bound_iff]
  exact Iff.rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma bound_connector (c d : Crate v A) (t : ℝ) :
    v.HasBound (c.connector d) t ↔ c.x ≤ shift d.x t := by
  erw [← thread_aid, bound_thread, AF.map_aid, BF.sends_aid, OrderIso.le_iff_le]


lemma bound_fan (c : Crate v A) (t : ℝ) :
    v.HasBound c.g.hom t ↔ c.x ≤ shift 0 t := by
  have h : c.connector (origin v A) = c.g.hom := Mor.seq_aid _
  exact (congrArg (fun f => v.HasBound f t) h).symm.to_iff.trans (bound_connector ..)

lemma bound_collect (c : Crate v A) (t : ℝ) :
    v.HasBound c.g.inv t ↔ 0 ≤ shift c.x t := by
  have h : (origin v A).connector c = c.g.inv := Mor.aid_seq _
  exact (congrArg (fun f => v.HasBound f t) h).symm.to_iff.trans (bound_connector ..)

lemma bound_integral (c : Crate v A) (d : Crate v B) {f : Mor A.inB B.inB} {t : ℝ}
    (h : c.x.form.Integral (shift d.x t).form (A.map B f)) :
    v.HasBound (c.thread d (v.atL.map f)) t :=
  (bound_thread ..).mpr (v.sends_formalLat_map f h)

end Crate
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
