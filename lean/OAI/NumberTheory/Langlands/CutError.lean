module

public import OAI.NumberTheory.Langlands.Tail
public import OAI.NumberTheory.Langlands.Cuts.Trunc
public import OAI.NumberTheory.Langlands.CompleteDef

/-!
# Error of cuts induced by an arrow

In particular: comparing at the same cut, we can pay mass on a small
strip on *either* object. If we pay on the target, the strip can lie
entirely above the cut.
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory
open scoped Real

variable {C : TriCat.{0}} {A B D H L : C} {f : A ⟶ B} {g : B ⟶ D}

namespace Cuts

variable (P : Cuts C)

/-- Cone comparison on cutting an arrow. -/
theorem ext_cut_cones {p : ℝ} {u : P.upper p B ⟶ H} {v : P.lower p B ⟶ L}
    (t : C.tri f g)
    (th : C.tri (P.upperMap p f) u) (tl : C.tri (P.lowerMap p f) v) :
    C.ext H D L := by
  obtain ⟨J, j, tj⟩ := C.cone (P.inc p A ≫ f)
  obtain ⟨a, a', ta, ha, _⟩ := (P.cut_tri p A).oct t tj
  rw [← P.upperMap_inc] at tj
  obtain ⟨b', b, tb, _, hb⟩ := th.oct (P.cut_tri p B) tj
  have eq : P.lowerMap p f = a ≫ b := by
    apply P.proj_ext p (P.lower_low p B)
    rw [proj_lowerMap, ← Category.assoc, ← ha, Category.assoc, hb]
  rw [eq] at tl
  obtain ⟨_, s⟩ := C.exists_susp H
  obtain ⟨_, t'⟩ := tb.rot s
  exact (ta.oct_ext t' tl).rot' s

theorem high_upper_cone {p : ℝ} {u : P.upper p B ⟶ H}
    (t : C.tri (P.upperMap p f) u) : P.High p H :=
  P.high_right t.ext (P.upper_high ..) (P.upper_high ..) (by linarith)

theorem low_lower_fiber {p : ℝ} {v : L ⟶ P.lower p A}
    (t : C.tri v (P.lowerMap p f)) : P.Low p L :=
  P.low_left t.ext (P.lower_low ..) (P.lower_low ..) (by linarith)

theorem low_lower_cone {p : ℝ} {v : P.lower p B ⟶ L}
    (t : C.tri (P.lowerMap p f) v) : P.Low (p+1) L := by
  obtain ⟨_, _, t'⟩ := C.fiber (P.lowerMap p f)
  exact (P.low_susp (t'.susp t)).mpr (P.low_lower_fiber t')

theorem ext_cut_coneObj (f : A ⟶ B) (p : ℝ) :
    C.ext (C.coneObj (P.upperMap p f)) (C.coneObj f) (C.coneObj (P.lowerMap p f)) :=
  P.ext_cut_cones (C.coneObj_tri f).choose_spec
    (C.coneObj_tri _).choose_spec (C.coneObj_tri _).choose_spec

end Cuts

namespace Price

variable (P : Price C) {δ : ℝ}

theorem abs_cost_cut_sub_le (f : A ⟶ B) (p : ℝ) :
    |P.cost (P.upperMap p f) - P.cost (P.lowerMap p f)| ≤ P.cost f := by
  have t := P.ext_cut_coneObj f p
  unfold cost
  rw [abs_le]
  constructor
  · linarith [P.mass_triangle_right t]
  · linarith [P.mass_triangle_left t]

theorem cost_upper_le_left (f : A ⟶ B) (p : ℝ) (hδ : 0 < δ) :
    P.cost (P.upperMap p f) ≤ tailConst δ * P.cost f + P.mass (P.piece (p-δ) p A) := by
  obtain ⟨R, _, tr⟩ := C.fiber (P.lowerMap p f)
  have sr := tr.susp (C.coneObj_tri _).choose_spec
  have tc := (P.ext_cut_coneObj f p).rot' sr
  obtain ⟨W, sw⟩ := C.exists_loop (P.lower p B)
  rw [← sub_le_iff_le_add]
  unfold cost
  apply tailConst_bound hδ (P.mass_nonneg _)
  intro d hd hdδ hd'
  have ht := P.tailUp_triangle (p-d) tc
  have hw := P.tailUp_triangle (p-d) (tr.ext.rot' sw)
  rw [P.tailUp_low (P.low_shift sw (P.lower_low ..) (by linarith))] at hw
  have hu := P.high_upper_cone (C.coneObj_tri (P.upperMap p f)).choose_spec
  have hh := P.tailUp_large hd hd' (p := p-d)
    (by rw [sub_add_cancel]; exact P.high_ge hu)
  linarith [P.tailUp_le (p-d) (C.coneObj f),
    P.tailUp_lower p A hd.le (by linarith) hdδ]

theorem cost_lower_le_right (f : A ⟶ B) (p : ℝ) (hδ : 0 < δ) :
    P.cost (P.lowerMap p f) ≤ tailConst δ * P.cost f + P.mass (P.piece p (p+δ) B) := by
  obtain ⟨R, _, tr⟩ := C.fiber (P.lowerMap p f)
  have sr := tr.susp (C.coneObj_tri _).choose_spec
  obtain ⟨V, sv⟩ := C.exists_loop (C.coneObj f)
  have tc := ((P.ext_cut_coneObj f p).rot' sr).rot' sv
  obtain ⟨W, sw⟩ := C.exists_susp (P.upper p A)
  rw [← sub_le_iff_le_add]
  unfold cost
  rw [P.mass_susp sr, P.mass_susp sv]
  apply tailConst_bound hδ (P.mass_nonneg _)
  intro d hd hdδ hd'
  have ht := P.tailLo_triangle (p+d) tc
  have tu := (C.coneObj_tri (P.upperMap p f)).choose_spec
  have hw := P.tailLo_triangle (p+d) (tu.ext.rot sw)
  rw [P.tailLo_ge (P.high_ge (P.high_shift sw (P.upper_high ..) (by linarith)))] at hw
  have hh := P.tailLo_large hd hd' (p := p+d)
    (by rw [add_sub_cancel_right]; exact P.low_lower_fiber tr)
  linarith [P.tailLo_le (p+d) V,
    P.tailLo_upper p B hd.le (by linarith) hdδ]

theorem cost_lower_le_left (f : A ⟶ B) (p : ℝ) (hδ : 0 < δ) :
    P.cost (P.lowerMap p f) ≤
      (1 + tailConst δ) * P.cost f + P.mass (P.piece (p-δ) p A) := by
  linarith [P.cost_upper_le_left f p hδ, (abs_le.mp (P.abs_cost_cut_sub_le f p)).1]

theorem cost_upper_le_right (f : A ⟶ B) (p : ℝ) (hδ : 0 < δ) :
    P.cost (P.upperMap p f) ≤
      (1 + tailConst δ) * P.cost f + P.mass (P.piece p (p+δ) B) := by
  linarith [P.cost_lower_le_right f p hδ, (abs_le.mp (P.abs_cost_cut_sub_le f p)).2]

end Price

end OAI.NumberTheory.Langlands
