module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Fork
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Saddle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DartsValid

/-!
Drawing the square rows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Fork

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

open WX

variable {C : Context} {W : WX C} (F : Fork W)

structure Drawing where
  A : W.WireBox
  B : W.WireBox
  va : A.Valid
  vb : B.Valid
  segX : A.Segment F.x.wireBox F.t.wireBox
  segL : B.Segment F.l.wireBox F.m.wireBox
  link : A.Refines B
  saddle : A.Saddle B F.g

variable {X Y : W.α → Ribbon} {p p' q : W.Pose}

private lemma trim
    (x : p.Lays X) (y : q.Lays Y)
    (h : ∀ i, (X i).Trim (Y i) {W.k i F.a})
    (m : ∀ i, W.k i F.a ∈ (X i).leaves) :
    W.Darts p q (fun i => Ribbon.segDart (X i) (Y i) (W.k i F.a)) := by
  have s := fun i => (h i).same_leaves (m i)
  refine ⟨x, y, fun i => ⟨x.valid i, y.valid i, h i, ?_⟩, .of_subset s⟩
  intro _ m
  exact ((Finset.mem_sdiff.mp m).2 (s i (Finset.mem_sdiff.mp m).1)).elim

variable [Nonempty W.α]

private lemma segment
    (x : p.Lays X) (y : q.Lays Y)
    (d : W.Darts p' q (fun i => Ribbon.segDart (X i) (Y i) (W.k i F.a))) :
    d.wireBox.Segment x.wireBox y.wireBox := by
  rw [← Darts.wireBox_one x, ← Darts.wireBox_one y]
  exact d.segment (.one x) (.one y) F.a (fun i => Dart.line_one _ _ (d.valid i).trim)

lemma draw : Nonempty F.Drawing := by
  have d := F.trim F.x F.t (fun i => (F.fence i).xr) (fun i => (F.fence i).leaf)
  have e := d.re_pose
    (F.trim F.l F.m (fun i => (F.fence i).lm)
      (fun i => (F.fence i).xl.subset (F.fence i).leaf))
    (fun i => (F.fence i).toForking)
  exact ⟨⟨_, _, d.wireBox_valid, e.wireBox_valid, F.segment F.x F.t d, F.segment F.l F.m e,
    d.refines e (fun i => (F.fence i).rel_dart),
    d.saddle_fenced (fun _ => rfl) e F.g F.fence⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Fork
