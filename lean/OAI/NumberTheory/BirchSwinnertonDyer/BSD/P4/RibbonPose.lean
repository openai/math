module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Mirror

/-!
# Geometric operations on ribbon poses

Auxiliary lemmas for producing adjustments and mirrors in a given
window.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open BSD.Bound Ribbon

namespace NodePose

variable {I : Type}

/-- Point pose. -/
@[instance_reducible]
def point (a : I) : NodePose I where
  root := a
  nodes := []
  nodup := by simp

@[simp] lemma root_point (a : I) : (point a).root = a := rfl
@[simp] lemma nodes_point (a : I) : (point a).nodes = [] := rfl
@[simp] lemma leaves_point (a : I) : (point a).leaves = ∅ := rfl

lemma eq_point (p : NodePose I) (h : p.leaves = ∅) : p = point p.root := by
  apply NodePose.ext
  · rfl
  · change p.nodes = []
    simpa using congrArg Finset.val h

end NodePose

namespace WX

variable {C : Context} {W : WX C} {X : W.α → Ribbon} {b : W.α → ℝ → ℝ}

namespace Sample

variable (h : W.Sample X)
include h

lemma reset (v : W.Plc)
    (hb : ExpLin (fun x : W.α × ℝ => W.b.u x.1) (fun x => b x.1 x.2))
    (e : ∀ i x, x ∉ (X i).star.face → b i x = (X i).width x) :
    W.Sample (fun i => (X i).reset (v i) (b i)) :=
  ⟨h.ctrl.reset_of v.ctrl hb e,h.weight,
    fun i => (live_reset _ _ _ (e i)).subset.trans (h.axes i)⟩

lemma adjust (v : W.Plc) :
    W.Sample (fun i => (X i).adjust (v i)) :=
  h.reset v h.geo.targets (fun i => (X i).target_outside)

lemma raise (v : W.Plc) :
    W.Sample (fun i => (X i).raise (v i)) :=
  h.reset v h.geo.raised (fun i => (X i).raised_outside)

lemma pane (e : ∀ i, (X i).Passive) :
    W.Sample (fun i => (X i).pane) :=
  ⟨h.ctrl.pane e,h.weight,fun i => (live_pane ..).trans (h.axes i)⟩

lemma mirror (v : W.Plc) :
    W.Sample (fun i => (X i).mirror (v i)) :=
  ⟨h.ctrl.mirror v,h.weight,fun i => (live_mirror ..).trans (h.axes i)⟩

end Sample

namespace Pose.Lays

variable {p : W.Pose} (h : p.Lays X)
include h

lemma reset (v : W.Plc)
    (hb : ExpLin (fun x : W.α × ℝ => W.b.u x.1) (fun x => b x.1 x.2))
    (e : ∀ i x, x ∉ (X i).star.face → b i x = (X i).width x) :
    p.Lays (fun i => (X i).reset (v i) (b i)) :=
  ⟨h.toSample.reset v hb e,h.toFits.of_star (fun _ => rfl)⟩

lemma adjust (v : W.Plc) : p.Lays (fun i => (X i).adjust (v i)) :=
  ⟨h.toSample.adjust v,h.toFits.of_star (fun _ => rfl)⟩

lemma raise (v : W.Plc) : p.Lays (fun i => (X i).raise (v i)) :=
  ⟨h.toSample.raise v,h.toFits.of_star (fun _ => rfl)⟩

lemma pane (e : ∀ i, (X i).Passive) : Lays (.point p.root) (fun i => (X i).pane) :=
  ⟨h.toSample.pane e,h.root,by simp⟩

lemma mirror (v : W.Plc) : Lays (.point p.root) (fun i => (X i).mirror (v i)) :=
  ⟨h.toSample.mirror v,h.root,by simp⟩

end Pose.Lays
end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
