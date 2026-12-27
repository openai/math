module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.SystemsEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Rows

/-!
Peeking at all labels (row projections with transport cleared)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent BSDSpec.Laurent.Impact

open Raw Stars
open SharedCat hiding Faces

variable {C : P4.Context} {I J : Finset ℝ} {m n : Node}
  (D : Sheet C) (X : Station n)

abbrev value (a : Wheel C n) : Formal.PIP C :=
  Pro.const.obj ((D.venueC .f n).V a |>.obj X.A)

abbrev peek (i : ℤ) (s : Faces J) (a : Wheel C n) (ha : s.val ⊆ a.val.face) :
    (X.complexC .f D J).X i ⟶ value D X a :=
  faceCochain.π (-1) J _ i s ≫ X.projC .f D a ha ≫
    Pro.const.map (X.transport.split (D.venueC .f _) a).ι


theorem route_peek {X} {Y : Station m} (r : Route (n := n) X Y)
    (i) (s : Faces J) (a : Wheel C n) (ha) :
    (r.complexMapC .f D J).f i ≫ peek D Y i s (a.up r.change.le) ha =
      peek D X i s a ha ≫ Pro.const.map (r.transport.entry (D.flowC .f r.change.le) a) := by
  rw [Route.complexMapC, peek, faceCochain.map_π_assoc, r.faceMap_projC_assoc,
      ← Functor.map_comp, peek, Category.assoc, Category.assoc, ← Functor.map_comp]
  congr 3
  exact r.transport.app_ι _ _

theorem eval_peek {j : ℕ} (s : Faces J) (h : s.val.card = j+1)
    (a : Wheel C n) (ha) :
    (X.evalC .f D J).f j ≫ peek D X j s a ha =
      Pro.const.map (X.emitC .f D a (FaceRead.vertices s.val h)
        (fun k => ha (FaceRead.mem _ _ k))) := by
  erw [peek, X.eval_projC_assoc _ _ _ _ h, ← Functor.map_comp, X.read_ιC]

section
open Filter
variable {j : ℕ} (s : Faces J) (h : s.val.card = j+1)
    (a : Wheel C n) {T : FAb} (f : T.obj ⟶ X.ambient.X j)

abbrev ear (x : Raw.Paint) : T ⟶ X.A :=
  ⟨f ≫ X.listen a.val.face a.val.root (FaceRead.vertices s.val h) x⟩

theorem ear_label (ha : s.val ⊆ a.val.face) :
    n.Label a.val.face (ear X s h a f) := by
  have t (x : T.obj) : n.Label a.val.face (fun y => (ear X s h a f y).hom x) :=
    X.label_listen a.val.root_mem (fun i => ha (FaceRead.mem _ _ i)) (f x)
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr (fun y => ?_), fun e =>
    FAb.hom_ext (fun x => (t x).eq_of e)⟩
  filter_upwards [eventually_all.mpr (fun x => (t x).lc.eventually_eq y)] with z hz
  exact FAb.hom_ext hz

theorem hear (ha : s.val ⊆ a.val.face) :
    (D.PWC .f).map f ≫ (X.evalC .f D J).f j ≫ peek D X j s a ha =
      Pro.const.map ((D.tap_maps a T).child .f ≫
        (D.venueC .f n).act a (ear X s h a f)) := by
  erw [eval_peek D X s h]
  change Pro.const.map ((D.WC .f).map f) ≫ _ = _
  erw [← Functor.map_comp]
  refine congrArg Pro.const.map (EW.ext _ _ _ (fun x => ?_))
  rw [EW.gen_map_assoc]
  exact X.gen_emitC _ _ _ _ _ _ x (ear_label X s h a f ha) (fun _ => rfl)
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
