module

public import OAI.NumberTheory.Langlands.DG.Anchor.AnchorRead

/-! Shape restriction with anchors. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.DG

variable {M N V A : DGCat.{0}} {K L J P Q P₀ : Shape}

namespace StrictIso

theorem comp_cancel (e : StrictIso M N) {f g : Strict A M}
    (h : e.hom.comp f = e.hom.comp g) : f = g := by
  have a := congrArg (e.inv.comp ·) h
  rwa [← Strict.comp_assoc, ← Strict.comp_assoc, e.left, Strict.id_comp, Strict.id_comp] at a

end StrictIso

namespace Anchor

variable (a : Anchor M K A) (b : Anchor N L A) (c : Anchor V J A)

/-- Pullback along a shape map. -/
def res (r : K.Hom L) : Strict N M := a.inv.comp ((r.pull A).comp b.hom)

theorem res_comm (r : K.Hom L) :
    a.hom.comp (a.res b r) = (r.pull A).comp b.hom := by
  rw [res, ← Strict.comp_assoc, a.right, Strict.id_comp]

theorem id_res : a.res a (.id K) = Strict.id M := by
  rw [res, Shape.Hom.id_pull, Strict.id_comp, a.left]

theorem comp_res (r : K.Hom L) (s : L.Hom J) :
    a.res c (s.comp r) = (a.res b r).comp (b.res c s) := by
  apply a.comp_cancel
  rw [res_comm, Shape.Hom.comp_pull, Strict.comp_assoc, ← res_comm b c,
    ← Strict.comp_assoc, ← res_comm a b, Strict.comp_assoc]

theorem res_std (r : K.Hom L) :
    (std K A).res (std L A) r = r.pull A := by
  change (Strict.id _).comp ((r.pull A).comp (.id _)) = _
  rw [Strict.id_comp, Strict.comp_id]

theorem res_point (i : K.Obj) :
    (one A).res a (Shape.one.atVertex i) = (vert A i).comp a.hom := by
  change (vert A Shape.one.v).comp (((Shape.one.atVertex i).pull A).comp a.hom) = _
  rw [← Strict.comp_assoc, Shape.Hom.vert_pull]
  rfl

theorem res_vertex (i : K.Obj) :
    (one A).res (std K A) (Shape.one.atVertex i) = vert A i := by
  rw [res_point]
  exact Strict.comp_id _

theorem res_atObj (r : K.Hom L) (X : N.Obj) :
    a.atObj ((a.res b r).obj X) = r.act (b.atObj X) :=
  Strict.objCongr (a.res_comm b r) _

theorem res_wire (r : K.Hom L) (x : Cord N) :
    a.hom.wire ((a.res b r).wire x) = r.walk (b.hom.wire x) := by
  rw [← Strict.comp_wire, res_comm, Strict.comp_wire]
  rfl

theorem res_expand (r : K.Hom L) (P : Shape) :
    (a.expand P).hom.comp ((a.res b r).post P) =
    (((Shape.Hom.id P).tensor r).pull A).comp (b.expand P).hom := by
  rw [expand_hom, expand_hom, Strict.comp_assoc, ← Strict.comp_post, res_comm,
    Strict.comp_post, ← Strict.comp_assoc, uncurry_pull_right, Strict.comp_assoc]

theorem out_res (r : K.Hom L) (X : Diag P N) :
    a.out ((a.res b r).enh.comp X) =
      ((Shape.Hom.id P).tensor r).act (b.out X) := by
  rw [Strict.enh_comp]
  exact Strict.objCongr (a.res_expand b r P) _

variable {a b} {t : (P.tensor K).Hom P₀} {u : (Q.tensor L).Hom P₀}

/-- If two diagrams read the same data, they agree on compatible pullbacks. -/
theorem Reads.compare {X : Diag P M} {Y : Diag Q N} {X₀ : Diag P₀ A}
    (h : a.Reads t X X₀) (k : b.Reads u Y X₀)
    (r : K.Hom L) (s : Q.Hom P)
    (w : t.comp (s.tensor (.id K)) = u.comp ((Shape.Hom.id Q).tensor r)) :
    s.act X = (a.res b r).enh.comp Y := by
  apply a.out_injective
  rw [out_act, out_res, h.eq, k.eq, ← Shape.Hom.comp_act, ← Shape.Hom.comp_act, w]

theorem Threads.compare {x : Cord (P ⤇ M)} {y : Cord (Q ⤇ N)} {x₀ : Cord (P₀ ⤇ A)}
    (h : a.Threads t x x₀) (k : b.Threads u y x₀)
    (r : K.Hom L) (s : Q.Hom P)
    (w : t.comp (s.tensor (.id K)) = u.comp ((Shape.Hom.id Q).tensor r))
    (i : Q.Obj) :
    x.tip (s.obj i) = (a.res b r).wire (y.tip i) := by
  apply a.inject_wire
  rw [res_wire, k.vertex, h.vertex, ← Shape.Hom.comp_walk]
  congr 1
  have l := congrArg (fun f => f.comp (K.inr i)) w
  rw [Shape.Hom.comp_assoc, Shape.Hom.comp_assoc,
    Shape.Hom.tensor_inr, Shape.Hom.tensor_inr, Shape.Hom.comp_id] at l
  rw [Shape.Hom.comp_assoc]
  exact l

theorem res_eval (a : Anchor M K A) (b : Anchor N L A) (r : K.Hom L) :
    a.eval.comp ((a.res b r).enh.barMap.tensor (.id K)) =
    b.eval.comp ((Shape.Hom.id N.bar).tensor r) := by
  have h := a.out_res b r N.eta
  rw [DGCat.Obj.comp_eta] at h
  rw [← out_barMap, h, Shape.Hom.act_barMap]
  rfl

end Anchor
end OAI.NumberTheory.Langlands.DG
