module

public import OAI.NumberTheory.Langlands.DG.AnchorRes

/-! Extension of a unary operation to diagrams (arbitrary anchors). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Anchor

variable {K L P P₀ : Shape} {A B C M N V M' N' : DGCat.{0}}
  (a : Anchor M K A) (b : Anchor N K B)

/-- Extend `f` to diagrams. -/
def unary (f : Enh A B) : Enh M N :=
  b.extend a.eval f

/-- `F` is the extension of `f`. -/
def Unary (f : Enh A B) (F : Enh M N) : Prop :=
  b.Reads a.eval F f

theorem is_unary (f : Enh A B) : Unary a b f (unary a b f) :=
  b.reads_extend ..

theorem unary_eta : Unary a a A.eta M.eta := a.reads_eta

namespace Unary

variable {a b} {a' : Anchor M' L A} {b' : Anchor N' L B}
    {F : Enh M N} {F' : Enh M' N'} {f : Enh A B} {X : Diag P M} {x : Diag P₀ A}
    {t : (P.tensor K).Hom P₀}
    (h : Unary a b f F)

include h

theorem reads : b.Reads a.eval F f := h

theorem unique {G} (j : Unary a b f G) : F = G := h.reads.unique j

theorem apply (k : a.Reads t X x) : b.Reads t (F.comp X) (f.comp x) :=
  h.reads.act _ _ k.square

theorem vert (i : M.Obj) : b.atObj (F.ob i) = f.comp (a.atObj i) := by
  rw [h.reads.vertex, ← atObj_barMap]
  rfl

theorem comp {c : Anchor V K C} {G : Enh V M} {g : Enh C A}
    (j : Unary c a g G) : Unary c b (f.comp g) (F.comp G) :=
  h.apply j.reads

theorem compare (j : Unary a' b' f F') (r : K.Hom L) :
    F.comp (a.res a' r).enh = (b.res b' r).enh.comp F' :=
  h.reads.compare j.reads _ _ (res_eval ..)

theorem res_obj (j : Unary a' b' f F') (r : K.Hom L) (i : M'.Obj) :
    (b.res b' r).obj (F'.ob i) = F.ob ((a.res a' r).obj i) :=
  congrArg (fun G => G.ob i) (h.compare j r).symm

theorem res_wire (j : Unary a' b' f F') (r : K.Hom L) (z : Cord M') :
    (b.res b' r).wire (F'.route z) = F.route ((a.res a' r).wire z) := by
  rw [← Strict.enh_route, ← Strict.enh_route,
      ← DGCat.Obj.comp_route, ← DGCat.Obj.comp_route, h.compare j]

end Unary

section Unit

open Shape.one (v)

theorem one_expand (P : Shape) :
    ((P.inl v).pull A).comp ((one A).expand P).hom = .id _ := by
  rw [inl_expand, show (vert A v).comp (one A).hom = .id _ from (one A).left, Strict.id_post]

theorem one_out (X : Diag P A) :
    (P.inl v).act ((one A).out X) = X :=
  Strict.objCongr (one_expand P) _

theorem one_thread (x : Cord (P ⤇ A)) :
    (P.inl v).walk ((one A).thread x) = x := by
  unfold thread Shape.Hom.walk
  rw [← Strict.comp_wire, one_expand, Strict.id_wire]

theorem one_eval (A : DGCat.{0}) :
    (one A).eval.comp (A.bar.inl v) = .id _ := by
  rw [eval, ← Shape.Hom.act_barMap, one_out]
  exact A.eta_barMap_id

theorem reads_one {r : (P.tensor Shape.one).Hom P}
    (e : r.comp (P.inl v) = .id _) (X : Diag P A) :
    (one A).Reads r X X := by
  have h := (one A).reads_extend r X
  have k := one_out ((one A).extend r X)
  rw [h.eq, ← Shape.Hom.comp_act, e, Shape.Hom.id_act] at k
  rwa [← k] at h

theorem threads_one {r : (P.tensor Shape.one).Hom P}
    (e : r.comp (P.inl v) = .id _) (x : Cord (P ⤇ A)) :
    (one A).Threads r x x := by
  have h := (one A).threads_weave r x
  have k := one_thread ((one A).weave r x)
  rw [h.eq, ← Shape.Hom.comp_walk, e, Shape.Hom.id_walk] at k
  rwa [← k] at h

theorem unary_one (f : Enh A B) : Unary (one A) (one B) f f :=
  reads_one (one_eval A) _

end Unit

section Std

variable {F : Enh (K ⤇ A) (K ⤇ B)} {f : Enh A B}
    (h : Unary (std K A) (std K B) f F)

include h

theorem Unary.post (X : Diag K A) : F.ob X = f.comp X := h.vert X

theorem Unary.tip (x : Cord (K ⤇ A)) (i : K.Obj) :
    (F.route x).tip i = f.route (x.tip i) := by
  have e := (unary_one f).res_wire h (Shape.one.atVertex i) x
  rw [res_vertex, res_vertex] at e
  exact e

end Std

end OAI.NumberTheory.Langlands.DG.Anchor
