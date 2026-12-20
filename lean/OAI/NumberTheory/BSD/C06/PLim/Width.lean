module

public import OAI.NumberTheory.BSD.C06.PLim.Basic
public import OAI.NumberTheory.BSD.C06.Lex.Width

/-!
# Transport of width modules

Width-specific enhancements of `LLink` transport.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.LLink

open BSD RankCircuits.EC Filter

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable {E : Geo} {s : Scope}
variable {F G : ∀ i, LexMod (widthChart E s) (C i)} {f g : LexMod (widthChart E s) D}
variable (l : P.LLink F f) (m : P.LLink G g)
variable {W : Width}

abbrev eval (W : Width) : P.Link (fun i => (F i).eval W) (f.eval W) := l.app _

abbrev rawEval (W : Width) : P.Link (fun i => (F i).rawEval W) (f.rawEval W) := l.on _

theorem rel_act (U V : Width) (a : MarkVal) :
    (l.eval U).relHom (l.eval V) (fun i => (F i).act U V a) (f.act U V a) :=
  l.rel_map ..

theorem rel_rawAct (U V : Width) (a : MarkVal) :
    (l.rawEval U).relHom (l.rawEval V) (fun i => (F i).rawAct U V a) (f.rawAct U V a) :=
  l.rel_hom _

theorem rel_evalIsoOfEq {V : Width} (h : roundWidth s W = V) :
    (l.eval W).relIso (l.rawEval V)
      (fun i => (F i).evalIsoOfEq h) (f.evalIsoOfEq h) := by
  subst V; exact l.rel_map ..

theorem rel_evalIso (h : GoodWidthIn s W) :
    (l.eval W).relIso (l.rawEval W) (fun i => (F i).evalIso h) (f.evalIso h) :=
  l.rel_evalIsoOfEq _

section
variable {l m}

theorem relHom.eval {A a} (h : l.relHom m A a) (W : Width) :
    (l.eval W).relHom (m.eval W) (fun i => (A i).eval W) (a.eval W) := h _

theorem relHom.rawEval {A a} (h : l.relHom m A a) (W : Width) :
    (l.rawEval W).relHom (m.rawEval W) (fun i => (A i).rawEval W) (a.rawEval W) := h _

theorem relIso.eval {A a} (h : l.relIso m A a) (W : Width) :
    (l.eval W).relIso (m.eval W) (fun i => (A i).eval W) (a.eval W) := h _

theorem relIso.rawEval {A a} (h : l.relIso m A a) (W : Width) :
    (l.rawEval W).relIso (m.rawEval W) (fun i => (A i).rawEval W) (a.rawEval W) := h _

end

variable [P.Exact]
include l

theorem good [Nonempty ι] (h : ∀ i, (F i).Good W) : f.Good W :=
  ⟨(h (Classical.arbitrary _)).valid, fun d => l.acyclic fun i => (h i).acyclic_add d⟩

theorem goodPD (h : ∀ i, (F i).GoodPD) : f.GoodPD :=
  fun W hw p => ⟨hw, fun d => l.acyclic fun i => (h i W hw p).acyclic_add d⟩

variable [D.Strict] {u : Ultrafilter ι} {r : ι → ℝ} (lim : P.Limit u r)
include lim

theorem good_of_eventually (h : ∀ᶠ i in (u : Filter ι), (F i).Good W) : f.Good W :=
  ⟨h.exists.choose_spec.valid, fun d =>
    l.acyclic_of_eventually lim (h.mono fun _ g => g.acyclic_add d)⟩

theorem goodPD_of_eventually (h : ∀ᶠ i in (u : Filter ι), (F i).GoodPD) : f.GoodPD :=
  fun _ hw p => l.good_of_eventually lim (h.mono fun _ g => g _ hw p)

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.LLink
