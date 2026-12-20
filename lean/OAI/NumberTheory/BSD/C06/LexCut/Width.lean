module
public import OAI.NumberTheory.BSD.C06.LexCut.Pre
public import OAI.NumberTheory.BSD.C06.LexCut.QuotStrict
public import OAI.NumberTheory.BSD.C06.Lex.Width

/-!
# Cuts on the width chart

* `X.eval W`, `X.rawEval W`, mirroring `F`.
* `X.Good W` etc. for the subfunctor.
* Basic interaction with acts, isos, push, and quotients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod

open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR AG
open RankCircuits.EC (Geo)

variable {E : Geo} {J : Scope} {C D : Stage}
variable {F G H : LexMod (widthChart E J) C}
variable {U V W : Width}

namespace Cut

variable (X : F.Cut)

/-- Evaluation at a tag. -/
abbrev eval (W : Width) : (F.eval W).Cut := X.obj (.ofTag W)

/-- Evaluation at the actual line. -/
abbrev rawEval (W : Width) : (F.rawEval W).Cut := X.sec (widthLine E J W)

abbrev IsAcyclic (W : Width) := X.sub.IsAcyclic W
abbrev Good (W : Width) := X.sub.Good W
abbrev HasGood := X.sub.HasGood
abbrev GoodPD := X.sub.GoodPD

theorem Good.sub {X : F.Cut} (h : X.Good W) : X.sub.Good W := h

theorem act_map_le (U V : Width) (s : MarkVal) :
    (F.act U V s).map (X.eval U) ≤ X.eval V := X.map_le _ _ _

theorem act_mem (U V : Width) (s : MarkVal) {x : F.eval U} (hx : x ∈ X.eval U) :
    F.act U V s x ∈ X.eval V := X.map_mem _ _ _ hx

theorem rawAct_map_le (U V : Width) (s : MarkVal) :
    (F.rawAct U V s).map (X.rawEval U) ≤ X.rawEval V := X.map_le _ _ _

theorem rawAct_mem (U V : Width) (s : MarkVal) {x : F.rawEval U} (hx : x ∈ X.rawEval U) :
    F.rawAct U V s x ∈ X.rawEval V := X.map_mem _ _ _ hx

@[simp] theorem evalIsoOfEq_cut (e : roundWidth J U = V) :
    (F.evalIsoOfEq e).cut (X.eval U) = X.rawEval V := by
  subst V
  exact X.toVB_cut _

@[simp] theorem evalIso_cut (h : GoodWidthIn J W) :
    (F.evalIso h).cut (X.eval W) = X.rawEval W := X.evalIsoOfEq_cut _

theorem sub_eval (W : Width) : X.sub.eval W = (X.eval W).sub := rfl

theorem incl_eval (W : Width) : X.incl.eval W = (X.eval W).incl := rfl

theorem sub_act (U V : Width) (s : MarkVal) :
    X.sub.act U V s = (F.act U V s).subMap _ _ (X.act_map_le U V s) := rfl

@[simp] theorem sub_eval_vol (W : Width) :
    (X.sub.eval W).vol = len (X.eval W) := X.sub_vol _

@[simp] theorem top_eval (W : Width) : (⊤ : F.Cut).eval W = ⊤ := rfl

@[simp] theorem bot_eval (W : Width) : (⊥ : F.Cut).eval W = ⊥ := rfl

@[simp] theorem inf_eval (Y : F.Cut) (W : Width) :
    (X ⊓ Y).eval W = X.eval W ⊓ Y.eval W := rfl

@[simp] theorem iInf_eval [C.Full] {ι : Sort*} (X : ι → F.Cut) (W : Width) :
    (⨅ i, X i).eval W = ⨅ i, (X i).eval W := iInf_obj _ _

@[gcongr] theorem eval_mono {X Y : F.Cut} (h : X ≤ Y) (W : Width) : X.eval W ≤ Y.eval W := h _

@[simp] theorem top_good : (⊤ : F.Cut).Good W ↔ F.Good W := F.topSubIso.good_iff

@[simp] theorem bot_good : (⊥ : F.Cut).Good W ↔ GoodWidthIn J W :=
  ⟨fun h => h.valid, fun h => (bot_exact (F := F)).good h⟩

theorem comap_incl_good {X Y : F.Cut} (h : X ≤ Y) :
    (Y.incl.comap X).Good W ↔ X.Good W := (X.inclusionIso Y h).good_iff.symm

end Cut

namespace Hom

@[simp] theorem comap_eval (p : F.Hom G) (Y : G.Cut) (W : Width) :
    (p.comap Y).eval W = (p.eval W).comap (Y.eval W) := rfl

@[simp] theorem ker_eval (p : F.Hom G) (W : Width) :
    p.ker.eval W = (p.eval W).ker := rfl

variable (p : F.Hom G) (hp : ∀ U, Function.Injective (p.app U))

@[simp] theorem range_eval (W : Width) : (p.range hp).eval W = (p.eval W).range := rfl

@[simp] theorem mapInj_eval (X : F.Cut) (W : Width) :
    (p.mapInj hp X).eval W = (p.eval W).map (X.eval W) := rfl

@[simp] theorem range_good :
    (p.range hp).Good W ↔ F.Good W := (p.subIso hp rfl).good_iff.symm

@[simp] theorem mapInj_good (X : F.Cut) :
    (p.mapInj hp X).Good W ↔ X.Good W := (p.mapInjIso hp X).good_iff.symm

end Hom

namespace Iso

variable (e : F.Iso G)

@[simp] theorem cut_eval (X : F.Cut) (W : Width) :
    (e.cut X).eval W = (e.eval W).cut (X.eval W) := rfl

@[simp] theorem cut_good (X : F.Cut) :
    (e.cut X).Good W ↔ X.Good W := (e.sub X _ rfl).good_iff.symm

theorem comap_good (Y : G.Cut) :
    (e.hom.comap Y).Good W ↔ Y.Good W := by rw [e.comap_eq_cut, cut_good]

end Iso

namespace Cut

variable (X : F.Cut) (P : AddFun C D) [P.LExact]

theorem push_eval (W : Width) : (X.push P).eval W = P.cut (X.eval W) := rfl

theorem push_good [P.RExact] {X : F.Cut} (h : X.Good W) : (X.push P).Good W :=
  ⟨h.valid, fun d => X.push_acyclic P (h.acyclic_add d)⟩

end Cut

namespace Link

variable {P : AddFun C D} [P.LExact] {F' : LexMod (widthChart E J) D}
variable (l : Link P F F')

@[simp] theorem sendCut_eval (X : F.Cut) (W : Width) :
    (l.sendCut X).eval W = (l.link (.ofTag W)).cut (X.eval W) := l.sendCut_obj X _

@[xfer] theorem relCut.eval {l : Link P F F'} {X : F.Cut} {X' : F'.Cut}
    (hr : l.relCut X X') (W : Width) :
    (l.link (.ofTag W)).relCut (X.eval W) (X'.eval W) := hr.obj _

theorem sendCut_good [P.RExact] {X : F.Cut} (h : X.Good W) :
    (l.sendCut X).Good W := (l.cut_good _).mpr (Cut.push_good P h)

theorem relCut.good [P.RExact] {X : F.Cut} {X' : F'.Cut} {l : Link P F F'}
    (hr : l.relCut X X') (h : X.Good W) : X'.Good W := hr.eq ▸ l.sendCut_good h

end Link

namespace Short

variable {p : F.Hom G} {q : G.Hom H}

theorem eval (h : Short p q) (ha : F.Good W) : (p.eval W).Short (q.eval W) :=
  h.app _ ha.isAcyclic

theorem good_of_exact (h : Short p q) (he : F.Exact) (hg : G.Good W) :
    H.Good W := ⟨hg.valid, fun d => h.acyclic_of_exact he (hg.acyclic_add d)⟩

end Short

namespace Cut

theorem quotStrict_good (X : F.Cut) (h : X.Exact) (hg : F.Good W) :
    (X.quotStrict h).Good W := (X.short_strict h).good_of_exact h hg

theorem quot_good_of_exact (X : F.Cut) (h : X.Exact) (hg : F.Good W) :
    X.quot.Good W := (X.hasQuot_of_exact h).short.good_of_exact h hg

end Cut
end OAI.NumberTheory.BSD.LexMod
