module

public import OAI.NumberTheory.BSD.C06.Lex.Width
public import OAI.NumberTheory.BSD.C06.Lex.Prod

/-!
# Pushing, linking and products on width section functors

* `push_eval` etc.
* `Link.evalLink` (the Iso is `l.eval` via the `Iso` API).
* `Good.push`, `Link.good_of` (exact pushes/links).
* `Link.reflect_good`, `of_good_push` (faithful).
* `Good.prod`, `good_prod_iff`, likewise pi (under validity).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod
open RankCircuits.EC (Geo)
open ShaFiniteness ShaFiniteness.Stage AG

variable {E : Geo} {J : Scope} {C D : Stage}
variable {F G : LexMod (widthChart E J) C} {U V W : Width}

section push
variable (F) (P : AddFun C D) [P.LExact]

theorem push_eval (W) : (F.push P).eval W = P.obj (F.eval W) := rfl
theorem push_rawEval (W) : (F.push P).rawEval W = P.obj (F.rawEval W) := rfl
theorem push_act (U V s) : (F.push P).act U V s = P.map (F.act U V s) := rfl
theorem push_rawAct (U V s) : (F.push P).rawAct U V s = P.map (F.rawAct U V s) := rfl

variable {F}

theorem Hom.push_eval (e : F.Hom G) (W) :
    (e.push P).eval W = P.map (e.eval W) := rfl
theorem Iso.push_eval (e : F.Iso G) (W) :
    (e.push P).eval W = P.mapIso (e.eval W) := rfl

variable [P.RExact]

theorem Good.push (h : F.Good W) : (F.push P).Good W :=
  ⟨h.valid, fun d => (h.acyclic_add d).push P⟩

theorem HasGood.push (h : F.HasGood) : (F.push P).HasGood :=
  let ⟨_,g⟩ := h
  (g.push P).hasGood

theorem GoodPD.push (h : F.GoodPD) : (F.push P).GoodPD :=
  fun _ v p => (h _ v p).push P

end push

namespace Link

-- Not specific to widths.
theorem reflect_acyclic {S : LexChart} {P : AddFun C D} [P.LExact] [P.Faithful]
    {F : LexMod S C} {H : LexMod S D} (l : Link P F H) {A : VB S.X}
    (h : H.Acyclic A) : F.Acyclic A :=
  acyclic_of_surj fun _ _ _ g s =>
    (l.rel_hom g).reflect_surjective (h.short s).surjective

variable {P : AddFun C D} [P.LExact] {f g : LexMod (widthChart E J) D}
variable (l : Link P F f)

include l in
theorem good_of [P.RExact] (h : F.Good W) : f.Good W :=
  Iso.good l (h.push P)

include l in
theorem hasGood_of [P.RExact] (h : F.HasGood) : f.HasGood :=
  Iso.hasGood l (h.push P)

include l in
theorem goodPD_of [P.RExact] (h : F.GoodPD) : f.GoodPD :=
  Iso.goodPD l (h.push P)

include l in
theorem reflect_good [P.Faithful] (h : f.Good W) : F.Good W :=
  ⟨h.valid, fun d => l.reflect_acyclic (h.acyclic_add d)⟩

include l in
theorem reflect_hasGood [P.Faithful] (h : f.HasGood) : F.HasGood :=
  let ⟨_,g⟩ := h
  (l.reflect_good g).hasGood

include l in
theorem reflect_goodPD [P.Faithful] (h : f.GoodPD) : F.GoodPD :=
  fun _ v p => l.reflect_good (h _ v p)

@[xfer] abbrev evalLink (W) : P.Link (F.eval W) (f.eval W) :=
  l.link (.ofTag W)

@[xfer] abbrev rawEvalLink (W) : P.Link (F.rawEval W) (f.rawEval W) :=
  l.link _

theorem evalLink_iso (W) : (l.evalLink W).iso = l.eval W := rfl
theorem rawEvalLink_iso (W) : (l.rawEvalLink W).iso = l.rawEval W := rfl

@[xfer] theorem rel_action (U V s) :
    (l.evalLink U).relHom (l.evalLink V) (F.act U V s) (f.act U V s) :=
  l.rel_mapObj _ _ _

@[xfer] theorem rel_rawAct (U V s) :
    (l.rawEvalLink U).relHom (l.rawEvalLink V) (F.rawAct U V s) (f.rawAct U V s) :=
  l.rel_hom _

@[xfer] theorem rel_evalIsoOfEq (h : roundWidth J U = V) :
    (l.evalLink U).relIso (l.rawEvalLink V) (F.evalIsoOfEq h) (f.evalIsoOfEq h) := by
  subst V
  exact l.rel_toVB _

@[xfer] theorem rel_evalIso (h : GoodWidthIn J W) :
    (l.evalLink W).relIso (l.rawEvalLink W) (F.evalIso h) (f.evalIso h) :=
  l.rel_evalIsoOfEq _

variable {l} {m : Link P G g}

@[xfer] theorem relHom.eval {a b} (h : l.relHom m a b) (W) :
    (l.evalLink W).relHom (m.evalLink W) (a.eval W) (b.eval W) := h _

@[xfer] theorem relHom.rawEval {a b} (h : l.relHom m a b) (W) :
    (l.rawEvalLink W).relHom (m.rawEvalLink W) (a.rawEval W) (b.rawEval W) := h _

@[xfer] theorem relIso.eval {a b} (h : l.relIso m a b) (W) :
    (l.evalLink W).relIso (m.evalLink W) (a.eval W) (b.eval W) := h _

@[xfer] theorem relIso.rawEval {a b} (h : l.relIso m a b) (W) :
    (l.rawEvalLink W).relIso (m.rawEvalLink W) (a.rawEval W) (b.rawEval W) := h _

end Link

theorem of_good_push {P : AddFun C D} [P.LExact] [P.Faithful] (h : (F.push P).Good W) :
    F.Good W :=
  (F.rootLink P).reflect_good h

section prod

theorem Good.prod (h : F.Good W) (k : G.Good W) : (F.prod G).Good W :=
  ⟨h.valid, fun d => (h.acyclic_add d).prod (k.acyclic_add d)⟩

theorem good_prod_iff : (F.prod G).Good W ↔ F.Good W ∧ G.Good W :=
  ⟨fun h => ⟨h.of_surjective (fst F G) (fun _ => fst_surjective F G _),
              h.of_surjective (snd F G) (fun _ => snd_surjective F G _)⟩,
   fun h => h.1.prod h.2⟩

theorem GoodPD.prod (h : F.GoodPD) (k : G.GoodPD) : (F.prod G).GoodPD :=
  fun _ v p => (h _ v p).prod (k _ v p)

theorem goodPD_prod_iff : (F.prod G).GoodPD ↔ F.GoodPD ∧ G.GoodPD :=
  ⟨fun h => ⟨fun _ v p => (good_prod_iff.mp (h _ v p)).1,
              fun _ v p => (good_prod_iff.mp (h _ v p)).2⟩,
   fun h => h.1.prod h.2⟩

variable (F G)

theorem prod_eval (W) : (F.prod G).eval W = (F.eval W ×ₒ G.eval W) := rfl
theorem prod_act (U V s) :
    (F.prod G).act U V s = (F.act U V s).prodMap (G.act U V s) := rfl

end prod

section pi

variable {ι : Type} [Finite ι] {F : ι → LexMod (widthChart E J) C}

theorem Good.pi (v : GoodWidthIn J W) (h : ∀ i, (F i).Good W) :
    (LexMod.pi F).Good W :=
  ⟨v, fun d => Acyclic.pi fun i => (h i).acyclic_add d⟩

theorem good_pi_iff (v : GoodWidthIn J W) :
    (pi F).Good W ↔ ∀ i, (F i).Good W :=
  ⟨fun h i => h.of_surjective (piEval F i) (fun _ => piEval_surjective F i _), Good.pi v⟩

theorem GoodPD.pi (h : ∀ i, (F i).GoodPD) : (LexMod.pi F).GoodPD :=
  fun _ v p => Good.pi v fun i => h i _ v p

theorem goodPD_pi_iff : (pi F).GoodPD ↔ ∀ i, (F i).GoodPD :=
  ⟨fun h i _ v p => (good_pi_iff v).mp (h _ v p) i, GoodPD.pi⟩

variable (F)

theorem pi_eval (W) : (pi F).eval W = C.pi fun i => (F i).eval W := rfl
theorem pi_act (U V s) :
    (pi F).act U V s = Obj.Hom.piMap fun i => (F i).act U V s := rfl

end pi

end OAI.NumberTheory.BSD.LexMod
