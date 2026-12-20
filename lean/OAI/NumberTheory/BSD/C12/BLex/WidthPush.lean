module

public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C12.BLex.Push
public import OAI.NumberTheory.BSD.C12.BLex.Prod
public import OAI.NumberTheory.BSD.C06.Lex.WidthPush
public import OAI.NumberTheory.BSD.C03.Strong.BundleOps

/-!
# Pushing, linking, widths and products

`BLex.Link` analogue of `LexMod.Link` API in `OAI.NumberTheory.BSD.C06.Lex.Prod`,
then the `OAI.NumberTheory.BSD.C06.Lex.WidthPush` API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex
open ShaFiniteness ShaFiniteness.Stage AG AC

namespace Link

variable {S : LexChart} {C D : AC}

section
variable {F G H I : BLex S C}

variable {P : AC.Map C D} {f g h i : BLex S D}
variable (l : Link P F f) (m : Link P G g)

def prod : Link P (F.prod G) (f.prod g) where
  «over» := l.over.prod m.over
  gen := l.gen.prod m.gen
  comm := fun U => ((l.link U).prod (m.link U)).comm

@[simp] theorem prod_over : (l.prod m).over = l.over.prod m.over := rfl
@[simp] theorem prod_gen : (l.prod m).gen = l.gen.prod m.gen := rfl

theorem prod_link (U) :
    (l.prod m).link U = (l.link U).prod (m.link U) := rfl

theorem rel_fst : (l.prod m).relHom l (fst F G) (fst f g) :=
  LexMod.Link.rel_fst l.over m.over

theorem rel_snd : (l.prod m).relHom m (snd F G) (snd f g) :=
  LexMod.Link.rel_snd l.over m.over

theorem rel_inl : l.relHom (l.prod m) (inl F G) (inl f g) :=
  LexMod.Link.rel_inl l.over m.over

theorem rel_inr : m.relHom (l.prod m) (inr F G) (inr f g) :=
  LexMod.Link.rel_inr l.over m.over

variable {l m} {r : Link P H h} {s : Link P I i}

theorem relHom.prod {a b c d}
    (h : l.relHom m a b) (k : l.relHom r c d) :
    l.relHom (m.prod r) (a.prod c) (b.prod d) :=
  LexMod.Link.relHom.prod h.over k.over

theorem relHom.prodMap {a b c d}
    (h : l.relHom r a b) (k : m.relHom s c d) :
    (l.prod m).relHom (r.prod s) (a.prodMap c) (b.prodMap d) :=
  LexMod.Link.relHom.prodMap h.over k.over

theorem relIso.prod {a b c d}
    (h : l.relIso r a b) (k : m.relIso s c d) :
    (l.prod m).relIso (r.prod s) (a.prod c) (b.prod d) :=
  LexMod.Link.relIso.prod h.over k.over

end

section
variable {ι : Type} [Finite ι]
variable {F G : ι → BLex S C} {H : BLex S C}

variable {P : AC.Map C D} {f g : ι → BLex S D}
variable (l : ∀ i, Link P (F i) (f i))

def pi : Link P (BLex.pi F) (BLex.pi f) where
  «over» := LexMod.Link.pi (fun i => (l i).over)
  gen := LexMod.Link.pi (fun i => (l i).gen)
  comm := fun U => (Map.Link.pi (fun i => (l i).link U)).comm

@[simp] theorem pi_over : (pi l).over = LexMod.Link.pi (fun i => (l i).over) := rfl
@[simp] theorem pi_gen : (pi l).gen = LexMod.Link.pi (fun i => (l i).gen) := rfl

theorem pi_link (U) :
    (pi l).link U = Map.Link.pi fun i => (l i).link U := rfl

theorem rel_piEval (i) :
    (pi l).relHom (l i) (piEval F i) (piEval f i) :=
  LexMod.Link.rel_piEval (fun i => (l i).over) i

theorem rel_single [DecidableEq ι] (i) :
    (l i).relHom (pi l) (single F i) (single f i) :=
  LexMod.Link.rel_single (fun i => (l i).over) i

variable {l} {m : ∀ i, Link P (G i) (g i)}

theorem rel_pi {h : BLex S D} {r : Link P H h}
    {a : ∀ i, H.Hom (F i)} {b : ∀ i, h.Hom (f i)}
    (k : ∀ i, r.relHom (l i) (a i) (b i)) :
    r.relHom (pi l) (Hom.pi a) (Hom.pi b) :=
  LexMod.Link.rel_pi (fun i => (k i).over)

theorem rel_piMap {a : ∀ i, (F i).Hom (G i)} {b : ∀ i, (f i).Hom (g i)}
    (k : ∀ i, (l i).relHom (m i) (a i) (b i)) :
    (pi l).relHom (pi m) (Hom.piMap a) (Hom.piMap b) :=
  LexMod.Link.rel_piMap (fun i => (k i).over)

theorem rel_piIso {a : ∀ i, (F i).Iso (G i)} {b : ∀ i, (f i).Iso (g i)}
    (k : ∀ i, (l i).relIso (m i) (a i) (b i)) :
    (pi l).relIso (pi m) (Iso.pi a) (Iso.pi b) :=
  LexMod.Link.rel_piIso (fun i => (k i).over)

end

end Link

open RankCircuits.EC (Geo)

variable {E : Geo} {J : Scope} {C D : AC}
variable {F G : BLex (widthChart E J) C} {U V W : Width}

section push
variable (F) (P : AC.Map C D)

theorem push_eval (W) : (F.push P).eval W = P.bundle (F.eval W) := rfl
theorem push_rawEval (W) : (F.push P).rawEval W = P.bundle (F.rawEval W) := rfl
theorem push_act (U V s) : (F.push P).act U V s = (P.root _).map (P.root _) (F.act U V s) :=
  ((F.rootLink P).rel_mapObj _ _ _).eq.symm
theorem push_rawAct (U V s) : (F.push P).rawAct U V s = (P.root _).map (P.root _) (F.rawAct U V s) :=
  ((F.rootLink P).rel_hom _).eq.symm

variable {F}

theorem Hom.push_eval (e : F.Hom G) (W) :
    (e.push P).eval W = (P.root _).map (P.root _) (e.eval W) :=
  ((Link.rel_push P e).app _).eq.symm
theorem Iso.push_eval (e : F.Iso G) (W) :
    (e.push P).eval W = (P.root _).mapIso (P.root _) (e.eval W) :=
  ((Link.rel_pushIso P e).app _).eq.symm

theorem Good.push (h : F.Good W) : (F.push P).Good W :=
  LexMod.Good.push (F := F.over) P.C h

theorem HasGood.push (h : F.HasGood) : (F.push P).HasGood :=
  LexMod.HasGood.push (F := F.over) P.C h

theorem GoodPD.push (h : F.GoodPD) : (F.push P).GoodPD :=
  LexMod.GoodPD.push (F := F.over) P.C h

end push

namespace Link

-- Not specific to widths.
theorem reflect_acyclic {S : LexChart} {P : AC.Map C D} [P.C.Faithful]
    {F : BLex S C} {H : BLex S D} (l : Link P F H) {A : VB S.X}
    (h : H.Acyclic A) : F.Acyclic A :=
  l.over.reflect_acyclic h.over

variable {P : AC.Map C D} {f g : BLex (widthChart E J) D}
variable (l : Link P F f)

include l in
theorem good_of (h : F.Good W) : f.Good W :=
  l.over.good_of h.over

include l in
theorem hasGood_of (h : F.HasGood) : f.HasGood :=
  l.over.hasGood_of h.over

include l in
theorem goodPD_of (h : F.GoodPD) : f.GoodPD :=
  l.over.goodPD_of h.over

include l in
theorem reflect_good [P.C.Faithful] (h : f.Good W) : F.Good W :=
  l.over.reflect_good h.over

include l in
theorem reflect_hasGood [P.C.Faithful] (h : f.HasGood) : F.HasGood :=
  l.over.reflect_hasGood h.over

include l in
theorem reflect_goodPD [P.C.Faithful] (h : f.GoodPD) : F.GoodPD :=
  l.over.reflect_goodPD h.over

abbrev evalLink (W) : P.Link (F.eval W) (f.eval W) :=
  l.link (.ofTag W)

abbrev rawEvalLink (W) : P.Link (F.rawEval W) (f.rawEval W) :=
  l.link _

theorem evalLink_iso (W) : (l.evalLink W).iso = l.iso.eval W := rfl
theorem rawEvalLink_iso (W) : (l.rawEvalLink W).iso = l.iso.rawEval W := rfl

theorem rel_action (U V s) :
    (l.evalLink U).relHom (l.evalLink V) (F.act U V s) (f.act U V s) :=
  l.rel_mapObj _ _ _

theorem rel_rawAct (U V s) :
    (l.rawEvalLink U).relHom (l.rawEvalLink V) (F.rawAct U V s) (f.rawAct U V s) :=
  l.rel_hom _

theorem rel_evalIsoOfEq (h : roundWidth J U = V) :
    (l.evalLink U).relIso (l.rawEvalLink V) (F.evalIsoOfEq h) (f.evalIsoOfEq h) :=
  l.over.rel_evalIsoOfEq h

theorem rel_evalIso (h : GoodWidthIn J W) :
    (l.evalLink W).relIso (l.rawEvalLink W) (F.evalIso h) (f.evalIso h) :=
  l.rel_evalIsoOfEq _

variable {l} {m : Link P G g}

theorem relHom.eval {a b} (h : l.relHom m a b) (W) :
    (l.evalLink W).relHom (m.evalLink W) (a.eval W) (b.eval W) :=
  h.app _

theorem relHom.rawEval {a b} (h : l.relHom m a b) (W) :
    (l.rawEvalLink W).relHom (m.rawEvalLink W) (a.rawEval W) (b.rawEval W) :=
  h.app _

theorem relIso.eval {a b} (h : l.relIso m a b) (W) :
    (l.evalLink W).relIso (m.evalLink W) (a.eval W) (b.eval W) :=
  h.app _

theorem relIso.rawEval {a b} (h : l.relIso m a b) (W) :
    (l.rawEvalLink W).relIso (m.rawEvalLink W) (a.rawEval W) (b.rawEval W) :=
  h.app _

end Link

theorem of_good_push {P : AC.Map C D} [P.C.Faithful] (h : (F.push P).Good W) :
    F.Good W :=
  (F.rootLink P).reflect_good h

section prod

theorem Good.prod (h : F.Good W) (k : G.Good W) : (F.prod G).Good W :=
  LexMod.Good.prod (F := F.over) (G := G.over) h k

theorem good_prod_iff : (F.prod G).Good W ↔ F.Good W ∧ G.Good W :=
  LexMod.good_prod_iff (F := F.over) (G := G.over)

theorem GoodPD.prod (h : F.GoodPD) (k : G.GoodPD) : (F.prod G).GoodPD :=
  LexMod.GoodPD.prod (F := F.over) (G := G.over) h k

theorem goodPD_prod_iff : (F.prod G).GoodPD ↔ F.GoodPD ∧ G.GoodPD :=
  LexMod.goodPD_prod_iff (F := F.over) (G := G.over)

variable (F G)

theorem prod_eval (W) : (F.prod G).eval W = (F.eval W ×ᵦ G.eval W) := rfl
theorem prod_act (U V s) :
    (F.prod G).act U V s = (F.act U V s).prodMap (G.act U V s) := rfl

end prod

section pi

variable {ι : Type} [Finite ι] {F : ι → BLex (widthChart E J) C}

theorem Good.pi (v : GoodWidthIn J W) (h : ∀ i, (F i).Good W) :
    (BLex.pi F).Good W :=
  LexMod.Good.pi (F := fun i => (F i).over) v h

theorem good_pi_iff (v : GoodWidthIn J W) :
    (pi F).Good W ↔ ∀ i, (F i).Good W :=
  LexMod.good_pi_iff (F := fun i => (F i).over) v

theorem GoodPD.pi (h : ∀ i, (F i).GoodPD) : (BLex.pi F).GoodPD :=
  LexMod.GoodPD.pi (F := fun i => (F i).over) h

theorem goodPD_pi_iff : (pi F).GoodPD ↔ ∀ i, (F i).GoodPD :=
  LexMod.goodPD_pi_iff (F := fun i => (F i).over)

variable (F)

theorem pi_eval (W) : (pi F).eval W = Bundle.pi fun i => (F i).eval W := rfl
theorem pi_act (U V s) :
    (pi F).act U V s = Bundle.Hom.piMap fun i => (F i).act U V s := rfl

end pi

end OAI.NumberTheory.BSD.BLex
