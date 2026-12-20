module

public import OAI.NumberTheory.BSD.C02.Landing.Manifest
public import OAI.NumberTheory.BSD.C02.Landing.Library
public import OAI.NumberTheory.BSD.C02.Landing.Record
public import OAI.NumberTheory.BSD.C02.Compare.Column
import OAI.NumberTheory.BSD.C02.Landing.Formation
import OAI.NumberTheory.BSD.C02.Compare.PathOps
import OAI.NumberTheory.BSD.C02.Landing.Recital
import OAI.NumberTheory.BSD.C02.Compare.Neat

/-!
# Preparing comparison samples

Checks the test and vow parts of the enlargement interface.
Given the issued comparison system, lifts all the requested plays (the
manifest and fleets).
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Landing

open Assign Sync HeckeWeil AR G

variable {B : Bench} {R : Run B} {P : Album B} {C : Catalog Arena2} (s : Shoe R C)

public theorem test_laws : TestLaws s.web slimRoster s.test where
  scalar h c :=
    ⟨_, .diag h (fun _ _ => le_refl |c|), funext fun ω => funext fun t =>
      ((s.trial ω).path_reed_const (s.coda ω) h c t).symm⟩
  reindex {_ _} _ _ e {_} hx := by
    obtain ⟨_,hm,rfl⟩ := hx
    exact ⟨_, hm.reix e, funext fun ω => funext fun t =>
      ((s.coda ω).W.pull_reindex _ _ _).trans
      ((s.trial ω).path_reed_reix (s.coda ω) hm e t).symm⟩
  tensor {_ _} _ _ {_ _} hx hy := by
    obtain ⟨_,hm,rfl⟩ := hx
    obtain ⟨_,hn,rfl⟩ := hy
    exact ⟨_, hm.prod hn, funext fun ω => funext fun t =>
      ((s.coda ω).W.pull_ltensor _ _ _).trans
      ((s.trial ω).path_reed_prod (s.coda ω) hm hn t).symm⟩
  stack K {_} _ x hx := by
    choose m hm he using hx
    obtain ⟨_,hn,en⟩ := Reed.path_stack K m hm
    rw [funext he]
    exact ⟨_, hn, funext fun ω => funext fun t => (en (s.trial ω) (s.coda ω) t).symm⟩
  mix K {_} _ g {_} hx := by
    obtain ⟨_,hm,rfl⟩ := hx
    obtain ⟨_,hn,en⟩ := hm.path_mix K g
    exact ⟨_, hn, funext fun ω => funext fun t => (en (s.trial ω) (s.coda ω) t).symm⟩
  dil {_} _ {_ _} hd hx := by
    obtain ⟨_,hm,rfl⟩ := hx
    exact ⟨_, hm.dilate _, funext fun ω => funext fun t =>
      ((s.trial ω).path_reed_dilate (s.coda ω) hm hd.le t).symm⟩

public theorem test_sum {A L : Slot} (x : Paths s.web A.row) (y : Paths s.web L.row)
    (hx : s.test x) (hy : s.test y) :
    s.test (A := (A+L).row)
      (fun ω t => (s.coda ω).W.sum (.const A L) (x ω t) (y ω t)) := by
  obtain ⟨_,hm,rfl⟩ := hx
  obtain ⟨_,hn,rfl⟩ := hy
  exact ⟨_, hm.sum hn, funext fun ω => funext fun t =>
    ((s.trial ω).path_reed_sum (s.coda ω) hm hn (.const A L) t).symm⟩

public theorem vow_laws (hc : P.Close) (hv : P.Valid R) :
    VowLaws s.web slimRoster s.test (s.vow P) where
  of_test {_} _ {_} hx := by
    obtain ⟨_,hm,rfl⟩ := hx
    exact ⟨_, hc.free hm, rfl⟩
  tensor {_ _} _ _ {_ _ _ _} hx hy := by
    obtain ⟨_,hm,rfl⟩ := hx
    obtain ⟨_,hn,rfl⟩ := hy
    exact ⟨_, hc.prod hm hn, funext fun ω => funext fun t =>
      ((s.coda ω).W.pull_ltensor _ _ _).trans
      ((s.trial ω).path_prod (s.coda ω) (hv hm) (hv hn) t).symm⟩
  dil {_} _ {_ _ _} hd hx := by
    obtain ⟨m,hm,rfl⟩ := hx
    exact ⟨_, hc.dilate hd hm, funext fun ω => funext fun t =>
      ((s.trial ω).path_dilate (s.coda ω) m hd t).symm⟩
  nonneg {_} _ {_ _} hx := by obtain ⟨_,hm,_⟩ := hx; exact hc.nonneg hm
  isRay {_} _ {_ _} hx ω := by obtain ⟨_,hm,rfl⟩ := hx; exact (hv hm).ray _ (s.coda ω)
  nonpos {_} _ {_ _} hx ω _ ht := by
    obtain ⟨_,_,rfl⟩ := hx
    exact (s.trial ω).path_nonpos (s.coda ω) _ ht
  size_eq {_} _ {_ _} hx ω z := by
    obtain ⟨_,hm,rfl⟩ := hx
    exact (hv hm).size_eq _ (s.coda ω) _ (s.coda z)
  len_eq {_} _ {_ _} hx ω z := by
    obtain ⟨_,hm,rfl⟩ := hx
    exact (hv hm).len_eq _ (s.coda ω) _ (s.coda z)
  tight {_} _ {_ _} hx _ hε := by
    obtain ⟨_,hm,rfl⟩ := hx
    obtain ⟨M,hM,e⟩ := (hv hm).clip_tight hε
    exact ⟨M,hM,fun ω _ ht => e _ (s.coda ω) ht⟩

variable [Nonempty Time]
variable {s}
variable {L : C.kind → Slot} {Y : ∀ k ω, s.web ω (.single k) (L k).row}
variable {common : CommonPred s.web}
variable {D : Persona s.mesh (palette C slimRoster)}
variable (r : ∀ ω, Reads (s.web ω) (D.W ω) L (fun k => Y k ω))
variable {U : palette C slimRoster}

/-- Playing in the sky of every enlarged sample. -/
private def soar (h : Plain U) (x : Duo B U.row) (hx : x.Realized R) : D.Family U :=
  fun ω => {
    path t := ((r ω).plain h).symm (s.trail x ω t)
    isRay := by
      intro a b ha hb
      rw [IsometryEquiv.dist_eq, IsometryEquiv.dist_eq]
      exact hx.ray (s.trial ω) (s.coda ω) ha hb
    nonpos := by
      intro t ht
      apply ((r ω).plain h).injective
      rw [IsometryEquiv.apply_symm_apply, (r ω).plain_zero]
      exact (s.trial ω).path_nonpos (s.coda ω) _ ht
  }

private theorem soar_read (h : Plain U) (x : Duo B U.row) (hx : x.Realized R) (ω t) :
    (r ω).plain h (soar r h x hx ω t) = s.trail x ω t :=
  ((r ω).plain h).apply_symm_apply _

variable {r}
variable (hi : Issued s.web common s.test (s.vow P) L Y D r)

include hi

private theorem ticket {x : Duo B U.row} {hx : x.Realized R} {h : Plain U}
    {b : ℝ} (hp : P.plays x b) : D.Quote (soar r h x hx) b :=
  hi.plain h _ b ⟨_,hp, funext fun ω => funext fun t => soar_read r h x hx ω t⟩

variable (hc : P.Close) (hv : P.Valid R)
include hc hv

private theorem manifest {d : B.F.Pl → Diorama B.size.ent}
    {goals : Set (Set (Request d))}
    (recorder : Recording R P d goals) : Nonempty (Manifest D goals) := by
  have h : Allows slimRoster B := fun A => hc.slim (recorder.anchor_play A)
  have hp (A) : Plain (h.code C A) := h.tag_plain C A
  choose a ha he using fun ω => recorder.records (s.trial ω) (s.coda ω)
  exact ⟨{
    r := h.code C
    anc A := soar r (hp A) _ (hv (recorder.anchor_play A))
    ticket A := ticket hi (recorder.anchor_play A)
    picture ω := h.picture (r ω) (a ω)
    lineage ω := h.lineage (r ω) (recorder.lineage _ (s.coda ω))
    accurate ω := h.accurate (r ω) (ha ω)
    solves g :=
      ⟨_, recorder.mem g, soar r (hp _) _ (hv (recorder.X_play g)),
        ticket hi (recorder.X_play g),
        fun ω => h.answer (r ω) (he ω g)⟩
  }⟩

variable [ColumnAPI]

private theorem fleet (d : Dial B) : Nonempty (Fleet D d) := by
  have h : d.Fits slimRoster := d.slim
  exact ⟨{
    r := d.regs C h
    graph {j} m := soar r (Dial.plain_pair C h j) _ (hv (d.graph_any hc m).choose_spec)
    fork {j} m n := soar r (Dial.plain_four C h j) _ (hv (d.fork_any hc m n).choose_spec)
    graph_quote hm := ticket hi (d.graph_play hc hm)
    fork_quote hm hn := ticket hi (d.fork_play hc hm hn)
    fork_any m n := ⟨_, ticket hi (d.fork_any hc m n).choose_spec⟩
    formation ω _ hs :=
      formation (s.trial ω) (s.coda ω) h _ _ (r ω) hs
        (fun _ => soar_read r _ _ _ _ _)
        (fun _ _ => soar_read r _ _ _ _ _)
  }⟩

/-- If issued on the library, the comparison family is ready (provided
it separates). -/
public theorem ready {d : B.F.Pl → Diorama B.size.ent}
    {goals : Set (Set (Request d))} (recorder : Recording R P d goals)
    {f : Sep.Schedule} (hf : D.Separates f) : Ready D goals f :=
  ⟨hi.valid, hi.windows, hf, manifest hi hc hv recorder, fleet hi hc hv⟩

end OAI.NumberTheory.BSD.C02.Landing
