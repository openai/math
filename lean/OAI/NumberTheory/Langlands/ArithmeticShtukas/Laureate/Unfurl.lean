module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Palette
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Factory
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Cure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Bright.Stock

/-!
# Sealing colored plates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open DG.Brand

variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R} {Y : Type}
variable {A C D : DGCat.{0}}
variable {P : Press.Plate K Y} {r : P.graph.Rep A.Obj}

open LatticeModifications Press

variable {m : Enh A D} {u : Hue V (leaf r) m} {F : Enh C D}
  {v : (P.color V).graph.Rep C.Obj} {j : Enh A C}
  {w : (P.color V).graph.Obj → Brand D.Obj}

private lemma underpaint (sq : Path (v.post F.h) u.rep w) :
    Path ((v.pre (P.base V)).post F.h) (r.post m.h) w :=
  ⟨sq.fits, fun e => by
    simpa only [Hue.base] using! sq.natural (Dye.base e)⟩

private lemma hue {t : Hue V (leaf r) j} {z : Brand (Enh A D)}
    (h : z.Fits (F.comp j) m)
    (p : Path (t.rep.post F.h) u.rep (fun (i : (P.color V).graph.Obj) => vertex (r.obj i) z)) :
    t.To u F z where
  fits := h
  across y X Z f := by
    rw [← t.push_rep] at p
    simpa only [Hue.aux] using! p.natural (Dye.aux y f)

private def Moves (v : (P.color V).graph.Rep C.Obj) : Prop :=
  ∀ ⦃a b c⦄ (e : Dye P V a b) (d : Dye P V b c),
    v.map (Dye.seq e d) = v.map e ≫ v.map d


private lemma Moves.overlay (mv : Moves v) {z}
    (p : Path (r.post j.h) (v.pre (P.base V)) z) :
    ∃ t : Hue V (leaf r) j, Path t.rep v z := by
  choose fs sq using fun y X Z (f : V.arr X Z) =>
    (p.fits ⟨y,X⟩).source (p.fits ⟨y,Z⟩) (v.map (Dye.aux y f))
  let t : Hue V (leaf r) j := ⟨fs⟩
  refine ⟨t,p.fits, ?_⟩
  intro _ _ e
  induction e with
  | base e => rw [Hue.base]; exact p.natural e
  | aux y f => rw [Hue.aux]; exact sq y _ _ f
  | seq e d a b => rw [Hue.seq,mv e d]; exact a.comp b

variable [Stable A] [Stable C] [Stable D] {J : Type}
  {p : J → Price A.triCat} {q : J → Price C.triCat} {s : J → Price D.triCat}

omit [Stable A] in
private lemma moves (sq : Path (v.post F.h) u.rep w) (f : Speed q s 1 F)
    (b : Bright q v.obj) : Moves v := by
  intro i _ k e d
  apply b.faithful f i k
  rw [F.h.map_comp]
  have a := sq.natural (Dye.seq e d)
  rw [u.seq] at a
  exact a.symm.unique ((sq.natural e).comp (sq.natural d)).symm


private lemma overlay (sq : Path (v.post F.h) u.rep w) (c : Cured .full q s v F)
    (a : Basis .direct p r) (d : Rich .full s) (m₀ : Speed p s 1 m) :
    ∃ j : Enh A C, ∃ t : Hue V (leaf r) j, ∃ z : Brand (Enh A D),
      Speed p q 1 j ∧ Cured .full q s t.rep F ∧ t.To u F z := by
  have old := underpaint sq
  obtain ⟨j,y,k⟩ := a.solution c.rich.ofFull d.ofFull c.speed (y := v.pre (P.base V))
    ⟨m₀, old.symm⟩
  have b : Bright q v.obj := (a.bright.map k.speed).iso fun i => (k.path.fits i).iso
  obtain ⟨t,tp⟩ := (moves sq c.speed b).overlay k.path
  have new := (k.post c.speed).path.trans old
  obtain ⟨z,f,e⟩ := a.word d.ofFull (k.post c.speed).speed m₀ _ new.fits (fun _ _ => new.natural)
  refine ⟨j,t,z,k.speed,c.iso tp.iso.symm, hue f ?_⟩
  have l := (tp.push F).trans sq
  exact ⟨fun i => by rw [e]; exact l.fits i, fun g => by rw [e,e]; exact l.natural g⟩


/-- Factor a displayed color assignment through a sealed world. Its generators are
again the old ones with color edges; their representation agrees with that induced
via plain input and the extra active arrows. -/
lemma unfurl [SealLaw] (a : Basis .direct p r) (d : Rich .full s)
    (m₀ : Speed p s 1 m) (u : Hue V (leaf r) m) :
    ∃ C : DGCat.{0}, ∃ _ : Stable C, ∃ q : J → Price C.triCat, ∃ F : Enh C D,
    ∃ j : Enh A C, ∃ t : Hue V (leaf r) j, ∃ z : Brand (Enh A D),
      Speed p q 1 j ∧ Cured .full q s t.rep F ∧ t.To u F z := by
  obtain ⟨C,_,q,v,F,c,⟨e⟩⟩ := cure u.rep d
  exact ⟨C,inferInstance,q,F,overlay (Path.ofIso e) c a d m₀⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
