module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Hue
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Trial
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Chromatic

/-!
# Representing colored plates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open DG.Brand

variable {K : Ac.{0}} [Tensor K] {R : Store.{0}} {V : Stock K R} {Y : Type}
variable {A C D E : DGCat.{0}}
variable {P : Press.Plate K Y} {r : P.graph.Rep A.Obj}


abbrev leaf (r : P.graph.Rep A.Obj) (y : Y) (X : K) := r.obj ⟨y,X⟩

namespace Hue

variable {j : Enh A C} {t : Hue V (leaf r) j} {m : Enh A D} {u : Hue V (leaf r) m}
  {F : Enh C D} {w : Brand (Enh A D)} {G : Enh D E}

/-- As colors on the representation. -/
abbrev colors (t : Hue V (leaf r) j) : Press.Colors V (r.post j.h) := ⟨@t.act⟩

/-- The extended representation. -/
abbrev rep (t : Hue V (leaf r) j) := t.colors.rep

lemma base (t : Hue V (leaf r) j) {a b} (e : P.edge a b) :
    t.rep.map (Press.Dye.base e) = j.h.map (r.map e) :=
  t.colors.rep_base e

lemma aux (t : Hue V (leaf r) j) (y : Y) {X Z} (f : V.arr X Z) :
    t.rep.map (Press.Dye.aux y f) = t.act y f :=
  t.colors.rep_aux y f

lemma seq (t : Hue V (leaf r) j) {a b c} (e : Press.Dye P V a b) (d : Press.Dye P V b c) :
    t.rep.map (Press.Dye.seq e d) = t.rep.map e ≫ t.rep.map d :=
  t.colors.rep_seq e d


lemma push_rep (t : Hue V (leaf r) j) (F : Enh C D) :
    (t.push F).rep = t.rep.post F.h := by
  refine congrArg (Graph.Rep.mk _) ?_
  funext a b e
  change (t.push F).rep.map e = F.h.map (t.rep.map e)
  induction e with
  | base => rw [base,base,F.comp_h_map]
  | aux => rw [aux,aux]; rfl
  | seq _ _ g h => rw [seq,seq,g,h,F.h.map_comp]

lemma To.path (h : t.To u F w) :
    Path (t.rep.post F.h) u.rep (fun (i : (P.color V).graph.Obj) => vertex (r.obj i) w) := by
  rw [← push_rep]
  refine ⟨fun i => h.fits.vertex (r.obj i), ?_⟩
  intro a b e
  induction e with
  | base e => rw [base,base]; exact vertex_natural h.fits (r.map e)
  | aux y f => rw [aux,aux]; exact h.across y f
  | seq _ _ g h' => rw [seq,seq]; exact g.comp h'

end Hue

variable [Stable A] [Stable C] [Stable D]
variable {J : Type} {p : J → Price A.triCat} {q : J → Price C.triCat}
  {s : J → Price D.triCat} {k : ℝ}
variable {j : Enh A C} {t : Hue V (leaf r) j} {m : Enh A D} {u : Hue V (leaf r) m}
  {F : Enh C D} {w : Brand (Enh A D)} {G : Enh D E}


private lemma word (a : Basis .direct p r) (d : Speed p q 1 j)
    (h : Speed p s k m) (c : Rich .full s)
    {g} (f : Runner q s k t.rep u.rep F g) :
    ∃ w : Brand (Enh A D), t.To u F w := by
  have l := f.path
  rw [← t.push_rep] at l
  obtain ⟨w,fw,hw⟩ := a.word c.ofFull (d.pre f.speed) h g l.fits (fun _ _ e => by
    simpa only [Hue.base] using! l.natural (Press.Dye.base e))
  refine ⟨w, fw, ?_⟩
  intro y X Z n
  have e := l.natural (Press.Dye.aux y n)
  rw [Hue.aux,Hue.aux, ← hw, ← hw] at e
  exact e


/-- If plain and color representations are bases, the map changing from plain
to color is universal for adding the color arrows. -/
lemma telescope (a : Basis .direct p r) (d : Speed p q 1 j)
    (b : Basis .full q t.rep) :
    Telescope p q t where
  speed := d
  compare {D} _ {s} c {_ _ m u F H w z} f h x y := by
    obtain ⟨l,e,v⟩ := b.compare c (y := u.rep) ⟨f,x.path⟩ ⟨h,y.path⟩
    have g := d.pre f
    have i := g.iso x.fits.iso
    refine ⟨l,e, a.word_ext c.ofFull g i ((e.pre j).trans y.fits) x.fits ?_⟩
    intro n
    rw [map_mul, vertex_pre]
    exact v n
  lift {D E} _ _ {r' s} c c' {k m u G} e {H z} h y := by
    have i : Speed p r' k m := e.reflect ((d.pre h).iso y.fits.iso)
    have l := y.path
    rw [u.push_rep] at l
    obtain ⟨F,g,f⟩ := b.solution c c' e (y := u.rep) ⟨h,l⟩
    obtain ⟨w,x⟩ := word a d i c f
    exact ⟨F,w,f.speed,x⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
