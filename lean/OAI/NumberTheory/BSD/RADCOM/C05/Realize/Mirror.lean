module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Triple
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Window
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Length

/-!
# Arrows mirroring verticals
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize

open Post Sheet OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {C : Sheet} [C.Tensor] {W : World T C}
  {P : Patch W} {s : Finset ℕ}

namespace Vertical.Valid

variable {d : Vertical W} (v : d.Valid s)
  (i : ∀ ⦃c : Carrier C⦄, c.Valid W s → (d.a c).Iso)
include v i

lemma inverse :
    Vertical.Valid (W := W) s ⟨d.tgt,d.src,fun c => (d.a c).inv⟩ := by
  refine ⟨v.target,v.source,fun c => by dsimp only; have := v.on c; wt,?_⟩
  intro _ _ _ m
  symm
  exact WallRep.inv_square (i m.src) (i m.tgt) (v.comm m).symm
    ((v.source.mat_on m).tgt.trans (v.on m.tgt).src.symm)
    ((v.target.mat_on m).src.trans (v.on m.src).tgt.symm)

lemma map_eq {c u} (hu : Term W s c u) :
    (d.a c).map (d.src.cut (c.X W) u) = d.tgt.cut (c.X W) u := by
  refine le_antisymm (v.term hu) ?_
  have h := (d.a c).map_mono ((v.inverse i).term hu)
  dsimp only at h
  rw [← Arr.map_comp, (i hu.valid).comp_inv, Ob.map_id, (v.on hu.valid).tgt,
    ← Shot.cut_full] at h
  exact le_trans (le_inf le_rfl (v.target.le (fun _ _ _ x => hu.le x))) h

end Vertical.Valid

variable [C.Ab]

namespace Patch

def pane (P : Patch W) (l : Loc) : C.Slice :=
  (l.read (P.c.X W)).slice (l.read P.lo) (l.read P.hi)

def glassShot (P : Patch W) : Shot → C.Slice
  | .single l => P.pane l
  | .pair l m => P.pane l ⊞ P.pane m

variable {e : Shot}

lemma valid_pane {l} : (P.pane l).Valid := Ob.valid_slice ..

lemma valid_glassShot : (P.glassShot e).Valid := by
  cases e
  · exact valid_pane
  exact valid_pane.plus valid_pane

lemma Valid.pane_lo (p : P.Valid s) {l : Loc} (h : l.Valid W s) :
    (P.pane l).lo = l.read P.lo :=
  Ob.lo_slice (p.le h) (p.upper.le h)

lemma Valid.pane_hi (p : P.Valid s) {l : Loc} (h : l.Valid W s) :
    (P.pane l).hi = l.read P.hi :=
  Ob.hi_slice (p.upper.le h)

lemma Valid.glassShot_lo (p : P.Valid s) (h : e.Valid W s) :
    (P.glassShot e).lo = (P.seg e).lo := by
  cases e
  · exact p.pane_lo h
  rw [glassShot, valid_pane.lo_plus valid_pane, p.pane_lo h.1, p.pane_lo h.2]
  rfl

lemma Valid.glassShot_hi (p : P.Valid s) (h : e.Valid W s) :
    (P.glassShot e).hi = (P.seg e).hi := by
  cases e
  · exact p.pane_hi h
  rw [glassShot, valid_pane.hi_plus valid_pane, p.pane_hi h.1, p.pane_hi h.2]
  rfl

lemma Valid.rk [C.Length] (p : P.Valid s) (h : e.Valid W s) :
    (P.glassShot e).obj.rk = P.wt e := by
  rw [valid_glassShot.rk_obj, p.glassShot_hi h, p.glassShot_lo h]
  rfl

end Patch

namespace Vertical

structure Mirror (s : Finset ℕ) (P : Patch W) (d : Vertical W) (f : C.Arr) : Prop where
  valid : d.Valid s
  over : (P.glassShot d.src).Over (P.glassShot d.tgt) (d.a P.c) f

namespace Mirror
variable {d : Vertical W} {f : C.Arr}

lemma iso (m : d.Mirror s P f) (p : P.Valid s)
    (i : ∀ ⦃c : Carrier C⦄, c.Valid W s → (d.a c).Iso) : f.Iso := by
  apply m.over.iso (i p.car).mono
  · rw [p.glassShot_lo m.valid.source, p.glassShot_lo m.valid.target]
    exact m.valid.map_eq i p.lower
  · rw [p.glassShot_hi m.valid.source, p.glassShot_hi m.valid.target]
    exact m.valid.map_eq i p.upper

variable [C.Length]

lemma ker (m : d.Mirror s P f) (p : P.Valid s) :
    len f.ker = P.h d := by
  have h := m.over.src.len_pull (U := f.ker) (by rw [← m.over.obj.src]; exact f.ker_le_full)
  rw [m.over.pull_ker, inf_comm, p.glassShot_lo m.valid.target, p.glassShot_lo m.valid.source,
    p.glassShot_hi m.valid.source] at h
  exact (sub_eq_iff_eq_add.mpr h).symm

lemma im (m : d.Mirror s P f) (p : P.Valid s) :
    len f.im = P.wt d.src - P.h d := by
  rw [Arr.len_im, ← m.ker p, ← p.rk m.valid.source, ← m.over.obj.src,
    ← f.len_add_ker, add_sub_cancel_right]

end Mirror
end Vertical

/-- Arrow of window covering a single edge. -/
abbrev Beam (s : Finset ℕ) (P : Patch W) (l : Loc) (a : Carrier C → C.Arr) (k : Loc)
    (f : C.Arr) : Prop :=
  Vertical.Mirror s P ⟨.single l,.single k,a⟩ f

variable {l k k' m : Loc} {a b c d : Carrier C → C.Arr} {f g h j : C.Arr}

namespace Beam

lemma flow (u : Beam s P l a k f) : l.Flow W s a k := u.valid

lemma pane (u : Beam s P l a k f) : (P.pane l).Over (P.pane k) (a P.c) f := u.over

lemma pair (u : Beam s P l a k f) (v : Beam s P l b k' g) :
    Vertical.Mirror s P ⟨.single l,.pair k k',fun x => (a x).pair (b x)⟩ (f.pair g) :=
  ⟨u.flow.pair v.flow, u.pane.pair v.pane⟩

lemma spin (u : Beam s P k c m h) (v : Beam s P k' d m j) :
    Vertical.Mirror s P ⟨.pair k k',.single m,fun x => (-c x).copair (d x)⟩ ((-h).copair j) :=
  ⟨u.flow.spin v.flow, u.pane.neg.copair v.pane⟩

end Beam

namespace Triple

def line (r : Triple W) (c : Carrier C) : Sat.Line C := ⟨r.f c,r.g c⟩

structure Mirror (s : Finset ℕ) (P : Patch W) (r : Triple W) (e : Sat.Line C) : Prop where
  fst : r.fst.Mirror s P e.f
  snd : r.snd.Mirror s P e.g

variable {r : Triple W} {e : Sat.Line C}

lemma Mirror.valid (u : r.Mirror s P e)
    (h : ∀ ⦃x : Carrier C⦄, x.Valid W s → (r.line x).Lex) : r.Valid s :=
  ⟨u.fst.valid, u.snd.valid, fun hx => (h hx).1, fun hx => (h hx).2⟩

lemma Mirror.defect [C.Length] (u : r.Mirror s P e) (p : P.Valid s) :
    e.defect = r.defect P := by
  rw [Sat.Line.defect, u.fst.ker p, u.snd.ker p, u.fst.im p]
  rfl

lemma Mirror.fork
    (u : Beam s P l a k f) (v : Beam s P l b k' g)
    (w : Beam s P k c m h) (x : Beam s P k' d m j) :
    (Triple.fork W l k k' m a b c d).Mirror s P (.fork f g h j) :=
  ⟨u.pair v,w.spin x⟩

end Triple
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
