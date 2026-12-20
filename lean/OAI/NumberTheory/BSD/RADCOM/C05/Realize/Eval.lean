module
public import OAI.NumberTheory.BSD.RADCOM.C05.Post.Term
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Segment

/-!
# Evaluators

Single or double evaluation of sections. Validity is relative to a
set of old axes. Vertical arrows (between evaluators) are families of
arrows natural for all matrices. We show they transport terms.
Quantities `h` etc. from `Segment` are now applied to a vertical arrow
on a term interval.

No term operations required in this file; we just use the presentation
of an existing term.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize

open Post Sheet OAI.NumberTheory.HeckeWeil.AR

variable {T : Tower} {C : Sheet}

/-- Address of an evaluation. -/
structure Loc where
  t : Finset ℕ
  face : Face
  A : HMat ℕ

def Loc.Valid (W : World T C) (s : Finset ℕ) (p : Loc) : Prop :=
  W.Test s p.t p.face p.A

abbrev Loc.read {α : Type*} (p : Loc) (f : Ev α) : α := f p.t p.face p.A

inductive Shot
  | single (p : Loc)
  | pair (p q : Loc)

namespace Shot

def obj (e : Shot) (X : Ev C.Ob) : C.Ob :=
  match e with
  | single p => p.read X
  | pair p q => p.read X ⊞ q.read X

def arr (e : Shot) (f : Ev C.Arr) : C.Arr :=
  match e with
  | single p => p.read f
  | pair p q => p.read f ⊞ q.read f

def cut (e : Shot) (X : Ev C.Ob) (u : Ev C.Cut) : C.Cut :=
  match e with
  | single p => p.read u
  | pair p q => (p.read X).box (q.read X) (p.read u) (q.read u)

/-- Valid as evaluator on terms over s. -/
def Valid (W : World T C) (s : Finset ℕ) : Shot → Prop
  | single p => p.Valid W s
  | pair p q => p.Valid W s ∧ q.Valid W s

section
variable {W : World T C} {s : Finset ℕ} {e : Shot}

lemma Valid.single {p} (hp : Loc.Valid W s p) : (single p).Valid W s := hp

variable {X Y : Ev C.Ob} {u v : Ev C.Cut} {f : Ev C.Arr}

lemma Valid.on (he : e.Valid W s)
    (h : ∀ ⦃p : Loc⦄, p.Valid W s → (p.read f :ₒ p.read X ⟶ p.read Y)) :
    e.arr f :ₒ e.obj X ⟶ e.obj Y := by
  cases e with
  | single _ => exact h he
  | pair _ _ => exact (h he.1).plus (h he.2)

lemma Valid.le (he : e.Valid W s)
    (h : ∀ ⦃t F A⦄, W.Test s t F A → u t F A ≤ v t F A) :
    e.cut X u ≤ e.cut X v := by
  cases e with
  | single _ => exact h he
  | pair _ _ => exact Ob.box_mono _ _ (h he.1) (h he.2)

lemma Valid.eq (he : e.Valid W s)
    (h : ∀ ⦃t F A⦄, W.Test s t F A → u t F A = v t F A) :
    e.cut X u = e.cut X v :=
  le_antisymm (he.le (fun _ _ _ p => (h p).le)) (he.le (fun _ _ _ p => (h p).ge))

lemma cut_bot : e.cut X ⊥ = ⊥ := by cases e; rfl; exact Ob.box_bot_bot ..

lemma cut_inf : e.cut X (u ⊓ v) = e.cut X u ⊓ e.cut X v := by
  cases e; rfl; exact Ob.box_inf ..

lemma cut_sup : e.cut X (u ⊔ v) = e.cut X u ⊔ e.cut X v := by
  cases e; rfl; exact Ob.box_sup ..

end

variable [C.Tensor] {W : World T C} {s : Finset ℕ}
  {e : Shot} {c d : Carrier C} {f : Ev C.Arr}

lemma Valid.mat_on (he : e.Valid W s) (hf : Mat W s c d f) :
    e.arr f :ₒ e.obj (c.X W) ⟶ e.obj (d.X W) :=
  he.on (fun _ h => hf.on h)

lemma cut_full : e.cut (c.X W) (c.full W) = (e.obj (c.X W)).full := by
  cases e; rfl; exact Ob.box_full_full ..

lemma Valid.map (he : e.Valid W s) (hf : Mat W s c d f) (u) :
    (e.arr f).map (e.cut (c.X W) u) =
      e.cut (d.X W) (fun t F A => (f t F A).map (u t F A)) := by
  cases e; rfl
  exact (hf.on he.1).map_plus_box (hf.on he.2) _ _

lemma Valid.comap (he : e.Valid W s) (hf : Mat W s c d f) (v) :
    (e.arr f).comap (e.cut (d.X W) v) =
      e.cut (c.X W) (fun t F A => (f t F A).comap (v t F A)) := by
  cases e; rfl
  exact (hf.on he.1).comap_plus_box (hf.on he.2) _ _

lemma Valid.ker (he : e.Valid W s) (hf : Mat W s c d f) :
    (e.arr f).ker = e.cut (c.X W) (fun t F A => (f t F A).ker) := by
  have h := he.comap hf ⊥
  rw [cut_bot] at h
  exact h

lemma Valid.im (he : e.Valid W s) (hf : Mat W s c d f) :
    (e.arr f).im = e.cut (d.X W) (fun t F A => (f t F A).im) := by
  rw [← (e.arr f).map_full (he.mat_on hf).src, ← cut_full, he.map hf]
  exact he.eq (fun _ _ _ h => Arr.map_full (hf.on h).src)

end Shot

/-- A vertical arrow across two shots. -/
structure Vertical (_W : World T C) where
  src : Shot
  tgt : Shot
  a : Carrier C → C.Arr

variable [C.Tensor] {W : World T C} {s : Finset ℕ}

namespace Vertical

/-- A natural vertical arrow. -/
structure Valid (s : Finset ℕ) (d : Vertical W) : Prop where
  source : d.src.Valid W s
  target : d.tgt.Valid W s
  on {c} : c.Valid W s → (d.a c :ₒ d.src.obj (c.X W) ⟶ d.tgt.obj (c.X W))
  comm {c c' f} : Mat W s c c' f →
    d.tgt.arr f ⊚ d.a c = d.a c' ⊚ d.src.arr f

variable {d : Vertical W} {c : Carrier C} {u : Ev C.Cut}

/-- Naturality extends to terms. -/
lemma Valid.term (h : d.Valid s) (hu : Term W s c u) :
    (d.a c).map (d.src.cut (c.X W) u) ≤ d.tgt.cut (c.X W) u := by
  obtain ⟨b,c',f,g,hf,hg,he⟩ := hu
  have eq (e : Shot) (v : e.Valid W s) :
      e.cut (c.X W) u = (e.arr f).comap (e.arr g).im := by
    rw [v.im hg, v.comap hf]
    exact v.eq he
  rw [eq _ h.source, eq _ h.target]
  rw [← Arr.map_le_iff_le_comap, ← Arr.map_comp, h.comm hf, Arr.map_comp, Arr.map_comap]
  · apply le_trans ((d.a c').map_mono inf_le_right)
    rw [← Arr.im_comp, ← h.comm hg, Arr.im_comp]
    exact Arr.map_le_im ..
  · rw [(h.target.mat_on hf).src, ← (h.on hf.src).tgt]
    exact Arr.map_le_full ..

end Vertical

/-- A term interval in a carrier. -/
structure Patch (_W : World T C) where
  c : Carrier C
  lo : Ev C.Cut
  hi : Ev C.Cut

namespace Patch

def seg (P : Patch W) (e : Shot) : Seg C :=
  ⟨e.cut (P.c.X W) P.lo, e.cut (P.c.X W) P.hi⟩

def term (W : World T C) (c : Carrier C) (u : Ev C.Cut) : Patch W :=
  ⟨c, ⊥, u⟩

def upto (P : Patch W) (u : Ev C.Cut) : Patch W :=
  ⟨P.c, P.lo, u⟩

/-- Freshness (only valid tests matter). -/
structure Valid (s : Finset ℕ) (P : Patch W) : Prop where
  lower : Term W s P.c P.lo
  upper : Term W s P.c P.hi
  le {t F A} : W.Test s t F A → P.lo t F A ≤ P.hi t F A

/-- A competitor for vertical attainment. -/
structure Sub (s : Finset ℕ) (P : Patch W) (u : Ev C.Cut) : Prop where
  term : Term W s P.c u
  low {t F A} : W.Test s t F A → P.lo t F A ≤ u t F A
  high {t F A} : W.Test s t F A → u t F A ≤ P.hi t F A

structure Map (s : Finset ℕ) (P : Patch W) (f : Ev C.Arr) (Q : Patch W) : Prop where
  src : P.Valid s
  tgt : Q.Valid s
  mat : Mat W s P.c Q.c f
  low {t F A} : W.Test s t F A → (f t F A).map (P.lo t F A) ≤ Q.lo t F A
  high {t F A} : W.Test s t F A → (f t F A).map (P.hi t F A) ≤ Q.hi t F A

def Onto (s : Finset ℕ) (P : Patch W) (f : Ev C.Arr) (Q : Patch W) : Prop :=
  ∀ ⦃t F A⦄, W.Test s t F A → Q.hi t F A ≤ (f t F A).map (P.hi t F A) ⊔ Q.lo t F A

def pre (P : Patch W) (f : Ev C.Arr) (v : Ev C.Cut) : Ev C.Cut :=
  P.hi ⊓ fun t F A => (f t F A).comap (v t F A)

def post (Q : Patch W) (f : Ev C.Arr) (u : Ev C.Cut) : Ev C.Cut :=
  (fun t F A => (f t F A).map (u t F A)) ⊔ Q.lo

def ker (P : Patch W) (f : Ev C.Arr) (Q : Patch W) : Patch W :=
  P.upto (P.pre f Q.lo)

section
variable [C.Length]

def wt (P : Patch W) (e : Shot) : ℝ := (P.seg e).w

def h (P : Patch W) (d : Vertical W) : ℝ :=
  (P.seg d.src).h (d.a P.c) (P.seg d.tgt)

def co (P : Patch W) (d : Vertical W) : ℝ :=
  (P.seg d.src).c (d.a P.c) (P.seg d.tgt)

def euler (P : Patch W) (d : Vertical W) : ℝ :=
  P.wt d.src - P.wt d.tgt

def miss (P : Patch W) (d : Vertical W) (u : Ev C.Cut) : ℝ :=
  P.h d - (P.upto u).euler d

end

variable {P Q : Patch W} {f : Ev C.Arr} {u : Ev C.Cut} {d : Vertical W} {e : Shot}

lemma Valid.car (h : P.Valid s) : P.c.Valid W s := h.lower.valid

lemma Valid.upto (h : P.Valid s) (hs : P.Sub s u) : (P.upto u).Valid s :=
  ⟨h.lower, hs.term, hs.low⟩

lemma Valid.bottom (h : P.Valid s) : P.Sub s P.lo :=
  ⟨h.lower, fun _ => le_rfl, h.le⟩

lemma Valid.top (h : P.Valid s) : P.Sub s P.hi :=
  ⟨h.upper, h.le, fun _ => le_rfl⟩

lemma Valid.on (h : P.Valid s) (he : e.Valid W s) :
    (P.seg e).On (e.obj (P.c.X W)) :=
  ⟨he.le (fun _ _ _ ht => h.le ht), by
    rw [← Shot.cut_full]
    exact he.le (fun _ _ _ ht => h.upper.le ht)⟩

lemma Valid.seg (h : P.Valid s) (hd : d.Valid s) :
    (P.seg d.src).Map (d.a P.c) (P.seg d.tgt) :=
  ⟨(hd.on h.car).src.symm ▸ h.on hd.source, (hd.on h.car).tgt.symm ▸ h.on hd.target,
    hd.term h.lower, hd.term h.upper⟩

lemma Map.seg (m : P.Map s f Q) (he : e.Valid W s) :
    (P.seg e).Map (e.arr f) (Q.seg e) := by
  refine ⟨(he.mat_on m.mat).src.symm ▸ m.src.on he,
    (he.mat_on m.mat).tgt.symm ▸ m.tgt.on he, ?_, ?_⟩ <;>
    dsimp [Patch.seg] <;>
    rw [he.map m.mat]
  · exact he.le (fun _ _ _ ht => m.low ht)
  · exact he.le (fun _ _ _ ht => m.high ht)

lemma Map.square (m : P.Map s f Q) (hd : d.Valid s) :
    Seg.Square (P.seg d.src) (d.a P.c) (P.seg d.tgt)
      (Q.seg d.src) (d.a Q.c) (Q.seg d.tgt)
      (d.src.arr f) (d.tgt.arr f) :=
  ⟨m.src.seg hd, m.tgt.seg hd, m.seg hd.source, m.seg hd.target, hd.comm m.mat⟩

lemma Map.onto (m : P.Map s f Q) (ho : P.Onto s f Q) (he : e.Valid W s) :
    (P.seg e).Onto (e.arr f) (Q.seg e) := by
  dsimp [Seg.Onto, Patch.seg]
  rw [he.map m.mat, ← Shot.cut_sup]
  exact he.le ho

lemma Map.pre (m : P.Map s f Q) (he : e.Valid W s) :
    e.cut (P.c.X W) (P.pre f u) =
      (P.seg e).hi ⊓ (e.arr f).comap (e.cut (Q.c.X W) u) := by
  rw [he.comap m.mat, Patch.pre, Shot.cut_inf]
  rfl

lemma Map.post (m : P.Map s f Q) (he : e.Valid W s) :
    e.cut (Q.c.X W) (Q.post f u) =
      (e.arr f).map (e.cut (P.c.X W) u) ⊔ (Q.seg e).lo := by
  rw [he.map m.mat, Patch.post, Shot.cut_sup]
  rfl

lemma Map.ker (m : P.Map s f Q) (he : e.Valid W s) :
    (P.ker f Q).seg e = (P.seg e).upto ((P.seg e).ker (e.arr f) (Q.seg e)) :=
  Seg.ext rfl (m.pre he)

def coker (P : Patch W) (f : Ev C.Arr) (Q : Patch W) : Patch W :=
  { Q with lo := Q.post f P.hi }

lemma Sub.low_cut (hu : P.Sub s u) (he : e.Valid W s) :
    (P.seg e).lo ≤ e.cut (P.c.X W) u :=
  he.le (fun _ _ _ t => hu.low t)

lemma Sub.high_cut (hu : P.Sub s u) (he : e.Valid W s) :
    e.cut (P.c.X W) u ≤ (P.seg e).hi :=
  he.le (fun _ _ _ t => hu.high t)

variable [C.Length]

lemma Valid.wt_nonneg (h : P.Valid s) (he : e.Valid W s) :
    0 ≤ P.wt e := sub_nonneg.mpr (len_mono (h.on he).le)

lemma Valid.h_nonneg (h : P.Valid s) (hd : d.Valid s) :
    0 ≤ P.h d := (h.seg hd).h_nonneg

lemma Valid.co_nonneg (h : P.Valid s) (hd : d.Valid s) :
    0 ≤ P.co d := (h.seg hd).c_nonneg

lemma Valid.euler (h : P.Valid s) (hd : d.Valid s) :
    P.h d = P.euler d + P.co d := (h.seg hd).euler

lemma miss_seg : P.miss d u =
    (P.seg d.src).miss (d.a P.c) (P.seg d.tgt)
      (d.src.cut (P.c.X W) u) (d.tgt.cut (P.c.X W) u) := rfl

lemma Valid.miss_nonneg (h : P.Valid s) (hd : d.Valid s) (hu : P.Sub s u) :
    0 ≤ P.miss d u :=
  (h.seg hd).nonneg (hu.high_cut hd.source) (hu.low_cut hd.target) (hd.term hu.term)

lemma Map.wt_kernel (m : P.Map s f Q) (he : e.Valid W s) :
    (P.ker f Q).wt e = (P.seg e).h (e.arr f) (Q.seg e) := by
  rw [wt, m.ker he]; rfl

lemma Map.wt_coker (m : P.Map s f Q) (he : e.Valid W s) :
    (P.coker f Q).wt e = (P.seg e).c (e.arr f) (Q.seg e) := by
  dsimp only [wt, Patch.seg, Seg.w, coker]
  rw [m.post he]
  rfl

lemma Map.onto_co (m : P.Map s f Q) (ho : P.Onto s f Q) (hd : d.Valid s) :
    Q.co d ≤ P.co d := by
  simpa only [co, (m.seg hd.target).c_zero (m.onto ho hd.target), add_zero]
    using (m.square hd).c_le

lemma Map.pull (m : P.Map s f Q) (hd : d.Valid s) (hu : Q.Sub s u) :
    P.miss d (P.pre f u) ≤
      Q.miss d u + (P.coker f Q).wt d.src + (P.ker f Q).wt d.tgt := by
  rw [miss_seg, m.pre hd.source, m.pre hd.target,
    m.wt_kernel hd.target, m.wt_coker hd.source]
  exact (m.square hd).pull (hu.high_cut hd.source) (hu.low_cut hd.target)

lemma Map.push (m : P.Map s f Q) (ho : P.Onto s f Q) (hd : d.Valid s) (hu : P.Sub s u) :
    Q.miss d (Q.post f u) ≤ P.miss d u + (P.ker f Q).co d := by
  have h := (m.square hd).push (hu.high_cut hd.source) (hu.high_cut hd.target)
    (hu.low_cut hd.target) (hd.term hu.term)
  rw [(m.seg hd.source).c_zero (m.onto ho hd.source), add_zero] at h
  rw [miss_seg, m.post hd.source, m.post hd.target, co, m.ker hd.source, m.ker hd.target]
  exact h

lemma Valid.wt_pair (h : P.Valid s) {p q : Loc} (hp : p.Valid W s) (hq : q.Valid W s) :
    P.wt (.pair p q) = P.wt (.single p) + P.wt (.single q) := by
  dsimp [wt, Patch.seg, Seg.w, Shot.cut, Loc.read]
  rw [Ob.len_box (h.upper.le hp) (h.upper.le hq), Ob.len_box (h.lower.le hp) (h.lower.le hq)]
  ring

lemma wt_term (v : Ev C.Cut) (c : Carrier C) :
    (term W c v).wt e = len (e.cut (c.X W) v) := by
  simp [wt, Seg.w, seg, term, Shot.cut_bot]

end Patch
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
