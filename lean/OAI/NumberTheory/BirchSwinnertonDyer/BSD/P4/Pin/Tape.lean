module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.IntRectEval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Power
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Film

/-!
# Sensor presentations for actual objects

At a sensor `s` over a finite coefficient precision, arithmetic raw
objects have an actual evaluation via the corresponding prime-power
coefficients. We often realize their reductions as sensor sections,
via the `Viewer` interface.

This file packages such realizations at the level of a sensor
diagram on charts and an actual object:

* `Tape s X x` realizes `x` via sections of `X`, giving a recording
  procedure `run` taking arrows on sensor diagrams to actual arrows.
* `Says` is the graph predicate of `run`, used for equational
  reasoning.
* Construct tapes by viewers (`basic`), and change by isos or
  equality of addresses.

Viewer itself uses tight skips; this extra (partial) interface doesn't
need their laws directly. We do all computations where possible in the
diagram category (not on sections), so that slot projections are
epimorphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin
open _root_.CategoryTheory CategoryTheory P2 Log Opposite

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α}
variable {B : α → AxBlock ℝ I}

abbrev Diagram (s : Sonde R b B) := SharedCat.Chart I ⥤ Obj s.sense.P

abbrev audio (s : Sonde R b B) : Diagram s ⥤ Obj s.sense.P :=
  sections I _

abbrev reader (s : Sonde R b B) : s.Chip ⥤ R.sat.RAb :=
  Raw.evaluate _

abbrev listensAt (s : Sonde R b B) : Raw R.A ⥤ R.sat.RAb :=
  R.eval.obj ((powerTower s.p).obj (op s.n))

structure Tape (s : Sonde R b B) (X : Diagram s) (x : R.sat.RAb) where
  obj : s.Chip
  view : Viewer s.forget ((audio s).obj X) obj
  iso : (reader s).obj obj ≅ x

namespace Tape

variable {s : Sonde R b B}
variable {X Y Z : Diagram s} {x y z : R.sat.RAb}

/-- Use a raw object under actual evaluation, given a viewer
for its reduction at this precision. -/
def basic {u : Raw R.A} (r : Viewer s.forget ((audio s).obj X) (s.raw.obj u)) :
    Tape s X ((listensAt s).obj u) :=
  ⟨_,r,Iso.refl _⟩

variable (r : Tape s X x) (q : Tape s Y y) (p : Tape s Z z)

def run (f : X ⟶ Y) : x ⟶ y :=
  r.iso.inv ≫ (reader s).map (r.view.peer q.view ((audio s).map f)) ≫ q.iso.hom

lemma run_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    r.run p (f ≫ g) = r.run q f ≫ q.run p g := by
  simp [run, Viewer.peer_comp _ q.view]

@[simp] lemma run_id : r.run r (𝟙 X) = 𝟙 x := by
  simp [run]

@[simp] lemma run_zero [Finite I] : r.run q 0 = 0 := by
  simp [run]

@[simp] lemma run_add [Finite I] (f g : X ⟶ Y) : r.run q (f + g) = r.run q f + r.run q g := by
  simp [run]

def runHom [Finite I] : (X ⟶ Y) →+ (x ⟶ y) := AddMonoidHom.mk' _ (r.run_add q)

def Says (f : X ⟶ Y) (a : x ⟶ y) : Prop :=
  r.run q f = a

lemma says_run (f : X ⟶ Y) : r.Says q f (r.run q f) := rfl

lemma says_id : r.Says r (𝟙 X) (𝟙 x) := r.run_id

lemma says_zero [Finite I] : r.Says q 0 0 := r.run_zero q

namespace Says
variable {r q p} {f f' : X ⟶ Y} {a a' : x ⟶ y}

lemma eq (h : r.Says q f a) : r.run q f = a := h

lemma comp {g : Y ⟶ Z} {c : y ⟶ z}
    (h : r.Says q f a) (k : q.Says p g c) :
    r.Says p (f ≫ g) (a ≫ c) := by
  rw [Says, run_comp _ q, h.eq, k.eq]

lemma unique (h : r.Says q f a) (h' : r.Says q f' a') (e : f = f') : a = a' := by
  rw [← h.eq, e, h'.eq]

lemma zero [Finite I] (h : r.Says q f a) (e : f = 0) : a = 0 :=
  h.unique (r.says_zero q) e

lemma add [Finite I] (h : r.Says q f a) (h' : r.Says q f' a') :
    r.Says q (f + f') (a + a') := by
  rw [Says,run_add,h.eq,h'.eq]

lemma sub [Finite I] (h : r.Says q f a) (h' : r.Says q f' a') :
    r.Says q (f - f') (a - a') := by
  rw [← h.eq,← h'.eq]
  exact map_sub (r.runHom q) f f'

lemma nsmul [Finite I] (h : r.Says q f a) (n : ℕ) : r.Says q (n • f) (n • a) := by
  rw [← h.eq]
  exact map_nsmul (r.runHom q) n f

lemma zsmul [Finite I] (h : r.Says q f a) (n : ℤ) : r.Says q (n • f) (n • a) := by
  rw [← h.eq]
  exact map_zsmul (r.runHom q) n f

lemma sum [Finite I] {κ : Type*} [Fintype κ] {f : κ → (X ⟶ Y)} {a : κ → (x ⟶ y)}
    (h : ∀ i, r.Says q (f i) (a i)) : r.Says q (∑ i, f i) (∑ i, a i) := by
  rw [show a = _ from (funext (fun i => (h i).eq)).symm]
  exact map_sum (r.runHom q) _ _

lemma isIso (h : r.Says q f a) [IsIso f] : IsIso a := by
  rw [← h.eq,run]
  infer_instance

lemma inv (h : r.Says q f a) [IsIso f] [IsIso a] :
    q.Says r (inv f) (inv a) := by
  rw [Says, ← cancel_epi a, IsIso.hom_inv_id]
  exact (h.comp (q.says_run ..)).unique r.says_id (IsIso.hom_inv_id f)

end Says

lemma basic_says {u v : Raw R.A}
    {r : Viewer s.forget ((audio s).obj X) (s.raw.obj u)}
    {q : Viewer s.forget ((audio s).obj Y) (s.raw.obj v)}
    {f : X ⟶ Y} {a : u ⟶ v}
    (h : r.peer q ((audio s).map f) = s.raw.map a) :
    (basic r).Says (basic q) f ((listensAt s).map a) := by
  simp only [Says,run,basic,h,Iso.refl_hom,Iso.refl_inv]
  rfl

/-- Change actual endpoint. -/
def extend (e : x ≅ y) : Tape s X y :=
  ⟨r.obj,r.view,r.iso ≪≫ e⟩

lemma says_extend (e : x ≅ y) : r.Says (r.extend e) (𝟙 X) e.hom := by
  simp [Says,run,extend]

/-- Change sensor endpoint. -/
def shift (e : X ≅ Y) : Tape s Y x :=
  ⟨r.obj,r.view.along ((audio s).mapIso e),r.iso⟩

lemma says_shift (e : X ≅ Y) : r.Says (r.shift e) e.hom (𝟙 x) := by
  simp only [Says,run,shift]
  rw [show (audio s).map e.hom = ((audio s).mapIso e).hom from rfl, Viewer.peer_along,
    (reader s).map_id,Category.id_comp,Iso.inv_hom_id]

/-- Reindexed definitionally by equality of addresses. -/
def slide (e : X = Y) : Tape s Y x := e ▸ r

lemma says_slide (e : X = Y) : r.Says (r.slide e) (eqToHom e) (𝟙 x) := by
  subst Y
  exact r.says_id

end Tape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin
