module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Boarding
public import OAI.NumberTheory.Langlands.DG.Control

/-!
# Booking a claim at generators

The comparison needed at raw inputs in Boarding reduces further to
separate existence assertions at generators, given that expected
receipts have separating property and negative-Ext vanishing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory DG Carousel DG.Brand LatticeModifications.Cache

variable {M C : Type} [SmallCategory C]

def Sole {M C : Type} [SmallCategory C] (a b : Row M C) : Prop :=
  ∀ f g : a ⟶ b, f.src = g.src → f = g

lemma Sole.left {a b c : Row M C} (h : Sole a b) (e : a ≅ c) :
    Sole c b :=
  fun f g t => (cancel_epi e.hom).mp (h _ _ (by simp [t]))

variable {B X Y : DGCat.{0}} {s : Type} [SmallCategory s]

structure Crisp (l : Nick M X Y) (b : s → X.Obj) : Prop where
  sole (x y : s) : Sole (l.eval (b x)) (l.eval (b y))
  neg (x y : s) : Row.Across Y.NoNeg (l.eval (b x)) (l.eval (b y))

omit [SmallCategory s] in
lemma Crisp.pre {l : Nick M X Y} {b : s → B.Obj} (i : Enh B X)
    (h : Crisp l (i.ob ∘ b)) : Crisp (l.pre i) b where
  sole x y := by rw [Nick.eval_pre, Nick.eval_pre]; exact h.sole x y
  neg x y := by rw [Nick.eval_pre, Nick.eval_pre]; exact h.neg x y

variable [Stable Y]

lemma book {a l : Nick M X Y} {w} {b : s ⥤ X.Obj} (t : Control X Y b)
    (h : Crisp l b.obj)
    (f : Fits w a.src l.src)
    (p : ∀ x, PaySrc (a.eval (b.obj x)) (l.eval (b.obj x)) (vertex (b.obj x) w)) :
    PaySrc a l w := by
  obtain ⟨e,rfl⟩ := f
  choose d v using p
  have leg x : (d x).hom.src = atV e.hom (b.obj x) :=
    congrArg Iso.hom (Brand.injective ((v x).trans (sig_vertex _ e).symm))
  obtain ⟨u,eu⟩ := t.lift_app (F := a.tgt) (G := l.tgt)
    (fun x y => (h.neg x y).2.2.of_iso (Row.tgtIso (d x)).symm (Iso.refl _))
    (fun x => (d x).hom.tgt) (fun {x y} g => congrArg Row.Hom.tgt
      ((h.sole x y).left (d x).symm
        (a.evalMap (b.map g) ≫ (d y).hom)
        ((d x).hom ≫ l.evalMap (b.map g))
        (by rw [Row.comp_src, Row.comp_src, leg, leg]; exact atV_nat e.hom (b.map g))))
  have := t.reflects u (fun x => by rw [eu]; infer_instance)
  refine ⟨Row.isoMk e (asIso u) (fun m => t.ext
    (fun x y => (h.neg x y).1.2.of_iso (Row.srcIso (d x)).symm (Iso.refl _)) ?_),rfl⟩
  intro x
  rw [atV_comp, atV_comp, asIso_hom, eu, ← leg]
  exact (d x).hom.comm m

variable {R K : DGCat.{0}}

/-- Independent axis requirement. A raw column is playable.
And on playing it (with any extension comparison), the expected claim holds. -/
structure Axis (P : Price Y.triCat)
    (S : Diag seq R → Prop) (j : Enh R K) (k : Row M K.Obj)
    (q : R.Obj) (f : Enh R Y) (l : Row M Y.Obj) (u : Brand Y.Obj) : Prop where
  ready : ReadyRaw P S j f
  paid {g : Enh K Y} (h : Fill P S j g)
      {w} (e : Fits w (g.comp j) f) :
    PaySrc (k.map g.h) l (vertex q w * u)

variable {P : Price Y.triCat}
    {S : Diag seq R → Prop} {j : Enh R K}
    {T : Diag seq B → Prop} {i : Enh B X}
    {F : Act R X Y}

/-- Generation by objects. -/
def Spans {s : Type} [Stable B] (a : s → B.Obj) : Prop :=
  ∀ d, B.triCat.Stable d → (∀ x, d (a x)) → ∀ x, d x

omit [Stable Y] in
lemma vertex_column (w : Brand (Act K X Y)) (q x) :
    vertex q (column x w) = vertex x (vertex q w) := by
  rw [column, vertex_post, push_vert]

theorem board_axis [Stable K] [Stable X] [Stable B]
    {k : Row M K.Obj} {l : Nick M X Y} {q : R.Obj} {u}
    (r : Route S j)
    (source : k.src = j.ob q)
    (gen : Board j k.tgt)
    (t : Route T i) (a : Arrive T i) (c : P.DirectComplete)
    (f : FullInc P T i F)
    (b : Row.Both (Fill P T i) l)
    (latch : Fits u (F.ob q) l.src)
    {seeds : s ⥤ B.Obj}
    (spans : Spans seeds.obj)
    (control : Control B Y seeds)
    (crisp : Crisp l (i.ob ∘ seeds.obj))
    (axis : ∀ x, Axis P S j k q (col F (i.ob (seeds.obj x)))
      (l.eval (i.ob (seeds.obj x))) (vertex (i.ob (seeds.obj x)) u)) :
    ∃ G w, FullRun P S j G ∧ FullInc P T i G ∧
      Fits w (G.comp j) F ∧ PaySrc (charge G k) l (vertex q w * u) := by
  have s : ∀ x, ReadyRaw P S j (col (pull i F) x) := by
    simp only [← ob_turn]
    refine spans _ ((stable_readyRaw ..).comap (turn (pull i F)).exact) (fun x => ?_)
    rw [ob_turn, col_pull]
    exact (axis x).ready
  obtain ⟨H,v,h,e⟩ := play r c s
  refine board source gen t a c f b latch h e (book control (crisp.pre i) ?_ ?_)
  · change Fits _ (H.ob k.src) _
    rw [source]
    exact (e.vertex q).trans (latch.pre i)
  · intro x
    have z := fits_column e (seeds.obj x)
    rw [col_comp, col_pull] at z
    rw [← charge_col, Nick.eval_pre, map_mul, vertex_pre, ← vertex_column]
    exact (axis x).paid (h _) z

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
