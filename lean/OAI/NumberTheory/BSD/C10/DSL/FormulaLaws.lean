module
public import OAI.NumberTheory.BSD.C10.DSL.Formula
public import OAI.NumberTheory.BSD.C10.Sec.Coherent

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10

/-- Laws under the engine coherence hypothesis. -/
class FormulaLaws : Prop where
  /-- Semantics of exit image, using any compatible context. -/
  eval_exitMap {e : Engine} [e.Coherent] {E : e.P.External}
      {c d c' d' : Cfg} {p : Pack palette}
      {f : Face c d p} {f' : Face c' d' p} {g h}
      (sq : f.Sq f' g h) (x : Exit p) (t : Formula e d E) :
    (t.exitMap f x).eval g = (e.exitR f' x E).map (t.eval h)
  /-- Semantics of exit preimage. -/
  eval_exitComap {e : Engine} [e.Coherent] {E : e.P.External}
      {c d c' d' : Cfg} {p : Pack palette}
      {f : Face c d p} {f' : Face c' d' p} {g h}
      (sq : f.Sq f' g h) (x : Exit p) (t : Formula e c (E ⊗ₓ e.out x)) :
    (t.exitComap f x).eval h = (e.exitR f' x E).comap (t.eval g)

  /-- Naturality under relabeling. -/
  eval_iso {e : Engine} [e.Coherent] {E : e.P.External} {c d d' : Cfg}
      (t : Formula e c E) (g : c.Hom d) (i : d.Iso d') :
    t.eval (g.trans i.toHom) = (e.renameR i E).hom.map (t.eval g)
  /-- Naturality under block extension. -/
  eval_block {e : Engine} [e.Coherent] {E : e.P.External} {c d d' z : Cfg}
      (t : Formula e c E) (g : c.Hom d) (b : Block d d' z) :
    (e.splitR b E).hom.map (t.eval (g.trans b.toHom)) = t.eval g ⊗ₛₓ ⊤
  /-- Covariance under an exit of any parameter. -/
  eval_le_pullCut {e : Engine} [e.Coherent] {E : e.P.External}
      {c d d' : Cfg} {p : Pack palette}
      (t : Formula e c E) (g : c.Hom d) (f : Face d d' p) (x : Exit p) :
    t.eval (g.trans f.toHom) ≤ e.pullCut f x (t.eval g)

namespace Formula

export FormulaLaws (eval_exitMap eval_exitComap eval_iso eval_block eval_le_pullCut)

variable [FormulaLaws] {e : Engine} [e.Coherent] {E : e.P.External}
variable {c d c' d' : Cfg} {p : Pack palette}

section
variable {f : Face c d p} {f' : Face c' d' p} {g : c.Hom c'} {h : d.Hom d'}

theorem eval_exitPull (sq : f.Sq f' g h) (x : Exit p) (t : Formula e c E) :
    (t.exitPull f x).eval h = e.pullCut f' x (t.eval g) :=
  eval_exitComap sq x (t.cyl _)

theorem tr_exitMap (sq : f.Sq f' g h) (x : Exit p) (t : Formula e d E) :
    (t.exitMap f x).tr g = (t.tr h).exitMap f' x := by
  refine ext fun k => ?_
  obtain ⟨_,_,_,sq'⟩ := f'.exists_push k
  rw [eval_tr, eval_exitMap (sq.trans sq'), eval_exitMap sq', eval_tr]

theorem tr_exitComap (sq : f.Sq f' g h) (x : Exit p) (t : Formula e c (E ⊗ₓ e.out x)) :
    (t.exitComap f x).tr h = (t.tr g).exitComap f' x := by
  refine ext fun k => ?_
  obtain ⟨_,_,_,sq'⟩ := f'.exists_pull k
  rw [eval_tr, eval_exitComap (sq.trans sq'), eval_exitComap sq', eval_tr]

theorem tr_exitPull (sq : f.Sq f' g h) (x : Exit p) (t : Formula e c E) :
    (t.exitPull f x).tr h = (t.tr g).exitPull f' x :=
  tr_exitComap sq x (t.cyl _)

end

theorem eval_le_pull (t : Formula e c E) (g : c.Hom d) (f : Face d d' p) (x : Exit p) :
    (t.eval (g.trans f.toHom)).lim ≤ e.pull f x (t.eval g).lim :=
  External.Cut.lim_mono (t.eval_le_pullCut g f x)

theorem tr_le_exitPull (f : Face c d p) (x : Exit p) (t : Formula e c E) :
    t.tr f.toHom ≤ t.exitPull f x := by
  intro _ h
  obtain ⟨_,_,_,sq⟩ := f.exists_pull h
  rw [eval_tr, sq.comm, eval_exitPull sq]
  exact t.eval_le_pullCut _ _ _

/-- Induction on formulas in terms of the operations, under coherence. -/
theorem inductionOn {c : Cfg} {E : e.P.External}
    {motive : ∀ c E, Formula e c E → Prop}
    (t : Formula e c E)
    (top : ∀ c E, motive c E ⊤)
    (bot : ∀ c E, motive c E ⊥)
    (inf : ∀ c E t s, motive c E t → motive c E s → motive c E (t ⊓ s))
    (sup : ∀ c E t s, motive c E t → motive c E s → motive c E (t ⊔ s))
    (map : ∀ c E F (f : E ⟶ₓ F) t, motive c E t → motive c F (t.map f))
    (comap : ∀ c E F (f : E ⟶ₓ F) t, motive c F t → motive c E (t.comap f))
    (cyl : ∀ c E F t, motive c E t → motive c (E ⊗ₓ F) (t.cyl F))
    (exitMap : ∀ c d p E (f : Face c d p) (x : Exit p) t,
      motive d E t → motive c _ (t.exitMap f x))
    (exitComap : ∀ c d p E (f : Face c d p) (x : Exit p) t,
      motive c (E ⊗ₓ e.out x) t → motive d E (t.exitComap f x)) :
    motive c E t := by
  obtain ⟨t,v⟩ := t
  induction v with
  | top => exact top ..
  | bot => exact bot ..
  | inf _ _ ih ig => exact (without_expected_type inf _ _ _ _ ih ig)
  | sup _ _ ih ig => exact (without_expected_type sup _ _ _ _ ih ig)
  | map f _ ih => exact (without_expected_type map _ _ _ f _ ih)
  | comap f _ ih => exact (without_expected_type comap _ _ _ f _ ih)
  | cyl F _ ih => exact (without_expected_type cyl _ _ F _ ih)
  | exitMap f x spec v ih =>
    refine Eq.mp (congrArg (motive _ _) ?_) (exitMap _ _ _ _ f x _ ih)
    refine ext fun g => ?_
    obtain ⟨_,_,_,sq⟩ := f.exists_push g
    rw [eval_exitMap sq]
    exact (spec sq).symm
  | exitComap f x spec v ih =>
    refine Eq.mp (congrArg (motive _ _) ?_) (exitComap _ _ _ _ f x _ ih)
    refine ext fun g => ?_
    obtain ⟨_,_,_,sq⟩ := f.exists_pull g
    rw [eval_exitComap sq]
    exact (spec sq).symm

variable (f : Face c d p) (x : Exit p)

theorem exit_gc :
    GaloisConnection (exitMap (e := e) (E := E) f x) (exitComap f x) := by
  intro t s
  constructor
  · intro w _ h
    obtain ⟨_,f',g,sq⟩ := f.exists_pull h
    have a := w g
    rw [eval_exitMap sq] at a
    rw [eval_exitComap sq]
    exact fun i => (((e.exitR f' x E).fin i).gc _ _).mp (a i)
  · intro w _ g
    obtain ⟨_,f',h,sq⟩ := f.exists_push g
    have a := w h
    rw [eval_exitComap sq] at a
    rw [eval_exitMap sq]
    exact fun i => (((e.exitR f' x E).fin i).gc _ _).mpr (a i)

theorem exitMap_mono : Monotone (exitMap (e := e) (E := E) f x) :=
  (exit_gc f x).monotone_l

theorem exitComap_mono : Monotone (exitComap (e := e) (E := E) f x) :=
  (exit_gc f x).monotone_u

@[simp] theorem exitMap_bot :
    (⊥ : Formula e d E).exitMap f x = ⊥ := (exit_gc f x).l_bot

@[simp] theorem exitComap_top :
    exitComap (e := e) (E := E) f x ⊤ = ⊤ := (exit_gc f x).u_top

@[simp] theorem exitMap_sup (t s : Formula e d E) :
    (t ⊔ s).exitMap f x = t.exitMap f x ⊔ s.exitMap f x :=
  (exit_gc f x).l_sup

@[simp] theorem exitComap_inf (t s : Formula e c (E ⊗ₓ e.out x)) :
    (t ⊓ s).exitComap f x = t.exitComap f x ⊓ s.exitComap f x :=
  (exit_gc f x).u_inf

end Formula
end OAI.NumberTheory.BSD.C10
