module
public import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Line
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Equation
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Basic

/-!
# Windows

A stable interval in a grid. The cut-down grid is a slice,
has left exact sequences from concatenation, and inherits
the grid laws.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize
open Sheet

variable {T : Tower} {C : Sheet} {D : GridDom} {R : Grid T C}
  {U V X Y : Face → HMat ℕ → C.Cut} {F G : Face} {A B : HMat ℕ} {e : Grid.Edge T}

structure Window (D : GridDom) (R : Grid T C) (U V : Face → HMat ℕ → C.Cut) : Prop where
  closed : D.Closed
  typed : R.Typed D
  lower : R.Stable D U
  upper : R.Stable D V
  le {F : Face} {A : HMat ℕ} : D.Node F → D.Valid A → U F A ≤ V F A

variable [C.Ab]

def pane (R : Grid T C) (U V : Face → HMat ℕ → C.Cut) (F : Face) (A : HMat ℕ) : C.Slice :=
  (R.X F A).slice (U F A) (V F A)

def light (R : Grid T C) (U V : Face → HMat ℕ → C.Cut) (F : Face) (A : HMat ℕ) : C.Cut :=
  (R.incl V F A).comap (U F A)

def window (R : Grid T C) (U V : Face → HMat ℕ → C.Cut) : Grid T C :=
  (R.sub V).quot (light R U V)

lemma valid_pane : (pane R U V F A).Valid := Ob.valid_slice ..

namespace Window
variable (w : Window D R U V)
include w

lemma lo (f : D.Node F) (a : D.Valid A) : (pane R U V F A).lo = U F A :=
  Ob.lo_slice (w.le f a) (w.upper.le f a)

lemma hi (f : D.Node F) (a : D.Valid A) : (pane R U V F A).hi = V F A :=
  Ob.hi_slice (w.upper.le f a)

lemma stable : (R.sub V).Stable D (light R U V) :=
  (w.upper.incl w.typed).comap w.closed (w.typed.sub V) w.lower

lemma laws [C.Linear KB] [T.BasicLaws] (h : R.Laws D) : (window R U V).Laws D :=
  (h.sub w.closed w.upper).quot w.closed w.stable

lemma over (d : D.Active e) :
    (pane R U V e.srcF e.srcA).Over (pane R U V e.tgtF e.tgtA)
      (R.arrow e) ((window R U V).arrow e) :=
  ⟨valid_pane, valid_pane, w.typed d, ((w.typed.sub _).quot _) d,
    (R.sub V).arrow e, (w.typed.sub V) d, ((w.upper.incl w.typed).comm d).symm,
    ((w.stable.proj (w.typed.sub V)).comm d).symm⟩

lemma edge (h : Sat.OnEdge D e F A G B) :
    (pane R U V F A).Over (pane R U V G B)
      (R.arrow e) ((window R U V).arrow e) := by
  rcases h with ⟨d,rfl,rfl,rfl,rfl⟩
  exact w.over d

private lemma hom (x : Window D R X Y)
    (l : ∀ ⦃F A⦄, D.Node F → D.Valid A → U F A ≤ X F A)
    (h : ∀ ⦃F A⦄, D.Node F → D.Valid A → V F A ≤ Y F A) :
    ∃ g, (window R U V).Hom D (window R X Y) g ∧
      ∀ ⦃F A⦄, D.Node F → D.Valid A →
        (pane R U V F A).Over (pane R X Y F A) (R.X F A).id (g F A) := by
  let g F A := (pane R U V F A).act (pane R X Y F A) (R.X F A).id
  have o ⦃F A⦄ (f : D.Node F) (a : D.Valid A) :
      (pane R U V F A).Over (pane R X Y F A) (R.X F A).id (g F A) :=
    (valid_pane.span_id valid_pane (by rfl)
      (by rw [w.lo f a,x.lo f a]; exact l f a)
      (by rw [w.hi f a,x.hi f a]; exact h f a)).over
  exact ⟨g, ⟨fun f a => (o f a).obj, fun d =>
    ((o d.tgtF (d.tgtA w.closed)).id_comp (w.over d)).unique
      ((x.over d).comp_id (o d.srcF d.srcA))⟩, o⟩

lemma left (x : Window D R V X) :
    Sat.Left D (window R U V) (window R U X) (window R V X) := by
  have y : Window D R U X := ⟨w.closed,w.typed,w.lower,x.upper,
    fun f a => (w.le f a).trans (x.le f a)⟩
  obtain ⟨i,hi,ii⟩ := w.hom y (fun _ _ _ _ => le_rfl) (fun _ _ => x.le)
  obtain ⟨j,hj,jj⟩ := y.hom x (fun _ _ => w.le) (fun _ _ _ _ => le_rfl)
  exact ⟨i,j,hi,hj,fun _ _ f a => ⟨(ii f a).mono_id (by rw [w.lo f a,y.lo f a]),
    (ii f a).exact (jj f a) (by rw [w.hi f a,x.lo f a])⟩⟩

lemma total (u : U = fun _ _ => ⊥) (v : V = fun F A => (R.X F A).full) :
    ∃ g, (window R U V).Iso D R g := by
  let g F A := (pane R U V F A).act (R.X F A).whole (R.X F A).id
  have p ⦃F A⦄ (f : D.Node F) (a : D.Valid A) :
      (pane R U V F A).Over (R.X F A).whole (R.X F A).id (g F A) ∧ (g F A).Iso := by
    obtain ⟨i,hi,ii⟩ := valid_pane.exists_over_iso (s := pane R U V F A)
      (R.X F A).valid_whole rfl (by rw [w.lo f a, u, Ob.lo_whole])
      (by rw [w.hi f a, v, Ob.hi_whole])
    have e : g F A = i := hi.act
    exact e.symm ▸ ⟨hi,ii⟩
  exact ⟨g, ⟨fun f a => (p f a).1.obj, fun d =>
    ((p d.tgtF (d.tgtA w.closed)).1.id_comp (w.over d)).unique
      ((Slice.over_whole (w.typed d)).comp_id (p d.srcF d.srcA).1)⟩,
    fun f a => (p f a).2⟩

end Window
end OAI.NumberTheory.BSD.RADCOM.C05.Realize
