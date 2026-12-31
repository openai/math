module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Green
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Exhibit
public import OAI.NumberTheory.Langlands.LatticeModifications.Light.Splice

/-! Frame extraction on a leafed garden. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Probe

open scoped Ac

-- Faster unification of the trace and functor projections
set_option backward.isDefEq.lazyProjDelta false

variable {σ : Type} {d : σ → ℕ} {G : Graph}

section lit
variable {C : DGCat.{0}} {M : Metal}
  (p : G.Obj → Line ℚ d → Prop) (v : G.Obj) (ok : Line ℚ d → Prop)

abbrev testView (j : Light C M d) : C.Obj ⥤ Line ℚ d ⥤ M.C.Obj :=
  j.h ⋙ (M.portrait d).view

def litGarden (j : Light C M d) (x : G.Rep C.Obj)
    {Z} (u : x.obj v ⟶ Z) : (Garden p v ok).Rep M.C.Obj :=
  grow p v ok (testView j) x u

end lit

section cuts
variable {H : Heart}

def cutGarden (R : Roll G (Line ℚ d) H.C)
    (p : G.Obj → Line ℚ d → Prop) (v : G.Obj) (ok : Line ℚ d → Prop)
    (k : ∀ t, Sb (R.obj v t)) :
    (Garden p v ok).Rep H.C :=
  sow p v ok R (fun t => (k t).proj)

variable {C : DGCat.{0}}
  {R : Roll G (Line ℚ d) H.C}
  {v : G.Obj} {ok : Line ℚ d → Prop} {k : ∀ t, Sb (R.obj v t)}
  {x : G.Rep C.Obj} {Z} {u : x.obj v ⟶ Z}

theorem frameOfGarden {Y : Mint H} {j : Light C Y.metal d}
    (i : litGarden R.live v ok j x u ≅
      (cutGarden (H := H) R R.live v ok k).post Y.up) :
    ∃ sq : Light.Frame j (R.post Y.up) x, On sq v u ok k := by
  exact bloom (testView j) Y.up (R := R) (k := fun t => (k t).proj) i

end cuts

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}}
  [∀ i, Stable (C i)] {K : BUP U C} {M : I → Metal}
  {j : ∀ i, Light (C i) (M i) d}
  {J : Light K.cat (Metal.pack U M) d}
  {v : G.Obj} (x : G.Rep K.pre.Obj) {Z} (u : x.obj v ⟶ Z)

theorem plant_issues :
    K.Issues (fun i => plantOne (x.post (K.eval i).h) v ((K.eval i).h.map u))
      (plantOne (x.post K.q.h) v (K.q.h.map u)) :=
  ⟨plantOne x v u,fun _ => ⟨plantPost _ _ _ _⟩,⟨plantPost _ _ _ _⟩⟩

theorem garden_issues (p : G.Obj → Line ℚ d → Prop) (ok : Line ℚ d → Prop)
    (spin : Light.Spin K j J) :
    (Metal.bup U M).Issues
      (fun i => litGarden p v ok (j i) (x.post (K.eval i).h) ((K.eval i).h.map u))
      (litGarden p v ok J (x.post K.q.h) (K.q.h.map u)) :=
  (spin.issues (plant_issues x u)).pre (plantStrip p v ok)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
