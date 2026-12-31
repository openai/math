module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Basic
public import OAI.NumberTheory.Langlands.AF.InRoll
public import OAI.NumberTheory.Langlands.LatticeModifications.Feeds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Align

/-! Exhibiting a quotient along a roll. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications _root_.Filter Probe

open scoped Ac

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
  {L : Lab ι} {s : Lab.Stencil σ ι}
  {H : Heart} {C : DGCat.{0}} [Stable C]
  {p : (ι → ℂ) → Price C.triCat} {G : Graph} {g : G.Rep C.Obj}
  {R : Roll G (Line ℚ d) H.C} {v : G.Obj}
  {X : C.Obj} {u : g.obj v ⟶ X} {r : ℝ}
  {ok : Line ℚ d → Prop} {k : ∀ t, Sb (R.obj v t)}

def On {Y : Mint H} {j : Light C Y.metal d}
    (x : Light.Frame j (R.post Y.up) g)
    (v : G.Obj) (u : g.obj v ⟶ X) (ok : Line ℚ d → Prop) (k : ∀ t, Sb (R.obj v t)) :=
  ∀ t (h : R.live v t), ok t →
    Reads Y ((j.trace t).map u) (k t) (x.iso v t h)

def Exhibits (L : Lab ι) (s : Lab.Stencil σ ι) (p : (ι → ℂ) → Price C.triCat)
    (r : ℝ)
    (g : G.Rep C.Obj) (R : Roll G (Line ℚ d) H.C)
    (v : G.Obj) (u : g.obj v ⟶ X)
    (ok : Line ℚ d → Prop) (k : ∀ t, Sb (R.obj v t)) :=
  ∀ {Y : Mint H} {a}, Y.Good a → ∃ j, Light.Shines j L s p (r*a) ∧
    ∃ x : Light.Frame j (R.post Y.up) g, On x v u ok k

namespace Exhibits

theorem restrict {R' : Roll G (Line ℚ d) H.C}
    {ok' : Line ℚ d → Prop} {k' : ∀ t, Sb (R'.obj v t)}
    (e : Exhibits (H := H) L s p r g R v u ok k)
    (a : R.Match R')
    (h : ∀ t (l : R'.live v t), ok' t →
      ok t ∧ Mor.push (a.iso v t l).hom (k t) = k' t) :
    Exhibits (H := H) L s p r g R' v u ok' k' := by
  intro Y b y
  obtain ⟨j,sh,x,w⟩ := e y
  refine ⟨_,sh,x.usingMatch (a.post Y.up), fun t l ht => ?_⟩
  obtain ⟨o,b⟩ := h t l ht
  exact (w t (a.live l) o).change _ b

theorem post {J : Heart} {F : AF H.C J.C} {t : ℝ}
    (e : Exhibits (H := H) L s p r g R v u ok k)
    (f : F.Scales t) (pos : 0 < t) :
    Exhibits (H := J) L s p (r*t) g (R.post F.inRoll) v u ok (fun n => F.sub (k n)) := by
  intro Y b y
  obtain ⟨j,sh,x,w⟩ := e (y.pull f pos)
  rw [mul_assoc]
  exact ⟨j,sh,x, fun n l h => Reads.pull f.exact (w n l h)⟩

theorem pre {G' : Graph} (f : G'.Map G) {v : G'.Obj} {u : g.obj (f.obj v) ⟶ X}
    {k : ∀ t, Sb (R.obj (f.obj v) t)}
    (e : Exhibits (H := H) L s p r g R (f.obj v) u ok k) :
    Exhibits (H := H) L s p r (g.pre f) (R.pre f) v u ok k := by
  intro Y b y
  obtain ⟨j,sh,x,w⟩ := e y
  exact ⟨j,sh,x.fpre f,w⟩

end Exhibits
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
