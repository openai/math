module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.SignalCell
public import OAI.NumberTheory.Langlands.LatticeModifications.Narrow

/-! An exhibiting sensor with high readings. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Lab Probe _root_.Filter

open scoped Ac

variable {σ : Type} {d : σ → ℕ} {G : Graph}

variable [Fintype σ] {ι : Type} {L : Lab ι} {H : Heart}

structure BrightRow (V : Venue L) (s : Stencil σ ι) (r : ℝ)
    (x : G.Rep V.C.Obj) (R : Roll G (Line ℚ d) H.C)
    (v : G.Obj) {Z} (u : x.obj v ⟶ Z)
    (good : Line ℚ d → Prop) (k : ∀ t, Sb (R.obj v t)) : Prop where
  ex : Exhibits (H := H) L s V.P.price r x R v u good k
  high : ∀ᶠ t in probeHigh d, R.live v t ∧ good t

variable {V : Venue L} {s : Stencil σ ι} {r : ℝ}
    {x : G.Rep V.C.Obj} {R : Roll G (Line ℚ d) H.C}
    {v : G.Obj} {Z} {u : x.obj v ⟶ Z}
    {good : Line ℚ d → Prop} {k : ∀ t, Sb (R.obj v t)}

theorem BrightRow.light (br : BrightRow (H := H) V s r x R v u good k)
    {Y : Mint H} (m : Y.Good 1) :
    ∃ j, Light.Shines j L s V.P.price r ∧
      Receives (Y := Y) j R x v u good k ∧ Light.Lit j Z := by
  obtain ⟨j,sh,sq,h⟩ := br.ex m
  rw [mul_one] at sh
  refine ⟨j,sh,⟨sq,h⟩,?_⟩
  refine (eventually_map.mp br.high).mono fun t ht => ?_
  obtain ⟨i,_⟩ := h _ ht.1 ht.2
  have ok (A : H.C) : Y.metal.ok (Y.up.obj A) := (Y.lift A).2
  exact (ok _).iso i

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
