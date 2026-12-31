module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Petals

/-! Harvest a sensor lift with aligned row readings. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Probe _root_.Filter Lab

open scoped Ac

-- Eager projections cheaper on packed contexts
set_option backward.isDefEq.lazyProjDelta false

variable {σ : Type} {d : σ → ℕ} {G : Graph}

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] {J : Heart} {H : I → Heart}
  {E : AF J.C (Heart.step U H).C}
  {S : I → Graph} {h : ∀ i, G.Dap (S i)}
  {R : Roll G (Line ℚ d) J.C}
  {r : ∀ i, Roll (S i) (Line ℚ d) (H i).C}
  {W : ∀ i, Roll G (Line ℚ d) (H i).C}

variable {C : I → DGCat.{0}}
  {v : G.Obj} {ok : Line ℚ d → Prop} {k : ∀ t, Sb (R.obj v t)}
  {Y : ∀ i, Mint (H i)} {L : Mint.Pile U Y}
  {j : ∀ i, Light (C i) (Y i).metal d}

variable {w : Fenestration U E h R r W}
  {a : ∀ i, (h i).ok v}
  {good : I → Line ℚ d → Prop}
  {kr : ∀ i t, Sb ((r i).obj ((h i).obj v (a i)) t)}
  {y : ∀ i, (S i).Rep (C i).Obj}
  {Z' : ∀ i, (C i).Obj} {u' : ∀ i, (y i).obj ((h i).obj v (a i)) ⟶ Z' i}

variable [∀ i, Stable (C i)] {K : BUP U C} {f : Light K.cat (Mint.pileMetal U Y) d}

theorem Budding.harvest [Fintype σ] [PackLaw] [U.CI]
    (bud : Budding w v ok k a good kr)
    (high : ∀ᶠ t in probeHigh d, R.live v t ∧ ok t)
    (val : L.Valid)
    (x : G.Rep K.pre.Obj) (g : ∀ i, (h i).Gloss (x.post (K.eval i).h) (y i))
    (spin : Light.Spin K j f)
    (rows : ∀ᶠ i in U.f, Receives (Y := Y i) (j i) (r i) (y i) _ (u' i) (good i) (kr i))
    (bulk : (Metal.panel U (fun i => (Y i).metal) d).Bulk (fun i => (j i).obj (Z' i)) →
      K.Bulk Z') :
    ∃ Z : K.pre.Obj, ∃ u : x.obj v ⟶ Z,
      (∀ i, Align ((K.eval i).h.map u) (u' i) ((g i).iso v (a i))) ∧
      Receives (Y := L.mint.pull E) f R (x.post K.q.h) v (K.q.h.map u) ok k := by
  let s i := ((g i).iso v (a i)).hom ≫ u' i
  have p (i) : Align (s i) (u' i) ((g i).iso v (a i)) :=
    ⟨Iso.refl _,Category.comp_id _⟩
  let Z : K.pre.Obj := ⟨Z',bulk ((bud.petals val g p rows).bulk high)⟩
  let u : x.obj v ⟶ Z := K.hom s
  have q (i) : Align ((K.eval i).h.map u) (u' i) ((g i).iso v (a i)) := by
    erw [K.eval_hom]
    exact p i
  exact ⟨Z,u,q, Petals.receives spin x u (bud.petals val g q rows)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
