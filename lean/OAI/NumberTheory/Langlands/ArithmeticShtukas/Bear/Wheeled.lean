module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Sounds
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Punch

/-! Sparse ruler plates at any calibrated stamp. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records)
variable {Z : Type}

open Lab Probe
open scoped Ac
variable {x U c F m} {σ : Type} [Fintype σ] {d : σ → ℕ}
  {s : Stencil σ F} {G : Graph} {r r' : ℝ} {wide : Qty → Prop}
variable {X : Punch (program x U F m) G (Line ℚ d)}
variable {a b : Stamp (x.machine m)} {R : Recipe U (x.lamp m) Z} {z : Z}

abbrev Tested (X : Punch (program x U F m) G (Line ℚ d))
    (a : Stamp (x.machine m)) (s : Stencil σ F) (r : ℝ) :=
  (X.abacus a).Valid (program x U F m) s r X.seeds

abbrev buoyant (a : Stamp (x.machine m)) (h : X.Dot) :=
  let p := h.plate a
  ∃ c, Swell (x.machine m) (m.station U F) p.tag.width p.box p.tag.year a.mark c

abbrev Live (a : Stamp (x.machine m)) (h : X.Dot) := (X.roll a).live h.i h.t

structure Steam (x : Years K S) (U : UFrame I) (F : Face) (m : S.Records) : Prop where
  production : ∃ n, (program x U F m).Production F.cone n
  full (i) : (x.lamp m i).Full
  rich (i) : (x.lamp m i).eye.Rich
  fits {q y p k c} :
    Swell (x.machine m) (m.station U F) q p y k c →
    (plank U (x.lamp m)).ok (glow (x.lamp m) p)

theorem Steam.buoyant (u : Steam x U F m)
    (t : Tested X a s r) (h : X.Dot) (l : Live a h) : buoyant a h :=
  swell u.production.choose_spec t.calibrated.accepts t.toPlaced h.i l

theorem Steam.ok (u : Steam x U F m) (t : Tested X a s r) (h : X.Dot) (l : Live a h) :
    (plank U (x.lamp m)).ok ((x.viewer m).obj (h.plate a).box) :=
  u.fits (u.buoyant t h l).choose_spec

abbrev ProbeAt (X : Punch (program x U F m) G (Line ℚ d)) (c : Seal.Mode)
    (s : Stencil σ F) (a : Stamp (x.machine m)) (r : ℝ)
    (wide : Qty → Prop) (R : Recipe U (x.lamp m) Z) (z : Z)
    (v : G.Obj) {J} (j : (showSeed x U c F m).obj (X.seeds.obj v) ⟶ J) :=
  Probed x U c F m wide R z s r (X.abacus a) X.seeds v j

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
