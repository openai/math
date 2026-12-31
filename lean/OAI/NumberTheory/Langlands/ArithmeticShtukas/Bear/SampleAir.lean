module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Roots
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Bundle
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.BookUtil

/-! Sampling a sensor. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

open Tide Probe Lab _root_.Filter
open scoped Ac

private theorem pre {ι σ : Type} [Fintype σ] {d : σ → ℕ} {G G' : Graph} {L : Lab ι}
    {H : Heart} {V : Venue L} {s : Stencil σ ι} {r : ℝ}
    {x : G.Rep V.C.Obj} {R : Roll G (Line ℚ d) H.C}
    (f : G'.Map G) (v : G'.Obj) {Z} {u : x.obj (f.obj v) ⟶ Z}
    {g : Line ℚ d → Prop} {k : ∀ t, Sb (R.obj (f.obj v) t)}
    (h : BrightRow (H := H) V s r x R (f.obj v) u g k) :
    BrightRow (H := H) V s r (x.pre f) (R.pre f) v u g k :=
  ⟨Exhibits.pre f h.ex,h.high⟩

-- Hint to unfold projection aliases promptly.
set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {U : UFrame I} {S : Theme I} {x : Years K S}
variable {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records} {c : Seal.Mode}
variable {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
variable {π : (W.bind V).Reindex U}
variable {Z : Type} {wide : Qty → Prop}
variable {R : Recipe U (x.lamp m) Z} {R' : ∀ j, Recipe (V j) (rowLamp π x m j) Z} {z : Z}

variable [CanvasLaw] [CastLaw] [ZenithLaw] [Forge.DialLaw]
variable {X} {u : Arch.W x U c F m ⟶ X}
variable {X' : ∀ j, ((rowYears π x j).venue (V j) c F (rowRecords π m j)).C.Obj}
  {u' : ∀ j, Arch.W (rowYears π x j) (V j) c F (rowRecords π m j) ⟶ X' j}

private theorem bright (g : x.Grown U p s F m) (b : Broad F wide)
    (h : Bears x U c F m wide R z (Arch.vertex x U F m) u)
    {a} (eq : x.anchor p s F m = a) :
    BrightRow (H := (tower x U F m).heart) (x.venue U c F m) (F.window F) 1 (showSeed x U c F m)
      (a.roll (program x U F m)) (Arch.vertex x U F m) u
      (far x U F m wide a (Arch.vertex x U F m)) (cut x U F m R z a (Arch.vertex x U F m)) :=
  by
    subst a
    let prod := (ZenithLaw.polished g.choose_spec).toProduction
    let cal := g.choose_spec.anchor.calibrated
    exact ⟨Bears.sweeps_reset (a := x.anchor p s F m) h prod cal,
      b.eventually (a := x.anchor p s F m) cal F.window_enters prod _⟩

theorem sample_air [Bare.Hand] [EdenLaw] [SealLaw] [PackLaw] [PileLaw] [Test.RFLaw]
    (h : x.Choir π p s F m) (q : Years.GlassTruss x π m) (b : Broad F wide)
    (cross : SampleCross π x F m (fun w ws => wide w ∧ ws = fun _ => w) R R')
    (one : Bears x U c F m wide R z (Arch.vertex x U F m) u)
    (rest : ∀ᶠ j in W.f, Bears _ _ c F _ wide (R' j) z (stool π x F m j) (u' j))
    (peg : Arch.SamplePeg x π c F m) :
    ∃ B, ∃ v : peg.seat ⟶ B,
      Align (((bareDepot K c).scan x π F m).h.map u)
        ((x.repeatBook π F m c).bup.q.h.map v) peg.iso ∧
      (∀ j, Align (((x.repeatBook π F m c).bup.eval j).h.map v)
        (u' j) (peg.rowIso j)) := by
  have := h.ci
  let A := fun j => (rowYears π x j).venue (V j) c F (rowRecords π m j)
  let f := (x.clips π F m).forget F.plainHead.eff
  have v := h.full.choose_spec.anchor
  have prod := (ZenithLaw.polished h.full.choose_spec).toProduction
  have vb : ∀ᶠ j in W.f, (A j).P.Bench (F.light s) :=
    h.rows.mono fun _ g => (ZenithLaw.polished g.choose_spec).toProduction.valid.bench c
  refine sample (A := x.scene U F m) (c := c) (V := A)
    (w := h.panes q v) (a := clipOK x π F m) (v := Arch.clip x π F m)
    (F := (bareDepot K c).scan x π F m)
    (f := f) (u := u) (rate := 1) (y := x.clipRows π F m c) (u' := u')
    q.scales (roots h q v h.anchorRows cross z)
    (fun w => v.high prod.toStocked F.window_enters (f.obj w))
    vb F.window_covers tendsto_const_nhds ?_ ?_ prod.valid.ready (h.refuge c).resolves ?_
    peg.pre peg.out.symm peg.rows
  · have j := bright h.full b one rfl
    exact pre f (Arch.clip x π F m) j
  · filter_upwards [h.rows,rest] with j g be
    exact bright g b (u := u' j) (R := R' j) (z := z) be
      (Years.anchor_pull (p := p) (m := m) (slice π j))
  · intro z hz
    have st : (x.repeatBook π F m c).Stock (F.light s) := Catalog.family_stock vb
    have bn := st.inPrint.bench
    exact (h.recorded q c).sampled.toPassport.shows (prod.valid.bench _) bn hz (.self hz)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
