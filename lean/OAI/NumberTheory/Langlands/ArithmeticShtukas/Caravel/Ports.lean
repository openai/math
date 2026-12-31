module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Alarm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Shield

/-! # The row-local tests -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

open DG PIT Bench Filter Confluence Topology

namespace Plan

/-- A mooring point at port. -/
abbrev bollard (x : Plan s) (d) (X : s.D.N) : thread x.y (x.port d).waters :=
  ⟨fun _ => s.D.R.stored.into X, _, .of_forall fun _ => le_rfl⟩

abbrev slot (x : Plan s) (i : x.tide.Rows) := x.width i.2.1

namespace Cargo
variable {x : Plan s} (A B : x.Cargo)

abbrev here (i) := x.bollard (x.slot i) (s.root (A.X i.1))

abbrev Line := Thread.Arr A.late B.late

abbrev piece (g : A.Line B) (i) : Thread.Arr (A.here i) (B.here i) :=
  fun j => g (x.tide.sampler ⟨i, j⟩)

abbrev Hold (g : A.Line B) (i) :=
  Thread.Supported (x.port (x.slot i)).portside (A.piece B g i)

omit [Serre.Available] in
theorem hold_ae (g : A.Line B) (h : Thread.Supported x.late.portside g) :
    ∀ᶠ i in x.tide.rows.f, A.Hold B g i := h

end Cargo
end Plan

namespace Chart

variable {x : Plan s} {z : Chart x} {a : x.Flag}

def Clearance (l : z.Live a) : Prop :=
  ∀ d X, (z.port d).price.High (-(1 / 8)) ((l.port d).obj (x.bollard d X))

structure Cast (l : z.Live a) (B : x.Cargo) where
  stop : ∀ i, (z.row i).C.Obj
  narrow : ∀ i, (z.row i).price.Ioc (-(1 / 8)) (1 / 8) (stop i)
  test : ∀ i, (l.row i).obj (B.here i) ⟶ stop i

variable (q : Budget) (f : z.Fees)
  (l : z.Live a)
  (B : x.Cargo) {Z : z.late.C.Obj} (t : l.late.obj B.late ⟶ Z)

open Energy

abbrev Challenge (P : x.Cargo) (g k : P.Line B) (hg hk) :=
  Conflict q.lo q.hi q.δ q.α
    (screen z.late.price f.late (l.late.map _ _ g hg ≫ t))
    (screen z.late.price f.late (l.late.map _ _ k hk ≫ t))

variable {l B}

abbrev Cast.pull (c : Cast l B) (P : x.Cargo) (g : P.Line B) (i)
    (h : P.Hold B g i) :=
  (l.row i).map _ _ (P.piece B g i) h ≫ c.test i

abbrev Protected (c : Cast l B) (P : x.Cargo) (g k : P.Line B)
    (e : x.tide.Rows → ℝ) :=
  ∀ᶠ i in x.tide.rows.f, ∀ u v,
    Shield (z.row i).price (f.row i) q.M q.α (e i)
      (c.pull P g i u) (c.pull P k i v)

variable {r : Thread.Coast x.late.waters}

def Net (hr : Reserve x.late x.tide.late r) (c : Cast l B) : Prop :=
  ∀ (P : x.Cargo) (g k : P.Line B) (hg : Thread.Supported r g) (hk : Thread.Supported r k),
    Challenge q f l B t P g k (hr.inlet.support hg) (hr.inlet.support hk) →
    ∀ e, Tendsto e x.tide.rows.f (𝓝 0) → ¬ Protected q f c P g k e

end Chart
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
