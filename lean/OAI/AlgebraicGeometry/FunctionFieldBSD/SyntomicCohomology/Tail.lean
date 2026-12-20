module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.Probes
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.QSquare
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Window
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.Condition

/-!
# Boundary conditions for comparison

Explicit hypotheses, at fixed precision n and depth j, on the extension
over deep points. Here M coordinates in the top row use depth j;
on the bottom row (forming the logarithmic differentials), depth j/2.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence La Crystal Function

variable {p : ℕ} [Fact p.Prime] {A : AGp (Sp (G p))} {U : A.UVE}
  {m : Model p (rGW p) U}

def mtail (m : Model p (rGW p) U) (n j : ℕ) :
    AddSubgroup (m.Idx → ModPower p (Lc p) n) where
  carrier := {x | ∀ i, x i ∈ ltail p n j}
  zero_mem' _ := AddSubgroup.zero_mem _
  add_mem' hx hy i := AddSubgroup.add_mem _ (hx i) (hy i)
  neg_mem' hx i := AddSubgroup.neg_mem _ (hx i)

lemma mem_mtail {n j : ℕ} {x} : x ∈ mtail m n j ↔ ∀ i, x i ∈ ltail p n j := Iff.rfl

variable (c : Package m)

structure TailSide (v : Bool) (deep : AddSubgroup (A.pt (Sel.tipg p v))) (n j : ℕ) where
  bot_bij : Set.BijOn (c.botBar (localProbe p v) n) (mtail m n (j/2)) (mtail m n (j/2))
  B : AddSubgroup (c.Qbar (localProbe p v) n)
  φ_mem {q} : q ∈ B → c.mapBar n (localφ p v) q ∈ B
  ins_mem {x} : c.insBar (localProbe p v) n x ∈ B ↔ x ∈ mtail m n j
  point_mem {q} : q ∈ B → c.pointBar (localProbe p v) n q ∈ deep
  point_surj : Set.SurjOn (c.pointBar (localProbe p v) n) B deep
  θ_mem {q} : q ∈ B → c.θbar (localProbe p v) n q ∈ mtail m n (j/2)
  d_mem {q} : q ∈ B → c.dbar (localProbe p v) n q ∈ mtail m n j
  d_surj : Set.SurjOn (c.dbar (localProbe p v) n) B (mtail m n j)
  d_exact {q} : q ∈ B → c.dbar (localProbe p v) n q = 0 →
    ∃ a ∈ deep, c.liftP (localProbe p v) n a = q

def Tail (d : Sel.Condition A) (n j : ℕ) : Prop :=
  ∀ v, Nonempty (TailSide c v (d.geo v) n j)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn
