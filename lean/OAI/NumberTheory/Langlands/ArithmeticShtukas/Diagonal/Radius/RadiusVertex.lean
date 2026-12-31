module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling
public import OAI.NumberTheory.Langlands.Cyc.Vertex

/-!
# Radius vertex
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

variable {p : ℕ} [Fact p.Prime] {b : Cyc.K p} {q r : ℝ}

theorem Radius.of_vertex (x : Cyc.Vertex b q) : Radius b q x.r :=
  ⟨x.good, x.deep, x.pos, x.small, x.contact_iff⟩

def Radius.vertex (h : Radius b q r) : Cyc.Vertex b q :=
  ⟨h.good, h.deep, r, h.pos, h.small, h.contact_iff⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
