module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Album

/-!
# Restricting a plate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open Press
variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {W : Stock K S}
variable {I Y : Type} {P : Plate K Y} (t : I → Y) {L : Type}

abbrev larger (i : Cell K I) : Cell K Y := ⟨t i.y,i.X⟩

abbrev slice (P : Plate K Y) : Plate K I :=
  ⟨fun i j => P.edge (larger t i) (larger t j)⟩

abbrev roots : (slice t P).graph.Map P.graph :=
  ⟨larger t,fun e => e⟩

abbrev buds (s : Staff W P) : Staff W (slice t P) :=
  ⟨fun i => s.emit (t i),fun k {_ _} e => s.move k e,fun A {_ _} e => s.lay A e⟩

abbrev leaves (p : Print W P L) : Print W (slice t P) L :=
  ⟨p.page ∘ t,fun e => p.stroke e⟩

abbrev shade {tick} {p : Print W P L} (w : p.Clock tick) :
    (leaves t p).Clock tick :=
  ⟨fun i => w.line (t i)⟩

lemma graceful [Preorder L] {p : Print W P L} {s : Staff W P} (h : s.Clear p) :
    (buds t s).Clear (leaves t p) :=
  ⟨fun i => h.emit (t i),fun k {_ _} e => h.move k e,fun A {_ _} e => h.lay A e⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
