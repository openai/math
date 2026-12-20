module

public import OAI.NumberTheory.BSD.C02.Compare.Canvas
public import OAI.NumberTheory.BSD.C02.Sync.Mesh
public import OAI.NumberTheory.BSD.C02.Transfer.Coda
public import OAI.NumberTheory.BSD.C02.Assign.Core

/-!
# Local recovered spaces over the synchronization mesh

We package a collection of trials (indices mapping to a run), one per
sample, each with its chosen local result. We also read off the row web of
each trial: along the map from indices to times, pull back rows, obtaining
a family of webs on a common shape category.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

open scoped RankCircuits

variable {B : Bench}

abbrev Sync.Mesh.gear (M : Sync.Mesh B.wt) (n : ℕ) : Gear := ⟨M.scale n, M.spos n⟩

structure Shoe (R : Run B) (D : Catalog Arena2) where
  mesh : Sync.Mesh B.wt
  idx : mesh.Ω → Type 1
  trial : (ω : mesh.Ω) → Trial R ω.2.1 (mesh.gear ω.1) (idx ω)
  coda : (ω : mesh.Ω) → Coda (trial ω).cv D

variable {R : Run B} {D : Catalog Arena2}

abbrev Trial.web {v : B.V} {l : Gear} {I : Type 1} (T : Trial R v l I)
    (c : Coda T.cv D) : RowWeb Time D :=
  c.W.toRowWeb.pull T.time

abbrev Shoe.web (s : Shoe R D) (ω : s.mesh.Ω) : RowWeb Time D :=
  (s.trial ω).web (s.coda ω)

end OAI.NumberTheory.BSD.C02
