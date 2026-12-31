module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Stand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Expand
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Receiver

/-!
# Receiver at the last slot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

namespace Crown

variable {p} (c : Crown p r d)

abbrev see (m : S.Move) (t : Probe.Line ℚ d) : c.cup.C.Obj ⥤ (Db p.Z.C).Obj :=
  c.γ.c.h ⋙ (vert (Db p.Z.C) (Probe.corner d t.level)).enh.h ⋙ (expand p m).stir.h

abbrev receiver (b : Stand c.cup.C.triCat) (m : S.Move) (pixel : ℚ → Probe.Line ℚ d) :
    Camera.Receiver b.slot :=
  ⟨(Db p.Z.C).triCat, gold p, fun u => c.see m (pixel u)⟩

end Crown

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
