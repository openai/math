module

public import OAI.NumberTheory.BSD.C02.Landing.Sample
public import OAI.NumberTheory.BSD.C02.Compare.Path
public import OAI.NumberTheory.BSD.C02.Assign.Core

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02
open HeckeWeil.Ent

variable {B : Bench}

structure Recording (R : Run B) (P : Album B)
    (d : B.F.Pl → Diorama B.size.ent)
    (goals : Set (Set (Request d))) where
  anchor (A : Reg B.size.ent) : Duo B (B.grid.label A)
  anchor_play (A) : P.plays (anchor A) 0
  chosen (g : goals) : Request d
  mem (g : goals) : chosen g ∈ g.val
  X (g : goals) : Duo B (B.grid.label (chosen g).lab)
  X_play (g : goals) : P.plays (X g) (chosen g).price
  lineage {v l I} (T : Trial R v l I) {C} (c : Coda T.cv C) :
    Sample.Lineage B (c.W.toRowWeb.pull T.time) l
      (fun A t => T.path c (anchor A) (l.val * t))
  records {v l I} (T : Trial R v l I) {C} (c : Coda T.cv C) :
    ∃ a : Sample.Picture B (c.W.toRowWeb.pull T.time) (d v),
      Sample.Accurate B (c.W.toRowWeb.pull T.time) l
        (fun A t => T.path c (anchor A) (l.val * t)) a ∧
      ∀ g, Sample.Answer B (c.W.toRowWeb.pull T.time) l (chosen g) v a
        (fun t => T.path c (X g) (l.val * t))

end OAI.NumberTheory.BSD.C02
