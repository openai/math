module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Pier

/-!
# Action hall of a packet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Fleet

variable (q : Fleet) (w : Height)

@[instance_reducible]
def plate (X : q.N) (g : PIT.Grade) : q.Dish w where
  X := X ⊗ₒ q.coeff g
  d := (q.plateD w X g).obj
  chartD := (q.plateD w X g).q
  a i := (q.plateA w X g i).obj
  chartA i := (q.plateA w X g i).q

section

variable (a : q.PP)

abbrev setting (j : a.idx) := q.plate w (a.term j).aux (a.term j).g

@[instance_reducible]
def pier : Boat.Pier (q.setting w a) where
  d := a.sum q.gearD (q.D.eye w).eval
  a i := (q.pA a i).sum (q.gearA i) (q.A.eye w).eval

abbrev table := (q.pier w a).gather
abbrev tableD := (q.table w a).dishD
abbrev tableA := (q.table w a).dishA

/-- Common packet wire. -/
abbrev mast :=
  (q.stack (fun j => (a.term j).aux ⊗ₒ q.coeff (a.term j).g)).obj

/-- BP for the mess hall. -/
abbrev racks := (q.pier w a).bp

abbrev Hall := q.ev w (q.mast a)

end

variable {a b : q.PP}

def action (c : q.EMat w a b) : Mor (q.Hall w a) (q.Hall w b) :=
  (q.racks w a).blockMap (q.racks w b) (fun k j => (c.at j k).eval)

lemma action_cell (c : q.EMat w a b) (j k) :
    (q.racks w a).incl j ≫ₐ q.action w c ≫ₐ (q.racks w b).proj k =
      (c.at j k).eval :=
  (q.racks w a).blockMap_cell _ _ j k

omit [Wires.ExtensionKit] in
private lemma cell {B : Bench} {r : Graded B.N PIT.Grade} {a b : Pkt B.N PIT.Grade}
    {H : Heart} (e : B.Eye H) (f : Mat r B.A a b) (j k) :
    (a.sum r e.eval).incl j ≫ₐ e.map f.eval ≫ₐ (b.sum r e.eval).proj k =
      e.map (f.at j k).eval := by
  rw [← f.eval_cell, e.map_seq, e.map_seq]
  rfl

variable {q w} {X Y : q.N} {g h k : PIT.Grade}

lemma LiftD.reads {f : q.DCar g X Y} {c : q.ECar w g X Y}
    (p : q.LiftD w f c) (e : h + g = k) :
    (q.plate w X h).ReadsD (q.plate w Y k)
      ((q.D.eye w).map (f.act e)) (c.act e) := by
  obtain ⟨_,r,s⟩ := p
  exact ⟨_,s.act e,r.square _ e⟩

lemma LiftDM.reads {f : q.DMat a b} {c : q.EMat w a b}
    (p : q.LiftDM w f c) :
    (q.table w a).ReadsD (q.table w b)
      ((q.D.eye w).map f.eval) (q.action w c) := by
  apply Boat.Pier.cellD
  intro j k
  erw [cell, q.action_cell]
  exact (p j k).reads _

lemma LiftA.reads {f : q.ACar g X Y} {c : q.ECar w g X Y}
    (p : q.LiftA w f c) (e : h + g = k) :
    (q.plate w X h).ReadsA (q.plate w Y k)
      (fun i => (q.A.eye w).map ((f i).act e)) (c.act e) := by
  obtain ⟨_,r,s⟩ := p
  exact ⟨_,s.act e,fun i => (r i).square _ e⟩

lemma LiftAM.reads {f : q.AMat a b} {c : q.EMat w a b}
    (p : q.LiftAM w f c) :
    (q.table w a).ReadsA (q.table w b)
      (fun i => (q.A.eye w).map (f i).eval) (q.action w c) := by
  apply Boat.Pier.cellA
  intro j k
  erw [funext (fun i => cell (q.A.eye w) (f i) j k), q.action_cell]
  exact (p j k).reads _

variable (q w)

lemma action_proj (c : q.EMat w a b) (k) :
    q.action w c ≫ₐ (q.racks w b).proj k =
      ∑ j, (q.racks w a).proj j ≫ₐ (c.at j k).eval :=
  (q.racks w a).blockMap_proj _ _ _

lemma action_seq {t} (c : q.EMat w a b) (d : q.EMat w b t) :
    q.action w (c.seq d) = q.action w c ≫ₐ q.action w d := by
  apply (q.racks w a).blockMap_eq
  intro i k
  erw [Mor.seq_assoc, q.action_proj w d, Mor.seq_sum, Mor.seq_sum,
    Mat.seq_at, apply_sum_additive Ent.eval Ent.eval_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  dsimp only
  erw [← Mor.seq_assoc (q.action w c), ← Mor.seq_assoc,
    q.action_cell, Ent.eval_seq]
  rfl

lemma action_id (a : q.PP) :
    q.action w (Mat.id _ _ (q.pE a)) = aid _ := by
  apply (q.racks w a).blockMap_eq
  intro i j
  erw [Mor.aid_seq]
  by_cases h : i = j
  · subst j
    erw [(q.racks w a).diag, Mat.id_same, Ent.eval_id]
    rfl
  · erw [(q.racks w a).off h, Mat.id_ne _ _ (q.pE a) h, Ent.eval_zero]
    rfl

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
