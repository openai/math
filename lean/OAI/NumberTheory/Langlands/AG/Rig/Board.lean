module

public import OAI.NumberTheory.Langlands.AG.PennonPass.Pass
public import OAI.NumberTheory.Langlands.AG.Rig

/-!
# Hoisting rig passengers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

open GD Pennon
variable {G : GD X} {K : GD Y} {f : Y ⟶ X} {M : EQC G} {m : K.Map G f} {L : ELine K}

variable {Z W : Space k} (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

namespace Rig
variable {p} {H : Weather p (Pennon M.val)} {j : Z ⟶ Pennon M.val}
  (r : Rig M H j)

structure Ticket (S : PennonPass M m L) where
  u : Y ⟶ Z
  n : K.Map r.gd u
  beam : u ≫ j = S.beam
  horn : n.arr ≫ r.map.arr = S.play.arr

lemma board [Zariski Y] [PerfectLocal p Y] [Zariski K.arr] [PerfectLocal p K.arr]
    (S : PennonPass M m L) (hf : H.Fair S.beam) :
    Nonempty (r.Ticket S) := by
  obtain ⟨_,_,a,b⟩ := r.hoist S.play hf
  exact ⟨_,_,a,b⟩

namespace Ticket

variable {r} {S : PennonPass M m L} (t : r.Ticket S)

lemma point : t.u ≫ j ≫ π M.val = f := by
  rw [← Category.assoc,t.beam]; rfl

lemma arr : t.n.arr ≫ r.port.arr = m.arr := by
  change t.n.arr ≫ r.map.arr ≫ (action M).map.arr = _
  rw [← Category.assoc,t.horn]
  rfl

lemma eliminate (P : ∀ (v : Y ⟶ Pennon M.val), K.Map (action M).gd v → Prop)
    (h : P _ S.play) : P _ (t.n.trans r.map) := by
  have aux {v w} (i j) (e : v = w) (g : GD.Map.arr i = GD.Map.arr j) : P v i → P w j := by
    cases e; cases i; cases j; cases g; exact id
  exact aux _ _ t.beam.symm t.horn.symm h

lemma cloth : Nonempty ((r.cloth.dual.pull t.n).sheaf ≅ L.sheaf) :=
  t.eliminate (fun _ v => Nonempty (((eflag M).dual.pull v).sheaf ≅ L.sheaf)) ⟨S.back⟩

variable {d : M.val.Sec} (hd : ∀ ⦃A⦄ {x y : X A} {a} (e : G.Edge a x y),
  M.act e (d.eval x) = d.eval y)

lemma same (h : Fills d j) (D : EStamp K) {S : PennonPass M m D.L}
    (e : ∀ ⦃A⦄ (x : Y A), S.v.hom.app x (D.stamp.sec.eval x) = d.eval (f.app x))
    (t : r.Ticket S) :
    ((eStamp r.map h hd).pull t.n).Same D :=
  t.eliminate (fun v g => ∀ hv : Fills d v, (eStamp g hv hd).Same D)
    (S.same hd D e) (h.comp t.u)

end OAI.NumberTheory.Langlands.AG.Rig.Ticket
