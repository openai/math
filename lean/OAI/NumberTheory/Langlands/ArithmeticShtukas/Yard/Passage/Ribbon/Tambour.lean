module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage.Twine
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt
public import OAI.NumberTheory.Langlands.Spigot.SpigotMap

/-!
# Coins across passages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open Filter LatticeModifications
open scoped Ac
open Coat Cloud
variable [Wires.ExtensionKit.{0,0}]

namespace Passage
variable (q : Passage)

open Supply PIT
namespace Ribbon
variable {q} {X Y Z : q.N} {X' Y' Z' : q.N'}
variable (a : q.Ribbon X X') (b : q.Ribbon Y Y') (c : q.Ribbon Z Z')

variable {a b c}
variable {S : q.N} {S' : q.N'} {r : q.Ribbon S S'}

lemma wet_cash {f f' i i' o o'}
    (p : a.Lines (b.weave c) f f') (l : q.one.Sews a i i') (k : c.Sews q.one o o') :
    q.one.Sews b (cash f i o) (cash f' i' o') :=
  l.seq (p.active.seq ((k.wl b).seq b.lines_runit.active))

lemma wet_through {p g p' g'} (k : a.Lines (b.weave c) p p')
    (f : r.Lines (a.weave r) g g') :
    r.Lines (b.weave (c.weave r)) (Insert.through p g) (Insert.through p' g') :=
  f.seq ((k.weave r.lines_id).seq (b.lines_assoc c r))

lemma wet_spigot (v : Spigot X) :
    (q.straight _).Lines ((q.straight X).weave (q.straight _))
      v.val (v.map q.F.toSTFun).val := by
  rw [weave_straight]
  change Lines _ _ _ (q.F.map v.val ≫ₐ (q.F.mul ..).inv)
  have e := (q.F.mul X v.carrier).hom_inv
  erw [q.F_mul,Mor.aid_seq] at e
  erw [e,Mor.seq_aid]
  exact straight_lines v.val


lemma wet_exposes {g g' f f'} (p : a.Lines (b.weave c) f f') (h : q.one.Sews b g g')
    (t : Exposes g f) : Exposes g' f' := by
  obtain ⟨i,o,rfl,m,n⟩ := t
  have l := q.one.sews_forward a i
  have k := c.sews_forward q.one o
  exact ⟨_, _, h.eq.trans (wet_cash p l k).eq.symm, l.iso m, k.iso n⟩

lemma Sews.turned {g g'} (h : q.one.Sews b g g')
    (t : Turned g) : Turned g' := by
  obtain ⟨P,E,p,i,s,r,v,d,f⟩ := t
  have m := (q.straight P).lines_move (b.weave (q.straight E)) p
  have n := (b.weave (q.straight E)).lines_move (q.straight P) i
  have rank : ∀ X, q.D'.B.rank (q.img X) = q.D.B.rank X := fun _ => q.emb.rank_on _
  exact ⟨_, _, _, _, n.split m s, (rank E).trans r,
    v.map q.F.toSTFun, d.map _ rank, wet_exposes (wet_through m (wet_spigot v)) h f⟩

end Ribbon
end Passage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
