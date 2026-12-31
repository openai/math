module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Shelf
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcReassociation

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

open CategoryTheory.Langlands

/-!
## Gate calculus: active and passive, composition, actions
-/

open scoped Ac

variable {A B : Ac.{0}} [Tensor A] [Tensor B] {S T : Store.{0}}
  {X Y Z : A} (W : Stock A S)

theorem into_action (f : Shelf W) (X) :
    W.F.map (tLUnit X).hom ≫ₐ action W f X =
    W.A.wr f X ≫ₐ W.F.map (tLUnit X).hom := by
  unfold action
  rw [← raₐ% AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_seq]

theorem action_unit (f : Shelf W) : action W f (tUnit A) = f := by
  apply (W.F.map_isIso (tLUnit (tUnit A)).hom_isIso).cancel_left.mp
  rw [into_action, tLUnit_tUnit]; exact W.A.wr_unit _

theorem wr_action (f : Shelf W) (X Y : A) :
    W.A.wr (action W f X) Y = action W f (X ⊗ₒ Y) := by
  apply (W.A.wrIso (W.F.iso (tLUnit X)) Y).hom_isIso.cancel_left.mp
  rw [Active.wrIso_hom, show (W.F.iso _).hom = W.F.map (tLUnit X).hom from rfl, ← Active.wr_seq, into_action,
    Active.wr_seq, Active.wr_passive, ← tAssoc_tLUnit, AF.map_seq,
    raₐ% Active.wr_assoc, Mor.seq_assoc, into_action]

theorem action_comm {f : Shelf W} {g : W.arr X Y} (h : W.A.Commute f g) :
    action W f X ≫ₐ g = g ≫ₐ action W f Y := by
  apply (W.F.map_isIso (tLUnit X).hom_isIso).cancel_left.mp
  rw [raₐ% into_action, ← W.A.wl_unit g, raₐ% h.eq, ← raₐ% W.A.wl_unit, into_action]

theorem action_natural (f : Shelf W) (g : Mor X Y) :
    action W f X ≫ₐ W.F.map g = W.F.map g ≫ₐ action W f Y :=
  action_comm W (Active.Commute.passive_right _ _ _)

namespace Gate
variable {W} {V : Stock B T} (g : Gate W V)

theorem map_seq (f : W.arr X Y) (e : W.arr Y Z) :
    g.map (f ≫ₐ e) = g.map f ≫ₐ g.map e := g.fuse.map_seq ..

theorem map_add (f e : W.arr X Y) : g.map (f+e) = g.map f + g.map e := g.fuse.map_add ..

theorem map_aid (X) : g.map (aid (W.F X)) = aid (V.F (g.j X)) := g.fuse.map_aid _

theorem passive (f : Mor X Y) : g.map (W.F.map f) = V.F.map (g.j.map f) := g.fuse.passive ..

theorem wr (f : W.arr X Y) (Z : A) :
    V.A.wr (g.map f) (g.j Z) ≫ₐ V.F.map (g.j.mul Y Z).hom =
      V.F.map (g.j.mul X Z).hom ≫ₐ g.map (W.A.wr f Z) := by
  rw [V.pull_wr]; unfold map; rw [g.fuse.map_wr]

theorem rank (X) : W.rank X = V.rank (g.j X) := g.fuse.rank X

theorem send_unit (f : Shelf W) :
    g.send f ≫ₐ V.F.map g.j.unit.hom = V.F.map g.j.unit.hom ≫ₐ g.map f := by
  unfold send
  rw [Mor.seq_assoc,Mor.seq_assoc,←AF.map_seq,IsoA.inv_hom,AF.map_aid,Mor.seq_aid]

theorem map_action (f : Shelf W) (X : A) :
    g.map (action W f X) = action V (g.send f) (g.j X) := by
  apply (V.F.map_isIso (tLUnit (g.j X)).hom_isIso).cancel_left.mp
  rw [into_action, ← g.j.lunit, AF.map_seq, AF.map_seq, ← passive,
    ← V.A.wr_passive, Mor.seq_assoc, Mor.seq_assoc, ← map_seq, into_action,
    map_seq, ← raₐ% wr, ← raₐ% Active.wr_seq, ← send_unit, ← raₐ% Active.wr_seq]

theorem Moves.send {g : Gate W V} {a b} (h : g.Moves a b) (f : Shelf W) :
    V.stored.move b (g.send f) = g.send (W.stored.move a f) := by
  unfold Gate.send
  rw [V.stored.move_seq,V.stored.move_seq,V.stored.move_passive,V.stored.move_passive,h]

theorem see_scales [W.Sound] [V.Sound] : g.see.Scales 1 :=
  AF.scales_one_iff.mpr ⟨W.exact_wired _, fun X => by
    change len _ (V.F (g.j (W.off X))) = _
    rw [W.len_wired, V.len_eq, g.rank]⟩

@[instance_reducible]
def build (j : TFun A B)
    (m : ∀ {X Y : A}, W.arr X Y → V.arr (j X) (j Y))
    (seq : ∀ {X Y Z} (f : W.arr X Y) (e : W.arr Y Z), m (f ≫ₐ e) = m f ≫ₐ m e)
    (add : ∀ {X Y} (f e : W.arr X Y), m (f+e) = m f + m e)
    (pas : ∀ {X Y} (f : Mor X Y), m (W.F.map f) = V.F.map (j.map f))
    (wr : ∀ {X Y} (f : W.arr X Y) Z,
        V.A.wr (m f) (j Z) ≫ₐ V.F.map (j.mul Y Z).hom =
          V.F.map (j.mul X Z).hom ≫ₐ m (W.A.wr f Z))
    (rk : ∀ X, W.rank X = V.rank (j X)) :
    Gate W V where
  j := j
  fuse := ⟨m, seq, add, pas, fun {X _} f Z => by
    apply (V.F.map_isIso (j.mul X Z).hom_isIso).cancel_left.mp
    rw [←wr,V.pull_wr], rk⟩

variable {C : Ac.{0}} [Tensor C] {R : Store.{0}} {U : Stock C R} (k : Gate V U)

theorem seqWr (f : W.arr X Y) (Z : A) :
    U.A.wr (k.map (g.map f)) (k.j (g.j Z)) ≫ₐ U.F.map ((g.j.seq k.j).mul Y Z).hom =
      U.F.map ((g.j.seq k.j).mul X Z).hom ≫ₐ k.map (g.map (W.A.wr f Z)) := by
  have hm (X) : ((g.j.seq k.j).mul X Z).hom =
      (k.j.mul _ _).hom ≫ₐ k.j.map (g.j.mul X Z).hom := rfl
  rw [hm, hm, AF.map_seq, AF.map_seq, ← k.passive, ← k.passive,
    raₐ% k.wr, ← k.map_seq, g.wr, k.map_seq, Mor.seq_assoc]

@[instance_reducible]
def seq : Gate W U :=
  build (g.j.seq k.j) (fun f => k.map (g.map f))
    (fun _ _ => by rw [map_seq,map_seq])
    (fun _ _ => by rw [map_add,map_add])
    (fun _ => by rw [passive,passive]; rfl) (seqWr g k)
    (fun X => (g.rank X).trans (k.rank _))

theorem seq_map (f : W.arr X Y) : (g.seq k).map f = k.map (g.map f) := rfl
theorem seq_j : (g.seq k).j = g.j.seq k.j := rfl

theorem seq_send (f : Shelf W) : (g.seq k).send f = k.send (g.send f) := by
  apply (U.F.map_isIso (g.seq k).j.unit.hom_isIso).cancel_right.mp
  rw [send_unit,seq_map, show (g.seq k).j.unit.hom =
      k.j.unit.hom ≫ₐ k.j.map g.j.unit.hom from rfl, AF.map_seq, ← passive,
    raₐ% send_unit, ← map_seq, send_unit, map_seq, Mor.seq_assoc]

theorem Moves.seq {g : Gate W V} {k : Gate V U} {a b c}
    (h : g.Moves a b) (h' : k.Moves b c) : (g.seq k).Moves a c :=
  fun _ => by rw [seq_map,h',h,seq_map]

/-- Pull base change, with tautological gate. -/
@[instance_reducible]
def pull (V : Stock B T) (j : TFun A B) : Gate (V.pull j) V where
  j := j
  fuse := Stock.Fuse.id _

theorem pull_moves (j : TFun A B) (m : T.Move) : (pull V j).Moves m m :=
  fun f => (V.pull_move j f m).symm

variable {D : Stock A T}

@[instance_reducible]
def ofFuse (e : W.Fuse D) : Gate W D :=
  build (TFun.id A) e.map e.map_seq e.map_add e.passive
    (fun {X Y} f Z => by
      change D.A.wr _ Z ≫ₐ D.F.map (aid _) = D.F.map (aid _) ≫ₐ _
      rw [AF.map_aid,AF.map_aid,Mor.aid_seq,Mor.seq_aid,e.map_wr])
    e.rank

theorem ofFuse_send (e : W.Fuse D) (f : Shelf W) : (ofFuse e).send f = e.map f := by
  change D.F.map (aid _) ≫ₐ e.map f ≫ₐ D.F.map (aid _) = _
  rw [AF.map_aid,Mor.aid_seq,Mor.seq_aid]

end Gate

end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
