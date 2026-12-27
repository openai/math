module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Catalog.CatalogPush
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coherence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ScanPt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat

/-!
# Compatibility across reindexing the model

Operations known to lift on a slot on both sides (same request,
mapped cuts, corresponding fee) do so compatibly. Compare on
points by passing to sondes, where they are literally the same
operation.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model
open _root_.CategoryTheory CategoryTheory P2 SharedCat Log

variable {R : Realization} [R.World]
variable (M : Model R)
variable {α β I : Type}
variable [Finite I] [LinearOrder I]
variable {b : Budget α} {c : Budget β} {B : α → AxBlock ℝ I}
variable (r : β → α) (le : (b.comp r).LinLe c)
variable {ps : List (Cut (OTb b I))} {qs : List (Cut (OTb c I))}

local notation "S" => M.station b B
local notation "H" => M.station c (fun i => B (r i))
local notation "τ" => Twist.reindexMap r le.lin


variable {x y : α → Wrd I}

lemma reindex_descends (a : (S).Slot ps x) (e : (H).Slot qs (fun i => x (r i)))
    (h : qs = ps.map (τ).cut) :
    (M.reindex a.valid r le).Descends ps qs := by
  apply Txn.descends _ (Twist.reindexMap_rays r le.lin) (M.isPMat a.valid).toIsWeak
    (M.isPMat e.valid).toIsWeak (M.isPMat a.valid).conc_high a.reg e.reg
  rw [h]
  exact fun _ => .rfl


attribute [local instance] Vec.pushId

private lemma change_slot {q : Nat.Primes} (Z : Sense R q I) {x y : Wrd I}
    (f : WOp x y) {a b : List (Cut (STw q I))} (e : a = b)
    {c d : STw q I} (cd : c = d)
    (hx : STw.ofTT q f.cost ≤ c) (hy : STw.ofTT q f.cost ≤ d) :
    ∃ X : Txn (𝟭 _) (.id _) (Z.slot x a) (Z.slot x b),
    ∃ Y : Txn (𝟭 _) (.id _) (Z.slot y a) (Z.slot y b),
      (Txn.id _).NatRel X (QSlot.π _ a) (QSlot.π _ b) ∧
      (Txn.id _).NatRel Y (QSlot.π _ a) (QSlot.π _ b) ∧
      ∀ v, ((f.eval Z b).relax hy).pt (X.pt v) =
        Y.pt (((f.eval Z a).relax hx).pt v) := by
  subst b d
  refine ⟨.id _, .id _, fun _ => ?_, fun _ => ?_, ?_⟩
  all_goals simp [Txn.pt_id]


variable {d : OTb b I} {e : OTb c I}
variable {f : ∀ i, WOp (x i) (y i)}

private lemma rel_of {X : Txn (Obj.change (House.pull B r le.le)) τ
      ((S).slot x ps) ((H).slot (fun i => x (r i)) qs)}
    {Y : Txn (Obj.change (House.pull B r le.le)) τ
      ((S).slot y ps) ((H).slot (fun i => y (r i)) qs)}
    (a : (S).Has ps d f) (g : (H).Has qs e (fun i => f (r i)))
    (hX : (M.reindex a.src.valid r le).NatRel X (QSlot.π ..) (QSlot.π ..))
    (hY : (M.reindex a.tgt.valid r le).NatRel Y (QSlot.π ..) (QSlot.π ..))
    (h : qs = ps.map (τ).cut) (fee : e = τ d) :
    X.Rel Y ((S).eval ps d f) ((H).eval qs e (fun i => f (r i))) := by
  subst qs e
  refine Txn.rel_pt (Twist.reindexMap_rays r le.lin) g.tgt.scan.pm.toIsWeak
    a.src.scan.pm.spannedHigh a.tgt.scan.pm.spannedHigh (fun v => ?_)
  refine g.tgt.scan.le_pt ((τ).add v.deg d).ge ?_
  intro t
  let s : Sonde R b B := t.atIndex (r t.i)
  have px := M.catalog.push_reindex a.src.valid r le t
  have py := M.catalog.push_reindex a.tgt.valid r le t
  let U := s.tw (.ord b I)
  let V := t.tw (.ord c I)
  have sq (d) : U d = V (τ d) := (px.degree d).symm

  have cut : s.cuts (.ord b I) ps = t.cuts (.ord c I) (ps.map (τ).cut) := by
    rw [Sonde.cuts,Sonde.cuts,List.map_map]
    exact List.map_congr_left (fun p _ => Subtype.ext (sq p.val))
  obtain ⟨_,_,ax,ay,eqn⟩ := change_slot s.sense _ cut (sq d)
    (a.test_cost s) (g.test_cost t)
  have xp := px.qslot_of a.src.reg a.src.regSense g.src.reg g.src.regSense hX ax
  have yp := py.qslot_of a.tgt.reg a.tgt.regSense g.tgt.reg g.tgt.regSense hY ay
  erw [g.test_pt, xp.pt v, yp.pt, a.test_pt s v]
  exact (eqn _).le


theorem reindex_eval (a : (S).Has ps d f)
    (g : (H).Has qs e (fun i => f (r i)))
    (h : qs = ps.map (τ).cut) (fee : e = τ d) :
    ((M.reindex a.src.valid r le).qslot (M.reindex_descends r le a.src g.src h)).Rel
      ((M.reindex a.tgt.valid r le).qslot (M.reindex_descends r le a.tgt g.tgt h))
      ((S).eval ps d f) ((H).eval qs e (fun i => f (r i))) :=
  M.rel_of r le a g (Txn.natRel_π _ _) (Txn.natRel_π _ _) h fee

theorem reindex_evalX (a : (S).Has [] d f)
    (g : (H).Has [] e (fun i => f (r i))) (fee : e = τ d) :
    (M.reindex a.src.valid r le).Rel (M.reindex a.tgt.valid r le)
      ((S).evalX d f) ((H).evalX e (fun i => f (r i))) := by
  apply M.rel_of r le a g _ _ rfl fee
  all_goals
    change Txn.NatRel _ _ (𝟙 _) (𝟙 _)
    intro _
    simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model
