module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Reclaim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Sensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Settle

/-! # The characteristic equation in the integral model -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul
open scoped SharedCat.Cut

open QSlot Log

variable {R : Realization} [R.World]
variable {I α : Type} [Finite I] [LinearOrder I] {b : Budget α} {B : α → AxBlock ℝ I}

local notation "D" => Dial.ord b I

def song {X : Room R B D} (x : Sat X X 0) : List (Toll b) → Sat X X 0
  | [] => 0
  | z :: a => Sat.ofNat (z.sh.app X) + seq x (song x a)

variable {S : Station R B (.ord b I)} {ps : List (Cut (OTb b I))}
variable {u v : α → Wrd I}

/-- Lift at a nonnegative fee, stripped from the lift. -/
structure Receipt (S : Station R B D) (ps : List (Cut (OTb b I)))
    (o : ∀ i, WOp (u i) (v i)) (p : Cut (OTb b I)) (z : Sat (S.slot u ps) (S.slot v ps) 0) : Prop where
  has : S.Has ps p.val o
  clear (s : Sonde R b B) : UnitCut (s.sense.slot (v s.i) (s.cuts D ps)) ((s.tw D).cut p)
  relax : z.relax p.2 = S.eval ps p.val o

variable {o : ∀ i, WOp (u i) (v i)}

lemma cheap (h : S.Has ps 0 o) : Receipt S ps o 0 (S.eval ps 0 o) :=
  ⟨h,fun _ => by simp only [_root_.map_zero]; exact .zero _,rfl⟩

private lemma Receipt.sensor {z p} (h : Receipt S ps o p z) (s : Sonde R b B) :
    ∃ y, (h.has.src.test s).Rel (h.has.tgt.test s) z y ∧
      Quote (o s.i) y ((s.tw D).cut p) := by
  have le : STw.ofTT s.p (o s.i).cost ≤ ((s.tw D).cut p).val :=
    (STw.ofTT s.p).monotone' (h.has.cost s.i)
  refine ⟨reclaim (((o s.i).eval _ _).relax le) (h.clear s),?_,?_⟩
  · apply rel_unrelax p _ (h.clear s)
    rw [reclaim_eq,h.relax]
    exact (h.has.rel s).relax le_rfl le (.eq ..)
  · exact ⟨h.has.admits s,le,h.clear s,reclaim_eq ..⟩

private lemma solo (m : S.Slot ps u) (z : Toll b) (s : Sonde R b B) :
    (m.test s).Rel (m.test s) (Sat.ofNat (z.sh.app _)) (z.val s.i • Sat.id _) := by
  refine ⟨.zero _,fun t t' e => ?_⟩
  have h := (z.pairs_change s).onObj ((Γ (S.slot u ps)).obj t)
  rw [map_intCast,CatCenter.app_intCast] at h
  rw [Toll.sh_def,Sat.Γ_ofNat,CatCenter.Γmap_onSh,Sat.ofNat_app,
    CatCenter.onDiagram_app,Functor.map_comp,h,
    Category.assoc,(m.test s).naturality,
    Sat.Γ_zsmul,Sat.Γ_id,Sat.zsmul_app,Sat.id_app]
  erw [Preadditive.zsmul_comp, Category.id_comp, Preadditive.comp_zsmul]

private lemma play (m : S.Slot ps u) (s : Sonde R b B) {z : Sat (S.slot u ps) (S.slot u ps) 0}
    {y : Sat _ _ 0} (r : (m.test s).Rel (m.test s) z y) (a : List (Toll b)) :
    (m.test s).Rel (m.test s) (song z a) (ringOut y (a.map fun t => t.val s.i)) := by
  induction a with
  | nil => exact Txn.Rel.zero _ _ (.zero _)
  | cons t a ih => exact (solo m t s).add (rel_seq r ih)

variable {f : Loop b I} {V : Primary} {U W : α → Pole}

theorem concert {p q r F E G}
    (qF : Receipt S f.joint (fun i => jump V f.x (f.pt i)) p F)
    (qE : Receipt S f.joint (fun i => east V f.x f.y (f.pt i) (U i)) q E)
    (qG : Receipt S f.joint (fun i => west V f.x f.y (f.pt i) (W i)) r G)
    (good : ∀ i, V.obj.GoodAt (f.pt i).p)
    {a : List (Toll b)}
    (h : ∀ i, Matches V.obj (f.pt i).p (f.pt i).n (a.map fun t => t.val i)) :
    song (seq F (seq E G)) a = 0 := by
  apply qF.has.src.scan.ext_rel_hits qF.has.src.scan f.p.hits_ne
  intro s hs
  obtain ⟨f',rf,qf⟩ := qF.sensor s
  obtain ⟨e',re,qe⟩ := qE.sensor s
  obtain ⟨g',rg,qg⟩ := qG.sensor s
  have n := sensor qf qe qg f.ne hs.symm (good s.i)
    (by rw [f.sense_joint]; exact Sense.killed _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (by rw [f.sense_joint]; exact Sense.killed _ List.mem_cons_self) (h s.i)
  have m := play qF.has.src s (rel_seq rf (rel_seq re rg)) a
  rw [n] at m
  exact ⟨0,0,m,Txn.Rel.zero _ _ (.zero _)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
