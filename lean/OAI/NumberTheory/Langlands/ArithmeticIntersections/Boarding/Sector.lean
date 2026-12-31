module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Convoy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ClusterSplit

/-!
# Sector retention
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding

open scoped Ac
open Arith

variable {R : Arith}

open Filter
noncomputable section

variable {S : Arith} {L : ℝ} {P : PrimePlaces R} {P' : PrimePlaces S}
  {m : TMap R S} {F : GField}

variable {v : FinPlace F} {A : Palette R F} {A' : Palette S F}
  {ρ} (r : m.Reshape ρ (A.place v) (A'.place v))
  {a b a' b'} (ha : ρ a a') (hb : ρ b b')

namespace Flotilla

variable {t : ETape P L} {t' : ETape P' L} {f : Flotilla m t t'}
  {c : t.Color F} {c' : t'.Color F} {h : c.Valid} {h' : c'.Valid}

theorem sector [(A.spec v).Good] [(A'.spec v).Good]
    (d : f.Tow h h') (B w s) :
    m.c.subVia (r.reduceCmp ha hb ((f.berth B).iso w)) (c.sectorCell A v a b B w s) =
      c'.sectorCell A' v a' b' B w s := by
  rw [h.sectorCell_range, h'.sectorCell_range]
  exact (r.carries_reduce ha hb (d.incl B s w)).subVia_range m.exactC

end Flotilla

namespace Convoy

variable {t : Tape P L} {t' : Tape P' L} {f : Convoy m t t'}
  {c : Cargo t F} {c' : Cargo t' F}
  {l : t.Label F.G} {l' : t'.Label F.G}

theorem cell (d : f.Tow c c') (hc : c.Good l) (hc' : c'.Good l') (B w s) :
    m.subCmp (t.S B w) (t'.S B w) ((f.berth B).iso w) (l.cell B w s) = l'.cell B w s := by
  rw [← compl_compl s, ← hc.ker, ← hc'.ker]
  have k := (m.carries_iff (t.S B w) ((c.port B sᶜ).X w) (t'.S B w)
    ((c'.port B sᶜ).X w) ..).mp (d.deliver B sᶜ w)
  exact k.subVia_ker m.exactG

open Cargo

theorem sector (d : f.Tow c c') (hc : c.Clustered l A v) (hc' : c'.Clustered l' A' v)
    (B w s) :
    m.c.subVia (r.reduceCmp ha hb ((f.berth B).iso w)) (localCell l A v a b B w s) =
      localCell l' A' v a' b' B w s := by
  rw [← compl_compl s, ← hc.ker, ← hc'.ker]
  exact (r.carries_reduce ha hb (d.deliver B _ w)).subVia_ker m.exactC

end Convoy

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding
