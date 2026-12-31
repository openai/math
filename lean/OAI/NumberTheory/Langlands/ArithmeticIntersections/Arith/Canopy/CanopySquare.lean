module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CanopyWin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Shield

/-! # Passing reduced arrows through canopies -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
variable {A B C D : ∀ i, (R i).Bundle} {X Y Z W : S.Bundle}

namespace Canopy

variable (a : Canopy p A X) (b : Canopy p B Y) (c : Canopy p C Z) (d : Canopy p D W)
variable [GoodModelAPI] {v : ∀ i, (R i).Place} {w : S.Place}
variable (e : PlaceBridge p v w)
variable (x y : ℝ)
local notation "D[" i "]" => Place.reduce (v i) x y
local notation "L" => w.reduce x y

def shield : Shield p.model (fun i => D[i] (A i).obj) (L X.obj) where
  wall := fun i => D[i] (a.roof i).obj
  road := e.reduceFrame p.model a.over x y
  tor := e.reduce_tor p.model a.over x y
  pad := fun i => (D[i]).map (a.pad i)
  raw := Eventually.of_forall fun _ => inferInstance
  onto := a.win_epic x y
  tendsto := a.tends_deg e x y

def cross (j : ∀ i, Mor (D[i] (A i).obj) (D[i] (B i).obj)) :
    Mor (L X.obj) (L Y.obj) :=
  (a.shield e x y).map (b.shield e x y) j

lemma cross_aid :
    a.cross a e x y (fun _ => aid _) = aid _ :=
  Shield.map_aid _

lemma cross_bare (r : Bridge p A X) (s : Bridge p B Y)
    (j : ∀ i, Mor (D[i] (A i).obj) (D[i] (B i).obj)) :
    r.bare.cross s.bare e x y j = e.mor r s j := by
  refine (r.bare.shield e x y).map_eq (s.bare.shield e x y) j (z := j) ?_
  apply Eventually.of_forall
  intro i
  change (D[i]).map (aid _) ≫ₐ _ = _ ≫ₐ (D[i]).map (aid _)
  rw [AF.map_aid,AF.map_aid,Mor.aid_seq,Mor.seq_aid]

variable {a b c d}

lemma Drops.cross
    {f : ∀ i, Mor (A i).obj (C i).obj} {g : ∀ i, Mor (B i).obj (D i).obj}
    {f' : Mor X.obj Z.obj} {g' : Mor Y.obj W.obj}
    (hf : a.Drops c f f') (hg : b.Drops d g g')
    (j : ∀ i, Mor (D[i] (A i).obj) (D[i] (B i).obj))
    (k : ∀ i, Mor (D[i] (C i).obj) (D[i] (D i).obj))
    (sq : ∀ᶠ i in U.f, (D[i]).map (f i) ≫ₐ k i = j i ≫ₐ (D[i]).map (g i)) :
    (L).map f' ≫ₐ c.cross d e x y k = a.cross b e x y j ≫ₐ (L).map g' := by
  obtain ⟨u,hu,rfl⟩ := hf
  obtain ⟨v',hv,rfl⟩ := hg
  rw [← e.mor_reduce,← e.mor_reduce]
  refine Shield.square (a.shield e x y) (b.shield e x y)
    (c.shield e x y) (d.shield e x y) j k _ _
    (fun i => (D[i]).map (u i)) (fun i => (D[i]).map (v' i)) ?_ ?_ sq
  · filter_upwards [hu] with i h
    change (D[i]).map _ ≫ₐ _ = _ ≫ₐ (D[i]).map _
    erw [← AF.map_seq,h,AF.map_seq]
  · filter_upwards [hv] with i h
    change (D[i]).map _ ≫ₐ _ = _ ≫ₐ (D[i]).map _
    erw [← AF.map_seq,h,AF.map_seq]

end Canopy
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
