module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Loc

/-! # Passage by quotient projections of negligible rank -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
variable {A B C D : ∀ i, (R i).Bundle} {X Y Z W : S.Bundle}

structure Canopy (p : Passage U R S) (A : ∀ i, (R i).Bundle) (X : S.Bundle) where
  roof : ∀ i, (R i).Bundle
  pad : ∀ i, Mor (A i).obj (roof i).obj
  onto : ∀ᶠ i in U.f, (pad i).Epic
  rank : Tendsto (fun i => (A i).rank) U.f (𝓝 X.rank)
  over : Bridge p roof X

def Bridge.bare (a : Bridge p A X) : Canopy p A X :=
  ⟨A,fun _ => aid _, Eventually.of_forall (fun _ => (IsoA.refl _).hom_epic),a.tendsto_rank,a⟩

namespace Canopy

variable (a : Canopy p A X) (b : Canopy p B Y) (c : Canopy p C Z) (d : Canopy p D W)
variable {f : ∀ i, Mor (A i).obj (B i).obj} {f' : Mor X.obj Y.obj}
variable {g : ∀ i, Mor (B i).obj (C i).obj} {g' : Mor Y.obj Z.obj}

def Drops (f : ∀ i, Mor (A i).obj (B i).obj) (f' : Mor X.obj Y.obj) : Prop :=
  ∃ z : ∀ i, Mor (a.roof i).obj (b.roof i).obj,
    (∀ᶠ i in U.f, a.pad i ≫ₐ z i = f i ≫ₐ b.pad i) ∧
    a.over.mor b.over z = f'

lemma from_bare (r : Bridge p A X) (f : ∀ i, Mor (A i).obj (B i).obj) :
    r.bare.Drops b f (r.mor b.over (fun i => f i ≫ₐ b.pad i)) :=
  ⟨_,Eventually.of_forall (fun _ => Mor.aid_seq _),rfl⟩

lemma bare_drops (r : Bridge p A X) (s : Bridge p B Y) (f : ∀ i, Mor (A i).obj (B i).obj) :
    r.bare.Drops s.bare f (r.mor s f) :=
  ⟨_,Eventually.of_forall (fun _ => (Mor.aid_seq _).trans (Mor.seq_aid _).symm), rfl⟩

lemma drops_id : a.Drops a (fun _ => aid _) (aid _) :=
  ⟨_,Eventually.of_forall (fun _ => (Mor.seq_aid _).trans (Mor.aid_seq _).symm), a.over.mor_aid⟩

namespace Drops
variable {a b c}

lemma seq (h : a.Drops b f f') (k : b.Drops c g g') :
    a.Drops c (fun i => f i ≫ₐ g i) (f' ≫ₐ g') := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := k
  refine ⟨_,?_,a.over.mor_seq ..⟩
  filter_upwards [hz,hw] with i hz hw
  rw [← Mor.seq_assoc,hz,Mor.seq_assoc,hw,Mor.seq_assoc]

lemma uniq {g : ∀ i, Mor (A i).obj (B i).obj} {g' : Mor X.obj Y.obj}
    (h : a.Drops b f f') (k : a.Drops b g g') (e : ∀ᶠ i in U.f, f i = g i) : f' = g' := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := k
  apply a.over.mor_congr
  filter_upwards [hz,hw,e,a.onto] with i hz hw e epi
  apply epi.cancel.mp
  rw [hz,e,hw]

lemma unique {g'} (h : a.Drops b f f') (k : a.Drops b f g') : f' = g' :=
  h.uniq k (Eventually.of_forall fun _ => rfl)

lemma epic (h : a.Drops b f f')
    (he : ∀ᶠ i in U.f, ((A i).map (B i) (f i)).Epic) :
    (X.map Y f').Epic := by
  obtain ⟨z,hz,rfl⟩ := h
  apply (a.over.GenMor_mor b.over z).epic
  filter_upwards [hz,he,b.onto] with i hz he hb
  have e := he.seq ((B i).epic_map (b.roof i) hb)
  rw [← Bundle.map_seq, ← hz,Bundle.map_seq _ (a.roof i)] at e
  exact e.of_seq

end Drops
end Canopy
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
