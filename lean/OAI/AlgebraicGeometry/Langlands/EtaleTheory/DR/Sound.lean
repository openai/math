module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Loom
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Trail
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Scene
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Entree

/-! # Affine Čech calculation criterion for de Rham excision -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Cx

variable {ι : Type 1} {K : Type} [Field K] {B E X Y : Over (spec K)} (I : Band)

lemma pull_shift (f : X ⟶ Y) (i x) :
    (pullChain I f).f.f i x = (shift (solved I K) f).f i x :=
  congrArg (fun g => Cx.Hom.f g i x) (Raw.pull_linear ..)

namespace Skin

variable {P : Skin ι B} {Q : Skin ι E} {π : B ⟶ Y} {p : E ⟶ X}

structure Sound (P : Skin ι B) (π : B ⟶ Y) : Prop where
  cover : P.fam.Cover zariski
  aff {n} (w : Fin n → ι) : IsAffine (P.cloth π w).left

lemma Sound.qi (h : P.Sound π) :
    (P.enter π (solved I K)).QI :=
  qi_enter _ _ _ ((forms I K).descent_derived zariski B.hom h.cover)

lemma Sound.aff_qi [Entree] (h : P.Sound π) (n) :
    ((P.splice π ((forms I K).unit zariski)).hom n).QI :=
  Cx.Pi.qi _ (fun w => Entree.affine I (h.aff w))

namespace Arrow

variable (a : Q.Arrow p P π)

def seed : (edge I a.i).Map (a.weave (solved I K)).startEdge :=
  ⟨P.atZero π (solved I K),Q.atZero p (solved I K),fun i x =>
    (a.weave_zero (solved I K) i x).trans
      (congrArg ((Q.atZero p (solved I K)).f i) (pull_shift I a.i i x).symm)⟩

def send : (edge I a.j).Map (a.weave (solved I K)).totalEdge :=
  ⟨P.enter π (solved I K),Q.enter p (solved I K),fun i x =>
    (a.weave_enter (solved I K) i x).trans
      (congrArg ((Q.enter p (solved I K)).f i) (pull_shift I a.j i x).symm)⟩

lemma criterion [Entree] (h : P.Sound π) (g : Q.Sound p)
    (e : ∀ j, ((a.weave (forms I K)).trail j).ClearRow) :
    (edgeMap I π p a.comm).Q := by
  have s : (a.seed I).Q := Edge.Map.qi
    ((P.atZero π (solved I K)).qi_of_bijective (P.zero_bij _ _))
    ((Q.atZero p (solved I K)).qi_of_bijective (Q.zero_bij _ _))
  have t : (a.send I).Q := Edge.Map.qi (h.qi I) (g.qi I)
  have w : Edge.Comm (edgeMap I π p a.comm) (a.weave (solved I K)).stairEdge
      (a.seed I) (a.send I) :=
    ⟨fun i x => (congrArg ((P.enter π (solved I K)).f i) (pull_shift I π i x)).trans (P.enter_shift ..),
     fun i x => (congrArg ((Q.enter p (solved I K)).f i) (pull_shift I p i x)).trans (Q.enter_shift ..)⟩
  exact (w.iff s t).mpr (((a.weave (forms I K)).stair_iff (a.weave (solved I K)) _ _
    (a.weave_splice ((forms I K).unit zariski)) (h.aff_qi I) (g.aff_qi I)).mp
      ((a.weave (forms I K)).stair_q e))

end Arrow
end Skin

def Scene.patch (S : Scene Y) (P : Skin ι S.B) := P.lift S.π S.p S.j S.i S.w

lemma Scene.sound_pass [Entree] {S : Scene Y} {P : Skin ι S.B}
    (h : P.Sound S.π) (g : (P.pull S.j).Sound S.p)
    (e : ∀ j, (((S.patch P).weave (forms I K)).trail j).ClearRow) :
    S.Pass I :=
  (S.patch P).criterion I h g e

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
