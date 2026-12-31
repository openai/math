module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Junction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimTilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

/-! # Register systems through passages -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith Filter
open scoped Ac SG Topology

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}

namespace Arith.RowBridge

variable {A B C D : ∀ i, Row (R i).B} {X Y Z W : Row S.B}
    (a : RowBridge p A X) (b : RowBridge p B Y)
    (c : RowBridge p C Z) (d : RowBridge p D W)

lemma akinRefl : a.Akin a (fun _ => .refl _) (.refl _) :=
  a.mor_aid

lemma lifting (e : ∀ i, (A i).Iso (B i)) : ∃ f, a.Akin b e f :=
  ⟨Row.isoOfBdlObj (a.morIso b (fun i => (e i).bdlObj)), rfl⟩

lemma akinAssoc : ((a.prod b).prod c).Akin (a.prod (b.prod c))
    (fun _ => .mulAssoc _ _ _) (.mulAssoc _ _ _) :=
  a.mor_tAssoc b c

lemma akinBraid : (a.prod b).Akin (b.prod a)
    (fun _ => .mulComm _ _) (.mulComm _ _) :=
  a.mor_tBraid b

lemma akinLeft : ((one p).prod a).Akin a (fun _ => .oneMul _) (.oneMul _) :=
  a.mor_tLUnit

lemma akinRight : (a.prod (one p)).Akin a (fun _ => .mulOne _) (.mulOne _) :=
  a.mor_tRUnit

variable {a b c d} {e : ∀ i, (A i).Iso (B i)} {f : X.Iso Y}

lemma Akin.trans {e' : ∀ i, (B i).Iso (C i)} {f' : Y.Iso Z}
    (h : a.Akin b e f) (k : b.Akin c e' f') :
    a.Akin c (fun i => (e i).trans (e' i)) (f.trans f') :=
  (a.mor_seq b c (fun i => (e i).bdlObj.hom) (fun i => (e' i).bdlObj.hom)).trans
    (congrArg₂ Mor.seq h k)

lemma Akin.mul {e' : ∀ i, (C i).Iso (D i)} {f' : Z.Iso W}
    (h : a.Akin b e f) (k : c.Akin d e' f') :
    (a.prod c).Akin (b.prod d) (fun i => (e i).mul (e' i)) (f.mul f') :=
  (a.mor_tMap c b d (fun i => (e i).bdlObj.hom) (fun i => (e' i).bdlObj.hom)).trans
    (congrArg₂ tMap h k)

lemma Akin.agree {e' : ∀ i, (A i).Iso (B i)} {f' : X.Iso Y}
    (h : a.Akin b e f) (k : a.Akin b e' f')
    (h' : ∀ i, e i = e' i) : f = f' := by
  cases funext h'
  unfold Akin at *
  exact Row.Iso.ext (h.symm.trans k)

end Arith.RowBridge

private lemma tilt_zero {A : S.Bundle} (h : A.Neutral) :
    A.tiltSup [] 0 ≤ 0 := by simp [Bundle.tiltSup, h.nonpos]

lemma Arith.UI.neutral_family {A : ∀ i, (R i).Bundle}
    (hn : ∀ i, (A i).Neutral) (h : ∃ c, ∀ᶠ i in U.f, (A i).rank ≤ c) :
    UI U A := by
  refine ⟨h, fun ε hε => ⟨0, ?_⟩, fun ε hε => ⟨0, ?_⟩⟩
  · exact Eventually.of_forall fun i => (tilt_zero (hn i)).trans (by simpa using hε.le)
  · refine Eventually.of_forall fun i => ?_
    rw [neg_zero, (hn i).deg, zero_mul, add_zero, zero_add]
    exact (tilt_zero (hn i)).trans (by simpa using hε.le)

lemma Arith.Bridge.neutral_family {A : ∀ i, (R i).Bundle} {X : S.Bundle}
    (a : Bridge p A X) (hn : ∀ i, (A i).Neutral) : X.Neutral := by
  constructor
  · apply tendsto_nhds_unique a.tendsto_deg
    simp [fun i => (hn i).deg]
  · have ht : X.tiltSup [] 0 ≤ 0 :=
      le_of_tendsto (a.tendsto_tiltSup_nil tendsto_const_nhds)
        (Eventually.of_forall fun i => tilt_zero (hn i))
    simpa [Bundle.tiltSup] using ht

namespace Carry

variable {Γ Δ : SG} {F : ∀ i, Regs Γ (R i)} {G : Regs Γ S}

def Junction.pull (j : Junction p F G) (P : SGFun Δ Γ) :
    Junction p (fun i => (F i).pull P) (G.pull P) where
  row X := j.row (P X)
  iso e := j.iso (P.map e)
  unit := j.unit.trans (j.iso P.unit)
  mul X Y := (j.mul (P X) (P Y)).trans (j.iso (P.mul _ _))

theorem exists_junction (p : Passage U R S) (F : ∀ i, Regs Γ (R i)) :
    ∃ G : Regs Γ S, Nonempty (Junction p F G) := by
  have aux (X : Γ) : ∃ A : Row S.B, A.dim = 1 ∧ A.bdl.Neutral ∧
      Nonempty (RowBridge p (fun i => (F i).row X) A) := by
    have hn := fun i => (F i).neutral X
    have h i : ((F i).row X).bdl.rank = 1 := (F i).dim X
    have hu := UI.neutral_family (U := U) hn ⟨1, Eventually.of_forall fun i => (h i).le⟩
    have a := p.bridge hu
    have hk : (p.lim hu).rank = 1 := tendsto_nhds_unique a.tendsto_rank (by simp [h])
    exact ⟨(p.lim hu).row (by rw [hk]; norm_num), hk, a.neutral_family hn, ⟨a⟩⟩
  choose A dim neu a using aux
  let q := fun X => (a X).some
  choose f hf using fun {X Y} (g : GA X Y) =>
    (q X).lifting (q Y) (fun i => (F i).iso g)
  choose m hm using fun X Y =>
    ((q X).prod (q Y)).lifting (q _) (fun i => (F i).mulIso X Y)
  obtain ⟨u,hu⟩ := (RowBridge.one p).lifting (q _) (fun i => (F i).unitIso)
  refine ⟨{
    obj := A
    map := f
    mul := m
    unit := u
    neutral := neu
    dim := dim
    map_id := fun X => (hf _).agree (q X).akinRefl (fun i => (F i).map_id X)
    map_seq := fun g g' => (hf _).agree ((hf g).trans (hf g')) (fun i => (F i).map_seq g g')
    mul_nat := fun g g' => (((hf g).mul (hf g')).trans (hm _ _)).agree
      ((hm _ _).trans (hf _)) (fun i => (F i).mul_nat g g')
    assoc := fun X Y Z => (((hm X Y).mul (q Z).akinRefl).trans
      ((hm _ _).trans (hf _))).agree (((q X).akinAssoc (q Y) (q Z)).trans
        (((q X).akinRefl.mul (hm Y Z)).trans (hm _ _))) (fun i => (F i).assoc X Y Z)
    braid := fun X Y => ((hm X Y).trans (hf _)).agree
      (((q X).akinBraid (q Y)).trans (hm Y X)) (fun i => (F i).braid X Y)
    lunit := fun X => ((hu.mul (q X).akinRefl).trans ((hm _ _).trans (hf _))).agree
      (q X).akinLeft (fun i => (F i).lunit X)
    runit := fun X => (((q X).akinRefl.mul hu).trans ((hm _ _).trans (hf _))).agree
      (q X).akinRight (fun i => (F i).runit X)
  }, ⟨⟨q,hf,hu,hm⟩⟩⟩

end Carry
end OAI.NumberTheory.Langlands.ArithmeticIntersections
