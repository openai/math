module

public import OAI.NumberTheory.Langlands.BlochKato.StitchSupport
public import OAI.NumberTheory.Langlands.BlochKato.Square.PanelView
public import OAI.NumberTheory.Langlands.BlochKato.Motif.Eval

/-!
# Viewer: a stitched model evaluates to triangles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open Section ArithmeticIntersections.Packet Square

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F]
  {J : Type} {S : Space} {A : Slots G J S} {s : Set Wire}


variable (V : Viewer A F)
  (H : External.Standard (S.pred Mat.one)ᵒᵈ)
  {P : Post G J}

/-- Triangle orientation lemmas and elementary cylinder identity.
To be derived via square geometry. -/
structure Square.StitchFacts (A : Slots G J S) : Prop where
  absorbs : Absorbs S
  box (P : Post G J) (i) : A.box (P.get (!i)) (P.get i) = P.box A
  tri (P : Post G J) (i) (f : Age G) : f.Compact →
    A.tri (P.get (!i)) (P.get i) (Stitch.turn i f).toProfile = P.triAge A f

theorem Stitch.Valid.eval {l : Stitch G (S.pred Mat.one)ᵒᵈ}
    (hl : l.Valid) (ha : StitchFacts A)
    (hs : Local s) (hd : Disjoint P.wires s)
    (hb : l.Based s) (i) :
    V.eval P (l.model V.ext H).val =
      (l.lane atom i).eval (P.box A).lo
        (fun f => A.tri (P.get (!i)) (P.get i) f.toProfile) := by
  refine (V.eval_panel H ha.absorbs hs hd l.frame hb (fun j => B.rel (l.f j))
    (fun j => B.rel_nonneg.mpr (hl.age_nonneg j))).trans ?_
  rw [Motif.Lane.eval]
  refine congrArg _ (congrArg (Finset.univ.sup) (funext fun j => ?_))
  rw [V.eval_rel P (hl.age_nonneg j), ← ha.tri P i _ (hl.age_compact j)]
  rfl


/-- Triangle evaluation in either orientation. -/
theorem Stitches.Valid.eval {l : Stitches G (S.pred Mat.one)ᵒᵈ}
    (hl : l.Valid) (ha : StitchFacts A)
    (hs : Local s) (hd : Disjoint P.wires s)
    (hb : l.Based s) (i) :
    V.eval P (l.model V.ext H).val =
      (l.motif atom i).tri A (P.get (!i)) (P.get i) := by
  rw [val_model, V.eval_bigInf hs hd (fun j => (hb j).model V.ext H),
    Motif.tri, Motif.eval, ha.box]
  exact congrArg _ (congrArg (Finset.univ.sup) (funext fun j =>
    (hl.pins j).eval V H ha hs hd (hb j) i))

end OAI.NumberTheory.Langlands.BlochKato
