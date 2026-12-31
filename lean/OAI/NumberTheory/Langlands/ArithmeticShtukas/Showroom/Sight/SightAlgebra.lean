module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Sight
import OAI.NumberTheory.Langlands.SpreeWhisk
import OAI.NumberTheory.Langlands.Cloud.Spree.SpreeArrows

/-! # Algebra of matching arrows -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
open scoped Ac WindowOp
open Low

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
  {I : Type} {B : Cloud} [B.Central] {U : UFrame I} [Blend]
open Display
variable {M J : Type} {V : UFrame M} {D : DiskChart} {S : Slots B D V} {a : Band D}
  {W : UFrame J} {A : Rig S a U}

namespace Sight

variable {T : Stage A.actor.op} {R : Stage B.op} {r : W.Reindex U}
  (q : Sight T R r)
  {d : ℝ} {X Y Z : A.actor.op.N}

lemma wireMat (d) (f : Mor X Y) :
    q.MatchesMat d (A.actor.op.W.wire.map f)
      (fun j => B.op.W.wire.map ((room B U (r j)).map f)) := by
  unfold MatchesMat
  change q.wash.s.Rel d _ ((loft B W).W.coeff (sendMat B W (route B r X) (route B r Y)
    (fun j => B.op.W.wire.map ((room B W j).map ((route B r).map f)))) d)
  rw [sendMat_wire]
  exact q.wash.s.rel_map d f

namespace MatchesMat

variable {q} {f : A.actor.op.W.Mat X Y} {fs : ViaMat B r X Y}
  (h : q.MatchesMat d f fs)

include h

lemma rel :
    q.wash.s.Rel d (A.actor.op.W.coeff f d)
      ((loft B W).W.coeff (sendMat B W (route B r X) (route B r Y) fs) d) :=
  h

lemma seq {g : A.actor.op.W.Mat Y Z} {gs} (k : q.MatchesMat d g gs) :
    q.MatchesMat d (f ≫ₐ g) (fun j => fs j ≫ₐ gs j) := by
  unfold MatchesMat
  rw [sendMat_seq B W _ (route B r Y) _ fs gs]
  exact h.rel.seq k.rel

lemma add {g : A.actor.op.W.Mat X Y} {gs} (k : q.MatchesMat d g gs) :
    q.MatchesMat d (f + g) (fun j => fs j + gs j) := by
  unfold MatchesMat
  rw [sendMat_add]
  exact h.rel.add k.rel

lemma down {c} (k : c ≤ d) : q.MatchesMat c f fs := by
  have l := h.rel.res k
  rw [Wires.res_coeff,Wires.res_coeff] at l
  exact l

lemma wr (Z) :
    q.MatchesMat d (A.actor.op.R.active.wr f Z)
      (fun j => B.op.R.active.wr (fs j) (room B U (r j) Z)) := by
  unfold MatchesMat
  erw [sendMat_wr B W (route B r X) (route B r Y) (route B r Z) fs,
    Wires.Running.coeff_wr,Wires.Running.coeff_wr]
  refine h.rel.wr_of_sq (s := q.wash.s) (Z := Z) (T := route B r Z)
    (e := AI.refl _) (q.wash.whisk Z) ?_
  change ((loft B W).W.eval d).map (aid _) ≫ₐ _ = _ ≫ₐ ((loft B W).W.eval d).map (aid _)
  rw [AF.map_aid,AF.map_aid,Mor.aid_seq,Mor.seq_aid]

lemma wl (Z) :
    q.MatchesMat d (A.actor.op.R.active.wl Z f)
      (fun j => B.op.R.active.wl (room B U (r j) Z) (fs j)) :=
  (q.wireMat d (tBraid Z X).hom).seq ((h.wr Z).seq (q.wireMat d (tBraid Z Y).inv))

end MatchesMat
lemma wire (d) (u : Mor X Y) :
    q.MatchesArrow d (A.actor.op.intoCenter.F.map u)
      (fun j => B.op.intoCenter.F.map ((room B U (r j)).map u)) :=
  q.wireMat d u

lemma MatchesArrow.transport {q : Sight T R r} {f g : Mid A.actor.op X Y} {fs gs : ViaMid B r X Y}
    (h : q.MatchesArrow d f fs) (e : g = f) (es : ∀ j, gs j = fs j) :
    q.MatchesArrow d g gs := by rw [e, funext es]; exact h

lemma MatchesMat.transport {q : Sight T R r} {f g : A.actor.op.W.Mat X Y} {fs gs : ViaMat B r X Y}
    (h : q.MatchesMat d f fs) (e : g = f) (es : ∀ j, gs j = fs j) :
    q.MatchesMat d g gs := by rw [e, funext es]; exact h

lemma matches_aid (d) (X : A.actor.op.N) :
    q.MatchesArrow d (X := X) (aid _) (fun _ => aid _) := by
  have h := q.wire d (aid X)
  refine h.transport (AF.map_aid _ _).symm (fun j => ?_)
  exact (B.op.intoCenter.F.map_aid ..).symm

lemma matches_zero (d) (X Y : A.actor.op.N) :
    q.MatchesArrow d (X := X) (Y := Y) 0 (fun _ => 0) := by
  have h := q.wire d (0 : Mor X Y)
  refine h.transport (AF.map_zero _ _ _).symm (fun j => ?_)
  exact (B.op.intoCenter.F.map_zero ..).symm

namespace MatchesArrow

variable {q} {f : Mid A.actor.op X Y} {fs : ViaMid B r X Y}
  (h : q.MatchesArrow d f fs)

include h

lemma mat : q.MatchesMat d (midMat f) (fun j => midMat (fs j)) := h

lemma seq {g : Mid A.actor.op Y Z} {gs} (k : q.MatchesArrow d g gs) :
    q.MatchesArrow d (f ≫ₐ g) (fun j => fs j ≫ₐ gs j) :=
  h.mat.seq k.mat

lemma add {g : Mid A.actor.op X Y} {gs} (k : q.MatchesArrow d g gs) :
    q.MatchesArrow d (f + g) (fun j => fs j + gs j) :=
  h.mat.add k.mat

lemma neg : q.MatchesArrow d (-f) (fun j => -fs j) := by
  have w := q.wire d (-aid Y)
  refine (h.seq w).transport ?_ (fun j => ?_)
  · rw [AF.map_neg, AF.map_aid, Mor.seq_neg,Mor.seq_aid]
  · erw [AF.map_neg,AF.map_aid,Mor.seq_neg,Mor.seq_aid]

lemma down {c} (k : c ≤ d) : q.MatchesArrow c f fs := h.mat.down k

lemma wr (Z : A.actor.op.N) :
    q.MatchesArrow d (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z) (f ▷ₐ A.actor.op.intoCenter.F Z)
      (fun j => fs j ▷ₐ B.op.intoCenter.F (room B U (r j) Z)) := by
  exact (h.mat.wr Z).transport (A.actor.op.R.stored.coeArrow_wr ..)
    (fun _ => B.op.R.stored.coeArrow_wr ..)

lemma wl (Z : A.actor.op.N) :
    q.MatchesArrow d (X := Z ⊗ₒ X) (Y := Z ⊗ₒ Y) (A.actor.op.intoCenter.F Z ◁ₐ f)
      (fun j => B.op.intoCenter.F (room B U (r j) Z) ◁ₐ fs j) := by
  exact (h.mat.wl Z).transport (A.actor.op.R.stored.coeArrow_wl ..)
    (fun _ => B.op.R.stored.coeArrow_wl ..)

lemma tensor {Z Z'} {g : Mid A.actor.op Z Z'} {gs} (k : q.MatchesArrow d g gs) :
    q.MatchesArrow d (X := X ⊗ₒ Z) (Y := Y ⊗ₒ Z') (f ⊗ₐ g) (fun j => fs j ⊗ₐ gs j) :=
  ((h.wr Z).seq (k.wl Y)).transport (wr_seq_wl f g).symm
    (fun j => (wr_seq_wl (fs j) (gs j)).symm)

end MatchesArrow
end Sight
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom
