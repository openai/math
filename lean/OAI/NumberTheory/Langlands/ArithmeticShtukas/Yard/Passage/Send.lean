module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Passage
public import OAI.NumberTheory.Langlands.Cloud.SpreeSeq

/-!
# Recore sending active arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]


namespace Passage

variable (q : Passage) (w : Height)

variable {X Y Z : q.N}

def send (f : q.D.B.Arr X Y) : q.D'.B.Arr (q.img X) (q.img Y) :=
  q.emb.mat f

lemma send_map (f : Mor X Y) :
    q.send (q.through.map f) = q.through'.map (q.F.map f) := rfl

lemma send_seq (f : q.D.B.Arr X Y) (g : q.D.B.Arr Y Z) :
    q.send (f ≫ₐ g) = q.send f ≫ₐ q.send g := q.emb.mat_seq _ _

lemma send_aid (X : q.N) :
    q.send (aid (q.through X)) = aid _ := q.emb.mat_aid X

lemma send_zero (X Y : q.N) :
    q.send (0 : q.D.B.Arr X Y) = 0 := q.emb.mat_zero

lemma send_add (f g : q.D.B.Arr X Y) :
    q.send (f + g) = q.send f + q.send g := q.emb.mat_add _ _

lemma send_wr (f : q.D.B.Arr X Y) (Z : q.N) :
    q.send (q.D.B.A.wr f Z) = q.D'.B.A.wr (q.send f) (q.img Z) := by
  have h := q.emb.wr_square f Z
  erw [AF.map_aid, AF.map_aid, Mor.aid_seq, Mor.seq_aid] at h
  exact h.symm

lemma send_wl (Z : q.N) (f : q.D.B.Arr X Y) :
    q.send (q.D.B.A.wl Z f) = q.D'.B.A.wl (q.img Z) (q.send f) := by
  erw [Active.wl, send_seq, send_seq, send_wr, send_map, send_map, F_braid, F_braid_inv]
  rfl

abbrev medium := q.dye.medium
abbrev medium' := q.dye'.medium

lemma send_ok {w : ℝ} {f : q.D.B.Arr X Y} (h : (q.medium w).ok f) :
    (q.medium' w).ok (q.send f) :=
  q.ok _ h

abbrev eye := q.D.eye w
abbrev eye' := q.D'.eye w

abbrev redirect (X : q.N) :
    Wash ((q.eye w).eval X) ((q.eye' w).eval (q.img X)) :=
  q.emb.spree.tintWash w X

lemma spread_redirect (X : q.N) (p) :
    q.d'.spread w _ (q.redirect w X p) = q.emb.sub (q.d.spread w X p) :=
  q.emb.spree.spread_tintWash p

private lemma tint_push {A B : Cloud} (e : A.Emb B) {X Y : A.N} (f : A.W.Mat X Y) (p) :
    e.spree.tintWash w _ (((A.W.iris w).map f).push p) =
      ((B.W.iris w).map (e.mat f)).push (e.spree.tintWash w _ p) := by
  apply (B.spread w _).injective
  erw [Spree.spread_tintWash, Cloud.spread_push, Cloud.spread_push, Spree.spread_tintWash]
  exact (e.sub_push ..).trans (congrArg (fun u => Mor.push u _) (e.arr_coeff w f))

private lemma tint_pull {A B : Cloud} (e : A.Emb B) {X Y : A.N} (f : A.W.Mat X Y) (p) :
    e.spree.tintWash w _ (((A.W.iris w).map f).pull p) =
      ((B.W.iris w).map (e.mat f)).pull (e.spree.tintWash w _ p) := by
  apply (B.spread w _).injective
  erw [Spree.spread_tintWash, Cloud.spread_pull, Cloud.spread_pull, Spree.spread_tintWash]
  exact (e.sub_pull ..).trans (congrArg (fun u => Mor.pull u _) (e.arr_coeff w f))

lemma redirect_push (f : q.D.B.Arr X Y) (p) :
    q.redirect w Y (((q.eye w).map f).push p) =
      ((q.eye' w).map (q.send f)).push (q.redirect w X p) :=
  tint_push w q.emb f p

lemma redirect_pull (f : q.D.B.Arr X Y) (p) :
    q.redirect w X (((q.eye w).map f).pull p) =
      ((q.eye' w).map (q.send f)).pull (q.redirect w Y p) :=
  tint_pull w q.emb f p

lemma redirect_range (f : q.D.B.Arr X Y) :
    q.redirect w Y ((q.eye w).map f).range =
      ((q.eye' w).map (q.send f)).range := by
  rw [← Mor.push_top, redirect_push, RankMono.map_top, Mor.push_top]

lemma redirect_ker (f : q.D.B.Arr X Y) :
    q.redirect w X ((q.eye w).map f).ker =
      ((q.eye' w).map (q.send f)).ker := by
  rw [← Mor.pull_bot, redirect_pull, RankMono.map_bot, Mor.pull_bot]

end Passage
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
