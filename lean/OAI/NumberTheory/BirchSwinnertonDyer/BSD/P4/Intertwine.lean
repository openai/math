module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Played

/-!
# Naturality in coefficients and cutoffs

Equivariance plus transition conditions at the two frames imply
a matrix identity in Laurent and, after clearing, on the tile ring.
Comparing cleared presentations gives the result on scalar ponds.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P3 P2 SharedCat Surf Disk Common Hodge
open scoped SharedCat.Cut

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

variable {κ : Type} [Fintype κ] [DecidableEq κ]

namespace MatRep

variable {X : LocalRep p ι} {Y : LocalRep p κ} {a : Matrix κ ι ℤ_[p]}

lemma IsEquivariant.contAct (e : X.IsEquivariant Y a) (o : Dir) :
    Y.contAct o * a.map (algebraMap _ _) = a.map (algebraMap _ _) * X.contAct o := by
  refine Matrix.ext fun i j => ContinuousMap.ext fun g => ?_
  let f := ContinuousMap.evalAlgHom ℤ_[p] ℤ_[p] g
  change (Y.contAct o * a.map (algebraMap _ _)).map f i j =
    (a.map (algebraMap _ _) * X.contAct o).map f i j
  rw [Matrix.map_mul, Matrix.map_mul]
  cases o
  · exact congrArg (· i j) (e _)
  · exact congrArg (· i j) (e _)

variable (h : EdgeProfile p)

lemma IsEquivariant.maskAct (e : X.IsEquivariant Y a) (o : Dir) :
    o.mat (Y.maskAct h) * a.map (algebraMap _ _) =
      a.map (algebraMap _ _) * o.mat (X.maskAct h) := by
  have ae : (a.map (algebraMap _ _)).map h.maskCont = a.map (algebraMap _ _) :=
    Matrix.ext fun _ _ => h.maskCont.commutes _
  rw [mat_maskAct,mat_maskAct,← ae,← Matrix.map_mul,← Matrix.map_mul,e.contAct]

variable {B C : MIso ι ι (Mer p)} {B' C' : MIso κ κ (Mer p)}
variable {F G : Matrix κ ι (AInf p)}

private lemma focus_x (f : Focus B B' a F) :
    (F.map h.x).map h.toLaurent = (B'.map h.xMer).inv * a.map (algebraMap _ _) *
      (B.map h.xMer).val := by
  have ae : (a.map (algebraMap _ _)).map h.xMer = a.map (algebraMap _ _) :=
    Matrix.ext fun _ _ => h.xMer_algebraMap _
  have eq : (F.map (Mer.of p)).map h.xMer = (F.map h.x).map h.toLaurent :=
    Matrix.ext fun _ _ => h.xMer_of _
  rw [← eq,f.map,Matrix.map_mul,Matrix.map_mul,ae]
  rfl


private lemma focus_y (f : Focus B B' a F) :
    (F.map h.y).map h.toLaurent = (B'.map h.yMer).inv * a.map (algebraMap _ _) *
      (B.map h.yMer).val := by
  have ae : (a.map (algebraMap _ _)).map h.yMer = a.map (algebraMap _ _) :=
    Matrix.ext fun _ _ => h.yMer_algebraMap _
  have eq : (F.map (Mer.of p)).map h.yMer = (F.map h.y).map h.toLaurent :=
    Matrix.ext fun _ _ => h.yMer_of _
  rw [← eq,f.map,Matrix.map_mul,Matrix.map_mul,ae]
  rfl

lemma IsEquivariant.transport (e : X.IsEquivariant Y a)
    (f : Focus B B' a F) (g : Focus C C' a G) (o : Dir) :
    o.mat (Y.transport h B' C') * (o.src (F.map h.x) (G.map h.y)).map h.toLaurent =
    (o.dest (F.map h.x) (G.map h.y)).map h.toLaurent * o.mat (X.transport h B C) := by
  have both (r : Dir) :
      (r.dest (F.map h.x) (G.map h.y)).map h.toLaurent =
        (r.dest (B'.map h.xMer) (C'.map h.yMer)).inv * a.map (algebraMap _ _) *
          (r.dest (B.map h.xMer) (C.map h.yMer)).val := by
    cases r
    · exact focus_x h f
    · exact focus_y h g
  have src := both o.rev
  simp only [Dir.dest_rev] at src
  rw [src,both,mat_transport,mat_transport]
  simp only [Matrix.mul_assoc,MIso.val_inv_mul]
  rw [← Matrix.mul_assoc (o.mat _), e.maskAct, Matrix.mul_assoc]

lemma IsEquivariant.intertwine {o : Dir}
    {u T v T'} (e : X.IsEquivariant Y a)
    (f : Focus B B' a F) (g : Focus C C' a G)
    (t : X.IsClear h o B C u T) (t' : Y.IsClear h o B' C' v T') :
    u • (T' * o.src (F.map h.x) (G.map h.y)) =
    v • (o.dest (F.map h.x) (G.map h.y) * T) := by
  apply Matrix.map_injective h.toLaurent_injective
  have ms (c) (A : Matrix κ ι h.R) :
      (c • A).map h.toLaurent = h.toLaurent c • A.map h.toLaurent :=
    Matrix.ext fun _ _ => map_mul h.toLaurent _ _
  dsimp only
  rw [ms,ms,Matrix.map_mul,Matrix.map_mul,t.map,t'.map,Matrix.smul_mul,Matrix.mul_smul,
    e.transport h f g,smul_comm]

end MatRep

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y : I} {E E' : Cut Seam}
variable {ps qs : List (Cut (SBase p I))} {P P' : Cut (SBase p I)}

namespace Sense
open _root_.MeasureTheory MeasureTheory SimpleFunc

theorem Walk.prism_impl {j : Job p ι} {k : Job p κ}
    (w : S.Walk x y E ps j P) (z : S.Walk x y E ps k P)
    (h : j.o = k.o) {a} (e : j.X.IsEquivariant k.X a)
    {F G} (f : j.X.Prism k.X j.cx k.cx a F) (g : j.X.Prism k.X j.cy k.cy a G) (i l) :
    (∑ r, (S.walk x y E ps k P i r).prepend
      (S.pondAct (j.o.src x y) (w.src_live _)
        (Mist.red p S.n ((j.o.src F G) r l)))) =
    ∑ r, (S.walk x y E ps j P r l).append
      (S.pondAct (j.o.dest x y) (w.dest_live _)
        (Mist.red p S.n ((j.o.dest F G) i r))) := by
  let b := w.bay
  apply b.eq_of_tiles w.toWade
  obtain ⟨_,pd,-⟩ := w.budget
  obtain ⟨_,pd',-⟩ := z.budget
  filter_upwards [tiles_table b.compact w.valid pd Set.univ,
    tiles_table b.compact z.valid pd' Set.univ, tiles_basic Set.univ]
  rintro s ⟨T⟩ ⟨T'⟩ ⟨m,⟨θ,hθ⟩,-⟩
  have fx (q : PhasePair p) (hq : q ∈ s) :
      Focus (j.X.frame T.ix) (k.X.frame T'.ix) a (F.map (evalRingHom q.1)) := by
    rw [← T.x q hq,← T'.x q hq]; exact f q.1
  have gy (q : PhasePair p) (hq : q ∈ s) :
      Focus (j.X.frame T.iy) (k.X.frame T'.iy) a (G.map (evalRingHom q.2)) := by
    rw [← T.y q hq,← T'.y q hq]; exact g q.2
  let X := (F.map (evalRingHom θ.1)).map (b.lid s).x
  let Y := (G.map (evalRingHom θ.2)).map (b.lid s).y
  have ix (r c) : b.Ink w.toWade m (X r c)
      (S.pondAct x w.left (Mist.red p S.n (F r c))) := by
    refine b.ink_x w.toWade m (fun q hq => ?_)
    rw [← (fx q hq).eq (fx θ hθ) rfl]
    rfl
  have iy (r c) : b.Ink w.toWade m (Y r c)
      (S.pondAct y w.right (Mist.red p S.n (G r c))) := by
    refine b.ink_y w.toWade m (fun q hq => ?_)
    rw [← (gy q hq).eq (gy θ hθ) rfl]
    rfl
  have src (o : Dir) (r c) : b.Ink w.toWade m (o.src X Y r c)
      (S.pondAct (o.src x y) (w.src_live _) (Mist.red p S.n (o.src F G r c))) := by
    cases o
    · exact iy r c
    · exact ix r c
  have dst (o : Dir) (r c) : b.Ink w.toWade m (o.dest X Y r c)
      (S.pondAct (o.dest x y) (w.dest_live _) (Mist.red p S.n (o.dest F G r c))) := by
    cases o
    · exact ix r c
    · exact iy r c
  refine Bay.Played.cross
    (Bay.Played.sum fun r => (b.played_walk z m T' i r).prepend (src j.o r l))
    (Bay.Played.sum fun r => (b.played_walk w m T r l).append (dst j.o i r)) ?_
  have c' := T'.clear
  rw [← h] at c'
  exact congrArg (· i l)
    (e.intertwine (b.lid s) (fx θ hθ) (gy θ hθ) T.clear c')

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
