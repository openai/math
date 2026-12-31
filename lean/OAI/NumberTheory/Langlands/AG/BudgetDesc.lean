module

public import OAI.NumberTheory.Langlands.AG.ProperDescent
public import OAI.NumberTheory.Langlands.AG.WeakCut
import OAI.NumberTheory.Langlands.AG.Dense
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Proper descent of equivariant sections with singleton support fibres

For rational divisor classes it suffices to produce the section on a
proper perfect modification, as long as it vanishes off the set of points
with singleton geometric fibre. Invariance descends too, by surjectivity
on arrow points.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p]
variable {f : Y ⟶ X}

public lemma Space.Pt.exists_perfect_repr (x : X.Pt) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : PerfectRing K p)
      (y : X (CommAlgCat.of k K)), point y ⊥ = x := by
  induction x using Pt.inductionField with | point K x =>
    let L := AlgebraicClosure K
    let φ : CommAlgCat.of k K ⟶ CommAlgCat.of k L :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k K L)
    have := ZeroCast.algebra k L p
    have := ZeroCast.charP L p
    have : PerfectRing L p := by infer_instance
    exact ⟨L, _, _, this, X.map φ x, (point_map φ x ⊥).trans
      (congrArg (point x) (Subsingleton.elim ..))⟩


open EQC in
public lemma EQC.inv_of_pull {M : EQC G} (hm : M.val.IsBundle)
    (s : M.val.Sec) (hr : Reduced G.arr)
    (F : GD.Map H G f) (ho : Function.Surjective (ptMap F.arr))
    (hi : ((pull F).obj M).Inv (s.pull f)) :
    M.Inv s := by
  rw [inv_iff, ← sub_eq_zero]
  apply QC.Sec.zero_of_dense_zero _ (hm.pull _) hr
  apply dense_univ.mono
  intro a _
  obtain ⟨b,rfl⟩ := ho a
  induction b using Pt.inductionField with | point K b =>
    let h : H.Edge b (H.src.app b) (H.tgt.app b) := ⟨rfl,rfl⟩
    have r {x y} (e : G.Edge (F.arr.app b) x y)
        (good : M.act e (s.eval x) = s.eval y) :
        (M.moveSec s).eval (F.arr.app b) = (s.pull G.tgt).eval (F.arr.app b) := by
      rcases e with ⟨rfl,rfl⟩
      exact good
    rw [ptMap_point, QC.Sec.zeroSet_field, QC.Sec.eval_sub, sub_eq_zero]
    exact r (h.push F) (hi h)


section
variable {M : QC X} (s : ((QC.pull f).obj M).Sec)

/-- Difference of values on pairs above the same point. -/
def deltaPair : ((QC.pull (pb.snd f f ≫ f)).obj M).Sec where
  eval t := M.move t.property (s.eval t.val.1) - (show M.obj (f.app t.val.2) from s.eval t.val.2)
  naturality {A B x y} φ e := by
    have a : Y.map φ x.val.1 = y.val.1 := congrArg (fun z => z.val.1) e
    have b : Y.map φ x.val.2 = y.val.2 := congrArg (fun z => z.val.2) e
    change M.map φ (show X.map φ (f.app x.val.2) = f.app y.val.2 by
      rw [← f.naturality,b]) _ = _
    erw [M.map_sub', M.map_move]
    rw [← s.naturality φ a, ← s.naturality φ b]
    erw [M.move_map]
    rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma eq_of_singles
    (hs : ∀ (K : Type) [Field K] [Algebra k K] [PerfectRing K p]
      (x y : Y (CommAlgCat.of k K)), f.app x = f.app y → point x ⊥ ∈ s.nonvanishing → x = y)
    (L : CommAlgCat.{0} k) (hL : IsField L) (x y : Y L) (e : f.app x = f.app y) :
    M.move e (s.eval x) = s.eval y := by
  let : Field L := hL.toField
  have van (w : (pb f f).Pt) : w ∈ (deltaPair s).zeroSet := by
    obtain ⟨K,_,_,_,z,rfl⟩ := w.exists_perfect_repr p
    obtain ⟨⟨x,y⟩,e⟩ := z

    rw [QC.Sec.zeroSet_field]
    change M.move e (s.eval x) - (show M.obj (f.app y) from s.eval y) = 0
    by_cases g : x = y
    · subst y; simp
    have gx : s.eval x = 0 := not_ne_iff.mp fun u =>
      g (hs K x y e ((s.nonvanishing_field x).mpr u))
    have gy : s.eval y = 0 := not_ne_iff.mp fun u =>
      g (hs K y x e.symm ((s.nonvanishing_field y).mpr u)).symm
    rw [gx,gy]
    exact sub_eq_zero.mpr (M.move_zero _)
  let z : (pb f f) (CommAlgCat.of k L) := ⟨(x,y),e⟩
  have u := van (point z ⊥)
  rw [QC.Sec.zeroSet_field] at u
  exact sub_eq_zero.mp u

end

open EPicR in
public lemma EPicR.Shade.descPresent [ProperDescent k] [PerfectRing k p] (hp : PerfectPresentation X)
    (F : GD.Map H G f) (hx : Reduced G.arr) (hy : Reduced Y)
    (hu : UniversallyClosed f) (ho : Function.Surjective (ptMap f))
    (ha : Function.Surjective (ptMap F.arr))
    {c : EPicR G} (hc : RealCoeff.Rational c)
    {U : Set Y.Pt} (h : EPicR.Shade (EPicR.pull F c) U)
    (hs : ∀ (K : Type) [Field K] [Algebra k K] [PerfectRing K p]
      (x y : Y (CommAlgCat.of k K)), f.app x = f.app y → point x ⊥ ∈ U → x = y) :
    EPicR.Shade c (ptMap f '' U) := by
  obtain ⟨n,hn,l,e⟩ := hc
  have q := (Shade.nsmul_iff hn).mpr h
  rw [← map_nsmul, e, pull_of, shade_of] at q
  obtain ⟨m,hm,q⟩ := q
  rw [← Shade.nsmul_iff hn, e, shade_of]
  refine ⟨m, hm, ?_⟩
  rw [← map_nsmul] at q
  let L := (m • l).rep
  have ec : L.cls = m • l := EPic.cls_rep _
  obtain ⟨s,i,rfl⟩ := q.span (L := L.pull F) (by rw [← ec]; rfl)

  obtain ⟨t,te⟩ := ProperDescent.sec hp
    hu ho hy L.isLine.isBundle s (eq_of_singles p s hs)
  refine ⟨L, ec, t, EQC.inv_of_pull L.isLine.isBundle t hx F ha ?_, ?_⟩
  · rw [te]; exact i
  · erw [← te, t.nonvanishing_pull L.isLine.isBundle, image_preimage_eq _ ho]

open EPicR in
public lemma EPicR.Shade.desc [ProperDescent k] [PerfectRing k p] [PerfectLocal p X]
    (F : GD.Map H G f) (hx : Reduced G.arr) (hy : Reduced Y)
    (hu : UniversallyClosed f) (ho : Function.Surjective (ptMap f))
    (ha : Function.Surjective (ptMap F.arr))
    {c : EPicR G} (hc : RealCoeff.Rational c)
    {U : Set Y.Pt} (h : EPicR.Shade (EPicR.pull F c) U)
    (hs : ∀ (K : Type) [Field K] [Algebra k K] [PerfectRing K p]
      (x y : Y (CommAlgCat.of k K)), f.app x = f.app y → point x ⊥ ∈ U → x = y) :
    EPicR.Shade c (ptMap f '' U) := by
  exact Shade.descPresent p (PerfectLocal.perfectPresentation p X) F hx hy hu ho ha hc h hs

end OAI.NumberTheory.Langlands.AG
