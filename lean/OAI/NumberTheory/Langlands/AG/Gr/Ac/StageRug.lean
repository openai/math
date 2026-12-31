module

public import OAI.NumberTheory.Langlands.AG.StagePerfect
public import OAI.NumberTheory.Langlands.AG.Gr.Stage
public import OAI.NumberTheory.Langlands.AG.QC.Move

import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.PairDesc

/-! # Descending a line on a torsor; Stage implies Rug -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr.Ac
open Space

variable {k : Type} [Field k]
  {G X Y : Space k} [Gr G] {a : Ac G X}
  {A : CommAlgCat.{0} k}

namespace IsTorsor

variable {f : X ⟶ Y} (t : a.IsTorsor f)

private def ride (x y : X A) (e : f.app x = f.app y) : G A :=
  (t.unique _ _ e).exists.choose

private lemma ride_act (x y : X A) (e) : a.act (t.ride x y e) x = y :=
  (t.unique _ _ e).exists.choose_spec

private def transition : (GD.pair f).Map a.gd (𝟙 _) where
  arr :=
    { app u := (t.ride _ _ u.2,u.val.1)
      naturality φ u := Prod.ext (by
        apply t.free (x := X.map φ u.val.1)
        refine (t.ride_act _ _ ((GD.pair f).arr.map φ u).2).trans ?_
        exact (congrArg (X.map φ) (t.ride_act _ _ u.2).symm).trans (a.natural ..)) rfl }
  src _ := rfl
  tgt x := t.ride_act _ _ x.2
  comp := by
    rintro A u v e
    refine Prod.ext ?_ rfl
    apply t.free (x := u.val.1)
    refine (t.ride_act _ _ ((GD.pair f).comp u v e).2).trans ?_
    change v.val.2 = a.act (t.ride _ _ v.2 * t.ride _ _ u.2) _
    rw [a.mul_act,ride_act,show u.val.2 = v.val.1 from e,ride_act]


public structure Lobby (f : X ⟶ Y) (M : ELine a.gd) where
  L : QC.Line Y
  iso : M.sheaf.val ≅ (L.pull f).sheaf
  read {A : _} {x : X A} {z} (e : f.app x = z) : M.sheaf.val.obj x ≃ₗ[A] L.sheaf.obj z
  map {A B : _} {x : X A} {y : X B} {z w} (φ : A ⟶ B)
    (e : f.app x = z) (d : f.app y = w) (i : X.map φ x = y) (j : Y.map φ z = w) (m) :
    read d (M.sheaf.val.map φ i m) = L.sheaf.map φ j (read e m)
  act {A : _} {x y : X A} {z} (e : f.app x = z) (d : f.app y = z)
    {α} (h : a.gd.Edge α x y) (m) :
    read d (M.sheaf.act h m) = read e m

include t in
public lemma lobby (M : ELine a.gd) : Nonempty (Lobby f M) := by
  obtain ⟨d⟩ := EQC.PairDesc.exists t.surj ((EQC.pull t.transition).obj M.sheaf)
  refine ⟨⟨⟨_,d.rank t.surj M.isLine⟩,d.iso,d.equiv,d.map,?_⟩⟩
  intro A x y z e i α h m
  have : α = (t.ride x y (e.trans i.symm),x) := by
    obtain ⟨g,w⟩ := α
    obtain ⟨rfl,k⟩ := h
    exact Prod.ext (t.free (k.trans (t.ride_act _ _ (e.trans i.symm)).symm)) rfl
  subst α
  exact d.equiv_act e i m

end IsTorsor

variable [AmpleAPI]

public lemma Stage.of_affine (a : Ac G X) (q : QP X) (s : Smooth (toPt X))
    (d : ∃ n, PureDim X n) (h : IsAffine X) : a.Stage :=
  ⟨q,s,d,.one _, h.ample _⟩

public lemma Stage.rug (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (ha : a.Stage) (g : Actor G) : (a.perfection p).Rug p := by
  have := g.qp
  have := ha.qp
  refine ⟨inferInstance,inferInstance,?_⟩
  intro B P T _ _ _ b f q bs bd ht hu
  have := ht.scheme g.smooth
  have tw := b.isTwist a ht
  let R := b.twist a
  have : Zariski R := inferInstanceAs (Zariski (b.prod a).quot)
  obtain ⟨L,amp⟩ := ha.ample
  have eqv : (b.prod a).Equivariant a Space.prod.snd := fun _ _ _ => rfl
  obtain ⟨d⟩ := tw.proj.lobby (L.pull eqv.gdMap)
  obtain ⟨qp,s,n,h⟩ := tw.stadium ⟨inferInstance,bs,bd⟩ ⟨ha.qp,ha.smooth,ha.pure⟩ amp
    (L := d.L) d.iso
  obtain ⟨i,_⟩ := (tw.proj.after_perfection p).iso_over hu
    (asIso (bisect p P X)) (equiv_bisect p b a)
  exact ⟨n,inferInstance,R,qp,s,h,i.hom,
    fun _ _ => (isIso_iff_bijective i.hom).mp inferInstance _⟩

end OAI.NumberTheory.Langlands.AG.Gr.Ac
