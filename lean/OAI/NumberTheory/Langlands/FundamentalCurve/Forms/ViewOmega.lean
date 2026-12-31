module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Oculus.ViewNull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Harmonic
import OAI.NumberTheory.Langlands.FundamentalCurve.LCQAction

/-!
# Descending representation of any section from the root

Use sheafification on the root, witness a comparison with the other
presentation originally over the closed test, then descend the match.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms
open CategoryTheory Sites Cardinal Filter Oculus

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} {d : Deco R}

theorem Deco.hom_of_push {S} {d' : Deco S} {f : R ⟶ S} (h : d.push f = d') :
    d.Hom d' f := h ▸ d.hom_push f

namespace Rooted

lemma hom (r : Rooted d) : r.o.Hom d r.g := Deco.hom_of_push r.pushed

variable {r : Rooted d}

lemma Lift.arrow {v : Oculus R} (w : r.Lift v) : r.o.Hom w.dec w.g :=
  Deco.hom_of_push w.pushed

variable [Points k] [HaveOmega k]

private def Simple (r : Rooted d) (a : r.o.O) : Prop :=
  ∃ (S : CommAlgCat.{0} k) (d' : Deco S) (f : r.B ⟶ S) (p : r.o.push f = d')
    (j : S ⟶ R) (z : Expr d'), Generated f ∧
      Expr.realize z = (Deco.hom_of_push p).omap a ∧ f ≫ j = r.g

private lemma locally_simple (r : Rooted d) (a : r.o.O) :
    ∃ (ι : Type) (_ : Finite ι) (x : ι → R),
      Ideal.span (Set.range x) = ⊤ ∧ ∀ i, Simple (r.localize (x i)) a := by
  obtain ⟨t,ht,H⟩ := ((leaf (omega_locally a)).pull r.hom.arrow).principal_finset r.closed
  change Finset R at t
  refine ⟨t, inferInstance, Subtype.val, by simpa using! ht, fun i => ?_⟩
  obtain ⟨Y,f,cf,hf,⟨z,hz⟩,l,e⟩ := Locally.holds
    (H i.val i.property (d.hom_push (toAway R i.val)).arrow (toAway_unit ..))
  exact ⟨_, Deco.obj Y,(baseMap f).unop,(Deco.cartesian_iff f).mp cf, (baseMap l).unop,z,hf,hz,by
    rw [← unop_comp,← baseMap_comp,e,baseMap_comp]
    rfl⟩

variable [HaveComponent k] [Points.AccessAPI k]

private lemma simple {a : r.o.O} {y : Expr d} (s : Simple r a)
    (e : Expr.realize y = r.hom.omap a) :
    ∀ᶠ v in views R, ∀ (w : r.Lift v) z, Expr.map w.hom z = y →
      Expr.realize z = w.arrow.omap a := by
  obtain ⟨S,d',f,p,j,x,hf,hx,hj⟩ := s
  have g : d'.Hom d j := Deco.hom_of_push (by rw [← p,Deco.push_push,hj,r.pushed])
  have n : Null d (y - Expr.map g x) := (Expr.realize_eq_zero _).mp (by
    rw [map_sub,e, ← Deco.Hom.omap_realize,hx,← Deco.Hom.omap_comp,sub_eq_zero]
    congr 2
    exact hj.symm)
  filter_upwards [hf j, sees_null r n] with v H J w z hz
  obtain ⟨l,hl,hl'⟩ := H w.g (hj.trans w.comm)
  have g' : d'.Hom w.dec l := Deco.hom_of_push (by rw [← p,Deco.push_push,hl',w.pushed])
  have : Expr.realize (z - Expr.map g' x) = 0 := (Expr.realize_eq_zero _).mpr
    (J w _ (by rw [map_sub,hz,← Expr.map_comp]; congr 3; exact hl.symm))
  rw [map_sub,← Deco.Hom.omap_realize,hx,← Deco.Hom.omap_comp,sub_eq_zero] at this
  rw [this]
  congr 2

lemma descending {a : r.o.O} {y : Expr d} (e : Expr.realize y = r.hom.omap a) :
    ∀ᶠ v in views R, ∀ (w : r.Lift v) z, Expr.map w.hom z = y →
      Expr.realize z = w.arrow.omap a := by
  obtain ⟨ι,_,x,hx,H⟩ := locally_simple r a
  have hi i : Expr.realize (y.restrict (x i)) = (r.localize (x i)).hom.omap a := by
    rw [← Deco.ores_realize,e,Deco.ores,← Deco.Hom.omap_comp]
  filter_upwards [around hx (fun i => simple (H i) (hi i))]
  rintro v ⟨t,et,ht,J⟩ w z hz
  refine Deco.ores_ext t ht (fun i => ?_)
  rw [Deco.ores_realize,Deco.ores,← Deco.Hom.omap_comp]
  exact J i (w.localize _ _) _ (by rw [map_restrict,hz])

end Rooted
end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
