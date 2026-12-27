module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Cargo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.TouchImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gale.GaleSwap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surf.Job.Jets
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess

/-! # Transport of jet columns, hence jet rows

Reduce to the double leg slot; the thick edge vanishes there. Test at a
shallower window. The `Couples` factorization there gives success against
all sink tests since both xi actions are killed on the double leg slot.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory Limits LegTwist Filter Module
open scoped SharedCat.Cut

variable {I : Type} [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {p : Nat.Primes} {S : Sense R p I}
variable {qs : List (Cut (STw p I))}

namespace Sense.Passage
variable (q : Passage I) (bg : Option (Wrd I)) {u v : q.A.obj.ι → Mist p}
variable {L N : Cut Leg} {M : ℕ}

lemma via_couples (h : Surf.Couples (q.cross.job p) q.E u v L N M)
    (mx : S.Killed qs (legCut q.x L)) (my : S.Killed qs (legCut q.y N))
    (hk : S.Killed [legCut q.x L, legCut q.y N] (edgeCut q.x q.y q.E)) :
    q.KeepsColumn bg u v mx.moored_leg my.moored_leg (p ^ M) := by
  let rs : List (Cut (STw p I)) := [legCut q.cross.x L, legCut q.cross.y N]
  have left : S.Killed rs (legCut q.cross.x L) := S.killed List.mem_cons_self
  have right : S.Killed rs (legCut q.cross.y N) := S.killed (by simp [rs])
  have hr : S.ClearView rs q.cross.both := S.clearView_leg_pair q.ne L N
  have hr' : S.Restr rs qs := S.restr_cons.mpr ⟨mx,S.restr_cons.mpr ⟨my,S.restr_nil _⟩⟩
  obtain ⟨D,hD⟩ := left.moored_leg
  have w := q.walkable p
  have c := S.channel_race w.ne w.compact List.mem_cons_self D
  refine q.keeps_column bg u v c hr (S.restr_race hk hD) hr' _ ?_
  intro i s t st B σ hσ
  obtain ⟨A,D,e⟩ := h le_rfl (c.rides w) i
  have he : q.skew u v c i = (c.rides w).skew u v i := rfl
  rw [he,e,Sat.add_app,Sat.append_app,Sat.append_app,Preadditive.add_comp,
    Category.assoc,Category.assoc,hσ.xi c.left left,hσ.xi c.right right,
    comp_zero,comp_zero,add_zero]

end Sense.Passage

namespace Gale
variable {A : Primary} {x y : Gale} {E : Cut Seam} {u v : A.obj.ι → Mist p}
variable {z : A.dR p}

open Common.Hodge in
lemma sprays (h : x.Col A z (Brume.ofMist p ∘ u)) :
    (A.obj.localRep p).Sprays x.c x.a x.b x.τ z u := by
  refine ⟨x.ab,x.bc, fun q j hj i => ?_⟩
  rw [← Jet.eq_zero,map_sub,sub_eq_zero, ← legJ_apply, ← Vapor.eval_ofMist q j hj]
  exact (congrArg (Vapor.eval q j hj) (h i)).trans
    (congrArg (· i ()) (Vapor.eval_col A x.a x.b x.τ x.c z q j hj))

lemma windCols_of_couples (hf : Forward E x.c y.c)
    (ht : Thick x y E) {M}
    (h : Surf.Couples (A.job p .toX x.c y.c) E u v x.cut y.cut M) :
    WindCols A x y E (Brume.ofMist p ∘ u) (Brume.ofMist p ∘ v) M := by
  intro R _ I _ _ S i j P ps w bg
  have hk : S.Killed [legCut i x.cut, legCut j y.cut] (edgeCut i j E) :=
    Sense.Impl.killed_thick (hab := x.ab) (hcd := y.ab) w.ne ht
      (S.killed List.mem_cons_self)
      (S.killed (List.mem_cons_of_mem _ List.mem_cons_self))
  let q : Sense.Passage I := ⟨A,i,j,x.c,y.c,E,P,w.ne,hf,w.pays⟩
  exact q.via_couples bg (L := x.cut) (N := y.cut) h w.first w.second hk

lemma thickWindCols (hc : E.val.Compact) (hf : Forward E x.c y.c) (ht : Thick x y E)
    (hx : x.Col A z (Brume.ofMist p ∘ u)) (hy : y.Col A z (Brume.ofMist p ∘ v)) :
    ∀ᶠ M in atTop, WindCols A x y E (Brume.ofMist p ∘ u) (Brume.ofMist p ∘ v) M := by
  have ok : (A.job p .toX x.c y.c).Valid E := ⟨⟨_,A.height_spec.localRep p⟩,hf⟩
  exact (Surf.Job.couples ok hc (sprays hx) (sprays hy)).mono fun _ => windCols_of_couples hf ht

lemma Impl.thickWindRows (A : Primary)
    (hc : E.val.Compact) (hf : Forward E x.c y.c)
    (ht : Thick x y E) (l : Dual ℚ_[p] (A.dR p)) :
    ∀ᶠ k in atTop, WindRows A x y E l k :=
  of_windCols (fun _ _ _ => thickWindCols hc hf ht) l

end Gale
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
