module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Low
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Splice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Unwind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Baste
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Admit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.High

/-!
# All seeds

* Stamp criterion: if the kernel is seeded, so too the sequence.
* Primary induction. The low letter and dual Tate steps give all twists.
  Stamp criterion plus duality lets us continue on both signs together
  through stamp generation. Thus solos on all letters.
* Both signs of all designations: low already handled; stamp as above.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
open _root_.CategoryTheory CategoryTheory P2

variable {R : Realization} [R.World]

section
variable (A B C : Primary) {i : A.obj ⟶ B.obj} {p : B.obj ⟶ C.obj}
    (d : Coeff.Stamp i p)

public lemma Honors.stamp {H : Request → Prop} {L : Model R}
    (h : Honors H L) (a : H (Solo R (.plus A))) :
    Green L.Allows ((Rod.design A B C d.designated).Suite R) := by
  have x := h.word (leafy_twig a)
  have w : Green L.Allows (Solo R (.base C.obj.ι)) := h.word (by simp [Leafy])
  have y : Green L.Allows (Solo R (.plus C)) :=
    w.imp fun _ t => summand t _ (Patch.ofIso_whole d.kTrivial.kIso.symm)
  have z : Green L.Allows (fun _ r => r.b.Light) :=
    ⟨0, Filter.Eventually.of_forall fun _ _ _ _ o => o.light⟩
  have g : (Rod.design A B C d.designated).Good := Rod.good_design d.designated
  exact (x.and (y.and (z.and (g.sensor R).fit))).imp fun _ ⟨u,v,l,k⟩ =>
    splice k (stampLift A B C d l u v) u v

private lemma stamp_seed (a : Bud R (.plus A))
    (a' : Bud R (.minus A)) (c' : Bud R (.minus C)) :
    Evergreen ((Rod.design A B C d.designated).Suite R) ∧
    Evergreen ((Rod.design A B C d.designated).back.Suite R) :=
  have j : Evergreen ((Rod.design A B C d.designated).Suite R) :=
    fun _ m =>
      let ⟨_,k,h⟩ := grand R m
      (h.stamp A B C d a).restrict (fun _ => k.allows)
  ⟨j, j.dual ⟨rfl,rfl⟩ (Rod.good_design _) a' c'⟩

end

variable (R)

private theorem prim (V : Primary) :
    Bud R (.plus V) ∧ Bud R (.minus V) := by
  induction V using Primary.twist_induction with
  | low A a => exact ⟨low_pos R A a, low_neg R A a⟩
  | twist A B _ e _ _ x =>
    have u := Evergreen.mul x.1 (low_pos R _ Primary.low_tate)
    have v := Evergreen.mul x.2 (neg_tate R)
    let t := A.obj.tensorTateIso ≪≫ eqToIso e.symm
    exact ⟨u.iso _ t, v.iso _ (eqToIso (A.obj.dual_tensor _).symm ≪≫ Coeff.dualCongr t)⟩
  | stamp A B C _ _ d x z =>
    have j := stamp_seed A B C d x.1 x.2 z.2
    exact ⟨j.1.middle, j.2.middle⟩
  | sum A B x y =>
    exact ⟨Evergreen.sum x.1 y.1 _ rfl, Evergreen.sum x.2 y.2 _ (A.obj.dual_sum B.obj)⟩
  | iso A B e x =>
    exact ⟨Evergreen.iso x.1 _ e, Evergreen.iso x.2 _ (Coeff.dualCongr e)⟩

public theorem bud : ∀ a, Bud R a
  | ⟨A,false⟩ => (prim R A).1
  | ⟨A,true⟩ => (prim R A).2

public theorem flags : Flags R Evergreen := by
  intro A B C i p d
  rcases d.tag with ⟨a,b,c⟩ | s
  · exact low_seq R d a b c
  · exact stamp_seed A B C s (bud R _) (bud R _) (bud R _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
