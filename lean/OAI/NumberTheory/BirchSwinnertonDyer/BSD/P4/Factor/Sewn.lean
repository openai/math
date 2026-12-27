module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Watch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor.Oblique

/-!
# Uniqueness of the wide wires in K

Detector injection, fan, and padding give comparison independent of
log lengths (above the common minimum `eye`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory Limits ShelfSpot
open scoped NNReal

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R}
    (X : Dawn S.toHorizon) (C : Catalog R M n) {j : Job R M n b I S}
    {D E : OTb b I} {s t : Span b.u}

namespace Kit

variable {X C} (z z' : Kit X C j)

private lemma tight (d : j.Wide D) (h : j.Detect D j.eye) :
    (z.near.tie d).Lift (z'.near.tie d) (𝟙 _) :=
  (z'.read_lsm d z'.long h).lift_of_comp (by rw [Category.id_comp]; exact z.read d z.long)

private lemma stitch_null (d : j.Wide D) (n : D.Null) :
    (z.near.tie d).Lift (z'.near.tie d) (𝟙 _) := by
  obtain ⟨e, _, _, f, a, h⟩ := Job.Wide.fan d n
  refine (z.cover f a).test
    (without_expected_type Liminal.resums e.expBatch (z.near.tie d) (z'.near.tie d)) ?_
  have l := (z.pull e.drop).tight (z'.pull e.drop) (f.wideN a) h
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  exact without_expected_type (l.comp (z'.cover f a).lift).congr (Category.id_comp _)

private lemma stitch (d : j.Wide D) :
    (z.near.tie d).Lift (z'.near.tie d) (𝟙 _) := by
  obtain ⟨_,l,n,e⟩ := D.exists_null_ge_wideWith j.margin
  apply (z'.near.rise d e l).lift_of_comp
  rw [Category.id_comp, ← Category.comp_id (j.pq.hop (wi l))]
  exact (z.near.rise d e l).lift.comp (z.stitch_null z' e n)

lemma sewn (d : j.Wide D) :
    (z.near.tie d).Same (z'.near.tie d) :=
  ⟨z.stitch z' d, z'.stitch z d⟩

lemma pixel_slate (p : j.Course C) (d : j.Wide D) (h : Slate j.c s.val) :
    z.near.Pixel d s (j.pmark X C d s) := by
  obtain ⟨k,l⟩ := p.cases z.fits h
  have e := k.kit.sewn z d
  obtain ⟨a,m,g⟩ := k.kit.pixel d l
  exact ⟨a.replace e (Rig.lIso_refl _), fun u => (m u).replace e (Rig.lIso_refl _),
    fun u => (g u).replace e (Rig.lIso_refl _)⟩

end Kit

variable {X C} in
lemma Job.Course.haveKit (p : j.Course C) (fits : X.Fits (S := S)) :
    Nonempty (Kit X C j) :=
  let ⟨k,_⟩ := p.cases fits j.slate_H
  ⟨k.kit⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
