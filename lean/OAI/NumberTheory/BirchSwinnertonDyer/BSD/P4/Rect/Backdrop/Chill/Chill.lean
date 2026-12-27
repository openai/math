module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Frozen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Bluster
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Star

/-!
# Strong prices on physical steps
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide Depth

open P3.Stars

variable {C : Context} {ι J : Type} {u : ι → ℝ}

variable {D : ι → Backdrop C} {s : ι → Scene}

namespace Chill
variable (h : Chill u D s) (Y : Primary)
include h

lemma fair :
    Shore.Fair u (fun i => (D i).pilot Y (h.here i)) := by
  exact h.ctrl.fair Y h.geo


variable {I : ι → Slab}
lemma stage (m : (Set.range I).Finite) :
    C.R.W.tameA.GoodObj u (fun i => ((D i).road Y (h.here i)).step (I i).lo (I i).hi) := by
  have := m.to_subtype
  apply TameSys.GoodObj.locally
  refine (Locally.cases (Set.rangeFactorization I)).mono ?_
  rintro J _ f ⟨L,k⟩
  refine (((h.reindex f).fair Y).fleet.step L.val.lo L.val.hi).congr (fun j => ?_)
  rw [← k j]; rfl

lemma stepZ (m : (Set.range I).Finite) :
    C.R.W.tameA.GoodObj u (fun i => (D i).stepZ Y (s i) (I i)) :=
  (h.stage Y m).congr (fun i => ((D i).gauge_eq Y (h.here i) _).symm)


lemma step (m : (Set.range I).Finite) :
    (hard C).GoodObj u (fun i => (D i).step Y (s i) (I i)) :=
  (paysHard C).obj (h.stepZ Y m)

lemma gauge_hom (m : (Set.range I).Finite) :
    C.R.W.tameΛ.strong.GoodMap u (fun i => ((D i).gauge Y (h.here i) (I i)).hom) := by
  have g : C.R.W.tameΛ.strong.GoodObj u (fun i => (payΛ C).obj ((D i).step Y (s i) (I i))) :=
    h.step Y m
  exact g.eqToHom (fun i => (D i).gaugeΛ_eq Y (h.here i) _)

lemma gauge_inv (m : (Set.range I).Finite) :
    C.R.W.tameΛ.strong.GoodMap u (fun i => ((D i).gauge Y (h.here i) (I i)).inv) :=
  ((Shore.preserves_strong C.R).obj (h.stage Y m)).eqToHom (fun i => ((D i).gaugeΛ_eq Y (h.here i) _).symm)

variable (I : Slab)

lemma see (c : ℝ) {a} (ma : TightPole u a)
    (ha : ∀ i, ((D i).wide Y (s i) c).High (a i)) :
    (hard C).GoodMap u (fun i => (D i).see Y (s i) I c (ha i)) := by
  rcases le_total I.hi I.lo with empty|ok
  · exact TameSys.GoodMap.zero.congr (fun i => ((D i).step_empty Y _ _ empty).eq_of_tgt ..)
  · refine (((h.fair Y).service.read ok ma ha).comp
      (h.gauge_inv Y (I:=fun _ => I) Set.finite_range_const)).congr (fun i => ?_)
    refine ((D i).see_gauge_assoc Y (h.here i) I ok _ _ _).symm.trans ?_
    rw [Iso.hom_inv_id, Category.comp_id]


/-- To price an arrow out of a step, test after the upper-end reading. -/
lemma test {a} (ma : TightPole u a)
    (hl : ∀ i, ((D i).wide Y (s i) I.lo).High (a i))
    (hr : ∀ i, ((D i).wide Y (s i) I.hi).High (a i))
    {Z : ι → QA C} {f : ∀ i, (D i).step Y (s i) I ⟶ Z i}
    (mf : (hard C).GoodMap u (fun i => (D i).see Y (s i) I I.hi (hr i) ≫ f i)) :
    (hard C).GoodMap u f := by
  rcases le_total I.hi I.lo with empty|ok
  · exact TameSys.GoodMap.zero.congr (fun i => ((D i).step_empty Y _ _ empty).eq_of_src ..)
  let g i := (D i).gauge Y (h.here i) I
  have z : C.R.W.tameΛ.strong.GoodMap u (fun i => (g i).inv ≫ (payΛ C).map (f i)) := by
    apply (h.fair Y).service.descent ok ma hl hr
    change C.R.W.tameΛ.strong.GoodMap _ (fun i => (payΛ C).map _) at mf
    refine mf.congr (fun i => ?_)
    symm
    refine ((D i).see_gauge_assoc Y (h.here i) I ok _ _ _).symm.trans ?_
    rw [Iso.hom_inv_id_assoc, (payΛ C).map_comp]
  exact ((h.gauge_hom Y (I:=fun _ => I) Set.finite_range_const).comp z).congr (fun i => Iso.hom_inv_id_assoc ..)

end Chill
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop
