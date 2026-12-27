module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Chill.Chill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cold
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal

/-!
# Frozen backdrop operations

* Extension by zero in singleton step gauges.
* Convert frozen prices between arrows and matrices.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Log Depth
variable {C : Context} {ι : Type} {u : ι → ℝ}

/-- Cold matrix price for an arrow family. -/
abbrev Crisp (u : ι → ℝ) {X Y : ι → QA C} (f : ∀ i, X i ⟶ Y i) :=
  (cold C).Good (.basic u) (fun i ↦ (f i).matrix)

private lemma int_nsmul {X Y : QA C} (f : X ⟶ Y) (d : ℕ) :
    IntMap (d • (payΛ C).map f) ↔ ∀ r s, d • C.R.W.aqΛ (f.matrix r s) ∈ C.R.W.integral := by
  change (∀ r s, (d • (payΛ C).map f).matrix r s ∈ C.R.W.integral) ↔ _
  let entry (r : Y.shape) (s : X.shape) :
      ((payΛ C).obj X ⟶ (payΛ C).obj Y) →+ C.R.W.Λ :=
    { toFun g := g.matrix r s
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change (∀ r s, entry r s (d • _) ∈ _) ↔ _
  simp only [map_nsmul]
  rfl

lemma Crisp.hard {X Y : ι → QA C} {f : ∀ i, X i ⟶ Y i} (h : Crisp u f) :
    (hard C).GoodMap u f := by
  obtain ⟨k,c⟩ := (cold_good_iff C).mp h
  change C.R.W.tameΛ.strong.GoodMap u (fun i ↦ (payΛ C).map (f i))
  refine ⟨Raw.goodMap k, ?_⟩
  exact c.imp fun _ _ _ h ↦ (int_nsmul ..).mpr h


lemma Crisp.of_hard {X Y : ι → QA C} {f : ∀ i, X i ⟶ Y i}
    (hx : (Rect.hard C).GoodObj u X) (hy : (Rect.hard C).GoodObj u Y)
    (h : (Rect.hard C).GoodMap u f) : Crisp u f := by
  change C.R.W.tameΛ.strong.GoodObj _ (fun i ↦ (payΛ C).obj _) at hx hy
  change C.R.W.tameΛ.strong.GoodMap _ (fun i ↦ (payΛ C).map _) at h
  obtain ⟨k,c⟩ := TameSys.strong_map.mp h
  exact (cold_good_iff C).mpr ⟨(Raw.goodMap_iff hx.1 hy.1).mp k,
    c.imp fun _ _ _ h ↦ (int_nsmul ..).mp h⟩

end BSD.P4.Rect

namespace BSD.P4.Rect.Backdrop
open _root_.CategoryTheory CategoryTheory Limits P3.Stars
variable {C : Context} (D : Backdrop C) (Y : Primary)

/-! ## Extension by zero on the pilot atlas -/

variable {s : Scene} (hs : Here C s.face) {I J K : Slab}

/-- Step extension by zero in the gauge of physical steps. -/
def ballast (le : I ≤ J) : D.step Y s J ⟶ D.step Y s I :=
  if h : J.lo ≤ J.hi then
    (D.gaugeQ Y hs J).hom ≫
      (D.pilot Y hs).atlas.inject (le.1.trans (h.trans le.2)) h le.1 le.2 ≫
      (D.gaugeQ Y hs I).inv
  else 0


@[reassoc] lemma ballast_turn (le : I ≤ J) :
    D.ballast Y hs le ≫ D.turn Y (.self s le) = 𝟙 _ := by
  rcases le_total J.lo J.hi with h|h
  · rw [← cancel_mono (D.gaugeQ Y hs J).hom, Category.id_comp, Category.assoc,
      ← gaugeQ_proj D Y hs (le.1.trans (h.trans le.2)) h le, ballast, dite_eq_left h,
      Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Tide.Atlas.inject_proj]
    exact Category.comp_id _
  · exact (D.step_empty Y s J h).eq_of_src _ _

@[reassoc] lemma ballast_off (le : I ≤ J) (k : I ≤ K)
    (d : K.hi ≤ J.lo ∨ J.hi ≤ K.lo) :
    D.ballast Y hs le ≫ D.turn Y (.self s k) = 0 := by
  rcases le_total J.hi J.lo with h|h
  · exact (D.step_empty Y s J h).eq_of_src _ _
  rcases le_total K.hi K.lo with g|g
  · exact (D.step_empty Y s K g).eq_of_tgt _ _
  rw [← cancel_mono (D.gaugeQ Y hs K).hom, zero_comp, Category.assoc,
    ← gaugeQ_proj D Y hs (le.1.trans (h.trans le.2)) g k, ballast, dite_eq_left h,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rcases d with d|d
  · rw [Tide.Atlas.inject_below _ _ _ _ _ _ _ _ d, comp_zero]
  · rw [Tide.Atlas.inject_above _ _ _ _ _ _ _ _ d, comp_zero]


lemma ballast_Λ (le : I ≤ J) (h : J.lo ≤ J.hi) :
    (payΛ C).map (D.ballast Y hs le) = (D.gauge Y hs J).hom ≫
      (D.pilot Y hs).chart.inject (le.1.trans (h.trans le.2)) h le.1 le.2 ≫
      (D.gauge Y hs I).inv := by
  rw [ballast, dite_eq_left h, (payΛ C).map_comp, (payΛ C).map_comp]
  refine congrArg₂ (fun f g ↦ f ≫ g) (D.map_gaugeQ Y hs J) ?_
  have inj : _ = (D.pilot Y hs).chart.inject (le.1.trans (h.trans le.2)) h le.1 le.2 :=
    (Tide.Atlas.iter_inject (payΛ C) (D.pilot Y hs).atlas _ _ _ _).symm
  have inv : (payΛ C).map (D.gaugeQ Y hs I).inv = (D.gauge Y hs I).inv :=
    eqToHom_map _ (D.gaugeQ_eq Y hs I).symm
  exact congrArg₂ (fun f g ↦ f ≫ g) inj inv


variable {ι : Type} {u : ι → ℝ}

lemma Chill.ballast_const {E : ι → Backdrop C} {t : ι → Scene}
    (x : Chill u E t) (le : I ≤ J) :
    (hard C).GoodMap u (fun i ↦ (E i).ballast Y (x.here i) le) := by
  rcases le_total J.hi J.lo with h|h
  · exact TameSys.GoodMap.zero.congr (fun i ↦ ((E i).step_empty Y _ J h).eq_of_src _ _)
  exact ((x.gauge_hom Y (I:=fun _ ↦ J) Set.finite_range_const).comp
    (((x.fair Y).service.inject (le.1.trans (h.trans le.2)) h le.1 le.2).comp
      (x.gauge_inv Y (I:=fun _ ↦ I) Set.finite_range_const))).congr
        (fun i ↦ ((E i).ballast_Λ Y (x.here i) le h).symm)


lemma Chill.ballast {E : ι → Backdrop C} {t : ι → Scene}
    (x : Chill u E t) {I J : ι → Slab} (fi : (Set.range I).Finite) (fj : (Set.range J).Finite)
    (le : ∀ i, I i ≤ J i) :
    (hard C).GoodMap u (fun i ↦ (E i).ballast Y (x.here i) (le i)) := by
  apply TameSys.GoodMap.locally
  have := fi.to_subtype
  have := fj.to_subtype
  refine (Locally.cases (fun i ↦ (Set.rangeFactorization I i,
    Set.rangeFactorization J i))).mono ?_
  rintro κ ⟨k⟩ f ⟨⟨a,b⟩,h⟩
  have ea : I ∘ f = fun _ ↦ a.1 :=
    funext fun j ↦ congrArg (fun p ↦ p.1.1) (h j)
  have eb : J ∘ f = fun _ ↦ b.1 :=
    funext fun j ↦ congrArg (fun p ↦ p.2.1) (h j)
  suffices ∀ l : ∀ j, (I ∘ f) j ≤ (J ∘ f) j, (hard C).GoodMap (u ∘ f)
      (fun j ↦ (E (f j)).ballast Y (x.here (f j)) (l j)) by
    exact this (fun j ↦ le _)
  rw [ea, eb]
  intro l
  exact (x.reindex f).ballast_const Y (l k)

end BSD.P4.Rect.Backdrop

end OAI.NumberTheory.BirchSwinnertonDyer
