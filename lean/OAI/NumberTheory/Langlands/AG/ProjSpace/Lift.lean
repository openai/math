module

public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
public import OAI.NumberTheory.Langlands.AG.QC.FreeRank
public import OAI.NumberTheory.Langlands.AG.Grass.Lift

/-! # Universal property of projective space -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y Z : Space k}
  {ι : Type} {A B : CommAlgCat.{0} k}

namespace ProjSpace

open QC

variable (f : Y ⟶ X) (L : Line Y) (s : ι → L.sheaf.Sec)
    (hs : ∀ ⦃A⦄ (x : Y A), Submodule.span A (Set.range fun i => (s i).eval x) = ⊤)

/-- Map to projective space from a basepoint-free linear system. -/
def lift
    (hs : ∀ ⦃A⦄ (x : Y A), Submodule.span A (Set.range fun i => (s i).eval x) = ⊤) :
    Y ⟶ ProjSpace X ι :=
  Grass.lift f (free X ι) L.isLine (freeLift s) ((surjective_freeLift s).mpr hs)

@[reassoc (attr := simp)] lemma lift_π :
    lift f L s hs ≫ π X ι = f := rfl

lemma kernel_lift_app (y : Y A) :
    ((lift f L s hs).app y).pt.kernel = LinearMap.ker ((freeLift s).appL y) := rfl

/-- Identification of the pulled-back twisting bundle with the original line. -/
def liftIso :
    (QC.pull (lift f L s hs)).obj (O1 X ι).sheaf ≅ L.sheaf :=
  Grass.liftIso ..

lemma liftIso_hom_coord (i : ι) :
    Sec.map (liftIso f L s hs).hom ((coord X i).pull (lift f L s hs)) = s i := by
  apply Sec.ext
  intro A y
  rw [Sec.eval_map, Sec.eval_pull, eval_coord]
  exact (Grass.liftIso_hom_app f (free X ι) L.isLine (freeLift s)
      ((surjective_freeLift s).mpr hs) y (Finsupp.single i 1)).trans
    (freeLift_app s y i)

lemma liftIso_inv_coord (i : ι) :
    Sec.map (liftIso f L s hs).inv (s i) = (coord X i).pull (lift f L s hs) := by
  rw [← liftIso_hom_coord f L s hs i, ← Sec.map_comp, Iso.hom_inv_id, Sec.map_id]

lemma lift_comp (g : Z ⟶ Y) :
    lift (g ≫ f) (L.pull g) (fun i => (s i).pull g) (fun _ z => hs (g.app z)) =
      g ≫ lift f L s hs := rfl

lemma lift_iso (L' : Line Y) (s' : ι → L'.sheaf.Sec)
    (hs' : ∀ ⦃A⦄ (x : Y A), Submodule.span A (Set.range fun i => (s' i).eval x) = ⊤)
    (e : L.sheaf ≅ L'.sheaf) (he : ∀ i, Sec.map e.hom (s i) = s' i) :
    lift f L s hs = lift f L' s' hs' := by
  have : freeLift s ≫ e.hom = freeLift s' :=
    (freeLift_comp ..).trans (congrArg freeLift (funext he))
  exact Grass.lift_iso _ _ _ _ _ _ _ _ e this

lemma span_coord (x : ProjSpace X ι A) :
    Submodule.span A (Set.range fun i => (coord X i).eval x) = ⊤ := by
  rw [← freeLift_range, LinearMap.range_eq_top]
  rw [freeLift_coord]
  exact Grass.surjective_q _ _ x

lemma lift_pull (g : Y ⟶ ProjSpace X ι) :
    lift (g ≫ π X ι) ((O1 X ι).pull g) (fun i => (coord X i).pull g)
      (fun _ y => span_coord (g.app y)) = g := by
  refine Eq.trans ?_ (Grass.lift_pull g)
  apply Grass.lift_kernel
  have h : freeLift (fun i : ι => (coord X i).pull g) =
      (QC.pull g).map (Grass.q (free X ι) 1) := by
    rw [← pull_freeLift, freeLift_coord]
    rfl
  exact fun _ y => congrArg (fun t => LinearMap.ker (t.appL y)) h

lemma hom_ext {f g : Y ⟶ ProjSpace X ι} (hπ : f ≫ π X ι = g ≫ π X ι)
    (e : (QC.pull f).obj (O1 X ι).sheaf ≅ (QC.pull g).obj (O1 X ι).sheaf)
    (he : ∀ i : ι, Sec.map e.hom ((coord X i).pull f) = (coord X i).pull g) :
    f = g := by
  rw [← lift_pull f, ← lift_pull g, hπ]
  exact lift_iso _ _ _ _ _ _ _ e he

end ProjSpace
end OAI.NumberTheory.Langlands.AG
