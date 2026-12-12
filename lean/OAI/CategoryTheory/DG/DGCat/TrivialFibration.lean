import OAI.CategoryTheory.DG.AttachingCells.Basic
import OAI.CategoryTheory.DG.Chains.Cofibrations
import OAI.CategoryTheory.DG.DGCat.FilteredColimit
import OAI.CategoryTheory.DGCat.TabuadaModel

/-!
Trivial fibrations are surjective on objects and trivial fibrations on each hom complex.
-/

/-!
## Tracked DG categories

Thin maps are surjective on objects and thin on fibers. Also an induction principle for
cofibrations via cell attachments.
-/

namespace OAI.CategoryTheory.DG.DGCat

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open DGCat.PathObject.AcyclicSurjection MorphismProperty MonoidalCategory

set_option backward.isDefEq.respectTransparency false

variable {A B : DG.DGCat}

def cellPresentation : cellGenerators.SmallObjectArgument where
  attach b := (AttachingCells.ofData b).attachment
  small hc := by
    rintro ⟨a, b, k, x, m, z⟩
    obtain ⟨j, s, t, hs, ht, y, ⟨my, zy⟩, e⟩ := lift_cycle hc (m := x) (i := k+step) ⟨m, z⟩
    exact ⟨j, ⟨s, t, k, y, my, zy⟩, Boundary.map_mk _ hs ht e⟩

lemma trivialFibrations_chain {X Y : Cochain} (f : X ⟶ Y) :
    trivialFib Cochain f ↔ BoundaryLifting f := by
  rw [Chains.trivialFib_iff, Chains.epi_iff, boundaryLifting_iff]
  rfl

def trivialFibrations : MorphismProperty DGCat :=
  fun _ _ f => Function.Surjective f.obj ∧ ∀ a b, trivialFib Cochain (f.map a b)

lemma trivialFibrations_eq : trivialFibrations = cellGenerators.liftingClass := by
  ext A B f
  rw [cellGenerators_trivialFibrations]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h b y e
    obtain ⟨z, m, d, rfl⟩ := Disk.normalize e
    obtain ⟨x, mx, fx, dx⟩ := (trivialFibrations_chain _).mp (h b.src b.tgt) b.degree b.val z
      ⟨b.mem, b.closed⟩ m d.symm
    refine ⟨⟨b.src, b.tgt, b.degree, x, mx⟩, ?_, Disk.mk_congr fx⟩
    unfold Disk.bd; simp only [dx]
  · intro h a b
    apply (trivialFibrations_chain _).mpr
    intro k dx y c m e

    obtain ⟨w, bw, mw⟩ := h ⟨a, b, k, dx, c.1, c.2⟩ ⟨_, _, k, y, m⟩
      (by unfold Disk.bd Boundary.map; simp only [e])
    obtain ⟨x, mx, d, rfl⟩ := Disk.normalize bw
    exact ⟨x, mx, eq_of_heq (Disk.heq mw), d⟩

section

variable {J : Type} [SmallCategory J] [IsFiltered J]
  {F G : J ⥤ DG.DGCat} {c : Cocone F} {d : Cocone G}

lemma stable_with_section (W : MorphismProperty Cochain)
    [W.IsStableUnderColimitsOfShape J]
    (hc : IsColimit c) (hd : IsColimit d)
    (f : F ⟶ G) (h : ∀ j x y, W ((f.app j).map x y)) (g : c.pt ⟶ d.pt)
    (w : ∀ j, c.ι.app j ≫ g = f.app j ≫ d.ι.app j)
    (a b : c.pt.Obj) (x y : Section F)
    (hx : ∀ j, (c.ι.app j).obj (x.obj j) = a)
    (hy : ∀ j, (c.ι.app j).obj (y.obj j) = b) : W (g.map a b) := by
  let r := x.mapAlong f
  let s := y.mapAlong f
  have hr (j) : (d.ι.app j).obj (r.obj j) = g.obj a :=
    (obj_congr (w j).symm (x.obj j)).trans (congrArg _ (hx j))
  have hs (j) : (d.ι.app j).obj (s.obj j) = g.obj b :=
    (obj_congr (w j).symm (y.obj j)).trans (congrArg _ (hy j))
  refine IsStableUnderColimitsOfShape.condition _ _ _ _ (fiberColimit hc x y hx hy)
    (fiberColimit hd r s hr hs) (fiberMap f (fun _ => rfl) (fun _ => rfl))
    (fun j => h j _ _) _ (fun j => ?_)
  exact (on_comp _ g (hx j) (hy j) rfl rfl).trans
    ((on_congr (w j) ..).trans (on_comp _ _ rfl rfl (hr j) (hs j)).symm)

lemma stable (W : MorphismProperty Cochain)
    [∀ j : J, W.IsStableUnderColimitsOfShape (Under j)]
    (hc : IsColimit c) (hd : IsColimit d)
    (f : F ⟶ G) (h : ∀ j x y, W ((f.app j).map x y)) (g : c.pt ⟶ d.pt)
    (w : ∀ j, c.ι.app j ≫ g = f.app j ≫ d.ι.app j)
    (a b : c.pt.Obj) : W (g.map a b) := by
  obtain ⟨j, x, y, hx, hy⟩ := lift_pair hc a b
  exact stable_with_section W
    ((Functor.Final.isColimitWhiskerEquiv (Under.forget j) _).symm hc)
    ((Functor.Final.isColimitWhiskerEquiv _ _).symm hd)
    (Functor.whiskerLeft _ f) (fun u => h u.right) g (fun u => w u.right)
    a b (tailSection x) (tailSection y) (tail_eq c hx) (tail_eq c hy)

instance : trivialFibrations.IsStableUnderColimitsOfShape J where
  condition _ _ c _ hc hd f h g w := by
    constructor
    · intro b
      obtain ⟨j, y, rfl⟩ := lift_obj hd b
      obtain ⟨x, rfl⟩ := (h j).1 y
      exact ⟨(c.ι.app j).obj x, obj_congr (w j) x⟩
    · exact stable Chains.tf hc hd f (fun j => (h j).2) g w

end

instance : HasCofFactorization DG.DGCat where
  tf := trivialFibrations
  factor := by rw [trivialFibrations_eq]; exact cellPresentation.factor
  retract := by rw [trivialFibrations_eq]; infer_instance

lemma trivialFib_iff (f : A ⟶ B) :
    trivialFib DG.DGCat f ↔ Function.Surjective f.obj ∧ ∀ a b, trivialFib Cochain (f.map a b) :=
  Iff.rfl

lemma trivialFib_on {f : A ⟶ B} (h : trivialFib DG.DGCat f)
    {a b x y} (hx : f.obj a = x) (hy : f.obj b = y) :
    trivialFib Cochain (on f hx hy) := by
  subst x y
  exact h.2 _ _

lemma cof_eq : cof DG.DGCat = cellGenerators.liftingClass.llp := congrArg llp trivialFibrations_eq

instance : CofibrantUnit DGCat := by
  constructor
  unfold Cofibrant
  rw [cof_eq]
  exact cellGenerators.point_llp

lemma cof_cells (C : AttachingCells A) : cof DG.DGCat C.incl := by
  rw [cof_eq]; exact C.attachment.llp

lemma cof_induction (W : MorphismProperty DG.DGCat)
    (cells : ∀ {A} (C : AttachingCells A), W C.incl)
    (points : ∀ (A : DG.DGCat) (I : Type), W (coprod.inl : A ⟶ A ⨿ (∐ fun _ : I => 𝟙_ DG.DGCat)))
    (comp : ∀ {A B D : DG.DGCat} (f : A ⟶ B) (g : B ⟶ D), W f → W g → W (f ≫ g))
    (seq : CellGenerators.ClosedUnderSeqComp W)
    (split : CellGenerators.ClosedUnderRetract W) : cof DG.DGCat ≤ W := by
  rw [cof_eq]
  exact cellPresentation.induction W ⟨fun b => cells (AttachingCells.ofData b), points, comp,
      seq⟩ split

end

end OAI.CategoryTheory.DG.DGCat
