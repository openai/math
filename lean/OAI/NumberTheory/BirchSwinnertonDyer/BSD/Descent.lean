module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.BundleLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Projective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PointTests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Atlas

/-! # Descent and locality -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory

universe v

namespace BSD.Plate.QP
open AlgebraicGeometry
variable {R : Type} [CommRing R] {X Y : QP R}
variable {I : Type v} {U : I → QP R} {u : ∀ i, U i ⟶ X}

theorem glue_cover (hu : IsCover (fun i => (u i).hom))
    (f : ∀ i, U i ⟶ Y)
    (hf : ∀ i j {T : QP R} (s : T ⟶ U i) (t : T ⟶ U j),
      s ≫ u i = t ≫ u j → s ≫ f i = t ≫ f j) :
    ∃ g, ∀ i, u i ≫ g = f i := by
  obtain ⟨g,h⟩ := hu.exists_glue (fun i => (f i).hom) (by
    intro i j S _ a x y w
    have := hu.openImmersion i
    have sm := fiberSmooth (u i) (u j) inferInstance
    exact congrArg (fun p => p.hom.app a ⟨⟨x,y⟩,w⟩)
      (hf i j _ _ (fiberSquare sm).comm))
  exact ⟨⟨g⟩,fun i => hom_ext (h i)⟩

theorem allApp_cover (hu : IsCover (fun i => (u i).hom)) (x : X.space.All) :
    ∃ i y, (u i).hom.allApp y = x := by
  obtain ⟨r,x⟩ := x
  obtain ⟨i,y,rfl⟩ := hu.exists_lift x
  exact ⟨i,⟨_,y⟩,rfl⟩

theorem chart_hit {c : X.space.AffChart} {x : X.space.All} (hx : x ∈ c.region) :
    ∃ y, (X.chartι c).hom.allApp y = x := by
  obtain ⟨r,x⟩ := x
  obtain ⟨y,rfl⟩ := (c.contains_iff_range x).mp hx
  exact ⟨⟨_,y⟩,rfl⟩

variable [GoodBase R]

theorem cover_test (ho : ∀ i, IsOpenImmersion (u i).hom.scheme.left)
    (h : ∀ x, ∃ i y, (u i).hom.allApp y = x) :
    IsCover (fun i => (u i).hom) := by
  refine ⟨ho, fun p => ?_⟩
  obtain ⟨x,rfl⟩ := All.surjective_support p
  obtain ⟨i,y,rfl⟩ := h x
  exact ⟨i,_,((u i).hom.support_allApp y).symm⟩

theorem cover_charts {c : I → X.space.AffChart} (h : ∀ x, ∃ i, x ∈ (c i).region) :
    IsCover (fun i => (X.chartι (c i)).hom) := by
  refine cover_test (fun _ => inferInstance) fun x => ?_
  obtain ⟨i,hi⟩ := h x
  exact ⟨_,chart_hit hi⟩

variable {J : Type} [Finite J]

theorem exists_affine_map (w : J → X.space.All → ℂ) (h : ∀ j x, AlgAt (w j) x) :
    ∃ u : X ⟶ affine R J, ∀ j (x : X.space.All), u.hom.app x.r x.pt j = w j x := by
  choose a ha using fun (c : X.space.AffChart) j =>
    c.exists_value (w j) (fun x _ => h j x)
  let f (c : X.space.AffChart) : X.chart c ⟶ affine R J := ⟨(affine R J).space.ofPt (a c)⟩
  have k (c : X.space.AffChart) j (x : (X.chart c).space.All) :
      (f c).hom.app x.r x.pt j = w j ((X.chartι c).hom.allApp x) := by
    have hx : (X.chartι c).hom.allApp x ∈ c.region := c.contains_map_pt x.pt.1 x.pt.2
    rw [ha c j hx,c.value_eq hx]
    exact congrArg (· (a c j)) (c.lift_map_pt x.pt.1 x.pt.2).symm
  have C := cover_charts (c := fun c : X.space.AffChart => c)
    (fun x => X.space.exists_affChart_contains x.pt)
  obtain ⟨u,hu⟩ := glue_cover C f (by
    intro c d T s t e
    refine ext_test fun r x => funext fun j => (k c j (s.hom.allApp ⟨r,x⟩)).trans ?_
    refine Eq.trans ?_ (k d j (t.hom.allApp ⟨r,x⟩)).symm
    exact congrArg (fun m => w j (m.hom.allApp ⟨r,x⟩)) e)
  refine ⟨u,fun j x => ?_⟩
  obtain ⟨c,x,rfl⟩ := allApp_cover C x
  have hx := k c j x
  rw [← hu] at hx
  exact hx

end BSD.Plate.QP

namespace BSD.P6.PathMark.VB
variable {X Y : QP ℚ} {E F L M : VB X}
scoped instance : GoodBase ℚ := .of_field (algebraMap ℚ ℂ)

/-! ### Affine space classifies tuples of scalars -/
variable {I : Type} [Finite I]

def affineCoord (i : I) :
    LineBundle.Section (1 : LineBundle (QP.affine ℚ I).space) where
  app x := x i
  naturality _ _ e := by cases e; rfl

def affineTuple (I : Type) [Finite I] : free (QP.affine ℚ I) I ⟶ one _ :=
  write fun i => lineSect (affineCoord i) ≫ (lineOne _).hom

theorem affineTuple_gen (x : (QP.affine ℚ I).space.All) (i : I) :
    (gen _ i ≫ affineTuple I).value x = x.pt i := by
  rw [affineTuple, gen_write, comp_value,lineSect_value]
  rfl

theorem affineTuple_eq (w : free X I ⟶ one _) (u : X ⟶ QP.affine ℚ I) :
    (affineTuple I).pull u = w ↔
    ∀ i (x : X.space.All), u.hom.app x.r x.pt i = (gen X i ≫ w).value x := by
  constructor
  · rintro rfl i x
    exact (affineTuple_gen (u.hom.allApp x) i).symm
  · intro h
    exact gen_ext fun i => sect_ext fun x => (affineTuple_gen (u.hom.allApp x) i).trans (h i x)

theorem affineTuple_lift (w : free X I ⟶ one _) :
    ∃ u, (affineTuple I).pull u = w := by
  simp only [affineTuple_eq]
  exact QP.exists_affine_map _ fun i => (gen _ i ≫ w).valid_value

theorem affineTuple_ext {u v : X ⟶ QP.affine ℚ I}
    (h : (affineTuple I).pull u = (affineTuple I).pull v) :
    u = v :=
  QP.ext_test fun r x => funext fun i =>
    ((affineTuple_eq _ _).mp h i ⟨r,x⟩).trans (((affineTuple_eq _ v).mp rfl i ⟨r,x⟩).symm)

theorem line_one_surj (s : (line (X := X) 1).Sect) :
    ∃ t, lineSect t = s := by
  obtain ⟨u,hu⟩ := QP.exists_affine_map (fun _ : Unit => s.value)
    (fun _ x => line_one_valid.mp (s.valid_value x))
  exact ⟨(affineCoord ()).pull u.hom,sect_ext fun x => (lineSect_value _ _).trans (hu _ x)⟩

def freeUnique (X : QP ℚ) (I : Type) [Unique I] : free X I ≅ one X where
  hom := pick _ default
  inv := read fun _ => 𝟙 _
  hom_inv_id := hom_ext fun _ v => funext fun i => by rw [Unique.eq_default i]; rfl
  inv_hom_id := rfl

theorem Rank.trivialize (h : E.Rank 1) (x : X.space.All) :
    ∃ c : X.space.AffChart, x ∈ c.region ∧ Nonempty (E.pull (X.chartι c) ≅ one _) := by
  obtain ⟨c,hc,⟨e⟩⟩ := local_free E x (h x)
  exact ⟨c,hc,⟨e ≪≫ freeUnique _ _⟩⟩

/-! ### Factoring maps -/

theorem Surj.desc {q : E ⟶ F} (s : Surj q) (b : E ⟶ L)
    (h : ∀ x v, q.atPt x v = 0 → b.atPt x v = 0) :
    ∃ p, q ≫ p = b := by
  choose r hr using fun x =>
    LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr (s x))
  let f x := b.atPt x ∘ₗ r x
  have hf (x v) : f x (q.atPt x v) = b.atPt x v := by
    rw [show f x (q.atPt x v) = b.atPt x (r x _) from rfl, ← sub_eq_zero, ← map_sub]
    apply h
    rw [map_sub, ← LinearMap.comp_apply, hr]
    exact sub_self _
  refine ⟨⟨f,?_⟩,hom_ext hf⟩
  intro v x hv
  obtain ⟨w,hw,k⟩ := thick_fabric.mpr s hv
  apply L.fabric.cong (b.valid hw)
  filter_upwards [k] with y ky
  rw [← ky]
  exact (hf y (w y)).symm

theorem Short.desc {i : F ⟶ E} {q : E ⟶ L} (s : Short i q)
    (b : E ⟶ M) (h : i ≫ b = 0) :
    ∃ p, q ≫ p = b :=
  s.surj.desc b fun x v hv => by
    obtain ⟨w,rfl⟩ := (s.exact x v).mp hv
    exact congrArg (fun t => t.atPt x w) h

variable {q : E ⟶ L} {a : E ⟶ F} {p : F ⟶ M}

theorem Surj.of_comp (a : E ⟶ F) (s : Surj (a ≫ p)) : Surj p :=
  fun x => Function.Surjective.of_comp (s x)

theorem Carries.test (h : Carries q a p) (x v) :
    q.atPt x v = 0 ↔ (a ≫ p).atPt x v = 0 := by
  rw [← h.iso_comm]
  exact (map_eq_zero_iff _ (inj h.iso.hom x)).symm

theorem carries_test (s : Surj q) (t : Surj (a ≫ p))
    (h : ∀ x v, q.atPt x v = 0 ↔ (a ≫ p).atPt x v = 0) :
    Carries q a p := by
  obtain ⟨f,hf⟩ := s.desc (a ≫ p) (fun x v => (h x v).mp)
  obtain ⟨g,hg⟩ := t.desc q (fun x v => (h x v).mpr)
  have := s.epi
  have := t.epi
  exact ⟨⟨f,g,
    by rw [← cancel_epi q,← Category.assoc,hf,hg,Category.comp_id],
    by rw [← cancel_epi (a ≫ p),← Category.assoc,hg,hf,Category.comp_id]⟩,hf⟩

theorem carries_cover {J : Type v} {U : J → QP ℚ} {u : ∀ j, U j ⟶ X}
    (hu : IsCover (fun j => (u j).hom))
    (s : Surj q) (t : Surj (a ≫ p))
    (h : ∀ j, Carries (q.pull (u j)) (a.pull (u j)) (p.pull (u j))) :
    Carries q a p := by
  refine carries_test s t fun x => ?_
  obtain ⟨j,y,rfl⟩ := QP.allApp_cover hu x
  exact (h j).test y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB
