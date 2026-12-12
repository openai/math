import OAI.CategoryTheory.DG.SupportCones

/-!
Degree-zero cohomology of a graded category and its comparison with tensor products.
-/

namespace OAI.CategoryTheory.DG.Truncation

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

open SupportCone
attribute [local instance] DGCat.relativeDK

def zeroCohomology : DG.DGCat ⥤ DG.DGCat where
  obj A := zeroCone.reflection (totalCohomology.obj A)
  map f := zeroCone.desc (totalCohomology.map f ≫ zeroCone.projectTo _) (zeroCone.supported_reflection _)
  map_id A := (cancel_epi (zeroCone.projectTo (totalCohomology.obj A))).mp (by
    rw [desc_project, totalCohomology.map_id, Category.id_comp, Category.comp_id])
  map_comp f g := (cancel_epi (zeroCone.projectTo _)).mp (by
    rw [desc_project_assoc, desc_project, totalCohomology.map_comp, Category.assoc, Category.assoc, desc_project])

namespace ZeroCohomology
variable {A B C : DG.DGCat} {a b c : A.Obj}

def projection : totalCohomology ⟶ zeroCohomology where
  app A := zeroCone.projectTo (totalCohomology.obj A)
  naturality _ _ _ := rfl

def projectionH (A : DG.DGCat) {a b : A.Obj} :
    Morita.Cohomology (A.homComplex a b) →ₗ[ℂ] (zeroCohomology.obj A).homComplex a b :=
  RepresentationTheory.Graded.chainMap ((projection.app A).map a b)

theorem projectionH_surj : Function.Surjective (projectionH A (a := a) (b := b)) :=
  (zeroCone.kernelIdeal (totalCohomology.obj A)).surj

theorem point_zeroCohomology (A : DG.DGCat) : zeroCone.Supported (zeroCohomology.obj A) :=
  zeroCone.supported_reflection _

theorem projectionH_exists (x : (zeroCohomology.obj A).homComplex a b) :
    ∃ y : Morita.Cohomology (A.homComplex a b), Morita.Homogeneous 0 y ∧ projectionH A y = x :=
  (zeroCone.kernelIdeal (totalCohomology.obj A)).piece ((point_zeroCohomology A).zeroCone x)

theorem projectionH_inj (h : lexNonnegative.CohomologicallySupported A)
    {x y : Morita.Cohomology (A.homComplex a b)} (hx : Morita.Homogeneous 0 x)
    (hy : Morita.Homogeneous 0 y)
    (e : projectionH A x = projectionH A y) : x = y :=
  sub_eq_zero.mp (Supported.zeroCone_test h (hx.sub hy)
    ((map_sub (projectionH A) x y).trans (sub_eq_zero.mpr e)))

theorem projectionH_one :
    projectionH A (A.bundled.underlying.one a) = (zeroCohomology.obj A).unit a :=
  (projection.app A).map_unit a

theorem projectionH_mul (x : A.bundled.cohomology b c) (y : A.bundled.cohomology a b) :
    projectionH A (x ⋄ y) = ((zeroCohomology.obj A).comp a b c).e (projectionH A x)
      (projectionH A y) :=
  (projection.app A).map_comp x y

theorem projectionH_map (f : A ⟶ B) (x : Morita.Cohomology (A.homComplex a b)) :
    projectionH B (mapH (f.map _ _) x) = RepresentationTheory.Graded.chainMap
      ((zeroCohomology.map f).map _ _) (projectionH A x) :=
  rfl

theorem projectionH_cycle (x : (zeroCohomology.obj A).homComplex a b) :
    ∃ y ∈ (A.homComplex a b).G 0, ∃ hy, projectionH A ((A.homComplex a b).cl y hy) = x := by
  obtain ⟨y, hy, rfl⟩ := projectionH_exists x
  obtain ⟨z, h, h', rfl⟩ := (A.homComplex a b).surj_G hy
  exact ⟨z, h, h', rfl⟩

def RepresentsAtZero (x : A.homComplex a b) (y : (zeroCohomology.obj A).homComplex a b) : Prop :=
  x ∈ (A.homComplex a b).G 0 ∧ ∃ hx, projectionH A ((A.homComplex a b).cl x hx) = y

namespace RepresentsAtZero
variable {x x' : A.homComplex a b} {y y' : (zeroCohomology.obj A).homComplex a b}

theorem d (r : RepresentsAtZero x y) : (A.homComplex a b).d x = 0 :=
  r.2.choose

theorem eq (r : RepresentsAtZero x y) : projectionH A ((A.homComplex a b).cl x r.d) = y :=
  r.2.choose_spec

theorem unique (r : RepresentsAtZero x y) (h : lexNonnegative.Supported A)
    (r' : RepresentsAtZero x' y) :
    x = x' :=
  h.classOf_inj r.1 r'.1 (projectionH_inj h.cohomologicallySupported
      ((A.homComplex _ _).cl_G r.d r.1)
    ((A.homComplex _ _).cl_G r'.d r'.1) (r.eq.trans r'.eq.symm))

theorem add (r : RepresentsAtZero x y) (r' : RepresentsAtZero x' y') :
    RepresentsAtZero (x+x') (y+y') :=
  ⟨Submodule.add_mem _ r.1 r'.1,by rw [map_add,r.d,r'.d,add_zero],
    by rw [(A.homComplex a b).cl_add r.d r'.d,map_add,r.eq,r'.eq]⟩

theorem smul (r : RepresentsAtZero x y) (c : ℂ) : RepresentsAtZero (c • x) (c • y) :=
  ⟨Submodule.smul_mem _ _ r.1,by rw [map_smul,r.d,smul_zero],
    by rw [(A.homComplex a b).cl_smul r.d,map_smul,r.eq]⟩

theorem unit : RepresentsAtZero (A.unit a) ((zeroCohomology.obj A).unit a) :=
  ⟨A.unit_deg, A.unit_closed _, projectionH_one⟩

theorem mul {z : A.homComplex b c} {w : (zeroCohomology.obj A).homComplex b c}
    (s : RepresentsAtZero z w) (r : RepresentsAtZero x y) :
    RepresentsAtZero ((A.comp a b c).e z x) (((zeroCohomology.obj A).comp a b c).e w y) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (A.comp a b c).deg s.1 r.1
  · rw [(A.comp a b c).diff s.1, s.d, r.d]; simp
  · exact (projectionH_mul ((A.homComplex b c).cl _ s.d) ((A.homComplex a b).cl _ r.d)).trans
      (congrArg₂ (fun x y => ((zeroCohomology.obj A).comp a b c).e x y) s.eq r.eq)

theorem map (r : RepresentsAtZero x y) (f : A ⟶ B) :
    RepresentsAtZero (RepresentationTheory.Graded.chainMap (f.map _ _) x)
      (RepresentationTheory.Graded.chainMap ((zeroCohomology.map f).map _ _) y) := by
  refine ⟨(RepresentationTheory.Graded.chainCompatible_map (f.map _ _)).grade r.1, ?_, ?_⟩
  · exact ((f.map a b).comm _).symm.trans
      ((congrArg (RepresentationTheory.Graded.chainMap (f.map a b)) r.d).trans (map_zero _))
  · exact (projectionH_map f ((A.homComplex a b).cl _ r.d)).trans (congrArg _ r.eq)

end RepresentsAtZero

def representative (x : (zeroCohomology.obj A).homComplex a b) : A.homComplex a b :=
  (projectionH_cycle x).choose

theorem representative_representsAtZero (x : (zeroCohomology.obj A).homComplex a b) :
    RepresentsAtZero (representative x) x :=
  (projectionH_cycle x).choose_spec

private def representativeL (h : lexNonnegative.Supported A) (a b : A.Obj) :
    (zeroCohomology.obj A).homComplex a b →ₗ[ℂ] A.homComplex a b where
  toFun := representative
  map_add' x y := (representative_representsAtZero _).unique h ((representative_representsAtZero x).add (representative_representsAtZero y))
  map_smul' c x := (representative_representsAtZero _).unique h ((representative_representsAtZero x).smul c)

def inclusion (h : lexNonnegative.Supported A) : zeroCohomology.obj A ⟶ A where
  obj := id
  map a b := {
    map := representativeL h a b
    preservesDegree := by
      intro i x hx
      by_cases e : x = 0
      · rw [e, map_zero]; exact Submodule.zero_mem _
      have hi : i = 0 := point_zeroCohomology A a b hx e
      subst i; exact (representative_representsAtZero x).1
    comm := fun x =>
      ((congrArg (representativeL h a b) ((point_zeroCohomology A).differential_eq_zero x)).trans (map_zero _)).trans
        (representative_representsAtZero x).d.symm
  }
  map_unit a := (representative_representsAtZero _).unique h RepresentsAtZero.unit
  map_comp x y := (representative_representsAtZero _).unique h ((representative_representsAtZero x).mul (representative_representsAtZero y))

theorem inclusion_natural (f : A ⟶ B) (h : lexNonnegative.Supported A)
    (k : lexNonnegative.Supported B) :
    inclusion h ≫ f = zeroCohomology.map f ≫ inclusion k :=
  DGCat.hom_ext (fun _ => rfl) fun _ _ =>
    CochainMap.eq_of_apply_eq fun x => ((representative_representsAtZero x).map f).unique k
      (representative_representsAtZero _)

def onClasses (A : DG.DGCat) {a b : A.Obj} :
    Morita.Cohomology (A.homComplex a b) →ₗ[ℂ] Morita.Cohomology
      ((zeroCohomology.obj A).homComplex a b) :=
  let f := (zeroCohomology.obj A).homComplex a b
  RepresentationTheory.Graded.chainMap (f.toCohomology
      ((point_zeroCohomology A).differential_eq_zero)) ∘ₗ projectionH A

theorem onClasses_eq (x : Morita.Cohomology (A.homComplex a b)) :
    onClasses A x = ((zeroCohomology.obj A).homComplex a b).cl (projectionH A x)
      ((point_zeroCohomology A).differential_eq_zero _) :=
  Cochain.toCohomology_cl ..

theorem onClasses_one :
    onClasses A (A.bundled.underlying.one a) = (zeroCohomology.obj A).bundled.underlying.one a := by
  rw [onClasses_eq]
  exact Cochain.cl_congr _ projectionH_one

theorem onClasses_mul (x : A.bundled.cohomology b c) (y : A.bundled.cohomology a b) :
    onClasses A (x ⋄ y) = ((zeroCohomology.obj A).bundled.underlying.mul (i := a) (j := b) (k := c))
      (onClasses A x) (onClasses A y) := by
  rw [onClasses_eq, onClasses_eq, onClasses_eq]
  exact Cochain.cl_congr _ (projectionH_mul ..)

theorem onClasses_map (f : A ⟶ B) (x : Morita.Cohomology (A.homComplex a b)) :
    onClasses B (mapH (f.map _ _) x) = mapH ((zeroCohomology.map f).map a b) (onClasses A x) := by
  rw [onClasses_eq, onClasses_eq]; rfl

theorem onClasses_gr (x : Morita.Cohomology (A.homComplex a b)) :
    Morita.Homogeneous 0 (onClasses A x) := by
  rw [onClasses_eq]; exact Cochain.cl_G _ _ ((point_zeroCohomology A).zeroCone _)

theorem onClasses_surj (x : Morita.Cohomology ((zeroCohomology.obj A).homComplex a b)) :
    ∃ y : Morita.Cohomology (A.homComplex a b), Morita.Homogeneous 0 y ∧ onClasses A y = x := by
  obtain ⟨z, rfl⟩ :=
    ((zeroCohomology.obj A).homComplex a b).toCohomology_bijective
      ((point_zeroCohomology A).differential_eq_zero) |>.2 x
  obtain ⟨y, hy, rfl⟩ := projectionH_exists z
  exact ⟨y, hy, rfl⟩

theorem onClasses_inj (h : lexNonnegative.CohomologicallySupported A)
    {x y : Morita.Cohomology (A.homComplex a b)}
    (hx : Morita.Homogeneous 0 x) (hy : Morita.Homogeneous 0 y) (e : onClasses A x =
        onClasses A y) : x = y :=
  projectionH_inj h hx hy ((((zeroCohomology.obj A).homComplex a b).toCohomology_bijective
        ((point_zeroCohomology A).differential_eq_zero)).1 e)

def onClasses_iso (v : A.bundled.Iso a b) : (zeroCohomology.obj A).bundled.Iso a b where
  val := onClasses A v.val
  inv := onClasses A v.inv
  degree := onClasses_gr _
  inv_degree := onClasses_gr _
  inverse_laws := ⟨(onClasses_mul ..).symm.trans ((congrArg _ v.inverse_laws.1).trans onClasses_one),
    (onClasses_mul ..).symm.trans ((congrArg _ v.inverse_laws.2).trans onClasses_one)⟩

theorem onClasses_inclusion (h : lexNonnegative.Supported A)
    (x : Morita.Cohomology ((zeroCohomology.obj A).homComplex a b)) :
    onClasses A (mapH ((inclusion h).map a b) x) = x := by
  obtain ⟨x, hx, rfl⟩ := ((zeroCohomology.obj A).homComplex a b).surj x
  rw [onClasses_eq]
  exact Cochain.cl_congr _ (representative_representsAtZero x).eq

theorem inclusion_onClasses (h : lexNonnegative.Supported A)
    {x : Morita.Cohomology (A.homComplex a b)} (hx : Morita.Homogeneous 0 x) :
    mapH ((inclusion h).map a b) (onClasses A x) = x :=
  onClasses_inj h.cohomologicallySupported ((mapH _).preservesDegree (onClasses_gr x)) hx
    (onClasses_inclusion ..)

theorem ff {f : A ⟶ B} (k : lexNonnegative.CohomologicallySupported B)
    (inj : ∀ {a b} {x y : Morita.Cohomology (A.homComplex a b)}, Morita.Homogeneous 0 x →
        Morita.Homogeneous 0 y →
      mapH (f.map a b) x = mapH (f.map a b) y → x = y)
    (surj : ∀ {a b} {y : Morita.Cohomology (B.homComplex (f.obj a) (f.obj b))},
        Morita.Homogeneous 0 y →
      ∃ x, mapH (f.map a b) x = y) :
    DGCat.QuasiFullyFaithful (zeroCohomology.map f) := by
  intro a b
  rw [quasi_iff_total]
  constructor
  · intro x y e
    obtain ⟨x, hx, rfl⟩ := onClasses_surj x
    obtain ⟨y, hy, rfl⟩ := onClasses_surj y
    apply congrArg _
    exact inj hx hy (onClasses_inj k ((mapH _).preservesDegree hx) ((mapH _).preservesDegree hy)
      ((onClasses_map ..).trans (e.trans (onClasses_map ..).symm)))
  · intro z
    obtain ⟨y, hy, rfl⟩ := onClasses_surj z
    obtain ⟨x, rfl⟩ := surj hy
    exact ⟨_, (onClasses_map ..).symm⟩

theorem ess {f : A ⟶ B} (e : DGCat.EssSurjH₀ f) : DGCat.EssSurjH₀ (zeroCohomology.map f) := by
  intro b
  obtain ⟨a, ⟨v⟩⟩ := e b
  exact ⟨a, ⟨onClasses_iso v⟩⟩

theorem we {f : A ⟶ B} (k : lexNonnegative.CohomologicallySupported B) (e : WeakEq f) :
    WeakEq (zeroCohomology.map f) :=
  have b := TotalCohomology.ff_chain e.1
  ⟨ff k (fun _ _ h => (b ..).1 h) (fun _ => (b ..).2 _), ess e.2⟩

end ZeroCohomology

end

end OAI.CategoryTheory.DG.Truncation

namespace OAI.CategoryTheory.DG.Truncation.ZeroCohomology

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

open SupportCone
attribute [local instance] DGCat.relativeDK

variable {A B : DG.DGCat} {i j : A.Obj} {s t : B.Obj}
open _root_.CategoryTheory.Functor OplaxMonoidal

def tensorComparison (A B : DG.DGCat) :
    zeroCohomology.obj (A ⊗ B) ⟶ zeroCohomology.obj A ⊗ zeroCohomology.obj B :=
  zeroCone.desc (OplaxMonoidal.δ totalCohomology A B ≫ (projection.app A ⊗ₘ projection.app B))
    (zeroCone.tensor (point_zeroCohomology A) (point_zeroCohomology B))

instance (A B : DG.DGCat) : IsIso (ZeroCohomology.tensorComparison A B) := by
  let X := totalCohomology.obj (A ⊗ B)
  let Y := totalCohomology.obj A ⊗ totalCohomology.obj B
  let d : X ⟶ Y := OplaxMonoidal.δ totalCohomology A B
  let d' := zeroCone.desc (d ≫ zeroCone.projectTo Y) (zeroCone.supported_reflection Y)
  have : IsIso d := by dsimp [d,X,Y]; infer_instance
  have : IsIso d' := by
    refine ⟨zeroCone.desc (inv d ≫ zeroCone.projectTo X) (zeroCone.supported_reflection X), ?_, ?_⟩
    · apply (cancel_epi (zeroCone.projectTo X)).mp
      dsimp only [d']
      rw [desc_project_assoc, Category.assoc, desc_project, IsIso.hom_inv_id_assoc,
          Category.comp_id]
    · apply (cancel_epi (zeroCone.projectTo Y)).mp
      dsimp only [d']
      rw [desc_project_assoc, Category.assoc, desc_project, IsIso.inv_hom_id_assoc,
          Category.comp_id]
  have e :
      ZeroCohomology.tensorComparison A B = d' ≫ zeroCone.tensorComparison (totalCohomology.obj A)
        (totalCohomology.obj B) := by
    apply (cancel_epi (zeroCone.projectTo X)).mp
    rfl
  rw [e]
  infer_instance

theorem projection_tensorComparison (A B : DG.DGCat) :
    TotalCohomology.pair A B ≫ projection.app (A ⊗ B) ≫ ZeroCohomology.tensorComparison A B =
    projection.app A ⊗ₘ projection.app B := by
  change LaxMonoidal.μ totalCohomology A B ≫ OplaxMonoidal.δ totalCohomology A B ≫
    (projection.app A ⊗ₘ projection.app B) = _
  rw [Monoidal.μ_δ_assoc]

theorem projection_tensorComparison_prod (x : Morita.Cohomology (A.homComplex i j))
    (y : Morita.Cohomology (B.homComplex s t)) :
    RepresentationTheory.Graded.chainMap ((ZeroCohomology.tensorComparison A B).map (i, s) (j, t))
      (projectionH (A ⊗ B) (a := (i, s)) (b := (j, t)) (Morita.crossProduct x y)) =
    (product ((zeroCohomology.obj A).homComplex i j) ((zeroCohomology.obj B).homComplex s t)).e
      (projectionH A x) (projectionH B y) := by
  exact congrArg (fun g => RepresentationTheory.Graded.chainMap g
      ((product ((totalCohomology.obj A).homComplex i j)
    ((totalCohomology.obj B).homComplex s t)).e x y))
    (DGCat.on_congr (projection_tensorComparison A B) (a := (i, s)) (b := (j, t)) rfl rfl rfl rfl)

theorem tensorComparison_representsAtZero {x : A.homComplex i j} {y : B.homComplex s t} {x' y'}
    (hx : RepresentsAtZero x x') (hy : RepresentsAtZero y y')
      (z : (zeroCohomology.obj (A ⊗ B)).homComplex (i, s) (j, t))
    (hz : RepresentationTheory.Graded.chainMap ((ZeroCohomology.tensorComparison A B).map (i, s)
          (j, t)) z =
      (product ((zeroCohomology.obj A).homComplex i j) ((zeroCohomology.obj B).homComplex s t)).e x' y') :
    RepresentsAtZero (A := A ⊗ B) (a := (i, s)) (b := (j, t)) ((product _ _).e x y) z := by
  let p := product (A.homComplex i j) (B.homComplex s t)
  refine ⟨?_, ?_, ?_⟩
  · change p.e x y ∈ (BigradedDG.tensor (A.homComplex i j) (B.homComplex s t)).G 0
    simpa using p.deg hx.1 hy.1
  · change (BigradedDG.tensor (A.homComplex i j) (B.homComplex s t)).d (p.e x y) = 0
    rw [p.diff hx.1, hx.d, hy.d]; simp
  apply (DGCat.chain_iso_bijective (DGCat.on (ZeroCohomology.tensorComparison A B)
    (a := (i, s)) (b := (j, t)) rfl rfl)).1
  exact (projection_tensorComparison_prod ((A.homComplex i j).cl x hx.d)
      ((B.homComplex s t).cl y hy.d)).trans
    ((congrArg₂ (fun u v => (product _ _).e u v) hx.eq hy.eq).trans hz.symm)

private theorem tensorComparison_inclusion_component (h : lexNonnegative.Supported A)
    (k : lexNonnegative.Supported B)
    (x y : (A ⊗ B).Obj) (z : (zeroCohomology.obj (A ⊗ B)).homComplex x y) :
    RepresentationTheory.Graded.chainMap ((inclusion h ⊗ₘ inclusion k).map x y)
      (RepresentationTheory.Graded.chainMap ((ZeroCohomology.tensorComparison A B).map x y) z) =
    RepresentationTheory.Graded.chainMap ((inclusion (lexNonnegative.tensor h k)).map x y) z := by
  let e :
      (zeroCohomology.obj (A ⊗ B)).homComplex x y ≃ₗ[ℂ] (zeroCohomology.obj A ⊗
          zeroCohomology.obj B).homComplex x y :=
    LinearEquiv.ofBijective _ (DGCat.chain_iso_bijective (DGCat.on (ZeroCohomology.tensorComparison A B) (a := x) (b := y) rfl rfl))
  suffices hh : ∀ w,
      RepresentationTheory.Graded.chainMap ((inclusion h ⊗ₘ inclusion k).map x y) w =
      RepresentationTheory.Graded.chainMap ((inclusion (lexNonnegative.tensor h k)).map x y) (e.symm w) by
    exact (hh (e z)).trans (congrArg _ (e.symm_apply_apply z))
  intro w
  induction w using Tensor.induction with
  | _zero => simp only [map_zero]
  | _add => simp only [_root_.map_add, *]
  | _prod u v =>
    exact RepresentsAtZero.unique (tensorComparison_representsAtZero
        (representative_representsAtZero u) (representative_representsAtZero v) _
      (e.apply_symm_apply _)) (lexNonnegative.tensor h k) (representative_representsAtZero _)

theorem tensorComparison_inclusion (h : lexNonnegative.Supported A)
    (k : lexNonnegative.Supported B) :
    ZeroCohomology.tensorComparison A B ≫ (inclusion h ⊗ₘ inclusion k) =
      inclusion (lexNonnegative.tensor h k) :=
  DGCat.hom_ext (fun _ => rfl) (fun x y => CochainMap.eq_of_apply_eq
      (tensorComparison_inclusion_component h k x y))

end

end OAI.CategoryTheory.DG.Truncation.ZeroCohomology
