import OAI.CategoryTheory.DG.SupportCones

/-!
An interval algebra defines paths with endpoint evaluations in a wide differential graded
subcategory.
-/

namespace OAI.CategoryTheory.DG.Truncation

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

open SupportCone
attribute [local instance] DGCat.relativeDK

structure WideSubcategory (A : DG.DGCat) where
  homSpace (a b : A.Obj) : Submodule ℂ (A.homComplex a b)
  stable (a b) : RepresentationTheory.Graded.Subcomplex (A.homComplex a b).cx (homSpace a b)
  unit (a) : A.unit a ∈ homSpace a a
  comp {a b c} {x y} : x ∈ homSpace b c → y ∈ homSpace a b → (A.comp a b c).e x y ∈ homSpace a c

namespace WideSubcategory
variable {A B C : DG.DGCat} (W : WideSubcategory A)

def subcategory : DG.DGCat where
  Obj := A.Obj
  homComplex a b := Cochain.bundle (W.stable a b).sub
  comp a b c := {
    e := LinearMap.mk₂ ℂ
      (fun x y => (⟨(A.comp a b c).e x.val y.val, W.comp x.property y.property⟩ : W.homSpace a c))
      (fun x y z => Subtype.ext (DFunLike.congr_fun (map_add (A.comp a b c).e x.val y.val) z.val))
      (fun s y z => Subtype.ext (DFunLike.congr_fun (map_smul (A.comp a b c).e s y.val) z.val))
      (fun _ y z => Subtype.ext (map_add _ y.val z.val))
      (fun s _ y => Subtype.ext (map_smul _ s y.val))
    deg := fun _ _ _ _ hx hy => (W.stable a c).grade.mem_sub.mpr
      ((A.comp a b c).deg ((W.stable b c).into.grade hx) ((W.stable a b).into.grade hy))
    diff := fun _ _ hx y => Subtype.ext ((A.comp a b c).diff ((W.stable b c).into.grade hx) y.val)
  }
  assoc' x y z := Subtype.ext (A.assoc' x.val y.val z.val)
  units := {
    u := fun a => ⟨A.unit a, W.unit a⟩
    deg := fun a => (W.stable a a).grade.mem_sub.mpr A.unit_deg
    d := fun _ => Subtype.ext (A.unit_closed _)
    before := fun _ _ x => Subtype.ext (A.id_comp x.val)
    after := fun _ _ x => Subtype.ext (A.comp_id x.val)
  }

def incl : W.subcategory ⟶ A where
  obj := id
  map a b := (W.stable a b).into.map
  map_comp _ _ := rfl
  map_unit _ := rfl

def lift (f : B ⟶ A) (h : ∀ a b x, RepresentationTheory.Graded.chainMap (f.map a b) x ∈
      W.homSpace _ _) :
    B ⟶ W.subcategory where
  obj := f.obj
  map a b := {
    map := (RepresentationTheory.Graded.chainMap (f.map a b)).codRestrict _ (h a b)
    preservesDegree := fun _ _ hx => (W.stable _ _).grade.mem_sub.mpr ((f.map a b).preservesDegree hx)
    comm := fun x => Subtype.ext ((f.map a b).comm x) }
  map_comp _ _ := Subtype.ext (f.map_comp _ _)
  map_unit _ := Subtype.ext (f.map_unit _)

theorem deg {a b} {x : W.subcategory.homComplex a b} {i : Degree} :
    x ∈ (W.subcategory.homComplex a b).G i ↔ x.val ∈ (A.homComplex a b).G i :=
  (W.stable a b).grade.mem_sub

def pre (f : B ⟶ A) : WideSubcategory B where
  homSpace a b := (W.homSpace _ _).comap (RepresentationTheory.Graded.chainMap (f.map a b))
  stable a b := {
    grade := fun z x h => by
      rw [Submodule.mem_comap, (RepresentationTheory.Graded.chainCompatible_map _).grade.scale]
      exact (W.stable _ _).grade z h
    d := fun x h => by
      rw [Submodule.mem_comap, (RepresentationTheory.Graded.chainCompatible_map _).d]
      exact (W.stable _ _).d h }
  unit a := by
    change f.map _ _ _ ∈ W.homSpace _ _
    rw [f.map_unit]
    exact W.unit _
  comp hx hy := by
    change f.map _ _ _ ∈ W.homSpace _ _
    rw [f.map_comp]
    exact W.comp hx hy

end WideSubcategory

/-- Piecewise specification. Intended submodule intersection with degree. -/
structure GradedSubcategory (A : DG.DGCat) where
  piece (i : Degree) (a b : A.Obj) : Submodule ℂ (A.homComplex a b)
  unit (a) : A.unit a ∈ piece 0 a a
  d {i a b} {x} : x ∈ (A.homComplex a b).G i → x ∈ piece i a b →
    (A.homComplex a b).d x ∈ piece (i+step) a b
  comp {a b c i j} {x y} : x ∈ (A.homComplex b c).G i → x ∈ piece i b c →
    y ∈ (A.homComplex a b).G j → y ∈ piece j a b →
    (A.comp a b c).e x y ∈ piece (i+j) a c

namespace GradedSubcategory
variable {A : DG.DGCat} (S : GradedSubcategory A) {a b : A.Obj}

def homSpace (a b : A.Obj) : Submodule ℂ (A.homComplex a b) where
  carrier := {x | ∀ i, (A.homComplex a b).cx.proj i x ∈ S.piece i a b}
  zero_mem' i := by simp
  add_mem' h k i := by rw [map_add]; exact Submodule.add_mem _ (h i) (k i)
  smul_mem' _ _ h i := by rw [map_smul]; exact Submodule.smul_mem _ _ (h i)

theorem mem_homSpace_iff_mem_piece {i : Degree} {x} (hx : x ∈ (A.homComplex a b).G i) :
    x ∈ S.homSpace a b ↔ x ∈ S.piece i a b := by
  refine ⟨fun h => (A.homComplex a b).cx.mem_component.mp hx ▸ h i, fun h j => ?_⟩
  by_cases e : j = i
  · rw [e, (A.homComplex a b).cx.mem_component.mp hx]; exact h
  rw [(A.homComplex a b).cx.proj_eq_zero_of_ne e hx]
  exact Submodule.zero_mem _

theorem gr :
    RepresentationTheory.Graded.GradedSubspace (A.homComplex a b).cx.toGrading
      (S.homSpace a b) := by
  intro z x h i
  rw [RepresentationTheory.Graded.proj_scale]
  exact Submodule.smul_mem _ _ (h i)

@[elab_as_elim]
theorem induction {x} (hx : x ∈ S.homSpace a b) {P : A.homComplex a b → Prop}
    (piece : ∀ i x, x ∈ (A.homComplex a b).G i → x ∈ S.piece i a b → P x)
    (add : ∀ x y, P x → P y → P (x+y)) : P x :=
  S.gr.sub.induction (p := fun x => P x.val) ⟨x, hx⟩
    (fun _ x hx => piece _ _ (S.gr.into hx) ((S.mem_homSpace_iff_mem_piece (S.gr.into hx)).mp x.property))
    (fun _ _ h k => add _ _ h k)

def wideSubcategory : WideSubcategory A where
  homSpace := S.homSpace
  stable a b := {
    grade := S.gr
    d := by
      intro _ hx
      refine S.induction hx (fun i x h k =>
        (S.mem_homSpace_iff_mem_piece ((A.homComplex a b).cx.d_mem h)).mpr (S.d h k)) ?_
      intro _ _ h k; rw [map_add]; exact Submodule.add_mem _ h k }
  unit a := (S.mem_homSpace_iff_mem_piece A.unit_deg).mpr (S.unit a)
  comp {a b c x y} hx hy := by
    refine S.induction hx ?_ ?_
    · intro i u g h
      refine S.induction hy (fun _ _ g' h' =>
        (S.mem_homSpace_iff_mem_piece ((A.comp a b c).deg g g')).mpr (S.comp g h g' h')) ?_
      intro _ _ l r; rw [map_add]; exact Submodule.add_mem _ l r
    · intro _ _ l r; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ l r

end GradedSubcategory

theorem quasiIso_of_graded_bijective {X Y : Cochain} {f : X ⟶ Y}
    (inj : ∀ i u, Morita.Homogeneous i u → mapH f u = 0 → u = 0)
    (surj : ∀ i v, Morita.Homogeneous i v → ∃ u, mapH f u = v) :
    CochainMap.QuasiIso f := by
  apply (quasi_iff_total f).mpr
  refine ⟨(injective_iff_map_eq_zero (RepresentationTheory.Graded.chainMap (mapH f))).mpr fun x
      h => ?_, fun y => ?_⟩
  · have g :
        RepresentationTheory.Graded.PreservesDegree X.coh.cx.toGrading Y.coh.cx.toGrading
          (RepresentationTheory.Graded.chainMap (mapH f)) :=
      (RepresentationTheory.Graded.chainCompatible_map (mapH f)).grade
    exact g.ker.sub.induction (p := fun z => z.val = 0) ⟨x, h⟩
      (fun i z hz => inj i _ (g.ker.into hz) z.property)
      (fun _ _ h k => by rw [Submodule.coe_add, h, k, add_zero])
  · exact Y.coh.cx.induction (p := fun v => v ∈ LinearMap.range
        (RepresentationTheory.Graded.chainMap (mapH f))) y surj
      (fun _ _ => Submodule.add_mem _)

theorem classOf_zero_iff_range {X : Cochain} {x : X} (h : X.d x = 0) :
    X.cl x h = 0 ↔ x ∈ LinearMap.range X.d := by
  rw [← X.cl_zero (map_zero _), X.cl_eq, sub_zero]

theorem exists_homogeneous_primitive {X : Cochain} {i x} (hx : x ∈ X.G i)
    (h : x ∈ LinearMap.range X.d) :
    ∃ y ∈ X.G (i-step), X.d y = x := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨_, X.cx.mem_component.mpr (X.cx.proj_idempotent _ _),
    (X.cx.proj_d _ y).symm.trans (X.cx.mem_component.mp hx)⟩

theorem GradedSubcategory.we {A : DG.DGCat} (S : GradedSubcategory A)
    (inj : ∀ a b i, ∀ x ∈ (A.homComplex a b).G i, x ∈ S.piece i a b →
      x ∈ LinearMap.range (A.homComplex a b).d →
      ∃ y ∈ (A.homComplex a b).G (i-step), y ∈ S.piece (i-step) a b ∧ (A.homComplex a b).d y = x)
    (surj : ∀ a b i, ∀ u : Morita.Cohomology (A.homComplex a b), Morita.Homogeneous i u →
      ∃ x ∈ (A.homComplex a b).G i, x ∈ S.piece i a b ∧ ∃ h, (A.homComplex a b).cl x h = u) :
    WeakEq S.wideSubcategory.incl := by
  refine ⟨fun a b => quasiIso_of_graded_bijective ?_ ?_, (WeakEq.id A).2⟩
  · intro i u hu he
    obtain ⟨x, hx, h, rfl⟩ := (S.wideSubcategory.subcategory.homComplex a b).surj_G hu
    rw [mapH_cl, classOf_zero_iff_range] at he
    rw [classOf_zero_iff_range]
    replace hx := S.wideSubcategory.deg.mp hx
    obtain ⟨y, g, h, e⟩ := inj a b i _ hx ((S.mem_homSpace_iff_mem_piece hx).mp x.property) he
    exact ⟨⟨y, (S.mem_homSpace_iff_mem_piece g).mpr h⟩, Subtype.ext e⟩
  · intro i v hv
    obtain ⟨x, g, h, k, rfl⟩ := surj a b i v hv
    exact ⟨(S.wideSubcategory.subcategory.homComplex a b).cl ⟨x, (S.mem_homSpace_iff_mem_piece g).mpr h⟩
        (Subtype.ext k), mapH_cl _ _⟩

end

end OAI.CategoryTheory.DG.Truncation

/-! Based interval resolution. -/

namespace OAI.CategoryTheory.DG.Truncation.IntervalAlgebra

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

open SupportCone
attribute [local instance] DGCat.relativeDK

abbrev V := (ℂ × ℂ) × ℂ

def degreeZero : V →ₗ[ℂ] V where
  toFun x := (x.1, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def degreeOne : V →ₗ[ℂ] V where
  toFun x := (0, x.2)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def grades : Grading ℂ V where
  proj i := if i = 0 then degreeZero else if i = step then degreeOne else 0
  proj_idempotent i x := by split_ifs <;> rfl
  proj_orthogonal i j x h := by
    split_ifs <;> first | rfl | exact (h (by subst i j; rfl)).elim
  spans p add level x := by
    have l := level 0 (degreeZero x) (by rw [ite_eq_left rfl]; rfl)
    have r := level step (degreeOne x) (by rw [ite_eq_right (by decide), ite_eq_left rfl]; rfl)
    exact (show degreeZero x + degreeOne x = x from Prod.ext (add_zero _) (zero_add _)) ▸ add l r

variable {x : V} {i : Degree}

theorem cases_grade (h : x ∈ grades.component i) :
    (i = 0 ∧ x.2 = 0) ∨ (i = step ∧ x.1 = 0) ∨ x = 0 := by
  replace h := (grades.mem_component.mp h).symm
  dsimp only [grades] at h
  split_ifs at h with e d
  · exact .inl ⟨e, congrArg Prod.snd h⟩
  · exact .inr (.inl ⟨d, congrArg Prod.fst h⟩)
  · exact .inr (.inr h)

theorem deg_zero (h : x.2 = 0) : x ∈ grades.component 0 :=
  grades.mem_component.mpr (Prod.ext rfl h.symm)

theorem deg_step (h : x.1 = 0) : x ∈ grades.component step :=
  grades.mem_component.mpr (Prod.ext h.symm rfl)

def d : V →ₗ[ℂ] V where
  toFun x := (0, x.1.2 - x.1.1)
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

theorem d_apply (x : V) : d x = (0, x.1.2 - x.1.1) := rfl

def cx : Complex ℂ V where
  toGrading := grades
  d := d
  d_mem i x h := by
    rcases cases_grade h with ⟨rfl,_⟩ | ⟨rfl,e⟩ | rfl
    · rw [zero_add]; exact deg_step rfl
    · rw [d_apply, e]
      rw [show (0, (0 : ℂ × ℂ).2 - (0 : ℂ × ℂ).1) = (0 : V) from Prod.ext rfl (sub_self _)]
      exact Submodule.zero_mem _
    · simp
  d_sq _ := Prod.ext rfl (sub_self _)

def prod : V →ₗ[ℂ] V →ₗ[ℂ] V :=
  LinearMap.mk₂ ℂ
    (fun x y => ((x.1.1*y.1.1, x.1.2*y.1.2), x.1.1*y.2+x.2*y.1.2))
    (by intros; ext <;> simp <;> ring)
    (by intros; ext <;> simp <;> ring)
    (by intros; ext <;> simp <;> ring)
    (by intros; ext <;> simp <;> ring)

theorem prod_apply (x y : V) : prod x y =
    ((x.1.1*y.1.1, x.1.2*y.1.2), x.1.1*y.2+x.2*y.1.2) := rfl

theorem deg {j y} (h : x ∈ grades.component i) (k : y ∈ grades.component j) :
    prod x y ∈ grades.component (i+j) := by
  by_cases a : x = 0
  · simp [a]
  by_cases b : y = 0
  · simp [b]
  rw [prod_apply]
  rcases cases_grade h with ⟨rfl,e⟩|⟨rfl,e⟩|rfl
  case inr.inr => exact (a rfl).elim
  all_goals rcases cases_grade k with ⟨rfl,f⟩|⟨rfl,f⟩|rfl
  all_goals try exact (b rfl).elim
  · rw [zero_add]; exact deg_zero (by simp [e, f])
  · rw [zero_add]; exact deg_step (by ext <;> simp [f])
  · rw [add_zero]; exact deg_step (by ext <;> simp [e])
  · refine Eq.mpr (congrArg (fun z => z ∈ grades.component _) ?_) (Submodule.zero_mem _)
    ext <;> simp [e, f]

theorem diff (h : x ∈ grades.component i) (y : V) :
    d (prod x y) = prod (d x) y + sign ℂ i • prod x (d y) := by
  rcases cases_grade h with ⟨rfl,e⟩|⟨rfl,e⟩|rfl
  · ext <;> simp [d_apply, prod_apply]; ring
  · ext <;> simp [d_apply, prod_apply, e]
  · simp

theorem assoc (x y z) : prod (prod x y) z = prod x (prod y z) := by
  ext <;> simp [prod_apply] <;> ring

def u : V := ((1, 1), 0)

theorem before (x) : prod u x = x := by ext <;> simp [prod_apply, u]

theorem after (x) : prod x u = x := by ext <;> simp [prod_apply, u]

abbrev chain := Cochain.bundle cx

def intervalCategory : DG.DGCat where
  Obj := Unit
  homComplex _ _ := chain
  comp _ _ _ := {
    e := prod
    deg := fun _ _ _ _ => deg
    diff := fun _ _ => diff }
  assoc' x y z := (IntervalAlgebra.assoc x y z).symm
  units := {
    u := fun _ => u
    d := fun _ => Prod.ext rfl (sub_self _)
    deg := fun _ => deg_zero rfl
    before := fun _ _ => after
    after := fun _ _ => before }

def value (t : Bool) : V →ₗ[ℂ] ℂ :=
  if t then LinearMap.snd .. ∘ₗ LinearMap.fst .. else LinearMap.fst .. ∘ₗ LinearMap.fst ..

def evalEndpoint (t : Bool) : chain ⟶ 𝟙_ Cochain where
  map := value t
  preservesDegree := by
    intro i x h
    rcases cases_grade h with ⟨rfl,_⟩|⟨_,e⟩|rfl
    · exact DGCat.TensorUnit.mem_degree_zero _
    · have : value t x = 0 := by cases t <;> simp [value,e]
      erw [this]; exact Submodule.zero_mem _
    · simp
  comm := by intro x; cases t <;> rfl

def endpoint (t : Bool) : intervalCategory ⟶ 𝟙_ DG.DGCat where
  obj _ := ()
  map _ _ := evalEndpoint t
  map_comp _ _ := by cases t <;> rfl
  map_unit _ := by cases t <;> rfl

theorem check_we (t : Bool) : CochainMap.QuasiIso (evalEndpoint t) := by
  apply quasiIso_of_graded_bijective
  · intro i x _ h
    obtain ⟨x, g, rfl⟩ := chain.surj x
    rw [mapH_cl, classOf_zero_iff_range] at h
    obtain ⟨_, k⟩ := h
    have k₀ : value t x = 0 := k.symm
    have l : x.1.2 = x.1.1 := sub_eq_zero.mp (congrArg Prod.snd g)
    have k₁ : x.1.1 = 0 := by
      cases t
      · exact k₀
      · rw [← l]; exact k₀
    rw [classOf_zero_iff_range]
    refine ⟨((0, x.2), 0), Prod.ext (Prod.ext k₁.symm (l.trans k₁).symm) (sub_zero _)⟩
  · intro i x _
    obtain ⟨z, g, rfl⟩ := (𝟙_ Cochain).surj x
    exact ⟨chain.cl ((z, z), 0) (Prod.ext rfl (sub_self _)),
      (mapH_cl ..).trans (Cochain.cl_congr _ (by cases t <;> rfl))⟩

theorem endpoint_we (t : Bool) : WeakEq (endpoint t) :=
  ⟨fun _ _ => check_we t, (WeakEq.id (𝟙_ DG.DGCat)).2⟩

def constantMap : 𝟙_ DG.DGCat ⟶ intervalCategory := DGCat.point ()

theorem constant_endpoint (t : Bool) : constantMap ≫ endpoint t = 𝟙 _ :=
  DGCat.unit_ext rfl

variable {A B : DG.DGCat}

def path : DG.DGCat ⥤ DGCat := (tensorLeft intervalCategory)

def evalPath (t : Bool) (A : DG.DGCat) : path.obj A ⟶ A :=
  (endpoint t ▷ A) ≫ (λ_ A).hom

def constantPath (A : DG.DGCat) : A ⟶ path.obj A := (λ_ A).inv ≫ constantMap ▷ A

theorem evalPath_natural (t : Bool) (f : A ⟶ B) :
    path.map f ≫ evalPath t B = evalPath t A ≫ f := by
  change whiskerLeft intervalCategory f ≫ endpoint t ▷ B ≫ (λ_ B).hom = _
  rw [whisker_exchange_assoc, leftUnitor_naturality, ← Category.assoc]
  rfl

theorem triangle (A : DG.DGCat) (t : Bool) :
    constantPath A ≫ evalPath t A = 𝟙 _ := by
  rw [constantPath, evalPath, Category.assoc, ← comp_whiskerRight_assoc, constant_endpoint]
  simp

theorem path_supported (p : SupportCone) (s : p.contains step) (h : p.Supported A) :
    p.Supported (path.obj A) := by
  apply p.tensor _ h
  intro _ _ i x hx e
  rcases cases_grade hx with ⟨rfl,_⟩|⟨rfl,_⟩|rfl
  · exact p.zero
  · exact s
  · exact (e rfl).elim

/-- Joint variation (enough for a relative lifting). -/
theorem start (a b : (path.obj A).Obj)
    (x : A.homComplex a.2 b.2) :
    ∃ y : (path.obj A).homComplex a b, RepresentationTheory.Graded.chainMap
      ((evalPath false A).map a b) y = x ∧
      RepresentationTheory.Graded.chainMap ((evalPath true A).map a b) y = 0 :=
  ⟨(product chain (A.homComplex a.2 b.2)).e ((1, 0), 0) x,
    one_smul ℂ x, zero_smul ℂ x⟩

end

end OAI.CategoryTheory.DG.Truncation.IntervalAlgebra
