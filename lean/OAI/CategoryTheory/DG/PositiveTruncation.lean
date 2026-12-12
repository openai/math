import OAI.CategoryTheory.DG.Interval
import OAI.CategoryTheory.DG.ZeroCohomology

/-!
The positive support region and the truncated category obtained by retaining closed degree-zero
maps.
-/

namespace OAI.CategoryTheory.DG.Truncation.ZeroTruncation

noncomputable section

open scoped Classical
open Module

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory DG MonoidalCategory
open BigradedDG OAI.RepresentationTheory.Graded.EntryTest
set_option backward.isDefEq.respectTransparency false

open SupportCone
attribute [local instance] DGCat.relativeDK

variable {A B : DG.DGCat} {a b c : A.Obj}

def cone : SupportCone where
  contains i := i.2 = 0 ∧ i.1 ≤ 0
  zero := by decide
  add := fun _ _ h k => ⟨by rw [Prod.snd_add, h.1, k.1, add_zero], add_nonpos h.2 k.2⟩

theorem unique (i) (h : cone.contains i) (k : lexNonnegative.contains i) : i = 0 := by
  refine Prod.ext ?_ h.1
  simp only [cone, lexNonnegative, totalDegree, Prod.fst_zero] at *
  omega

theorem sum_ne {i j} (h : cone.contains i) (k : cone.contains j)
    (e : i ≠ 0 ∨ j ≠ 0) : i + j ≠ 0 := by
  simp only [cone, Ne, Prod.ext_iff, Prod.fst_add, Prod.fst_zero, Prod.snd_zero] at *
  omega

def truncation (A : DG.DGCat) : GradedSubcategory A where
  piece i a b := if cone.contains i then
    if i = 0 then LinearMap.ker (A.homComplex a b).d else ⊤
    else ⊥
  unit a := by rw [ite_eq_left cone.zero,ite_eq_left rfl]; exact A.unit_closed _
  d {i a b x} _ hx := by
    by_cases e : (A.homComplex a b).d x = 0
    · rw [e]; exact Submodule.zero_mem _
    have hh : cone.contains i ∧ i ≠ 0 := by
      split_ifs at hx
      · exact (e hx).elim
      · exact ⟨by assumption, by assumption⟩
      · exact (e (by rw [show x = 0 from hx, map_zero])).elim
    have h : cone.contains (i+step) := by
      simp only [cone, Ne, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hh
      change i.2 + 0 = 0 ∧ i.1 + 1 ≤ 0
      omega
    rw [ite_eq_left h]
    split
    · exact (A.homComplex a b).cx.d_sq _
    · exact Submodule.mem_top
  comp {a b c i j x y} gx hx _ hy := by
    split_ifs at hx hy
    all_goals try
      rw [show x = 0 from hx, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    all_goals try
      rw [show y = 0 from hy, map_zero]; exact Submodule.zero_mem _
    all_goals rw [ite_eq_left (cone.add (by assumption : cone.contains i) (by assumption : cone.contains j))]
    · subst i j
      rw [ite_eq_left (add_zero _), LinearMap.mem_ker, (A.comp a b c).diff gx,
        LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp hy]
      simp
    all_goals
      rw [ite_eq_right (sum_ne (by assumption : cone.contains i) (by assumption : cone.contains j)
        (by first | exact .inl ‹_› | exact .inr ‹_›))]
      exact Submodule.mem_top

abbrev truncatedCategory (A : DG.DGCat) := (truncation A).wideSubcategory.subcategory

abbrev incl (A : DG.DGCat) : truncatedCategory A ⟶ A := (truncation A).wideSubcategory.incl

theorem supported (A : DG.DGCat) : cone.Supported (truncatedCategory A) := by
  intro a b i x hx hne
  by_contra e
  have := ((truncation A).mem_homSpace_iff_mem_piece ((truncation A).wideSubcategory.deg.mp hx)).mp x.property
  dsimp only [truncation] at this
  rw [ite_eq_right e] at this
  exact hne (Subtype.ext this)

open ZeroCohomology

abbrev zeroComponent (x : (truncatedCategory A).homComplex a b) : A.homComplex a b :=
  (A.homComplex a b).cx.proj 0 x.val

theorem zeroComponent_closed (x : (truncatedCategory A).homComplex a b) :
    (A.homComplex a b).d (zeroComponent x) = 0 := by
  have := x.property 0
  dsimp only [truncation] at this
  rw [ite_eq_left cone.zero, ite_eq_left rfl] at this
  exact this

def onHoms : (truncatedCategory A).homComplex a b →ₗ[ℂ] (zeroCohomology.obj A).homComplex a b where
  toFun x := projectionH A ((A.homComplex a b).cl (zeroComponent x) (zeroComponent_closed x))
  map_add' x y :=
    (congrArg _ ((A.homComplex a b).cl_congr
      (map_add ((A.homComplex a b).cx.proj 0) x.val y.val))).trans
      ((congrArg _ ((A.homComplex a b).cl_add (zeroComponent_closed x) (zeroComponent_closed y))).trans (map_add ..))
  map_smul' z x :=
    (congrArg _ ((A.homComplex a b).cl_congr
      (map_smul ((A.homComplex a b).cx.proj 0) z x.val))).trans
      ((congrArg _ ((A.homComplex a b).cl_smul (zeroComponent_closed x) z)).trans (map_smul ..))

theorem flips (x : (truncatedCategory A).homComplex a b) :
    RepresentsAtZero (zeroComponent x) (onHoms x) :=
  ⟨(A.homComplex a b).cx.mem_component.mpr ((A.homComplex a b).cx.proj_idempotent ..),
      zeroComponent_closed x, rfl⟩

theorem flips_zero (x : (truncatedCategory A).homComplex a b) (hx : zeroComponent x = 0) :
    onHoms x = 0 := by
  rw [← (flips x).eq]
  rw [((A.homComplex a b).cl_congr hx).trans ((A.homComplex a b).cl_zero (map_zero _)), map_zero]

theorem zeroComponent_mul (x : (truncatedCategory A).homComplex b c)
    (y : (truncatedCategory A).homComplex a b) :
    zeroComponent (((truncatedCategory A).comp a b c).e x y) =
      (A.comp a b c).e (zeroComponent x) (zeroComponent y) := by
  change (A.homComplex a c).cx.proj 0 ((A.comp a b c).e x.val y.val) = _
  unfold zeroComponent
  refine (supported A b c).induction x ?_ ?_ ?_
  · simp only [show ((0 : (truncatedCategory A).homComplex b c)).val = 0 from rfl, map_zero,
        LinearMap.zero_apply]
  · intro u v h k
    rw [show (u+v).val = _ from Submodule.coe_add _ _,
      map_add, LinearMap.add_apply, map_add, h, k, map_add, map_add, LinearMap.add_apply]
  · intro i hi u g
    refine (supported A a b).induction y ?_ ?_ ?_
    · simp only [show ((0 : (truncatedCategory A).homComplex a b)).val = 0 from rfl, map_zero]
    · intro x y h k
      rw [show (x+y).val = _ from Submodule.coe_add _ _, map_add, map_add, h, k, map_add, map_add]
    · intro j hj v k
      replace g := (truncation A).wideSubcategory.deg.mp g
      replace k := (truncation A).wideSubcategory.deg.mp k
      have p := (A.comp a b c).deg g k
      by_cases e : i = 0
      · by_cases d : j = 0
        · subst i j
          rw [(A.homComplex b c).cx.mem_component.mp g, (A.homComplex a b).cx.mem_component.mp k]
          rw [add_zero] at p
          exact (A.homComplex a c).cx.mem_component.mp p
        rw [(A.homComplex a b).cx.proj_eq_zero_of_ne (Ne.symm d) k, map_zero]
        exact (A.homComplex a c).cx.proj_eq_zero_of_ne (sum_ne hi hj (.inr d)).symm p
      rw [(A.homComplex b c).cx.proj_eq_zero_of_ne (Ne.symm e) g, map_zero, LinearMap.zero_apply]
      exact (A.homComplex a c).cx.proj_eq_zero_of_ne (sum_ne hi hj (.inl e)).symm p

def projection (A : DG.DGCat) : truncatedCategory A ⟶ zeroCohomology.obj A where
  obj := id
  map a b := {
    map := onHoms
    preservesDegree := by
      intro i x hx
      by_cases e : i = 0
      · subst i; exact (point_zeroCohomology A).zeroCone _
      erw [flips_zero x ((A.homComplex a b).cx.proj_eq_zero_of_ne (Ne.symm e)
            ((truncation A).wideSubcategory.deg.mp hx))]
      exact Submodule.zero_mem _
    comm := by
      intro x
      rw [(point_zeroCohomology A).differential_eq_zero]
      erw [← (flips _).eq]
      refine (congrArg _ ?_).trans (map_zero _)
      exact (classOf_zero_iff_range _).mpr ⟨_, ((A.homComplex a b).cx.proj_d _ x.val).symm⟩ }
  map_unit a :=
    ((congrArg (projectionH A) ((A.homComplex a a).cl_congr
      ((A.homComplex a a).cx.mem_component.mp A.unit_deg))).trans projectionH_one)
  map_comp {a b c} x y :=
    (congrArg (projectionH A) ((A.homComplex a c).cl_congr (zeroComponent_mul x y))).trans
      ((flips x).mul (flips y)).eq

theorem projection_at {x : (truncatedCategory A).homComplex a b}
    (hx : x ∈ ((truncatedCategory A).homComplex a b).G 0) :
    RepresentsAtZero x.val (onHoms x) :=
  (show zeroComponent x = x.val from
    (A.homComplex a b).cx.mem_component.mp ((truncation A).wideSubcategory.deg.mp hx)) ▸ flips x

theorem exists_projection (u : (zeroCohomology.obj A).homComplex a b) :
    ∃ x ∈ ((truncatedCategory A).homComplex a b).G 0, onHoms x = u := by
  obtain ⟨x, h, k, rfl⟩ := projectionH_cycle u
  refine ⟨⟨x, ((truncation A).mem_homSpace_iff_mem_piece h).mpr ?_⟩, (truncation A).wideSubcategory.deg.mpr h,
    (projection_at ((truncation A).wideSubcategory.deg.mpr h)).eq.symm⟩
  dsimp only [truncation]
  rw [ite_eq_left cone.zero, ite_eq_left rfl]; exact k

theorem null {i} {x : (truncatedCategory A).homComplex a b}
    (gx : x ∈ ((truncatedCategory A).homComplex a b).G i)
    (h : x.val ∈ LinearMap.range (A.homComplex a b).d) :
    x ∈ LinearMap.range ((truncatedCategory A).homComplex a b).d := by
  by_cases e : x = 0
  · rw [e]; exact Submodule.zero_mem _
  have hi := supported A a b gx e
  replace gx := (truncation A).wideSubcategory.deg.mp gx
  obtain ⟨y, k, r⟩ := exists_homogeneous_primitive gx h
  refine ⟨⟨y, ((truncation A).mem_homSpace_iff_mem_piece k).mpr ?_⟩, Subtype.ext r⟩
  have p : cone.contains (i-step) ∧ i-step ≠ 0 := by
    change (i.2 - 0 = 0 ∧ i.1 - 1 ≤ 0) ∧ _
    simp only [cone, Ne, Prod.ext_iff, Prod.fst_zero, Prod.fst_sub, step] at hi ⊢
    omega
  dsimp only [truncation]
  rw [ite_eq_left p.1, ite_eq_right p.2]
  exact Submodule.mem_top

theorem projection_we (k : lexNonnegative.CohomologicallySupported A) :
    WeakEq (ZeroTruncation.projection A) := by
  refine ⟨fun a b => quasiIso_of_graded_bijective ?_ ?_, (WeakEq.id (zeroCohomology.obj A)).2⟩
  · intro i u hu he
    obtain ⟨x, g, d, rfl⟩ := ((truncatedCategory A).homComplex a b).surj_G hu
    apply (classOf_zero_iff_range d).mpr
    apply null g
    have h : (A.homComplex a b).d x.val = 0 := congrArg Subtype.val d
    apply (classOf_zero_iff_range h).mp
    by_contra ne
    have w := (A.homComplex a b).cl_G h ((truncation A).wideSubcategory.deg.mp g)
    have hi := k a b w ne
    have x₂ : x ≠ 0 := fun e => ne (((A.homComplex a b).cl_congr
      (congrArg Subtype.val e)).trans ((A.homComplex a b).cl_zero (map_zero _)))
    obtain rfl := unique i (supported A a b g x₂) hi
    apply ne
    refine onClasses_inj k w Morita.Homogeneous.zero ?_
    rw [map_zero, onClasses_eq]
    exact (Cochain.cl_congr _ (projection_at g).eq).trans he
  · intro i v hv
    obtain ⟨y, h, rfl⟩ := Cochain.surj _ v
    obtain ⟨x, g, e⟩ := exists_projection y
    exact ⟨((truncatedCategory A).homComplex a b).cl x (Subtype.ext (projection_at g).d),
      (mapH_cl ..).trans (Cochain.cl_congr _ e)⟩

theorem comm (f : A ⟶ B) (k : lexNonnegative.Supported B) :
    incl A ≫ f = ZeroTruncation.projection A ≫ zeroCohomology.map f ≫ inclusion k := by
  refine DGCat.hom_ext (fun _ => rfl) fun a b => ?_
  suffices ∀ (g l : ((truncatedCategory A).homComplex a b ⟶ B.homComplex (f.obj a) (f.obj b))),
      (∀ x ∈ ((truncatedCategory A).homComplex a b).G 0, RepresentationTheory.Graded.chainMap g x = RepresentationTheory.Graded.chainMap l x) → g = l from by
    apply this
    intro x hx
    exact ((projection_at hx).map f).unique k (representative_representsAtZero _)
  intro g l h
  refine CochainMap.eq_of_apply_eq fun x => ?_
  change RepresentationTheory.Graded.chainMap g x = RepresentationTheory.Graded.chainMap l x
  refine (supported A a b).induction x (by simp) (by intros; simp only [map_add, *]) ?_
  intro i hi u hu
  by_cases e : i = 0
  · subst i; exact h _ hu
  exact (by_contra fun nz => e (unique i hi
        (k _ _ ((RepresentationTheory.Graded.chainCompatible_map g).grade hu) nz)) :
    RepresentationTheory.Graded.chainMap g u = 0).trans
    (by_contra fun nz => e (unique i hi (k _ _ ((RepresentationTheory.Graded.chainCompatible_map l).grade hu) nz)) :
    RepresentationTheory.Graded.chainMap l u = 0).symm

end

end OAI.CategoryTheory.DG.Truncation.ZeroTruncation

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

/-- Homological support cuts. -/
structure PositiveRegion where
  keep : Degree → Prop
  pos {i} : keep i → 0 < i.2
  step_up {i} : keep i → keep (i+step)
  add {i j} : keep i → keep j → keep (i+j)
  drop {i j} : keep i → keep j → keep (i+j-step)

namespace PositiveRegion
variable (S : PositiveRegion)

def cone : SupportCone where
  contains i := i = 0 ∨ S.keep i
  zero := .inl rfl
  add := by
    rintro i j (rfl|h) k
    · rwa [zero_add]
    rcases k with rfl|k
    · rw [add_zero]; exact .inr h
    exact .inr (S.add h k)

theorem cone_lexNonnegative (i) (h : S.cone.contains i) : lexNonnegative.contains i := by
  rcases h with e|h
  · exact e ▸ lexNonnegative.zero
  exact ⟨(S.pos h).le, fun e => ((S.pos h).ne e.symm).elim⟩

def isLowerEdge (i : Degree) : Prop := S.keep i ∧ ¬ S.keep (i-step)

def low : PositiveRegion where
  keep i := 0 < i.2
  pos := id
  step_up := fun h => by simpa [step] using h
  add := add_pos
  drop := fun h k => by simpa [step] using add_pos h k

def high : PositiveRegion where
  keep i := 0 < i.2 ∧ evenDiagonalCone.contains i
  pos := And.left
  step_up := fun h => ⟨by simpa [step] using h.1, evenDiagonalCone.add h.2 evenDiagonalCone_step⟩
  add := fun h k => ⟨add_pos h.1 k.1, evenDiagonalCone.add h.2 k.2⟩
  drop := by
    intro i j
    simp only [evenDiagonalCone, totalDegree, Prod.fst_add, Prod.fst_sub, Prod.snd_add,
        Prod.snd_sub, step]
    omega

theorem cone_evenDiagonalCone (i) : high.cone.contains i → evenDiagonalCone.contains i := by
  rintro (e|⟨_,h⟩)
  · exact e ▸ evenDiagonalCone.zero
  · exact h

variable {A : DG.DGCat}

structure DegreeZeroLift (A : DG.DGCat) where
  sub (a b : A.Obj) : Submodule ℂ (A.homComplex a b)
  unit (a) : A.unit a ∈ sub a a
  comp {a b c x y} : x ∈ sub b c → y ∈ sub a b →
    (A.comp a b c).e x y ∈ sub a c
  closed {a b x} : x ∈ sub a b → (A.homComplex a b).d x = 0
  inj {a b x} : x ∈ sub a b → x ∈ LinearMap.range (A.homComplex a b).d → x = 0
  surj {a b} (u : Morita.Cohomology (A.homComplex a b)) : Morita.Homogeneous 0 u →
    ∃ x ∈ (A.homComplex a b).G 0, x ∈ sub a b ∧ ∃ h, (A.homComplex a b).cl x h = u

structure LowerEdge (F : DegreeZeroLift A) (i : Degree) where
  sub (a b : A.Obj) : Submodule ℂ (A.homComplex a b)
  left {a b c x y} : x ∈ F.sub b c → y ∈ sub a b →
    (A.comp a b c).e x y ∈ sub a c
  right {a b c x y} : x ∈ sub b c → y ∈ F.sub a b →
    (A.comp a b c).e x y ∈ sub a c
  inj {a b x} : x ∈ sub a b → x ∈ LinearMap.range (A.homComplex a b).d → x = 0
  identifiesRep {a b x} : x ∈ (A.homComplex a b).G i →
    ∃ y ∈ (A.homComplex a b).G i, y ∈ sub a b ∧ y - x ∈ LinearMap.range (A.homComplex a b).d

variable {F : DegreeZeroLift A} {a b c : A.Obj}

abbrev EdgeLifts (F : DegreeZeroLift A) := ∀ i, S.isLowerEdge i → LowerEdge F i

def trivialEdgeLifts (F : DegreeZeroLift A) : low.EdgeLifts F := by
  intro i h
  exact False.elim (h.2 (by simpa [low, step] using h.1))

variable (L : S.EdgeLifts F)

def liftedSubspace (i : Degree) (a b : A.Obj) : Submodule ℂ (A.homComplex a b) :=
  if i = 0 then F.sub a b
  else if h : S.isLowerEdge i then (L i h).sub a b
  else if S.keep i then ⊤ else ⊥

theorem ne {i} (h : S.keep i) : i ≠ 0 :=
  fun e => (by decide : ¬ 0 < (0 : OAI.Algebra.BigradedComplex.Degree).2) (e ▸ S.pos h)

theorem full {i} (h : S.keep (i-step)) : S.liftedSubspace L i a b = ⊤ := by
  have hi : S.keep i := by simpa using S.step_up h
  rw [liftedSubspace, ite_eq_right (S.ne hi), dite_eq_right
      (show ¬ S.isLowerEdge i from fun t => t.2 h), ite_eq_left hi]

theorem isLowerEdge_sub {i} (h : S.isLowerEdge i) : S.liftedSubspace L i a b = (L i h).sub a b := by
  rw [liftedSubspace, ite_eq_right (S.ne h.1), dite_eq_left h]

theorem degreeZeroLift : S.liftedSubspace L 0 a b = F.sub a b := by
  rw [liftedSubspace, ite_eq_left rfl]

theorem support {i} {x} (hx : x ∈ S.liftedSubspace L i a b) (e : x ≠ 0) :
    S.cone.contains i := by
  by_contra n
  rw [liftedSubspace, ite_eq_right (fun h => n (.inl h)),
    dite_eq_right (fun h => n (.inr h.1)), ite_eq_right (fun h => n (.inr h))] at hx
  exact e hx

theorem identifiesRep {i} (hi : S.keep i) {x} (hx : x ∈ (A.homComplex a b).G i) :
    ∃ y ∈ (A.homComplex a b).G i, y ∈ S.liftedSubspace L i a b ∧
      y - x ∈ LinearMap.range (A.homComplex a b).d := by
  by_cases h : S.keep (i-step)
  · rw [S.full L h]
    exact ⟨x, hx, Submodule.mem_top, by simp⟩
  · rw [S.isLowerEdge_sub L ⟨hi, h⟩]
    exact (L _ ⟨hi, h⟩).identifiesRep hx

def supportedSubcategory : GradedSubcategory A where
  piece := S.liftedSubspace L
  unit a := (S.degreeZeroLift L).symm ▸ F.unit a
  d {i a b x} _ h := by
    by_cases e : x = 0
    · simp [e]
    rcases S.support L h e with k|k
    · rw [k, S.degreeZeroLift] at h
      rw [F.closed h]
      exact Submodule.zero_mem _
    · rw [S.full L (by simpa using k)]
      exact Submodule.mem_top
  comp {a b c i j x y} _ hx _ hy := by
    by_cases e : x = 0
    · simp [e]
    by_cases d : y = 0
    · simp [d]
    rcases S.support L hx e with hi|hi <;> rcases S.support L hy d with hj|hj
    · rw [hi, S.degreeZeroLift] at hx
      rw [hj, S.degreeZeroLift] at hy
      rw [hi, hj, zero_add, S.degreeZeroLift]; exact F.comp hx hy
    · rw [hi, S.degreeZeroLift] at hx
      rw [hi, zero_add]
      by_cases w : S.keep (j-step)
      · rw [S.full L w]; exact Submodule.mem_top
      rw [S.isLowerEdge_sub L ⟨hj, w⟩] at hy ⊢
      exact (L _ ⟨hj, w⟩).left hx hy
    · rw [hj, S.degreeZeroLift] at hy
      rw [hj, add_zero]
      by_cases w : S.keep (i-step)
      · rw [S.full L w]; exact Submodule.mem_top
      rw [S.isLowerEdge_sub L ⟨hi, w⟩] at hx ⊢
      exact (L _ ⟨hi, w⟩).right hx hy
    · rw [S.full L (S.drop hi hj)]
      exact Submodule.mem_top

theorem supported : S.cone.Supported (S.supportedSubcategory L).wideSubcategory.subcategory := by
  intro a b i x hx ne
  exact S.support L (((S.supportedSubcategory L).mem_homSpace_iff_mem_piece
        ((S.supportedSubcategory L).wideSubcategory.deg.mp hx)).mp x.property)
    (fun e => ne (Subtype.ext e))

private theorem d_sub {X : Cochain} {x y} (h : y - x ∈ LinearMap.range X.d) :
    X.d y = X.d x := by
  obtain ⟨z, hz⟩ := h
  rw [← sub_eq_zero, ← map_sub, ← hz]
  exact X.cx.d_sq _

theorem we (h : S.cone.CohomologicallySupported A) :
    WeakEq (S.supportedSubcategory L).wideSubcategory.incl := by
  rw [supportedSubcategory]
  apply GradedSubcategory.we
  · intro a b i x gx hx e
    by_cases ne : x = 0
    · subst x
      exact ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, map_zero _⟩
    rcases S.support L hx ne with hi|hi
    · change x ∈ S.liftedSubspace L i a b at hx
      rw [hi, S.degreeZeroLift] at hx
      exact (ne (F.inj hx e)).elim
    by_cases t : S.keep (i-step)
    · obtain ⟨y, g, k⟩ := exists_homogeneous_primitive gx e
      obtain ⟨z, g', m, d⟩ := S.identifiesRep L t g
      exact ⟨z, g', m, (d_sub d).trans k⟩
    · change x ∈ S.liftedSubspace L i a b at hx
      rw [S.isLowerEdge_sub L ⟨hi, t⟩] at hx
      exact (ne ((L _ ⟨hi, t⟩).inj hx e)).elim
  · intro a b i u hu
    dsimp only
    by_cases ne : u = 0
    · subst u
      exact ⟨0, Submodule.zero_mem _, Submodule.zero_mem _, map_zero _, Cochain.cl_zero ..⟩
    rcases h _ _ hu ne with hi|hi
    · subst i; rw [S.degreeZeroLift]; exact F.surj u hu
    obtain ⟨x, g, k, rfl⟩ := (A.homComplex a b).surj_G hu
    obtain ⟨y, g', m, d⟩ := S.identifiesRep L hi g
    exact ⟨y, g', m, (d_sub d).trans k, (Cochain.cl_eq ..).mpr d⟩

end PositiveRegion

end

end OAI.CategoryTheory.DG.Truncation
