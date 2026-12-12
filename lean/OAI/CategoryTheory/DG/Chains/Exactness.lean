import Mathlib.CategoryTheory.Abelian.EpiWithInjectiveKernel
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import OAI.Algebra.Graded.ExactSequence
import OAI.CategoryTheory.DG.DerivedBimodules

/-!
We relate exactness of complexes to exactness on graded pieces and compute morphisms from single
generators.
-/

/-! Exactness and quasi-isomorphisms. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open Limits
namespace Chains

open ShortComplex

variable {X Y Z : Cochain}

set_option backward.isDefEq.respectTransparency false
variable {S T : ShortComplex Cochain}

lemma exact_of_short (s : S.ShortExact) :
    Algebra.Graded.ExactSequence.ShortExact S.f S.g where
  comp_eq_zero x := app_eq x S.zero
  injective := (mono_iff S.f).mp s.mono_f
  exact_at_middle i x hx e := by
    have w := s.exact.map (graded i)
    obtain ⟨y, h⟩ := ((ShortExact.moduleCat_exact_iff_function_exact _).mp w
      (show S.X₂.G i from ⟨x, hx⟩)).mp (Subtype.ext e)
    change S.X₁.G i at y
    exact ⟨y.1, y.2, congrArg Subtype.val h⟩
  surjective_grade i x hx := by
    have := s.epi_g
    obtain ⟨y, h⟩ := (ModuleCat.epi_iff_surjective ((graded i).map S.g)).mp
      inferInstance (show S.X₃.G i from ⟨x, hx⟩)
    change S.X₂.G i at y
    exact ⟨y.1, y.2, congrArg Subtype.val h⟩

lemma weakEq_left (φ : S ⟶ T) (s : S.ShortExact) (t : T.ShortExact) :
    WeakEq φ.τ₂ → WeakEq φ.τ₃ → WeakEq φ.τ₁ :=
  Algebra.Graded.ExactComparison.quasiIso_left (a := φ.τ₁) (b := φ.τ₂) (c := φ.τ₃)
    (exact_of_short s) (exact_of_short t)
    (fun x => app_eq x φ.comm₁₂) (fun x => app_eq x φ.comm₂₃)

lemma weakEq_middle (φ : S ⟶ T) (s : S.ShortExact) (t : T.ShortExact) :
    WeakEq φ.τ₁ → WeakEq φ.τ₃ → WeakEq φ.τ₂ :=
  Algebra.Graded.ExactComparison.quasiIso_middle (a := φ.τ₁) (b := φ.τ₂) (c := φ.τ₃)
    (exact_of_short s) (exact_of_short t)
    (fun x => app_eq x φ.comm₁₂) (fun x => app_eq x φ.comm₂₃)

lemma weakEq_right (φ : S ⟶ T) (s : S.ShortExact) (t : T.ShortExact) :
    WeakEq φ.τ₁ → WeakEq φ.τ₂ → WeakEq φ.τ₃ :=
  Algebra.Graded.ExactComparison.quasiIso_right (a := φ.τ₁) (b := φ.τ₂) (c := φ.τ₃)
    (exact_of_short s) (exact_of_short t)
    (fun x => app_eq x φ.comm₁₂) (fun x => app_eq x φ.comm₂₃)

abbrev Acyclic (X : Cochain) := X.cx.Acyclic

lemma acyclic_of_zero (x : IsZero X) : Acyclic X := by
  intro i v _
  have hv : v = 0 := app_eq v (x.eq_of_src (𝟙 X) 0)
  subst v
  exact (X.cx.boundaries i).zero_mem

lemma acyclic_iff : Acyclic X ↔ Subsingleton (Morita.Cohomology X) := by
  rw [Acyclic, Cochain.acyclic_zero]
  exact ⟨fun h => ⟨fun x y => (h x).trans (h y).symm⟩, fun h x => h.elim ..⟩

lemma weakEq_of_acyclic (f : X ⟶ Y) (x : Acyclic X) (y : Acyclic Y) : WeakEq f := by
  rw [weakEq_chain, quasi_iff_total]
  rw [acyclic_iff] at x y
  exact ⟨Function.injective_of_subsingleton _, fun _ => ⟨0, y.elim ..⟩⟩

lemma weakEq_acyclic {f : X ⟶ Y} (w : WeakEq f) : Acyclic X ↔ Acyclic Y := by
  rw [acyclic_iff, acyclic_iff]
  rw [weakEq_chain, quasi_iff_total] at w
  constructor
  · intro h
    refine ⟨fun y y' => ?_⟩
    obtain ⟨x, rfl⟩ := w.surjective y
    obtain ⟨x', rfl⟩ := w.surjective y'
    rw [h.elim x x']
  · intro h
    exact ⟨fun _ _ => w.injective (h.elim ..)⟩

open scoped ZeroObject

lemma weakEq_f_iff (s : S.ShortExact) : WeakEq S.f ↔ Acyclic S.X₃ := by
  let T := ShortComplex.mk (𝟙 S.X₁) (0 : S.X₁ ⟶ 0)
  have t : T.ShortExact := {
    exact := (T.exact_iff_epi rfl).mpr (inferInstanceAs (Epi (𝟙 S.X₁)))
    mono_f := inferInstanceAs (Mono (𝟙 S.X₁))
    epi_g := inferInstanceAs (Epi (0 : S.X₁ ⟶ 0))
  }
  let φ : T ⟶ S := homMk (𝟙 _) S.f 0 (by simp [T]) (by simp [T])
  have i : WeakEq φ.τ₁ := WeakEq.id _
  have z : Acyclic T.X₃ := acyclic_of_zero (isZero_zero Cochain)
  exact ⟨fun w => (weakEq_acyclic (weakEq_right φ t s i w)).mp z,
    fun h => weakEq_middle φ t s i (weakEq_of_acyclic _ z h)⟩

lemma weakEq_g_iff (s : S.ShortExact) : WeakEq S.g ↔ Acyclic S.X₁ := by
  let T := ShortComplex.mk (0 : 0 ⟶ S.X₃) (𝟙 S.X₃)
  have t : T.ShortExact := {
    exact := (T.exact_iff_mono rfl).mpr (inferInstanceAs (Mono (𝟙 S.X₃)))
    mono_f := inferInstanceAs (Mono (0 : 0 ⟶ S.X₃))
    epi_g := inferInstanceAs (Epi (𝟙 S.X₃))
  }

  let φ : S ⟶ T := homMk 0 S.g (𝟙 _) (by simp [T]) (by simp [T])
  have i : WeakEq φ.τ₃ := WeakEq.id _
  have z : Acyclic T.X₁ := acyclic_of_zero (isZero_zero Cochain)
  exact ⟨fun w => (weakEq_acyclic (weakEq_left φ s t w i)).mpr z,
    fun h => weakEq_middle φ s t (weakEq_of_acyclic _ h z) i⟩

lemma kernel_short (f : X ⟶ Y) [Epi f] :
    (ShortComplex.mk _ _ (kernel.condition f)).ShortExact :=
  { exact := ShortComplex.exact_kernel f }

lemma cokernel_short (f : X ⟶ Y) [Mono f] :
    (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
  { exact := ShortComplex.exact_cokernel f }

lemma weakEq_iff_kernel (f : X ⟶ Y) [Epi f] :
    WeakEq f ↔ Acyclic (kernel f) := by
  simpa only using weakEq_g_iff (kernel_short f)

lemma weakEq_iff_cokernel (f : X ⟶ Y) [Mono f] :
    WeakEq f ↔ Acyclic (cokernel f) := by
  simpa only using weakEq_f_iff (cokernel_short f)

variable {W : Cochain} {i : X ⟶ Y} {j : Z ⟶ W} {f : X ⟶ Z} {g : Y ⟶ W}
  (p : IsPushout i f g j) [Mono i]

include p

lemma push_mono : Mono j :=
  Abelian.mono_inr_of_isColimit i f p.isColimit

lemma push_weakEq_mono : WeakEq i ↔ WeakEq j := by
  have := push_mono p
  rw [weakEq_iff_cokernel, weakEq_iff_cokernel]
  have := isIso_cokernel_map_of_isPushout p
  exact weakEq_acyclic (WeakEq.iso (cokernel.map i j f g p.w))

lemma push_weakEq : WeakEq f ↔ WeakEq g := by
  have := push_mono p
  have := isIso_cokernel_map_of_isPushout p
  let φ : ShortComplex.mk _ _ (cokernel.condition i) ⟶
      ShortComplex.mk _ _ (cokernel.condition j) :=
    homMk f g (cokernel.map i j f g p.w) p.w.symm (by simp)
  have h : WeakEq φ.τ₃ := WeakEq.iso (cokernel.map i j f g p.w)
  change WeakEq φ.τ₁ ↔ WeakEq φ.τ₂
  exact ⟨fun w => weakEq_middle φ (cokernel_short i) (cokernel_short j) w h,
    fun w => weakEq_left φ (cokernel_short i) (cokernel_short j) w h⟩

end Chains

end

end OAI.CategoryTheory.DG

/-! Acyclics are injective. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open Limits
namespace Chains

variable {X Y Z : Cochain}

lemma graded_retraction (f : X ⟶ Y) [Mono f] :
    ∃ p : Y →ₗ[ℂ] X,
      (∀ ⦃i y⦄, y ∈ Y.G i → p y ∈ X.G i) ∧
      ∀ x, p (f x) = x := by
  obtain ⟨p, h⟩ := f.map.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((mono_iff f).mp inferInstance))
  refine ⟨Y.cx.sumMaps (fun i => (X.cx.proj i).comp p), ?_, ?_⟩
  · intro i y hy
    rw [Y.cx.toGrading.sumMaps_apply hy, LinearMap.comp_apply]
    exact LinearMap.mem_range_self ..
  · intro x
    induction x using X.cx.toGrading.induction with
    | A x y u v => rw [map_add,map_add,u,v]
    | H i x hx =>
      have w : f x ∈ Y.G i := f.preservesDegree hx
      have l : p (f x) = x := DFunLike.congr_fun h x
      rw [Y.cx.toGrading.sumMaps_apply w, LinearMap.comp_apply, l]
      exact X.cx.toGrading.mem_component.mp hx

/-- Boundary of a degree -step linear map. -/
def boundary (s : X →ₗ[ℂ] Y)
    (h : ∀ ⦃i x⦄, x ∈ X.G i → s x ∈ Y.G (i - step)) : X ⟶ Y where
  map := Y.d.comp s + s.comp X.d
  preservesDegree i x hx := (Y.G i).add_mem
    (Y.cx.d_mem_component (sub_add_cancel i step).symm (h hx))
    (add_sub_cancel_right i step ▸ h (X.cx.d_mem hx))
  comm x := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add,
      Cochain.dd, map_zero, add_zero, zero_add]

lemma injective_of_acyclic (w : Acyclic Z) : CategoryTheory.Injective Z where
  factors {X Y} g f _ := by
    obtain ⟨p, d, e⟩ := graded_retraction f
    obtain ⟨s, b, u⟩ := Z.contraction w
    refine ⟨boundary (s.comp (g.map.comp p)) (fun _ _ h => b (g.preservesDegree (d h))), ?_⟩
    apply DFunLike.ext
    intro x
    change Z.d (s (g (p (f x)))) + s (g (p (Y.d (f x)))) = _
    have xf : f (X.d x) = Y.d (f x) := f.comm ..
    have xg : g (X.d x) = Z.d (g x) := g.comm ..
    rw [e, ← xf, e, xg, u]

open MorphismProperty

/-- Surjective quasi. -/
abbrev tf : MorphismProperty Cochain := epimorphisms Cochain ⊓ equivs Cochain

lemma tf_iff (f : X ⟶ Y) : tf f ↔ Epi f ∧ WeakEq f := .rfl

lemma mono_llp (f : X ⟶ Y) [Mono f] : tf.llp f := by
  intro _ _ p hp
  obtain ⟨e, w⟩ := (tf_iff _).mp hp
  exact Abelian.epiWithInjectiveKernel.hasLiftingProperty
    ⟨e, injective_of_acyclic ((weakEq_iff_kernel p).mp w)⟩ _

end Chains

end

end OAI.CategoryTheory.DG

/-! The closed adjunction and elementary properties of dg mapping spaces. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open Limits
namespace Chains

variable {X Y Z : Cochain}

lemma proj_natural (i) (f : X ⟶ Y) (x) :
    f (X.cx.proj i x) = Y.cx.proj i (f x) := by
  induction x using X.cx.toGrading.induction with
  | A x y h k => rw [map_add,map_add,h,k,map_add,map_add]
  | H j x h =>
    have k : f x ∈ Y.G j := f.preservesDegree h
    by_cases e : i = j
    · subst e; rw [X.cx.toGrading.mem_component.mp h, Y.cx.toGrading.mem_component.mp k]
    · rw [X.cx.toGrading.proj_eq_zero_of_ne e h, Y.cx.toGrading.proj_eq_zero_of_ne e k, map_zero]

lemma graded_section (f : X ⟶ Y) [Epi f] :
    ∃ p : Y →ₗ[ℂ] X,
      (∀ ⦃i y⦄, y ∈ Y.G i → p y ∈ X.G i) ∧
      ∀ y, f (p y) = y := by
  obtain ⟨p, h⟩ := f.map.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((epi_iff f).mp inferInstance))
  refine ⟨Y.cx.sumMaps (fun i => (X.cx.proj i).comp p), ?_, ?_⟩
  · intro i y hy
    rw [Y.cx.toGrading.sumMaps_apply hy, LinearMap.comp_apply]
    exact LinearMap.mem_range_self ..
  · intro y
    induction y using Y.cx.toGrading.induction with
    | A x y u v => rw [map_add,map_add,u,v]
    | H i y hy =>
      have l : f (p y) = y := DFunLike.congr_fun h y
      rw [Y.cx.toGrading.sumMaps_apply hy, LinearMap.comp_apply]
      have g (x) : f (X.cx.proj i x) = Y.cx.proj i (f x) := proj_natural i f _
      rw [g, l]
      exact Y.cx.toGrading.mem_component.mp hy

open DGCat.HomComplex

lemma post_surjective (W : Cochain) {f : Hom X Y} (h : Function.Surjective f) :
    Function.Surjective (post W f) := by
  have : Epi (f : X ⟶ Y) := (epi_iff _).mpr h
  obtain ⟨p, d, r⟩ := graded_section f
  let s : DGCat.HomComplex.HomogeneousMap Y X 0 := ⟨p, fun _ _ h => by rw [zero_add]; exact d h⟩
  intro y

  refine ⟨(DGCat.HomComplex.comp W Y X).e (inclusion _ s) y, ev_ext' fun x => ?_⟩
  rw [ev_post, comp_ev, ev_inclusion]
  exact r _

lemma pre_surjective (W : Cochain) {f : Hom X Y} (h : Function.Injective f) :
    Function.Surjective (pre W f) := by
  have : Mono (f : X ⟶ Y) := (mono_iff _).mpr h
  obtain ⟨p, d, r⟩ := graded_retraction f
  let s : DGCat.HomComplex.HomogeneousMap Y X 0 := ⟨p, fun _ _ h => by rw [zero_add]; exact d h⟩
  intro y
  refine ⟨(DGCat.HomComplex.comp Y X W).e y (inclusion _ s), ev_ext' fun x => ?_⟩
  rw [ev_pre, comp_ev, ev_inclusion]
  exact congrArg _ (r x)

def internalHom (X : Cochain) : Cochain ⥤ Cochain where
  obj := space X
  map f := post X f
  map_id _ := post_id
  map_comp f g := (post_comp f g).symm

lemma homotopical_internalHom (X : Cochain) : Homotopical (internalHom X) :=
  fun _ _ _ h => post_quasi h

abbrev tmul (x : X) (y : Y) : (X ⊗ Y).V := (product X Y).e x y

lemma tensor_ext {f g : X ⊗ Y ⟶ Z} (h : ∀ x y, f (tmul x y) = g (tmul x y)) :
    f = g := by
  refine DFunLike.ext _ _ (fun z => ?_)
  induction z using Tensor.ind with
  | hp => exact h _ _
  | ha _ _ i j => rw [map_add,map_add,i,j]

lemma whiskerRight_tmul (f : X ⟶ Y) (x : X) (z : Z) :
    (f ▷ Z) (tmul x z) = tmul (f x) z := Tensor.map_prod f Z.id x z

lemma whiskerLeft_tmul (f : X ⟶ Y) (z : Z) (x : X) :
    (Z ◁ f) (tmul z x) = tmul z (f x) := Tensor.map_prod Z.id f z x

def curry (f : X ⊗ Y ⟶ Z) : X ⟶ space Y Z :=
  DGCat.HomComplex.curry ((product _ _).post f)

lemma ev_curry (f : X ⊗ Y ⟶ Z) (x y) :
    (DGCat.HomComplex.ev Y Z).e ((Chains.curry f) x) y = f (tmul x y) :=
  DFunLike.congr_fun (DGCat.HomComplex.ev_curry _ x) y

def uncurry (g : X ⟶ space Y Z) : X ⊗ Y ⟶ Z :=
  Tensor.lift ((DGCat.HomComplex.ev Y Z).arg₁ g)

lemma uncurry_tmul (g : X ⟶ space Y Z) (x y) :
    uncurry g (tmul x y) = (DGCat.HomComplex.ev Y Z).e (g x) y := rfl

def adj (Y : Cochain) : tensorRight Y ⊣ internalHom Y :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun X Z =>
    { toFun := Chains.curry
      invFun := uncurry
      left_inv := fun f => tensor_ext (fun _ _ => Chains.ev_curry f _ _)
      right_inv := fun g => DFunLike.ext _ _ fun x => ev_ext' fun y =>
        Chains.ev_curry (uncurry g) x y }
    homEquiv_naturality_left_symm := by
      intro _ _ _ f g
      refine tensor_ext fun x y => ?_
      change uncurry (f ≫ g) (tmul x y) = uncurry g ((f ▷ Y) (tmul x y))
      rw [whiskerRight_tmul]
      rfl
    homEquiv_naturality_right := by
      intro _ _ _ f g
      refine DFunLike.ext _ _ fun x => ev_ext' fun y => ?_
      refine (Chains.ev_curry (f ≫ g) x y).trans ?_
      exact ((ev_post Y g (Chains.curry f x) y).trans (congrArg _ (Chains.ev_curry f x y))).symm
  }

end Chains

end

end OAI.CategoryTheory.DG

/-! Elements of (co)limits in `Cochain`. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat

open Limits
namespace Chains

set_option backward.isDefEq.respectTransparency false

variable {J : Type} [SmallCategory J] {X : J ⥤ Cochain}

@[elab_as_elim]
lemma colimit_induction {c : Cocone X} (hc : IsColimit c) (x : c.pt)
    {p : c.pt → Prop} (zero : p 0) (leg : ∀ j x, p (c.ι.app j x))
    (add : ∀ x y, p x → p y → p (x + y)) :
    p x := by
  let M : Submodule ℂ c.pt :=
    { carrier := {x | ∀ z : ℂ, p (z • x)}
      zero_mem' := fun z => by rw [smul_zero]; exact zero
      add_mem' := fun {x y} hx hy z => by rw [smul_add]; exact add _ _ (hx z) (hy z)
      smul_mem' := fun z x hx w => by rw [smul_smul]; exact hx _ }
  have e : ModuleCat.ofHom M.mkQ = 0 := by
    apply (isColimitOfPreserves vectors hc).hom_ext
    intro j; ext y
    apply (Submodule.Quotient.mk_eq_zero M).mpr
    change ∀ z : ℂ, p (z • c.ι.app j y)
    intro z; rw [← map_smul]; exact leg ..
  have h : x ∈ M := (Submodule.Quotient.mk_eq_zero M).mp
    (ConcreteCategory.congr_hom e x)
  rw [← one_smul ℂ x]
  exact h 1

lemma limit_ext {c : Cone X} (hc : IsLimit c) {x y : c.pt}
    (h : ∀ j, c.π.app j x = c.π.app j y) : x = y := by
  refine sub_eq_zero.mp (c.pt.cx.toGrading.induction_proj (· = 0) rfl
      (fun _ _ hx hy => by rw [hx, hy, add_zero]) _
    (fun i => ?_))
  rw [map_sub, sub_eq_zero]
  let p (z) : c.pt.G i := ⟨c.pt.cx.proj i z, LinearMap.mem_range_self ..⟩
  suffices e : p x = p y from congrArg Subtype.val e
  apply Concrete.isLimit_ext _ (isLimitOfPreserves (graded i) hc)
  intro j
  apply Subtype.ext
  exact (proj_natural i (c.π.app j) x).trans ((congrArg _ (h j)).trans
      (proj_natural i (c.π.app j) y).symm)

end Chains

end

end OAI.CategoryTheory.DG
