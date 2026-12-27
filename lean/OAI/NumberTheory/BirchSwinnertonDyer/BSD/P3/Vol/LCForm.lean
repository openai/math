module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lattice
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


section Snake

variable {C : Type*} [Category* C] [Abelian C]
open ShortComplex

private def snakeInput {S T : ShortComplex C} (s : S.ShortExact) (t : T.ShortExact)
    (u : S ⟶ T) : SnakeInput C where
  L₁ := S
  L₂ := T
  v₁₂ := u
  L₁_exact := s.exact
  epi_L₁_g := s.epi_g
  L₂_exact := t.exact
  mono_L₂_f := t.mono_f
  L₀ := .mk (kernel.map _ _ _ _ u.comm₁₂) (kernel.map _ _ _ _ u.comm₂₃)
    (by rw [← cancel_mono (kernel.ι u.τ₃)]; simp)
  L₃ := .mk (cokernel.map _ _ _ _ u.comm₁₂) (cokernel.map _ _ _ _ u.comm₂₃)
    (by rw [← cancel_epi (cokernel.π u.τ₁)]; simp)
  v₀₁ := homMk (kernel.ι _) (kernel.ι _) (kernel.ι _)
    (by simp) (by simp)
  v₂₃ := homMk (cokernel.π _) (cokernel.π _) (cokernel.π _)
    (by simp) (by simp)
  w₀₂ := by ext <;> exact kernel.condition _
  w₁₃ := by ext <;> exact cokernel.condition _
  h₀ := by
    apply isLimitOfIsLimitπ <;>
      exact (KernelFork.isLimitMapConeEquiv _ _).symm (kernelIsKernel _)
  h₃ := by
    apply isColimitOfIsColimitπ <;>
      exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm (cokernelIsCokernel _)


variable {L₁ L₂ L₃ G₁ G₂ G₃ : C}
  {u₁ : L₁ ⟶ G₁} {u₂ : L₂ ⟶ G₂} {u₃ : L₃ ⟶ G₃}
  {a : L₁ ⟶ L₂} {b : L₂ ⟶ L₃} {f : G₁ ⟶ G₂} {g : G₂ ⟶ G₃}

/-- Snake lemma, repackaged with individual maps. -/
theorem ses_snake (s : IsSES a b) (t : IsSES f g)
    (w : u₁ ≫ f = a ≫ u₂) (v : u₂ ≫ g = b ≫ u₃) :
    ∃ δ : kernel u₃ ⟶ cokernel u₁,
      Mono (kernel.map _ _ _ _ w) ∧
      ExactPair (kernel.map _ _ _ _ w) (kernel.map _ _ _ _ v) ∧
      ExactPair (kernel.map _ _ _ _ v) δ ∧
      ExactPair δ (cokernel.map _ _ _ _ w) ∧
      ExactPair (cokernel.map _ _ _ _ w) (cokernel.map _ _ _ _ v) ∧
      Epi (cokernel.map _ _ _ _ v) := by
  let S := snakeInput s.shortExact t.shortExact (homMk _ _ _ w v)
  have : Mono S.L₁.f := s.mono
  have : Epi S.L₂.g := t.epi
  exact ⟨S.δ,S.mono_L₀_f,S.L₀_exact.pair,S.L₁'_exact.pair,S.L₂'_exact.pair,
    S.L₃_exact.pair,S.epi_L₃_g⟩

end Snake

variable {X Y Z : P.RAb}

theorem pair_factor {f : X ⟶ Y} {g : Y ⟶ Z} (s : ExactPair f g) :
    ExactPair f (factorThruImageSubobject g) :=
  (exactPair_comp_mono_iff (imageSubobject g).arrow).mp (by simpa)

theorem ses_pair {f : X ⟶ Y} {g : Y ⟶ Z} (s : ExactPair f g) :
    IsSES (imageSubobject f).arrow (factorThruImageSubobject g) :=
  ses_image (pair_factor s)

variable [P.Saturated]

theorem LCCompact.of_exact {f : X ⟶ Y} {g : Y ⟶ Z}
    (s : ExactPair f g) [Epi g] (hX : LCCompact X) (hY : LCCompact Y) :
    LCCompact Z := by
  refine hY.of_epi ((hY.lc.quotient_iff g).mpr ?_) g
  rw [← image_exact s]
  exact hX.closed_image hY.lc f

private theorem tail_compact_iff {W : P.RAb} {i : W ⟶ X} {f : X ⟶ Y} {g : Y ⟶ Z}
    (s : ExactPair i f) (t : ExactPair f g) [Epi g] (hX : LC X) (hY : LCCompact Y) :
    LCCompact X ↔ LCCompact (imageSubobject i : P.RAb) ∧ LCCompact Z := by
  refine ⟨fun h => ⟨h.sub _ (hX.closed_of_exact hY.lc s), .of_exact t h hY⟩, ?_⟩
  rintro ⟨hi,hz⟩
  have hf := hY.sub _ (hY.lc.closed_of_exact hz.lc t)
  exact (hX.ses hf.lc (ses_pair s)).compact.mpr ⟨hi,hf⟩

namespace IsLCForm

theorem closed_comp {v : Y ⟶ Z} (hv : IsLCForm v) (a : X ⟶ Y) :
    LCClosed (imageSubobject (a ≫ v)) :=
  hv.lattice.closed_of_le (imageSubobject_comp_le a v)

/-- A sub-square (not yet assumed an integral form). -/
theorem subform {L M G H : P.RAb} {u : L ⟶ G} {v : M ⟶ H}
    {a : L ⟶ M} [Mono a] {f : G ⟶ H} [Mono f]
    (hv : IsLCForm v) (w : u ≫ f = a ≫ v) (hf : LCClosed (Subobject.mk f)) :
    LCDiscrete L ∧ LC G ∧ LCFinite (kernel u) ∧ LC (cokernel u) := by
  have hG := hv.tgt.of_mono f hf
  refine ⟨hv.src.of_mono a,hG,hv.ker.of_mono (kernel.map _ _ _ _ w), ?_⟩
  rw [← hG.closed_image_iff, ← hv.tgt.closed_image_comp_iff u f hf, w]
  exact hv.closed_comp a

variable {L₁ L₂ L₃ G₁ G₂ G₃ : P.RAb}
  {u₁ : L₁ ⟶ G₁} {u₂ : L₂ ⟶ G₂} {u₃ : L₃ ⟶ G₃}
  {a : L₁ ⟶ L₂} {b : L₂ ⟶ L₃} {f : G₁ ⟶ G₂} {g : G₂ ⟶ G₃}

/-- In an objectwise SES with middle term a form, the outer terms are
forms simultaneously (assuming the last ambient quotient is LC). -/
theorem ses_iff (h₂ : IsLCForm u₂) (hG₃ : LC G₃)
    (s : IsSES a b) (t : IsSES f g)
    (w : u₁ ≫ f = a ≫ u₂) (v : u₂ ≫ g = b ≫ u₃) :
    IsLCForm u₁ ↔ IsLCForm u₃ := by
  have := s.mono
  have := s.epi
  have := t.mono
  obtain ⟨hL₁,hG₁,hN₁,hC₁⟩ := h₂.subform w (h₂.tgt.ses hG₃ t).closed
  have hL₃ := h₂.src.of_epi b
  have hN₃ := hL₃.of_mono (kernel.ι u₃)
  obtain ⟨δ,-,-,d,c,e,_⟩ := ses_snake s t w v
  have hk : LCFinite (kernel u₃) ↔ LCCompact (imageSubobject δ : P.RAb) := by
    have hi := h₂.ker.of_epi (factorThruImageSubobject (kernel.map _ _ _ _ v))
    rw [lcFinite_iff,(hN₃.lc.ses (hN₃.imageSub δ).lc (ses_pair d)).compact,
      and_iff_right hN₃,and_iff_right hi.compact]
  have h := tail_compact_iff c e hC₁ h₂.coker
  rw [← hk] at h
  exact ⟨fun hu => ⟨hL₃,hG₃,(h.mp hu.coker).1,(h.mp hu.coker).2⟩,
    fun hu => ⟨hL₁,hG₁,hN₁,h.mpr ⟨hu.ker,hu.coker⟩⟩⟩

/-- Both components of a morphism of forms have closed image
(for the discrete component use `LCDiscrete.closed`). -/
theorem closed_square (h₁ : IsLCForm u₁) (h₂ : IsLCForm u₂) (w : u₁ ≫ f = a ≫ u₂) :
    LCClosed (imageSubobject f) := by
  let q := cokernel.π (u₁ ≫ f)
  let p := cokernel.map u₁ (u₁ ≫ f) (𝟙 _) f (by simp)
  have e : cokernel.π u₁ ≫ p = f ≫ q := by simp [p,q]
  have eq : Part.preimage 0 q = (⊤ : L₁.Part).image (u₁ ≫ f) :=
    ((pair_iff_part _ _).mp (.cokernel _)).symm
  have ep : (imageSubobject p).pull q = imageSubobject f := by
    apply Subobject.part_injective
    rw [Subobject.part_pull, Subobject.part_image, Subobject.part_image,
      ← Part.image_top (cokernel.π u₁), ← Part.image_comp, e,
      Part.image_comp, Part.preimage_image, eq, Part.image_comp, ← Part.image_add]
    congr 1
    exact top_unique (le_add_of_nonneg_right bot_le)
  rw [← ep]
  have hc : LC (cokernel (u₁ ≫ f)) := by
    rw [w]
    exact (h₂.tgt.closed_image_iff _).mp (h₂.closed_comp a)
  exact h₂.tgt.closed_pull q _ (h₁.coker.closed_image hc p)

omit [P.Saturated] in
theorem square_image (w : u₁ ≫ f = a ≫ u₂) :
    ∃ j : (imageSubobject a : P.RAb) ⟶ (imageSubobject f : P.RAb),
      u₁ ≫ factorThruImageSubobject f = factorThruImageSubobject a ≫ j ∧
      j ≫ (imageSubobject f).arrow = (imageSubobject a).arrow ≫ u₂ := by
  have hz : kernel.ι a ≫ u₁ ≫ factorThruImageSubobject f = 0 := by
    rw [← cancel_mono (imageSubobject f).arrow]
    simp [w]
  let j := (ses_factor a).desc _ hz
  have e := (ses_factor a).g_desc _ hz
  refine ⟨j,e.symm,?_⟩
  rw [← cancel_epi (factorThruImageSubobject a), ← Category.assoc]
  simp [j,e,w]

theorem exists_image (h₁ : IsLCForm u₁) (h₂ : IsLCForm u₂) (w : u₁ ≫ f = a ≫ u₂) :
    ∃ j, IsLCForm j ∧
      u₁ ≫ factorThruImageSubobject f = factorThruImageSubobject a ≫ j ∧
      j ≫ (imageSubobject f).arrow = (imageSubobject a).arrow ≫ u₂ := by
  obtain ⟨j,e,d⟩ := square_image w
  obtain ⟨hL,hG,hN,hC⟩ := h₂.subform d (by simpa using h₁.closed_square h₂ w)
  refine ⟨j,⟨hL,hG,hN,?_⟩,e,d⟩
  exact h₁.coker.of_epi hC (cokernel.map _ _ _ _ e)

theorem of_kernel (h₂ : IsLCForm u₂) (h₃ : IsLCForm u₃)
    [Mono a] [Mono f] (s : ExactPair a b) (t : ExactPair f g)
    (w : u₁ ≫ f = a ≫ u₂) (v : u₂ ≫ g = b ≫ u₃) :
    IsLCForm u₁ := by
  obtain ⟨j,hj,e,-⟩ := h₂.exists_image h₃ v
  exact (h₂.ses_iff hj.tgt ⟨pair_factor s,inferInstance,inferInstance⟩
    ⟨pair_factor t,inferInstance,inferInstance⟩ w e).mpr hj

theorem of_cokernel (h₁ : IsLCForm u₁) (h₂ : IsLCForm u₂)
    [Epi b] [Epi g] (s : ExactPair a b) (t : ExactPair f g)
    (w : u₁ ≫ f = a ≫ u₂) (v : u₂ ≫ g = b ≫ u₃) :
    IsLCForm u₃ := by
  obtain ⟨j,hj,-,d⟩ := h₁.exists_image h₂ w
  have hG₃ : LC G₃ := by
    rw [h₂.tgt.quotient_iff g, ← image_exact t]
    exact h₁.closed_square h₂ w
  exact (h₂.ses_iff hG₃ (ses_image s) (ses_image t) d v).mp hj

theorem kernel_map (h₁ : IsLCForm u₁) (h₂ : IsLCForm u₂) (w : a ≫ u₂ = u₁ ≫ f) :
    IsLCForm (kernel.map _ _ _ _ w) :=
  h₁.of_kernel h₂ (.kernel _) (.kernel _) (by simp) w.symm

theorem cokernel_map (h₁ : IsLCForm u₁) (h₂ : IsLCForm u₂) (w : a ≫ u₂ = u₁ ≫ f) :
    IsLCForm (cokernel.map _ _ _ _ w) :=
  h₁.of_cokernel h₂ (.cokernel _) (.cokernel _) w.symm (by simp)

end IsLCForm

/-! ## Abelian category -/

/-- Integral forms with LC target. -/
def lcFormProp (P : Probe.{u}) : ObjectProperty (ComposableArrows P.RAb 1) :=
  fun L => IsLCForm L.hom

abbrev LCForm (P : Probe.{u}) := (lcFormProp P).FullSubcategory

namespace LCForm

section
omit [P.Saturated]

private abbrev edge (L : ComposableArrows P.RAb 1) : L.obj 0 ⟶ L.obj 1 := L.hom

private def kerF : ComposableArrows P.RAb 1 ⥤ P.RAb where
  obj L := kernel (edge L)
  map f := kernel.map _ _ (f.app 0) (f.app 1) (f.naturality _)
  map_id L := by rw [← cancel_mono (kernel.ι _)]; simp
  map_comp f g := by rw [← cancel_mono (kernel.ι _)]; simp

private def cokerF : ComposableArrows P.RAb 1 ⥤ P.RAb where
  obj L := cokernel (edge L)
  map f := cokernel.map _ _ (f.app 0) (f.app 1) (f.naturality _)
  map_id L := by rw [← cancel_epi (cokernel.π _)]; simp
  map_comp f g := by rw [← cancel_epi (cokernel.π _)]; simp

private instance : (kerF (P := P)).Additive where
  map_add := by
    intro _ _ f g
    dsimp [kerF]; rw [← cancel_mono (kernel.ι _)]; erw [Preadditive.add_comp]; simp

private instance : (cokerF (P := P)).Additive where
  map_add := by
    intro _ _ f g
    dsimp [cokerF]; rw [← cancel_epi (cokernel.π _)]; erw [Preadditive.comp_add]; simp

private theorem lcFormProp_eq :
    lcFormProp P =
      LCDiscrete.inverseImage ((evaluation _ _).obj 0) ⊓
      LC.inverseImage ((evaluation _ _).obj 1) ⊓
      LCFinite.inverseImage kerF ⊓
      LCCompact.inverseImage cokerF := by
  funext L
  exact propext ⟨fun (h : IsLCForm L.hom) => ⟨⟨⟨h.src,h.tgt⟩,h.ker⟩,h.coker⟩,
    fun ⟨⟨⟨a,b⟩,c⟩,d⟩ => ⟨a,b,c,d⟩⟩

end

local instance limits_inf {C : Type*} [Category* C] {J : Type*} [Category* J]
    (A B : ObjectProperty C) [A.IsClosedUnderLimitsOfShape J] [B.IsClosedUnderLimitsOfShape J] :
    (A ⊓ B).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := le_inf
    ((ObjectProperty.limitsOfShape_monotone J inf_le_left).trans (A.limitsOfShape_le J))
    ((ObjectProperty.limitsOfShape_monotone J inf_le_right).trans (B.limitsOfShape_le J))

instance : (lcFormProp P).ContainsZero := by rw [lcFormProp_eq]; infer_instance
instance : (lcFormProp P).IsClosedUnderIsomorphisms := by
  rw [lcFormProp_eq]; infer_instance
instance : (lcFormProp P).IsClosedUnderBinaryProducts := by
  rw [lcFormProp_eq]; infer_instance

variable {L M N : ComposableArrows P.RAb 1}

theorem of_kernel (hm : lcFormProp P M) (hn : lcFormProp P N)
    {i : L ⟶ M} {f : M ⟶ N} [Mono i] (h : ExactPair i f) :
    lcFormProp P L :=
  IsLCForm.of_kernel (u₁ := edge L) (u₂ := edge M) (u₃ := edge N) hm hn
    (a := i.app 0) (f := i.app 1)
    (h.map ((evaluation _ _).obj 0)) (h.map ((evaluation _ _).obj 1))
    (i.naturality _) (f.naturality _)

theorem of_cokernel (hl : lcFormProp P L) (hm : lcFormProp P M)
    {i : L ⟶ M} {f : M ⟶ N} [Epi f] (h : ExactPair i f) :
    lcFormProp P N :=
  IsLCForm.of_cokernel (u₁ := edge L) (u₂ := edge M) (u₃ := edge N) hl hm
    (b := f.app 0) (g := f.app 1)
    (h.map ((evaluation _ _).obj 0)) (h.map ((evaluation _ _).obj 1))
    (i.naturality _) (f.naturality _)

instance : (lcFormProp P).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f,_,h,hm,hn⟩
    have k := of_kernel hm hn (.kernel f)
    exact (lcFormProp P).prop_of_iso ((limit.isLimit _).conePointUniqueUpToIso h) k

instance : (lcFormProp P).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f,_,h,hl,hm⟩
    have k := of_cokernel hl hm (.cokernel f)
    exact (lcFormProp P).prop_of_iso ((colimit.isColimit _).coconePointUniqueUpToIso h) k

instance : (lcFormProp P).IsClosedUnderFiniteProducts := .mk'

instance : Abelian (LCForm P) := inferInstance

instance : PreservesFiniteLimits (lcFormProp P).ι :=
  have := (lcFormProp P).preservesKernels_ι
  Functor.preservesFiniteLimits_of_preservesKernels _

instance : PreservesFiniteColimits (lcFormProp P).ι :=
  have := (lcFormProp P).preservesCokernels_ι
  Functor.preservesFiniteColimits_of_preservesCokernels _

end LCForm


namespace LCLattice

variable {q : X ⟶ Y} [Epi q]

theorem kernel_iff : LCLattice (kernelSubobject q) ↔
    LC X ∧ LCDiscrete (kernel q) ∧ LCCompact Y :=
  mk_iff (.kernel q)

theorem origin_kernel (h : LCLattice (kernelSubobject q)) :
    latticeOrigin (kernelSubobject q) =
      counting (kernel q) + probability Y - defect (kernel.ι q) q :=
  origin_mk h (.kernel q)

theorem origin_kernel_comp (h : LCLattice (kernelSubobject q)) (c : Y ⟶ Z) [Epi c]
    (hc : LCLattice (kernelSubobject (q ≫ c))) :
    latticeOrigin (kernelSubobject (q ≫ c)) =
      latticeOrigin (kernelSubobject q) + (kernel c).entropy.toReal := by
  have le := kernelSubobject_comp_le q c
  let i := Subobject.ofLE _ _ le
  obtain ⟨a,b,s,-,e⟩ := ses_fourth (.cokernel i)
    ((ses_sub_iff _ (q ≫ c)).mpr rfl) ((ses_sub_iff _ q).mpr rfl)
    (Subobject.ofLE_arrow le)
  replace e := (cancel_epi q).mp e
  subst b
  have := s.mono
  let j : cokernel i ≅ kernel c :=
    s.toExactPair.isKernel.conePointUniqueUpToIso (limit.isLimit _)
  rw [← entropy_iso j]
  exact h.origin_of_le hc le

/-- Lattice normalizations combine in a 3 × 3 diagram, with first
two rows lattices and ambients, third row quotients. Rows two and
three are given here, each short exact, with vertical epis. We also
record that lattices at columns two and three imply a lattice at
column one. -/
theorem grid {X₁ X₂ X₃ Y₁ Y₂ Y₃ : P.RAb}
    {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {a : Y₁ ⟶ Y₂} {b : Y₂ ⟶ Y₃}
    {q₁ : X₁ ⟶ Y₁} [Epi q₁] {q₂ : X₂ ⟶ Y₂} [Epi q₂] {q₃ : X₃ ⟶ Y₃} [Epi q₃]
    (h₂ : LCLattice (kernelSubobject q₂)) (h₃ : LCLattice (kernelSubobject q₃))
    (s : IsSES f g) (t : IsSES a b)
    (w : q₁ ≫ a = f ≫ q₂) (v : q₂ ≫ b = g ≫ q₃) :
    LCLattice (kernelSubobject q₁) ∧
    defect f g = latticeOrigin (kernelSubobject q₁) +
      latticeOrigin (kernelSubobject q₃) - latticeOrigin (kernelSubobject q₂) := by
  obtain ⟨δ,m,hk,e,-⟩ := ses_snake s t w v
  have epi := e.epi_iff.mpr ((isZero_cokernel_of_epi q₁).eq_zero_of_tgt δ)
  obtain ⟨hx₂,hk₂,hy₂⟩ := kernel_iff.mp h₂
  obtain ⟨hx₃,hk₃,hy₃⟩ := kernel_iff.mp h₃
  have r₁ := hk₂.lc.ses hk₃.lc ⟨hk,m,epi⟩
  have r₂ := hx₂.ses hx₃ s
  have r₃ := hy₂.lc.ses hy₃.lc t
  have h₁ := kernel_iff.mpr
    ⟨r₂.left,(r₁.discrete.mp hk₂).1,(r₃.compact.mp hy₂).1⟩
  refine ⟨h₁,?_⟩
  have e := (haarDet P).grid r₁ r₂ r₃ (r₂.left.ses_kernel r₃.left q₁)
    (hx₂.ses_kernel hy₂.lc q₂) (hx₃.ses_kernel hy₃.lc q₃)
    (by simp) (by simp) w v
  simp only [haarDet_ses,r₁.counting_defect hk₂,r₃.probability_defect hy₂] at e
  rw [h₁.origin_kernel,h₂.origin_kernel,h₃.origin_kernel]
  linarith

end LCLattice

omit [P.Saturated] in
private theorem snake_length {V W : P.RAb}
    {a : X ⟶ Y} [Mono a] {b : Y ⟶ Z} {δ : Z ⟶ V} {c : V ⟶ W}
    (s : ExactPair a b) (t : ExactPair b δ) (u : ExactPair δ c)
    (hx : LCFinite X) (hy : LCFinite Y) (hz : LCFinite Z) :
    X.entropy.toReal + Z.entropy.toReal =
      Y.entropy.toReal + (kernel c).entropy.toReal := by
  have hb := hy.of_epi (factorThruImageSubobject b)
  have hd := hz.of_epi (factorThruImageSubobject δ)
  have ey : Y.entropy = X.entropy + (imageSubobject b : P.RAb).entropy :=
    entropy_exact (IsSES.shortExact ⟨pair_factor s,inferInstance,inferInstance⟩)
  have ez : Z.entropy = (imageSubobject b : P.RAb).entropy +
      (imageSubobject δ : P.RAb).entropy :=
    entropy_exact (ses_pair t).shortExact
  have ec : (imageSubobject δ : P.RAb).entropy = (kernel c).entropy := by
    rw [image_exact u]
    exact entropy_iso (Subobject.underlyingIso (kernel.ι c))
  rw [ey,ez,ENNReal.toReal_add hx hb, ENNReal.toReal_add hb hd, ec, add_assoc]

namespace IsLCForm

variable {L₁ L₂ L₃ G₁ G₂ G₃ : P.RAb}
  {u₁ : L₁ ⟶ G₁} {u₂ : L₂ ⟶ G₂} {u₃ : L₃ ⟶ G₃}
  {a : L₁ ⟶ L₂} {b : L₂ ⟶ L₃} {f : G₁ ⟶ G₂} {g : G₂ ⟶ G₃}

theorem kernel_lattice (h₁ : IsLCForm u₁) :
    LCLattice (kernelSubobject (cokernel.π u₁)) := by
  rw [ker_coker]
  exact h₁.lattice

theorem defect (h₁ : IsLCForm u₁) (h₂ : IsLCForm u₂) (h₃ : IsLCForm u₃)
    (s : IsSES a b) (t : IsSES f g)
    (w : u₁ ≫ f = a ≫ u₂) (v : u₂ ≫ g = b ≫ u₃) :
    defect f g = integralOrigin u₁ + integralOrigin u₃ - integralOrigin u₂ := by
  obtain ⟨δ,_,hx,hy,hz,he,_⟩ := ses_snake s t w v
  let j := cokernel.map _ _ _ _ w
  let c := factorThruImageSubobject j
  have hw : (cokernel.π u₁ ≫ c) ≫ (imageSubobject j).arrow = f ≫ cokernel.π u₂ := by
    simp [c,j]
  obtain ⟨h,e⟩ := h₂.kernel_lattice.grid h₃.kernel_lattice t (ses_image he) hw (by simp)
  rw [h₁.kernel_lattice.origin_kernel_comp c h, ker_coker, ker_coker, ker_coker] at e
  have el := snake_length hx hy (pair_factor hz) h₁.ker h₂.ker h₃.ker
  unfold integralOrigin
  linarith

theorem finite_kernel (h₁ : IsLCForm u₁) (h₂ : IsLCForm u₂) [Mono f]
    (w : u₁ ≫ f = a ≫ u₂) : LCFinite (kernel a) :=
  (h₁.kernel_map h₂ w.symm).finite_src_iff.mpr (.of_isZero (isZero_kernel_of_mono f))

theorem finite_cokernel (h₁ : IsLCForm u₁) (h₂ : IsLCForm u₂) [Epi f]
    (w : u₁ ≫ f = a ≫ u₂) : LCFinite (cokernel a) :=
  (h₁.cokernel_map h₂ w.symm).finite_src_iff.mpr (.of_isZero (isZero_cokernel_of_epi f))

theorem index (h₁ : IsLCForm u₁) (h₂ : IsLCForm u₂) [IsIso f]
    (w : u₁ ≫ f = a ≫ u₂) :
    Vol.logDet f + integralOrigin u₂ - integralOrigin u₁ =
      (cokernel a).entropy.toReal - (kernel a).entropy.toReal := by
  obtain ⟨j,hj,w₁,w₂⟩ := h₁.exists_image h₂ w
  have hk := h₁.kernel_map h₂ w.symm
  have hc := h₁.cokernel_map h₂ w.symm
  have zk := isZero_kernel_of_mono f
  have zc := isZero_cokernel_of_epi f
  have e := hk.defect h₁ hj (ses_factor a) (ses_factor f) (by simp) w₁
  have d := hj.defect h₂ hc (ses_image (.cokernel a)) (ses_image (.cokernel f)) w₂ (by simp)
  rw [defect_of_isZero_left (h₁.tgt.ses hj.tgt (ses_factor f)) zk,
    hk.integral_of_isZero zk] at e
  rw [defect_of_isZero_right (h₂.tgt.ses hc.tgt (ses_image (.cokernel f))) zc,
    hc.integral_of_isZero zc] at d
  have := mono_of_mono_fac (imageSubobject_arrow_comp f)
  have := isIso_of_mono_of_epi (factorThruImageSubobject f)
  have := IsIso.of_isIso_fac_left (imageSubobject_arrow_comp f)
  rw [← imageSubobject_arrow_comp f,h₁.tgt.logDet_comp]
  linarith

end IsLCForm
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
