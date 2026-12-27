module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.GaugeQuotient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Interval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity
import Mathlib.CategoryTheory.Abelian.Exact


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

namespace Ban

variable [P.Saturated] {X Y Z : Ban 𝕜 P}

namespace Space

variable (S : X.Space)

/-- Quotient by a closed space. -/
@[instance_reducible]
def quot : Ban 𝕜 P where
  obj := S.sub.quot
  gauge := X.gauge.quotient S.sub.proj (by rw [Subobject.kernel_proj]; exact S.closed)
    (X.scalar.ofEpi S.sub.proj
      (fun a => Subobject.quotMap _ (S.stable a))
      (fun a => (Subobject.proj_quotMap _ (S.stable a)).symm))
    (fun a => (Subobject.proj_quotMap _ (S.stable a)).symm)

/-- Projection to the quotient. -/
def π : X ⟶ S.quot := ⟨S.sub.proj, fun a => (Subobject.proj_quotMap _ (S.stable a)).symm⟩

@[simp] theorem quot_obj : S.quot.obj = S.sub.quot := rfl

theorem π_hom : S.π.hom = S.sub.proj := rfl

instance : Epi S.π.hom := inferInstanceAs (Epi S.sub.proj)
instance : Epi S.π := (forget 𝕜 P).epi_of_epi_map (show Epi S.π.hom from inferInstance)

@[simp] theorem real_quot : S.real.quot = S.quot.real := rfl

theorem real_π : S.real.π = S.π.real := rfl

@[simp] theorem ker_π : ker S.π = S := ext S.sub.kernel_proj

@[reassoc (attr := simp)] theorem ι_π : S.ι ≫ S.π = 0 := by
  rw [← le_ker_iff, ker_π]

theorem comp_π_eq_zero_iff (f : Y ⟶ X) : f ≫ S.π = 0 ↔ range f ≤ S := by
  rw [← range_le_ker_iff, ker_π]

/-- Descend a map vanishing on a space. -/
def desc (f : X ⟶ Y) (h : S.ι ≫ f = 0) : S.quot ⟶ Y :=
  ⟨cokernel.desc S.sub.arrow f.hom (congrArg Hom.hom h),
    S.π.linear.cancel_epi (by
      rw [show S.π.hom = cokernel.π S.sub.arrow from rfl, cokernel.π_desc]; exact f.linear)⟩

@[reassoc (attr := simp)] theorem π_desc (f : X ⟶ Y) (h) :
    S.π ≫ S.desc f h = f :=
  hom_ext (cokernel.π_desc S.sub.arrow f.hom (congrArg Hom.hom h))

theorem desc_real (f : X ⟶ Y) (h) :
    (S.desc f h).real = S.real.desc f.real (congrArg Hom.real h) := rfl

def isColimit : IsColimit (CokernelCofork.ofπ _ S.ι_π) :=
  CokernelCofork.IsColimit.ofπ' _ _ fun f h => ⟨S.desc f h, S.π_desc ..⟩

def isLimit : IsLimit (KernelFork.ofι _ S.ι_π) :=
  KernelFork.IsLimit.ofι' _ _ fun f h => ⟨S.lift f ((S.comp_π_eq_zero_iff _).mp h), S.lift_ι ..⟩

theorem quot_ball (r : ℝ) :
    S.quot.ball r = ⨅ t, ⨅ _ : r < t, (X.ball t).image S.π.hom := rfl

theorem image_le_quot (r : ℝ) :
    (X.ball r).image S.π.hom ≤ S.quot.ball r :=
  le_iInf fun _ => le_iInf fun h => Part.image_mono _ (X.gauge.ball_mono h.le)

theorem quot_le_image {r t : ℝ} (h : r < t) :
    S.quot.ball r ≤ (X.ball t).image S.π.hom :=
  iInf₂_le t h

theorem closed_quot_iff (A : S.quot.obj.Part) :
    S.quot.gauge.Closed A ↔ X.gauge.Closed (A.preimage S.π.hom) :=
  X.gauge.closed_quotient_iff S.π.hom
    (show X.gauge.IsClosed (ker S.π).sub from (ker S.π).closed) S.quot.scalar S.π.linear A

@[simp] theorem ocost_π : ocost S.π 0 = 0 := by
  rw [ocost_eq_zero_iff, Real.exp_zero]
  exact S.image_le_quot 1

theorem ocost_π_comp_le (f : S.quot ⟶ Y) (t : ℝ) :
    ocost (S.π ≫ f) t ≤ ocost f t := by simpa using ocost_comp S.π f 0 t

/-- The cost of a map out of the quotient is interleaved with the
cost upstairs; we only claim this with arbitrarily small slack.
-/
theorem ocost_le_π_comp (f : S.quot ⟶ Y) {r t : ℝ} (h : r < t) :
    ocost f t ≤ ocost (S.π ≫ f) r := by
  have he : 1 < Real.exp (t-r) := Real.one_lt_exp_iff.mpr (sub_pos.mpr h)
  rw [ocost_eq, ocost_scaled _ _ (Real.exp_pos (t-r)), ← Real.exp_add, add_sub_cancel,
    comp_hom, Part.image_comp]
  exact h_mono_left (Part.image_mono _ (S.quot_le_image he)) _

@[simp] theorem ocost_π_comp_eq_zero_iff (f : S.quot ⟶ Y) (t : ℝ) :
    ocost (S.π ≫ f) t = 0 ↔ ocost f t = 0 := by
  refine ⟨fun h => ?_, fun h => bot_unique ((S.ocost_π_comp_le f t).trans h.le)⟩
  rw [ocost_eq_zero_iff]
  refine le_trans ?_ (Y.gauge.rightCont (Real.exp t)).le
  refine le_iInf fun s => le_iInf fun hs => ?_
  have ht : Tendsto Real.exp (𝓝[>] t) (𝓝 (Real.exp t)) := Real.continuous_exp.continuousWithinAt
  obtain ⟨r, hr, hs'⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds hs))).exists
  have h' := bot_unique ((S.ocost_le_π_comp f (show t < r from hr)).trans h.le)
  exact (ocost_eq_zero_iff.mp h').trans (Y.gauge.ball_mono hs'.le)

theorem ocost_desc (f : X ⟶ Y) (h) {r t : ℝ} (ht : r < t) :
    ocost (S.desc f h) t ≤ ocost f r := by
  simpa using S.ocost_le_π_comp (S.desc f h) ht

@[simp] theorem ocost_desc_eq_zero_iff (f : X ⟶ Y) (h) (t : ℝ) :
    ocost (S.desc f h) t = 0 ↔ ocost f t = 0 := by
  rw [← ocost_π_comp_eq_zero_iff, π_desc]

theorem ocost_comp_π (f : Y ⟶ X) (t : ℝ) :
    ocost (f ≫ S.π) t ≤ ocost f t := by simpa using ocost_comp f S.π t 0

/-- Induced map on quotients. -/
def quotMap (f : X ⟶ Y) {S : X.Space} {T : Y.Space} (h : S.push f ≤ T) :
    S.quot ⟶ T.quot :=
  S.desc (f ≫ T.π) (by rw [← Category.assoc, comp_π_eq_zero_iff, range_ι_comp]; exact h)

@[reassoc (attr := simp)]
theorem π_quotMap (f : X ⟶ Y) {S : X.Space} {T : Y.Space} (h : S.push f ≤ T) :
    S.π ≫ quotMap f h = f ≫ T.π := π_desc ..

theorem quotMap_hom (f : X ⟶ Y) {S : X.Space} {T : Y.Space} (h : S.push f ≤ T) :
    (quotMap f h).hom = Subobject.quotMap f.hom (push_le.mp h) := rfl

theorem ocost_quotMap (f : X ⟶ Y) {S : X.Space} {T : Y.Space} (h : S.push f ≤ T)
    {r t : ℝ} (ht : r < t) : ocost (quotMap f h) t ≤ ocost f r :=
  (S.ocost_desc _ _ ht).trans (T.ocost_comp_π f r)

theorem ocost_quotMap_eq_zero (f : X ⟶ Y) {S : X.Space} {T : Y.Space} (h : S.push f ≤ T)
    {t : ℝ} (hf : ocost f t = 0) : ocost (quotMap f h) t = 0 := by
  rw [← S.ocost_π_comp_eq_zero_iff, π_quotMap]
  exact bot_unique ((T.ocost_comp_π f _).trans hf.le)

end Space

@[reassoc (attr := simp)]
theorem range_comp_π (f : X ⟶ Y) : f ≫ (range f).π = 0 :=
  (Space.comp_π_eq_zero_iff ..).mpr le_rfl

def cokerDesc (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ≫ g = 0) :
    (range f).quot ⟶ Z := (range f).desc g (le_ker_iff.mp (range_le_ker_iff.mpr h))

@[reassoc (attr := simp)]
theorem π_cokerDesc (f : X ⟶ Y) (g : Y ⟶ Z) (h) :
    (range f).π ≫ cokerDesc f g h = g := Space.π_desc ..

def cokerIsColimit (f : X ⟶ Y) :
    IsColimit (CokernelCofork.ofπ _ (range_comp_π f)) :=
  CokernelCofork.IsColimit.ofπ' _ _ fun g h => ⟨cokerDesc f g h, π_cokerDesc ..⟩

instance : HasCokernels (Ban 𝕜 P) where
  has_colimit f := ⟨⟨⟨_, cokerIsColimit f⟩⟩⟩

instance (f : X ⟶ Y) : PreservesColimit (parallelPair f 0) (forgetReal 𝕜 P) :=
  preservesColimit_of_preserves_colimit_cocone (cokerIsColimit f)
    ((isColimitMapCoconeCoforkEquiv' _ _).symm (cokerIsColimit f.real))

@[simp] theorem ker_zero : ker (0 : X ⟶ Y) = ⊤ :=
  top_unique (le_ker_iff.mpr (by simp))

theorem ker_eq_top_iff {f : X ⟶ Y} : ker f = ⊤ ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ ker_zero⟩
  simpa using range_le_ker_iff.mp (show range (𝟙 X) ≤ ker f by rw [h]; exact le_top)

theorem range_eq_top_of_epi (f : X ⟶ Y) [Epi f] : range f = ⊤ := by
  rw [← Space.ker_π (range f), ker_eq_top_iff, ← cancel_epi f, range_comp_π, comp_zero]

theorem range_eq_top_iff {f : X ⟶ Y} : range f = ⊤ ↔ Epi f := by
  refine ⟨fun h => Preadditive.epi_of_cancel_zero _ fun g e => ?_, fun _ => range_eq_top_of_epi f⟩
  rw [← ker_eq_top_iff, ← top_le_iff, ← h, range_le_ker_iff]; exact e

instance (f : X ⟶ Y) [Epi f] : Epi f.real := range_eq_top_iff.mp (by
  rw [range_real, range_eq_top_of_epi, Space.top_real])

def coimageArrow (f : X ⟶ Y) : (ker f).quot ⟶ Y := (ker f).desc f (ker_ι_comp f)

@[reassoc (attr := simp)] theorem π_coimageArrow (f : X ⟶ Y) :
    (ker f).π ≫ coimageArrow f = f := Space.π_desc ..

@[reassoc (attr := simp)] theorem π_coimageArrow_hom (f : X ⟶ Y) :
    (ker f).π.hom ≫ (coimageArrow f).hom = f.hom := congrArg Hom.hom (π_coimageArrow f)

instance (f : X ⟶ Y) : Mono (coimageArrow f) := by
  refine (mono_hom_iff _).mp (Subobject.kernel_eq_bot_iff.mp ?_)
  apply Subobject.pull_injective (ker f).π.hom
  rw [← Subobject.kernel_comp, π_coimageArrow_hom, Subobject.pull_bot, ← sub_ker (ker f).π,
    Space.ker_π, sub_ker]

instance (f : X ⟶ Y) [Epi f.hom] : IsIso (coimageArrow f) := by
  have : Epi ((ker f).π.hom ≫ (coimageArrow f).hom) := by
    rw [π_coimageArrow_hom]
    infer_instance
  have : Epi (coimageArrow f).hom := epi_of_epi (ker f).π.hom _
  exact (isIso_hom_iff _).mp (isIso_of_mono_of_epi _)

theorem fill_le (f : X ⟶ Y) [Epi f.hom] {r t R : ℝ} (hr : 0 < r) (ht : Real.exp t * r < R) :
    h (Y.ball r) ((X.ball R).image f.hom) ≤ ocost (inv (coimageArrow f)) t := by
  rw [ocost_scaled _ _ hr]
  let i := coimageArrow f
  have h1 := h_image_le ((Y.ball r).image (inv i).hom) ((ker f).quot.ball (Real.exp t * r)) i.hom
  rw [← Part.image_comp, ← comp_hom, IsIso.inv_hom_id, id_hom, Part.image_id] at h1
  refine (h_anti_right _ ?_).trans h1
  refine (Part.image_mono _ ((ker f).quot_le_image ht)).trans ?_
  rw [← Part.image_comp, π_coimageArrow_hom]

theorem fill_epi_tendsto (f : X ⟶ Y) [Epi f.hom] {r : ℝ} (hr : 0 < r) :
    Tendsto (fun R => h (Y.ball r) ((X.ball R).image f.hom)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => absurd ha not_lt_bot, fun b hb => ?_⟩
  obtain ⟨t, ht⟩ := ((ocost_tendsto (inv (coimageArrow f))).eventually (gt_mem_nhds hb)).exists
  exact (eventually_gt_atTop (Real.exp t * r)).mono fun _ hR =>
    (fill_le f hr hR).trans_lt ht

theorem exact_iff_epi_kerLift (f : X ⟶ Y) (g : Y ⟶ Z) (h : f.hom ≫ g.hom = 0) :
    (ShortComplex.mk f.hom g.hom h).Exact ↔ Epi (kerLift g f (hom_ext h)).hom := by
  rw [ShortComplex.exact_iff_image_eq_kernel, ← Subobject.image_eq_top_iff,
    ← (Subobject.push_injective (ker g).ι.hom).eq_iff (b := ⊤),
    ← Subobject.image_comp, ← comp_hom, kerLift_ι, Subobject.push_top, Space.image_ι,
    sub_ker]

theorem fill_exact_tendsto (f : X ⟶ Y) (g : Y ⟶ Z) {hfg : f.hom ≫ g.hom = 0}
    (e : (ShortComplex.mk f.hom g.hom hfg).Exact) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun R => h (Y.ball r ⊓ Part.preimage ⊥ g.hom) ((X.ball R).image f.hom))
      atTop (𝓝 0) := by
  have := (exact_iff_epi_kerLift ..).mp e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (fill_epi_tendsto (kerLift g f (hom_ext hfg)) hr) (fun _ => bot_le) (fun R => ?_)
  have t := h_image_le ((ker g).obj.ball r)
    ((X.ball R).image (kerLift g f (hom_ext hfg)).hom) (ker g).ι.hom
  rwa [← Part.image_comp, ← comp_hom, kerLift_ι, Space.image_ball, part_ker, inf_comm] at t

end Ban

variable [P.Saturated] {X Y Z : Ban 𝕜 P}

theorem exact_fill_tendsto (f : X ⟶ Y) (g : Y ⟶ Z) {hfg : f.hom ≫ g.hom = 0}
    (e : (ShortComplex.mk f.hom g.hom hfg).Exact) :
    Tendsto (fill f g) atTop (𝓝 0) :=
  (Ban.fill_exact_tendsto f g e zero_lt_one).comp Real.tendsto_exp_atTop

namespace Ban

theorem closed_preimage_iff (f : X ⟶ Y) [Epi f.hom] (A : Y.obj.Part) :
    X.gauge.Closed (A.preimage f.hom) ↔ Y.gauge.Closed A := by
  refine ⟨?_, fun h => h.preimage (continuous f.hom)⟩
  rw [← π_coimageArrow_hom f, Part.preimage_comp, ← Space.closed_quot_iff]
  intro h
  have h' := h.preimage (continuous (inv (coimageArrow f)).hom)
  rwa [← Part.preimage_comp, ← comp_hom, IsIso.inv_hom_id, id_hom, Part.preimage_id] at h'

theorem isClosed_pull_iff (f : X ⟶ Y) [Epi f.hom] (A : Subobject Y.obj) :
    X.gauge.IsClosed (A.pull f.hom) ↔ Y.gauge.IsClosed A := by
  rw [Balls.IsClosed, Subobject.part_pull, closed_preimage_iff]; rfl

namespace Space

theorem push_ker (f : X ⟶ Y) : (ker f).push f = ⊥ := by
  rw [← range_ι_comp, ker_ι_comp, range_zero]

theorem ker_le_pull (f : X ⟶ Y) (T : Y.Space) : ker f ≤ T.pull f := by
  rw [← push_le_iff_le_pull, push_ker]; exact bot_le

variable (f : X ⟶ Y) [Epi f.hom]

theorem closed_push_of_ker_le {S : X.Space} (h : ker f ≤ S) :
    Y.gauge.IsClosed (S.sub.push f.hom) := by
  rw [← isClosed_pull_iff f, Subobject.pull_push, ← sub_ker f, sup_eq_right.mpr (sub_le_sub.mpr h)]
  exact S.closed

theorem sub_push_of_ker_le {S : X.Space} (h : ker f ≤ S) :
    (S.push f).sub = S.sub.push f.hom := (closed_push_of_ker_le f h).closure_eq

theorem pull_push_of_ker_le {S : X.Space} (h : ker f ≤ S) :
    (S.push f).pull f = S := by
  apply ext
  rw [sub_pull, sub_push_of_ker_le _ h, Subobject.pull_push, ← sub_ker]
  exact sup_eq_right.mpr h

theorem pull_push_of_epi (S : X.Space) : (S.push f).pull f = ker f ⊔ S := by
  have e : (ker f ⊔ S).push f = S.push f := by rw [push_sup, push_ker, bot_sup_eq]
  rw [← e]
  exact pull_push_of_ker_le _ le_sup_left

theorem push_pull_of_epi (T : Y.Space) : (T.pull f).push f = T := by
  apply ext
  rw [sub_push_of_ker_le _ (ker_le_pull ..), sub_pull, Subobject.push_pull_of_epi]

theorem pull_le_pull_iff (T T' : Y.Space) : T.pull f ≤ T'.pull f ↔ T ≤ T' := by
  rw [← push_le_iff_le_pull, push_pull_of_epi]

def epiInterval : Y.Space ≃o Set.Ici (ker f) where
  toFun T := ⟨T.pull f, ker_le_pull ..⟩
  invFun S := S.1.push f
  left_inv := push_pull_of_epi f
  right_inv S := Subtype.ext (pull_push_of_ker_le _ S.2)
  map_rel_iff' := pull_le_pull_iff _ _ _

end Space
end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
