import OAI.Geometry.Manifold.TransverseHeight
import OAI.Geometry.Skein.CylinderMovie.MovieOperations
import OAI.Geometry.Skein.CylinderReflection
import OAI.Geometry.Skein.FramedFamily.FrameIsotopy
import OAI.Geometry.Skein.FramingTransport
import OAI.Geometry.Skein.PhasedTangle.BoundaryExtension

/-!
Cone coordinates straighten transverse ends and localize field data in controlled box neighborhoods.
-/

/-! A cone-chart calculation. -/

namespace OAI.Geometry.Skein.PhaseExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {A : OpenManifold 2}

abbrev Cylinder (A : OpenManifold 2) := A.prod R

structure Straightenable (w : Frame (PhaseExtension.Cylinder A)) : Prop where
  regular (t : ℝ) : t ∈ Ioo 0 2 → ∀ x, RegularFrameAt (PhaseExtension.Cylinder A) w (x, t)
  uniformly_compact : ∀ᶠ x in cocompact A.X, ∀ t ∈ Ioo (0 : ℝ) 2, w (x, t) = 0
  vanishes_near_zero : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x, w (x, t) = 0

variable {w : Frame (PhaseExtension.Cylinder A)}

local instance [SecondCountableTopology A.X] : SecondCountableTopology (PhaseExtension.Cylinder A).X :=
  inferInstanceAs (SecondCountableTopology (A.X × ℝ))

lemma Straightenable.exists_regular_slice [SecondCountableTopology A.X] (h : Straightenable w) :
    ∃ r ∈ Ioo (1 : ℝ) 2, ∀ x,
      RegularFamilyAt R A univ (fun t => sliceFrame t w) (r, x) := by
  obtain ⟨r, hr, _, hreg⟩ :=
    (Manifold.TransverseHeight.dense_regularValues (n := 1) (PhaseExtension.Cylinder A) w Prod.snd
        countable_empty
    (by decide)).inter_open_nonempty (Ioo (1:ℝ) 2) isOpen_Ioo
      (nonempty_Ioo.mpr (by norm_num))
  refine ⟨r, hr, fun x => ?_⟩
  have hw := h.regular r ⟨zero_lt_one.trans hr.1, hr.2⟩ x
  let F : R.X × A.X → (PhaseExtension.Cylinder A).X := Prod.swap
  refine RegularFamilyAt.pull (A := A) (P := R) (F := F) (w := fun _ => w)
    hw.family trivial (smoothAt_snd.pair smoothAt_fst).smoothGermWithin ?_
  intro hx y
  have sur := (Manifold.TransverseHeight.regularOnKernel_iff_surjective (hw.surjective hx)).mp
    (hreg (x, r) hx rfl hw smoothAt_snd)
  rw [d_snd] at sur
  obtain ⟨⟨u, v⟩, e⟩ := sur (y, 0)
  have : v = 0 := congrArg Prod.snd e
  subst v
  exact ⟨u, (sliceFrame_apply (T := R) r w x u).trans (congrArg Prod.fst e)⟩

abbrev fiberMap (g : ℝ → Diffeo A A) (z : (PhaseExtension.Cylinder A).X) := (g z.2 z.1, z.2)

lemma smooth_fiberMap (g : ℝ → Diffeo A A) (z : (PhaseExtension.Cylinder A).X)
    (fg : SmoothDiffeoFamily R A A univ g z.2) :
    SmoothAt (PhaseExtension.Cylinder A) (PhaseExtension.Cylinder A) (fiberMap g) z :=
  SmoothAt.pair ((fg.act (t := univ) (C := PhaseExtension.Cylinder A)
        (x := z) smoothAt_snd.smoothGermWithin smoothAt_fst.smoothGermWithin
    trivial (Eventually.of_forall fun _ => trivial)).smoothAt univ_mem) smoothAt_snd

lemma smooth_localDiffeo_inv {m n : ℕ} {B : OpenManifold m} {C : OpenManifold n} {x} {f : B.X → C.X}
    {g : C.X → B.X} (hf : SmoothAt B C f x) (hg : SmoothAt C B g (f x))
    (e : g ∘ f =ᶠ[𝓝 x] id) (dim : m = n) :
    LocalDiffeoAt B C f x := by
  refine hf.localDiffeoAt_inj ?_ dim
  have j := hg.d_comp hf
  rw [d_congr e, d_id] at j
  exact LeftInverse.injective (g := derivAt C B g (f x)) (fun _ => DFunLike.congr_fun j.symm _)

lemma localDiffeo_fiberMap (g : ℝ → Diffeo A A) (z : (PhaseExtension.Cylinder A).X)
    (fg : SmoothDiffeoFamily R A A univ g z.2) :
    LocalDiffeoAt (PhaseExtension.Cylinder A) (PhaseExtension.Cylinder A) (fiberMap g) z :=
  smooth_localDiffeo_inv (smooth_fiberMap _ _ fg) (smooth_fiberMap _ _ (fg.symm trivial))
    (Eventually.of_forall fun _ => Prod.ext (Diffeomorph.symm_apply_apply ..) rfl) rfl

lemma exists_smooth_retraction_near {p : ℝ → Prop} {r} (h : ∀ᶠ t in 𝓝 r, p t) :
    ∃ f : ℝ → ℝ, f =ᶠ[𝓝 r] id ∧ (∀ t, SmoothAt R R f t) ∧ ∀ t, p (f t) := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp h
  let b : ContDiffBump r := ⟨ε/2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨fun x => r + b x * (x-r), ?_, ?_, fun x => hs ?_⟩
  · filter_upwards [b.eventuallyEq_one] with x e
    simp [e]
  · intro x
    exact (smoothAt_self_iff _ _ _ _).mpr (.of_forall fun y =>
      (contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const))).contDiffAt)
  · by_cases m : dist x r < ε
    · exact (convex_ball r ε).add_smul_sub_mem (Metric.mem_ball_self hε) m ⟨b.nonneg, b.le_one⟩
    · dsimp only
      rw [b.zero_of_le_dist (not_lt.mp m), zero_mul, add_zero]
      exact Metric.mem_ball_self hε

variable [T2Space A.X] [SecondCountableTopology A.X]

lemma Straightenable.exists_straightening (h : Straightenable w) :
    ∃ r ∈ Ioo (1 : ℝ) 2, ∃ p : FramedPoints A, ∃ g : ℝ → Diffeo A A,
      (∀ t, SmoothDiffeoFamily R A A univ g t) ∧
      (∀ᶠ x in cocompact A.X, ∀ t, g t x = x) ∧
      ∀ᶠ t in 𝓝 r, pullFrame A (g t) (sliceFrame t w) = p.w := by
  obtain ⟨r, hr, hw⟩ := h.exists_regular_slice
  have near : Ioo (0 : ℝ) 2 ∈ 𝓝 r :=
    Ioo_mem_nhds (zero_lt_one.trans hr.1) hr.2
  let a (t : ℝ) := sliceFrame (T := R) t w
  have nv (x) : RegularFrameAt A (a r) x := (hw x).slice trivial
  obtain ⟨K, c, hK⟩ := mem_cocompact.mp h.uniformly_compact
  have zero : ∀ᶠ t in 𝓝 r, ∀ x ∉ K, a t x = 0 :=
    Eventually.mono near fun t ht x hx => pullFrame_mono (b' := 0) (hK hx _ ht)
  obtain ⟨p, hp⟩ := mk_spot nv (c.of_isClosed_subset (closed_of_regularFrameAt nv)
    (fun _ hx => by_contra fun e => hx (zero.self_of_nhds _ e)))
  have pair : NormalDisplacement.FramePairAt R A K univ (fun _ => a r) a univ r :=
    ⟨trivial, rfl, fun x _ => (nv x).family, fun x _ => hw x,
      (zero.filter_mono nhdsWithin_le_nhds).mono fun _ e _ hx =>
        (zero.self_of_nhds _ hx).trans (e _ hx).symm⟩
  let : T2Space R.X := inferInstanceAs (T2Space ℝ)
  let : SecondCountableTopology R.X := inferInstanceAs (SecondCountableTopology ℝ)
  obtain ⟨L, cL, _, g, off, _, k⟩ := ambient_motion
    (P := R) (A := A) (a := fun _ => a r) (b := a)
    (D := {r}) (s := fun _ : Unit => univ)
    (α := fun _ => 1) isClosed_singleton (fun _ => isClosed_univ)
    c isOpen_univ (subset_univ _) (fun _ _ hz => (mem_singleton_iff.mp hz.1).symm ▸ pair)
    (fun _ _ _ => (smoothAt_const _).smoothGermWithin)
  have z := k () r ⟨rfl, trivial⟩
  rw [nhdsWithin_univ] at z
  obtain ⟨f, ef, sf, hf⟩ := exists_smooth_retraction_near z
  refine ⟨_, hr, p, g ∘ f, fun t => (hf t).1.reparam (sf t).smoothGermWithin trivial
      (.of_forall fun _ => trivial),
    Eventually.mono cL.compl_mem_cocompact (fun _ hx _ => off _ _ hx), ?_⟩
  filter_upwards [ef, z] with t e h
  rw [comp_apply, e, hp]
  exact h.2 rfl

lemma Straightenable.tighten (h : Straightenable w) :
    ∃ g : ℝ → Diffeo A A, (∀ z, LocalDiffeoAt (PhaseExtension.Cylinder A)
        (PhaseExtension.Cylinder A) (fiberMap g) z) ∧
      Straightenable (pullFrame (PhaseExtension.Cylinder A) (fiberMap g) w) ∧
      ∃ r ∈ Ioo (1 : ℝ) 2, ∃ p : FramedPoints A,
        ∀ᶠ t in 𝓝 r, ∀ x,
          pullFrame (PhaseExtension.Cylinder A) (fiberMap g) w (x, t) =
            pullFrame (PhaseExtension.Cylinder A) Prod.fst p.w (x, t) := by
  obtain ⟨r, hr, p, g, fg, off, s⟩ := h.exists_straightening
  have here (z) := localDiffeo_fiberMap g z (fg _)
  let v := pullFrame (PhaseExtension.Cylinder A) (fiberMap g) w
  have nice (t) (ht : t ∈ Ioo (0 : ℝ) 2) (x) :
      RegularFrameAt (PhaseExtension.Cylinder A) v (x, t) :=
    (here _).pull (h.regular t ht _)
  refine ⟨g, here, ⟨nice, ?_, ?_⟩, _, hr, p, ?_⟩
  · filter_upwards [off, h.uniformly_compact] with x hx h0 t ht
    refine pullFrame_mono (b' := 0) ?_
    change w (g t x, t) = _
    rw [hx]; exact h0 _ ht
  · filter_upwards [h.vanishes_near_zero] with t h0 x
    exact pullFrame_mono (b' := 0) (h0 _)
  · have eq : ∀ᶠ t in 𝓝 r, sliceFrame (T := R) t v = p.w := by
      filter_upwards [s] with t e
      rw [← e]
      funext x
      have sx (y) : SmoothAt A (PhaseExtension.Cylinder A) (fun x => (x, t)) y :=
        smoothAt_id.pair (smoothAt_const _)
      exact ((sx x).pullFrame_comp (here _).smoothAt w).trans
        (((localDiffeoAt_diffeo (g t) x).smoothAt.pullFrame_comp (sx _) w).symm)
    filter_upwards [show Ioo (0 : ℝ) 2 ∈ 𝓝 r from Ioo_mem_nhds (zero_lt_one.trans hr.1) hr.2,
      eq.eventually_nhds] with t ht e x
    rw [← sweepFrame_const]
    exact (sweepFrame_unique_scalar (w := fun _ => p.w)
      (nice t ht x) ((continuous_snd.continuousAt.eventually e).mono fun _ d => congrFun d _)
      (regularFrameAt_spot p x).surjective).symm

/-- A whole vector model embedding in any pointed neighborhood. -/
lemma exists_local_embedding {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (B : OpenManifold n) (dim : Module.finrank ℝ E = n) (p : E)
    (q : B.X) {U : Set B.X} (hu : U ∈ 𝓝 q) :
    ∃ f : E → B.X, f p = q ∧ Injective f ∧ range f ⊆ U ∧
      ∀ x, LocalDiffeoAt (vec E) B f x := by
  obtain ⟨c, hc⟩ := B.atlas.exists_euclidean_chart q
  have j := localDiffeoAt_partialDiffeo (A := B) (B := TangleCategory.Euclidean n) c hc
  obtain ⟨t, ht, inj⟩ := j.localDiffeoAt_inv.inj
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
    (j.localDiffeoAt_inv.near.and ((eventually_mem_set.mpr ht).and
      (eventually_mem_set.mpr (j.tendsto_inv hu))))
  let L : E ≃L[ℝ] Skein.Euclidean n := .ofFinrankEq (by rw [finrank_euclideanSpace_fin]; exact dim)
  let e : OpenPartialHomeomorph (Skein.Euclidean n) (Skein.Euclidean n) := .univBall (c q) r
  have s x : x ∈ e.source := by simp [e]
  have tgt : e.target = Metric.ball (c q) r := OpenPartialHomeomorph.univBall_target (c q) hr
  have inv (x) := e.left_inv (s x)
  have hit x : e x ∈ Metric.ball (c q) r := tgt ▸ e.map_source (s x)
  obtain ⟨a, ha⟩ : ∃ a, e a = c q :=
    ⟨_, e.right_inv (by rw [tgt]; exact Metric.mem_ball_self hr)⟩
  let g : E → Skein.Euclidean n := fun x => e (L (x-p) + a)
  let h : Skein.Euclidean n → E := fun y => L.symm (e.symm y - a) + p
  have left : LeftInverse h g := fun _ => by simp [h,g,inv]
  refine ⟨j.inv ∘ g, ?_, fun x y e => left.injective (inj (hs (hit _)).2.1
    (hs (hit _)).2.1 e), ?_, fun x => (hs (hit _)).1.comp ?_⟩
  · simp only [comp_apply, g, sub_self, map_zero, zero_add, ha, j.at_inv]
  · rintro _ ⟨_, rfl⟩; exact (hs (hit _)).2.2
  refine smooth_localDiffeo_inv (B := vec E) (C := TangleCategory.Euclidean n) (g := h)
    (f := g) ?_ ?_ (Eventually.of_forall left) dim
  · exact (smoothAt_self_iff _ _ _ _).mpr (.of_forall fun _ =>
      (OpenPartialHomeomorph.contDiff_univBall.comp ((L.contDiff.comp
        (contDiff_id.sub contDiff_const)).add contDiff_const)).contDiffAt)
  · refine (smoothAt_self_iff _ _ _ _).mpr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (hit _)] with y hy
    exact (L.symm.contDiff.contDiffAt.comp y
      ((OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
        (Metric.isOpen_ball.mem_nhds hy)).sub contDiffAt_const)).add contDiffAt_const

namespace Cone

open scoped ContDiff

abbrev BaseDisk := Manifold.Collars.planeDisk.toOpenManifold

abbrev DiskCylinder := PhaseExtension.Cylinder BaseDisk

abbrev E := Skein.Euclidean 2 × ℝ

abbrev factor (x : Skein.Euclidean 2) := 1 - ‖x‖ ^ 2

abbrev height (z : E) := factor z.1 * z.2

def coneMap (z : E) : E := (height z • z.1, height z)

def slope (w : E) : Skein.Euclidean 2 := w.2⁻¹ • w.1

def inverseMap (w : E) : E := (slope w, w.2 / factor (slope w))

abbrev core (q : ℝ) := disk 2 ×ˢ Ioo 0 q

abbrev level (q : ℝ) : Set DiskCylinder.X := (Prod.snd : DiskCylinder.X → ℝ) ⁻¹' (@Ioo ℝ _ 0 q)

abbrev ambient (z : DiskCylinder.X) : E := (z.1.val, z.2)

abbrev translatedCone (a : E) (z : DiskCylinder.X) : E := coneMap (ambient z) + a

lemma dimE : Module.finrank ℝ E = 3 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

lemma smooth_factor : ContDiff ℝ ∞ factor :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

lemma smooth_height : ContDiff ℝ ∞ height :=
  (smooth_factor.comp contDiff_fst).mul contDiff_snd

lemma smooth_coneMap : ContDiff ℝ ∞ coneMap :=
  (smooth_height.smul contDiff_fst).prodMk smooth_height

lemma coneMap_bottom (x : Skein.Euclidean 2) : coneMap (x, 0) = 0 := by simp [coneMap, height]

lemma coneMap_norm_one (x : Skein.Euclidean 2) (hx : ‖x‖ = 1) (t) : coneMap (x, t) = 0 := by
  simp [coneMap, height, factor, hx]

lemma core_open (q) : IsOpen (core q) := Metric.isOpen_ball.prod isOpen_Ioo

variable {q : ℝ} {z : E}

lemma factor_pos (hz : z ∈ core q) : 0 < factor z.1 :=
  sub_pos.mpr (by
    nlinarith [norm_nonneg z.1, Metric.mem_ball.1 hz.1, dist_zero_right z.1])

lemma height_pos (hz : z ∈ core q) : 0 < height z := mul_pos (factor_pos hz) hz.2.1

lemma slope_coneMap (hz : z ∈ core q) : slope (coneMap z) = z.1 :=
  inv_smul_smul₀ (height_pos hz).ne' _

lemma inverseMap_coneMap (hz : z ∈ core q) : inverseMap (coneMap z) = z := by
  rw [inverseMap, slope_coneMap hz]
  exact Prod.ext rfl (mul_div_cancel_left₀ z.2 (factor_pos hz).ne')

lemma smooth_inverseMap (hz : z ∈ core q) : SmoothAt (vec E) (vec E) inverseMap (coneMap z) := by
  have sl {y : E} (h : y.2 ≠ 0) : ContDiffAt ℝ ∞ slope y :=
    (contDiffAt_snd.inv h).smul contDiffAt_fst
  have nd : ∀ᶠ y : E in 𝓝 (coneMap z), y.2 ≠ 0 :=
    continuous_snd.continuousAt.eventually_ne (height_pos hz).ne'
  have h : factor (slope (coneMap z)) ≠ 0 := by rw [slope_coneMap hz]; exact (factor_pos hz).ne'
  have ns := (smooth_factor.continuous.continuousAt.comp
    (sl nd.self_of_nhds).continuousAt).eventually_ne h
  exact (smoothAt_self_iff _ _ _ _).mpr ((nd.and ns).mono fun y e =>
    (sl e.1).prodMk (contDiffAt_snd.div
      (smooth_factor.contDiffAt.comp y (sl e.1)) e.2))

lemma localDiffeo_coneMap (hz : z ∈ core q) : LocalDiffeoAt (vec E) (vec E) coneMap z :=
  smooth_localDiffeo_inv ((smoothAt_self_iff ..).mpr
      (.of_forall fun _ => smooth_coneMap.contDiffAt))
    (smooth_inverseMap hz) (Eventually.mono ((core_open q).mem_nhds hz) fun _ => inverseMap_coneMap)
      rfl

lemma localDiffeo_shift (a z : E) : LocalDiffeoAt (vec E) (vec E) (fun y : E => y + a) z :=
  smooth_localDiffeo_inv ((smoothAt_self_iff ..).mpr (.of_forall fun _ =>
    contDiffAt_id.add contDiffAt_const)) (g := fun y : E => y - a)
    ((smoothAt_self_iff ..).mpr (.of_forall fun _ => contDiffAt_id.sub contDiffAt_const))
    (.of_forall fun x : E => add_sub_cancel_right x a) rfl

lemma coreval {z : DiskCylinder.X} (hz : z ∈ level q) : ambient z ∈ core q :=
  ⟨z.1.property, hz⟩

lemma localDiffeo_ambient (z : DiskCylinder.X) : LocalDiffeoAt DiskCylinder (vec E) ambient z := by
  have i :
      LocalDiffeoAt (PhaseExtension.Cylinder (TangleCategory.Euclidean 2)) (vec E) id
        (ambient z) := by
    refine smooth_localDiffeo_inv ?_ (g := id) ?_ (.of_forall fun _ => rfl) dimE.symm
    · exact smoothAt_fst.prodVec smoothAt_snd
    · exact SmoothAt.pair
        ((smoothAt_self_iff (E := E) (F := Skein.Euclidean 2) ..).mpr (.of_forall fun _ => contDiffAt_fst))
        ((smoothAt_self_iff ..).mpr (.of_forall fun _ => contDiffAt_snd (E := Skein.Euclidean 2) (F := ℝ)))
  have j :
      LocalDiffeoAt DiskCylinder (PhaseExtension.Cylinder (TangleCategory.Euclidean 2)) ambient z :=
    LocalDiffeoAt.prod (localDiffeoAt_val (A := TangleCategory.Euclidean 2) ⟨disk 2, Metric.isOpen_ball⟩ _) localDiffeoAt_id
  exact i.comp j

lemma localDiffeo_translatedCone (a : E) {z : DiskCylinder.X} (hz : z ∈ level q) :
    LocalDiffeoAt DiskCylinder (vec E) (translatedCone a) z :=
  (localDiffeo_shift _ _).comp ((localDiffeo_coneMap (coreval hz)).comp (localDiffeo_ambient z))

lemma inj_translatedCone (a : E) (q) : InjOn (translatedCone a) (level q) := by
  intro x hx y hy e
  have v : ambient x = ambient y :=
    (inverseMap_coneMap (coreval hx)).symm.trans ((congrArg inverseMap (add_right_cancel e)).trans
      (inverseMap_coneMap (coreval hy)))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst v)) (congrArg (Prod.snd : E → ℝ) v)

lemma avoids_near_boundary {S : Set E} (closed : IsClosed S) {a : E} (ha : a ∉ S) :
    (∀ᶠ x in cocompact BaseDisk.X, ∀ t ∈ Ioo (0 : ℝ) 2, translatedCone a (x, t) ∉ S) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x, translatedCone a (x, t) ∉ S := by
  let K := closedDisk 2 ×ˢ Icc (0 : ℝ) 2 ∩ ((fun z => coneMap z + a) ⁻¹' S)
  have c : IsCompact K :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right
      (closed.preimage (smooth_coneMap.continuous.add continuous_const))
  have lifts (x : BaseDisk.X) {t} (ht : t ∈ Ioo (0 : ℝ) 2)
      (hx : translatedCone a (x, t) ∈ S) : (x.val, t) ∈ K :=
    ⟨⟨Metric.ball_subset_closedBall x.property, Ioo_subset_Icc_self ht⟩, hx⟩
  have core : Prod.fst '' K ⊆ disk 2 := by
    rintro _ ⟨⟨x, t⟩, ⟨⟨hx, _⟩, e⟩, rfl⟩
    refine lt_of_le_of_ne (Metric.mem_closedBall.mp hx) (fun h => ha ?_)
    change coneMap (x, t) + a ∈ S at e
    rw [coneMap_norm_one x ((dist_zero_right _).symm.trans h), zero_add] at e
    exact e
  have bottom : 0 ∉ Prod.snd '' K := by
    rintro ⟨⟨x, t⟩, ⟨_, e⟩, rfl'⟩
    have : t = 0 := rfl'
    subst t
    change coneMap (x, 0) + a ∈ S at e
    rw [coneMap_bottom, zero_add] at e
    exact ha e
  constructor
  · have hc : IsCompact ((fun x : BaseDisk.X => x.val) ⁻¹' (Prod.fst '' K)) := by
      apply IsInducing.isCompact_iff (show IsInducing (fun x :
            BaseDisk.X => x.val) from ⟨rfl⟩) |>.mpr
      rw [image_preimage_eq_of_subset]
      · exact c.image continuous_fst
      · exact fun x hx => ⟨⟨x, core hx⟩, rfl⟩
    exact Eventually.mono hc.compl_mem_cocompact fun x hx t ht m =>
      hx ⟨_, lifts x ht m, rfl⟩
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2),
      mem_nhdsWithin_of_mem_nhds
        ((c.image continuous_snd).isClosed.isOpen_compl.mem_nhds bottom)]
      with t ht d x m
    exact d ⟨_, lifts x ht m, rfl⟩

abbrev centerZ : E := (0, 1/2)

abbrev center : E := coneMap centerZ

lemma covers_neighborhood :
    ∃ C V : Set E, IsCompact C ∧ center ∈ interior C ∧ V ∈ 𝓝 0 ∧
      ∀ a ∈ V, C ⊆ translatedCone a '' level 1 := by
  have cz : centerZ ∈ core 1 := ⟨Metric.mem_ball_self zero_lt_one, by norm_num [centerZ]⟩
  have hs : coneMap '' core 1 ∈ 𝓝 center := by
    rw [center, ← (localDiffeo_coneMap cz).map]
    exact image_mem_map ((core_open 1).mem_nhds cz)
  have d : {z : E × E | z.1 - z.2 ∈ coneMap '' core 1} ∈ 𝓝 (center,0) :=
    (continuous_fst.sub continuous_snd).continuousAt.eventually
      (show ∀ᶠ y in 𝓝 (center - 0), y ∈ coneMap '' core 1 by rw [sub_zero]; exact hs)
  obtain ⟨U, hu, V, hv, h⟩ := mem_nhds_prod_iff.mp d
  obtain ⟨C, c, i, k⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hu)
  refine ⟨_, _, c, i, hv, fun a ha x hx => ?_⟩
  obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, e⟩ := @h (x, a) ⟨interior_subset (k hx), ha⟩
  exact ⟨(⟨y, hy⟩, t), ht, eq_sub_iff_add_eq.mp e⟩

end Cone

lemma frequently_clear {n : ℕ} {B : OpenManifold n} {w : Frame B} {x}
    (h : RegularFrameAt B w x) : ∃ᶠ y in 𝓝 x, y ∉ TangleCategory.support w := by
  obtain ⟨f, _, e⟩ := h
  intro bad
  have wall : ∀ᶠ y in 𝓝 x, y ∈ TangleCategory.support w := bad.mono fun _ => not_not.mp
  have mem := wall.self_of_nhds
  have d :=
    d_congr (A := B) (B := TangleCategory.Euclidean 2) (f' := fun _ => (0 : Skein.Euclidean 2))
    ((e.and wall).mono fun _ p => p.1.1.mpr p.2)
  rw [d_const, (e.self_of_nhds.2 mem).2] at d
  exact mem d

open Cone

structure ConeChart {M : OpenManifold 3} (C D : Set M.X) (w : Frame M)
    (f : DiskCylinder.X → M.X) : Prop where
  localDiffeo z : z ∈ level 2 → LocalDiffeoAt DiskCylinder M f z
  inj : InjOn f (level 2)
  covers : C ⊆ f '' level 1
  within : range f ⊆ D
  straightenable : Straightenable (pullFrame DiskCylinder f w)
  constant_near_slice : ∃ r ∈ Ioo (1 : ℝ) 2, ∃ p : FramedPoints BaseDisk,
    ∀ᶠ t in 𝓝 r, ∀ x,
      pullFrame DiskCylinder f w (x, t) = pullFrame DiskCylinder Prod.fst p.w (x, t)

lemma smooth_translatedCone (a : E) (z : DiskCylinder.X) :
    SmoothAt DiskCylinder (vec E) (translatedCone a) z :=
  (localDiffeo_shift ..).smoothAt.comp
    (((smoothAt_self_iff ..).mpr (.of_forall fun _ => smooth_coneMap.contDiffAt)).comp
      (localDiffeo_ambient z).smoothAt)

lemma fiberMap_surj (g : ℝ → Diffeo BaseDisk BaseDisk) (q) :
    SurjOn (fiberMap g) (level q) (level q) := by
  rintro ⟨x, t⟩ hx
  exact ⟨((g t).symm x, t), hx, Prod.ext (Diffeomorph.apply_symm_apply ..) rfl⟩

lemma fiberMap_inj (g : ℝ → Diffeo BaseDisk BaseDisk) : Injective (fiberMap g) := by
  rintro ⟨x, t⟩ ⟨y, s⟩ e
  have : t = s := congrArg Prod.snd e
  subst s
  exact Prod.ext ((g t).injective (congrArg Prod.fst e)) rfl

lemma pre_coneChart {M : OpenManifold 3} {C D : Set M.X} {w : Frame M}
    (f : DiskCylinder.X → M.X)
    (hsmooth : ∀ z, SmoothAt DiskCylinder M f z)
    (here : ∀ z ∈ level 2, LocalDiffeoAt DiskCylinder M f z)
    (inj : InjOn f (level 2)) (covers : C ⊆ f '' level 1) (within : range f ⊆ D)
    (h : Straightenable (pullFrame DiskCylinder f w)) :
    ∃ f, ConeChart C D w f := by
  obtain ⟨g, hg, k⟩ := h.tighten
  have e :
      pullFrame DiskCylinder (fiberMap g) (pullFrame DiskCylinder f w) = pullFrame DiskCylinder
        (f ∘ fiberMap g) w :=
    funext fun z => (hg z).smoothAt.pullFrame_comp (hsmooth _) w
  rw [e] at k
  exact ⟨_, fun z m => (here (fiberMap g z) m).comp (hg z),
    inj.comp (fiberMap_inj g).injOn (fun _ m => m),
    by rw [image_comp]; exact covers.trans (image_mono (fiberMap_surj g _)),
    (range_comp_subset_range ..).trans within, k.1, k.2⟩

lemma exists_coneChart {M : OpenManifold 3} (q : M.X) {U : Set M.X} (o : IsOpen U) (h : q ∈ U) :
    ∃ C D : Set M.X, IsCompact C ∧ q ∈ interior C ∧ IsCompact D ∧ D ⊆ U ∧
      ∀ w : Frame M, (∀ x, RegularFrameAt M w x) → ∃ f, ConeChart C D w f := by
  let := locallyCompact M
  obtain ⟨D, c, i, u⟩ := exists_compact_subset o h
  obtain ⟨f, hf, j, sub, k⟩ :=
    exists_local_embedding M dimE center q (mem_interior_iff_mem_nhds.mp i)
  obtain ⟨C, V, cC, cx, m, reach⟩ := covers_neighborhood
  refine ⟨f '' C, D, cC.image (continuous_iff_continuousAt.mpr fun x => (k x).continuous),
    mem_interior_iff_mem_nhds.mpr ?_, c, u, fun w hw => ?_⟩
  · rw [← hf, ← (k _).map]
    exact image_mem_map (mem_interior_iff_mem_nhds.mp cx)
  have away := frequently_clear ((k 0).pull (hw _))
  obtain ⟨a, ha, av⟩ := (away.and_eventually (eventually_mem_set.mpr m)).exists
  obtain ⟨d, e⟩ := avoids_near_boundary (closed_of_regularFrameAt (fun x => (k x).pull (hw _))) ha
  have ht z (m : z ∈ level 2) := (k _).comp (localDiffeo_translatedCone a m)
  refine pre_coneChart (f ∘ translatedCone a) (fun z => (k _).smoothAt.comp
      (smooth_translatedCone a z)) ht
    (j.injOn.comp (inj_translatedCone ..) (mapsTo_univ ..))
    (by rw [image_comp]; exact image_mono (reach a av))
    ((range_comp_subset_range ..).trans sub)
    ⟨fun t m x => (ht (x, t) m).pull (hw _), ?_, ?_⟩
  · exact d.mono fun x hx t ht =>
      ((smooth_translatedCone a _).pullFrame_comp (k _).smoothAt w).symm.trans
        (pullFrame_mono (b' := 0) (not_not.mp (hx t ht)))
  · exact e.mono fun t ht x =>
      ((smooth_translatedCone a _).pullFrame_comp (k _).smoothAt w).symm.trans
        (pullFrame_mono (b' := 0) (not_not.mp (ht x)))

end

end OAI.Geometry.Skein.PhaseExtension

namespace OAI.Geometry.Skein.PhaseExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle
open Cone Cylinder CylinderMovie

variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2}

abbrev diskCylinder := Manifold.Collars.planeDisk.cylinder

def diskCylinder_inside : diskCylinder.inside.X ≃ₜ (TangleCategory.Euclidean 3).X := by
  have d : Module.finrank ℝ E = Module.finrank ℝ (Skein.Euclidean 3) := by
    rw [dimE, finrank_euclideanSpace_fin]
  have b : Band = Metric.ball (0:ℝ) 1 := by simp [Real.ball_eq_Ioo,Band]
  let g : ℝ ≃ₜ Band := by rw [b]; exact Homeomorph.unitBall
  let e : E ≃ₜ diskCylinder.inside.X := Homeomorph.prodCongr Homeomorph.unitBall g
  exact e.symm.trans (ContinuousLinearEquiv.ofFinrankEq d).toHomeomorph

lemma diskCylinder_preconnected : PreconnectedSpace diskCylinder.inside.X := by
  let : PreconnectedSpace (TangleCategory.Euclidean 3).X :=
    inferInstanceAs (PreconnectedSpace (Skein.Euclidean 3))
  constructor
  rw [← range_eq_univ.mpr diskCylinder_inside.symm.surjective]
  exact isPreconnected_range diskCylinder_inside.symm.continuous

lemma orientation_dichotomy {n : ℕ} {A B : OpenManifold n} [PreconnectedSpace A.X]
    (u : Orientation.Field A) (v : Orientation.Field B) {f : A.X → B.X} (h : ∀ x,
        LocalDiffeoAt A B f x) :
    Manifold.Orientation.PreservesOrientation u v f ∨ Manifold.Orientation.PreservesOrientation
      u.neg v f := by
  by_cases p : ∃ x, Manifold.Orientation.PreservesOrientationAt u v f x
  · obtain ⟨x, p⟩ := p
    left
    exact Manifold.Orientation.positive_of fun _ => p.extend isPreconnected_univ
      (fun _ _ => h _) trivial trivial
  right
  apply Manifold.Orientation.PreservesOrientation.negL
  refine Manifold.Orientation.positive_of (fun x => ⟨h x, ?_⟩)
  refine (Orientation.eq_or_eq_neg _ (v.field (f x)) ?_).resolve_left
    (fun e => p ⟨x, h x, e⟩)
  rw [Fintype.card_fin, B.atlas.dim]

def heightAt (r : ℝ) (t : Band) : ℝ := (t.val + 1) * r / 2

abbrev collarMap (r : ℝ) : diskCylinder.inside.X → DiskCylinder.X :=
  Prod.map id (heightAt r)

variable {r : ℝ}

lemma heightAt_in (rp : 0 < r) (t : Band) : heightAt r t ∈ Ioo 0 r := by
  obtain ⟨l, h⟩ := t.property
  constructor <;> unfold heightAt <;> nlinarith

lemma collarMap_injective (rp : 0 < r) : Injective (collarMap r) := by
  rintro ⟨x, t⟩ ⟨y, s⟩ e
  have h : heightAt r t = heightAt r s := congrArg Prod.snd e
  unfold heightAt at h
  refine Prod.ext (congrArg (fun z : DiskCylinder.X => z.1) e) (Subtype.ext ?_)
  change t.val = s.val
  nlinarith

lemma collarMap_range (rp : 0 < r) : level r ⊆ range (collarMap r) := by
  rintro ⟨x, t⟩ h
  change ℝ at t
  change t ∈ Ioo (0 : ℝ) r at h
  refine ⟨(x, ⟨2 * t / r - 1, ?_, ?_⟩), Prod.ext rfl ?_⟩
  · have a : 0 < 2*t/r := div_pos (by linarith [h.1]) rp
    linarith
  · have a : 2*t/r < 2 := (div_lt_iff₀ rp).mpr (by linarith [h.2])
    linarith
  · change (2*t/r - 1 + 1)*r/2 = t
    field_simp; ring

lemma collarMap_localDiffeo (rp : 0 < r) (z) :
    LocalDiffeoAt (TangleCategory.cylinder Manifold.Collars.planeDisk) DiskCylinder
      (collarMap r) z := by
  have h (t : ℝ) : LocalDiffeoAt R R (fun u : ℝ => (u+1)*r/2) t := by
    refine smooth_localDiffeo_inv (g := fun v : ℝ => 2*v/r - 1) ?_ ?_ ?_ rfl
    · exact (smoothAt_self_iff ..).mpr (.of_forall (by fun_prop))
    · exact (smoothAt_self_iff ..).mpr (.of_forall (by fun_prop))
    · exact .of_forall fun u => by
        change ℝ at u
        change (2 * ((u+1)*r/2) / r - 1 : ℝ) = u
        field_simp; ring
  exact localDiffeoAt_id.prod ((h _).comp (band_here z.2))

lemma end_limits (rp : 0 < r) :
    Tendsto (heightAt r ∘ ClosedBand.innerLeft) startFilter (𝓝[>] (0 : ℝ)) ∧
    Tendsto (heightAt r ∘ ClosedBand.innerRight) startFilter (𝓝 r) := by
  have t : Tendsto Subtype.val startFilter (𝓝 (0 : ℝ)) := tendsto_comap
  constructor
  · apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · convert ((((t.sub_const 1).add_const 1).mul_const r).div_const 2) using 2
      · rfl
      · simp
    · exact Eventually.of_forall fun _ => (heightAt_in rp _).1
  · convert (((((t.sub_const 1).neg).add_const 1).mul_const r).div_const 2) using 2
    · rfl
    · ring

variable {B : OpenManifold 3} {C D : Set B.X} {w : Frame B} {f : DiskCylinder.X → B.X}

structure EndChart (C D : Set B.X) (w : Frame B) (j : diskCylinder.inside.X → B.X) : Prop where
  covers : C ⊆ range j
  within : range j ⊆ D
  inj : Injective j
  localDiffeo z : LocalDiffeoAt (TangleCategory.cylinder Manifold.Collars.planeDisk) B j z
  hasBarePullback : ∃ e : Cylinder.Boundary .bare Manifold.Collars.planeDisk, ∃ x : DecoratedTangle e.signature,
    pullFrame (TangleCategory.cylinder Manifold.Collars.planeDisk) j w = x.tangle.w

lemma ConeChart.endChart (h : ConeChart C D w f) : ∃ j, EndChart C D w j := by
  obtain ⟨r, ⟨hr, hr'⟩, p, hp⟩ := h.constant_near_slice
  have rp := zero_lt_one.trans hr
  have here := collarMap_localDiffeo rp
  have m (z : diskCylinder.inside.X) : collarMap r z ∈ level 2 :=
    Ioo_subset_Ioo_right hr'.le (heightAt_in rp _)
  refine ⟨f ∘ collarMap r, ?_, (range_comp_subset_range ..).trans h.within,
    fun x y e => collarMap_injective rp (h.inj (m x) (m y) e),
    fun z => (h.localDiffeo _ (m z)).comp (here z), ?_⟩
  · rw [range_comp]
    refine h.covers.trans (image_mono ((?_ : level 1 ⊆ level r).trans (collarMap_range rp)))
    exact preimage_mono (Ioo_subset_Ioo_right hr.le)

  let v :=
    makeField (pullFrame (TangleCategory.cylinder Manifold.Collars.planeDisk) (collarMap r)
        (pullFrame DiskCylinder f w)) 1
  let p₀ := FramedPoints.empty Manifold.Collars.planeDisk.toOpenManifold
  let e : Cylinder.Boundary .bare Manifold.Collars.planeDisk := Boundary.bare p₀ p
  have zero (x) : p₀.w x = 0 := by simp [p₀,FramedPoints.w,FramedPoints.empty]
  have matchAt (p : FramedPoints BaseDisk) (z : diskCylinder.inside.X)
      (hp : pullFrame DiskCylinder f w (collarMap r z) = pullFrame DiskCylinder Prod.fst p.w (collarMap r z)) :
      v z = gaugePull (TangleCategory.cylinder Manifold.Collars.planeDisk) Prod.fst 1 (makeField p.w 1) z :=
    Fiber.ext ((pullFrame_mono hp).trans ((here z).smoothAt.pullFrame_comp smoothAt_fst p.w))
      ((div_one _).symm)
  have wall :
      ∀ᶠ z in nearBoundary diskCylinder, MatchesBoundary diskCylinder e.signature.boundary.field v
        z := by
    obtain ⟨d, hd⟩ :=
      eventually_startFilter.mp (((end_limits rp).1.eventually
            h.straightenable.vanishes_near_zero).and
      ((end_limits rp).2.eventually hp))
    refine ⟨d, ?_⟩
    rintro ⟨x|x,t⟩ ht
    · refine (fromBoundary_inl e.src e.tgt v x t).mpr (matchAt p₀ _ ?_)
      exact ((hd t ht).1 x).trans (pullFrame_mono (b := 0) (zero x).symm)
    · exact (fromBoundary_inr e.src e.tgt v x t).mpr (matchAt p _ ((hd t ht).2 x))
  have small : ∀ᶠ z in atInfinity diskCylinder, v z = 0 := by
    apply atInfinity_cylinder.mpr
    exact h.straightenable.uniformly_compact.mono fun x hx t =>
      Fiber.ext (pullFrame_mono (b' := 0) (hx _ (m (x, t)))) rfl
  have glow :
      CompatibleField .bare (TangleCategory.cylinder Manifold.Collars.planeDisk) e.signature.phases
        v :=
    fun z => ⟨(here z).pull (h.straightenable.regular _ (m z) _), fun _ => rfl, by simp⟩
  exact ⟨e, realize glow small wall,
    funext fun z => ((here z).smoothAt.pullFrame_comp (h.localDiffeo _ (m z)).smoothAt w).symm⟩

lemma EndChart.mirror {j : diskCylinder.inside.X → B.X} (h : EndChart C D w j) :
    EndChart C D w (j ∘ flipBand Manifold.Collars.planeDisk) where
  covers := by
    rw [flipBand_involutive.surjective.range_comp]
    exact h.covers
  within := (range_comp_subset_range ..).trans h.within
  inj := h.inj.comp flipBand_involutive.injective
  localDiffeo z := (h.localDiffeo _).comp (flipBand_here _)
  hasBarePullback := by
    obtain ⟨e, x, hx⟩ := h.hasBarePullback
    refine ⟨_, x.mirror, ?_⟩
    have m :
        x.mirror.tangle.w = pullFrame (TangleCategory.cylinder Manifold.Collars.planeDisk)
          (flipBand Manifold.Collars.planeDisk) x.tangle.w :=
      congrArg Field.frame (mirror_field x)
    rw [m, ← hx]
    exact funext fun _ => ((flipBand_here _).smoothAt.pullFrame_comp (h.localDiffeo _).smoothAt
        w).symm

lemma EndChart.exists_pullback_tangle (h : PhaseMode) {j : diskCylinder.inside.X → B.X}
    (p : EndChart C D w j) :
    ∃ c : Background h diskCylinder, ∃ x : DecoratedTangle c,
      pullFrame (TangleCategory.cylinder Manifold.Collars.planeDisk) j w = x.tangle.w := by
  obtain ⟨e, x, hx⟩ := p.hasBarePullback
  cases h with
  | bare => exact ⟨_,x,hx⟩
  | lifted => exact ⟨_,addBackgroundDecoratedTangle x.tangle,hx⟩

theorem diskCylinder_centers (h : PhaseMode) {M : Manifold.Collars.CollaredPiece 2}
    (b : Background h M)
    (q : M.inside.X) (U) (o : IsOpen U) (i : q ∈ U) :
    ∃ C D : Set M.inside.X, IsCompact C ∧ q ∈ interior C ∧ IsCompact D ∧ D ⊆ U ∧
      ∀ u : DecoratedTangle b,
        ∃ (N : Manifold.Collars.CollaredPiece 2) (c : Background h N), N = diskCylinder ∧
        ∃ (F : Unary c b) (x : DecoratedTangle c), applyUnary F x = u ∧
          C ⊆ range (F.placements ()).f ∧ range (F.placements ()).f ⊆ D := by
  obtain ⟨C, D, c₁, c₂, c₃, c₄, g⟩ := exists_coneChart (M := M.inside.toOpenManifold) q o i
  refine ⟨C, D, c₁, c₂, c₃, c₄, fun u => ?_⟩
  obtain ⟨f, hf⟩ := g u.tangle.w (fun z => (u.compatible z).regularFrame)
  obtain ⟨e, p⟩ :
      ∃ e : Manifold.Collars.OrientedEmbedding diskCylinder.inside M.inside,
        EndChart C D u.tangle.w e.f := by
    obtain ⟨j, p⟩ := hf.endChart
    let := diskCylinder_preconnected
    rcases orientation_dichotomy diskCylinder.inside.orientation M.inside.orientation p.localDiffeo with h|h
    · exact ⟨⟨j, h, p.inj⟩, p⟩
    · exact ⟨(unflipPlacement Manifold.Collars.planeDisk).comp ⟨j, h, p.inj⟩, p.mirror⟩
  obtain ⟨c, x, hx⟩ := p.exists_pullback_tangle h
  obtain ⟨F, he, ha⟩ := (insertionSample_insertion (b := fun _ => c)
    (fun _ : Unit => e) (fun _ _ n => (n rfl).elim)
    (fun _ => x) u (fun _ => hx)).exists
  exact ⟨diskCylinder, c, rfl, F, x, ha, by rw [he]; exact p.covers, by rw [he]; exact p.within⟩

end

end OAI.Geometry.Skein.PhaseExtension
