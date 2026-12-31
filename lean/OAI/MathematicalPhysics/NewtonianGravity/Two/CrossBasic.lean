module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.CrossFrame
public import OAI.MathematicalPhysics.NewtonianGravity.Two.PhysicalDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Directional
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic

@[expose] public section
noncomputable section

/-!
## Optional instance cache

Use `open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed OAI.MathematicalPhysics.NewtonianGravity.Pair OAI.MathematicalPhysics.NewtonianGravity.Two.PortCache`. Definitionally equal
to canonical instances; only intended as a performance optimization for files
frequently using ports. As with the other caches, assumes standard canonical
structures only.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.PortCache

open scoped FastNormed Pair

variable (r : Center.Rep)

cache_space (priority := 1001) r.carrier
cache_space (priority := 1001) (r.carrier × Pair)

end OAI.MathematicalPhysics.NewtonianGravity.Two.PortCache

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Symp
open scoped FastNormed Pair PortCache Topology ContDiff

variable {d : ℕ} {α : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x v : E} {n : ℕ∞ω}

/-! ## Center dilation -/

theorem scaledPortForm_apply (u v : Port d) :
    scaledPortForm d α u v = α ^ 2 * centerForm d u.1 v.1 +
      (u.2.1 * v.2.2 - v.2.1 * u.2.2) := by
  rw [scaledPortForm, prodForm_apply, canon_real_apply]
  rfl

@[simp] theorem scaledPortForm_one : scaledPortForm d 1 = portForm d := by
  rw [scaledPortForm, one_pow, one_smul]; rfl

theorem portScale_form (u v : Port d) :
    portForm d (portScale α u) (portScale α v) = scaledPortForm d α u v := by
  rw [portForm, prodForm_apply, scaledPortForm, prodForm_apply]
  simp only [portScale, map_smul, smul_apply, smul_eq_mul, pow_two, mul_assoc]

theorem isSymp_scaledPortForm (h : α ≠ 0) : IsSymp (scaledPortForm d α) :=
  ((isSymp_centerForm d).smul (pow_ne_zero 2 h)).prodForm (isSymp_canon ℝ)

@[simp] theorem portScale_one (z : Port d) : portScale 1 z = z :=
  Prod.ext (one_smul _ _) rfl

@[simp] theorem portScale_fst (z : Port d) : (portScale α z).1 = α • z.1 := rfl

@[simp] theorem portScale_snd (z : Port d) : (portScale α z).2 = z.2 := rfl

theorem portScale_mul (α β : ℝ) (z : Port d) :
    portScale (α * β) z = portScale α (portScale β z) :=
  Prod.ext (mul_smul ..) rfl

@[simp] theorem portScale_inv (h : α ≠ 0) (z : Port d) :
    portScale α⁻¹ (portScale α z) = z := by
  rw [← portScale_mul, inv_mul_cancel₀ h, portScale_one]

@[simp] theorem portScale_inv' (h : α ≠ 0) (z : Port d) :
    portScale α (portScale α⁻¹ z) = z := by
  rw [← portScale_mul, mul_inv_cancel₀ h, portScale_one]

theorem portScale_injective (h : α ≠ 0) : Function.Injective (portScale (d := d) α) :=
  (show Function.LeftInverse (portScale α⁻¹) _ from portScale_inv h).injective

theorem contDiff_portScale : ContDiff ℝ n (portScale (d := d) α) :=
  (contDiff_const.smul contDiff_fst).prodMk contDiff_snd

theorem continuous_portScale : Continuous (portScale (d := d) α) :=
  (contDiff_portScale (n := 0)).continuous

theorem Dx_portScale (α : ℝ) {f : E → Port d} {w : Port d} (h : Dx x v f w) :
    Dx x v (fun t => portScale α (f t)) (portScale α w) :=
  (h.fst.const_smul α).prodMk h.snd

namespace Cross

variable {F G : Cross d} {z : Port d}

/-! ## Endpoints -/

section
variable (F : Cross d) (z : Port d)

theorem src_fst : (F.src z).1 = z.1 := rfl
theorem src_snd_fst : (F.src z).2.1 = z.2.1 := rfl
theorem src_snd_snd : (F.src z).2.2 = (F z).2.1 := rfl
theorem dst_fst : (F.dst z).1 = (F z).1 := rfl
theorem dst_snd_fst : (F.dst z).2.1 = z.2.2 := rfl
theorem dst_snd_snd : (F.dst z).2.2 = (F z).2.2 := rfl
end

theorem src_congr (h : F z = G z) : F.src z = G.src z := by
  unfold src; rw [h]

theorem dst_congr (h : F z = G z) : F.dst z = G.dst z := by
  unfold dst; rw [h]

section
variable {P : Type*} [TopologicalSpace P] {x : P}
variable (f : P → Cross d) {g : P → Port d}

theorem continuousAt_src (hg : ContinuousAt g x)
    (hf : ContinuousAt (fun y => f y (g y)) x) :
    ContinuousAt (fun y => (f y).src (g y)) x :=
  hg.fst.prodMk (hg.snd.fst.prodMk hf.snd.fst)

theorem continuousAt_dst (hg : ContinuousAt g x)
    (hf : ContinuousAt (fun y => f y (g y)) x) :
    ContinuousAt (fun y => (f y).dst (g y)) x :=
  hf.fst.prodMk (hg.snd.snd.prodMk hf.snd.snd)

end

section
variable (f : E → Cross d) {g : E → Port d}

theorem contDiffAt_src (hg : ContDiffAt ℝ n g x)
    (hf : ContDiffAt ℝ n (fun y => f y (g y)) x) :
    ContDiffAt ℝ n (fun y => (f y).src (g y)) x :=
  hg.fst.prodMk (hg.snd.fst.prodMk hf.snd.fst)

theorem contDiffAt_dst (hg : ContDiffAt ℝ n g x)
    (hf : ContDiffAt ℝ n (fun y => f y (g y)) x) :
    ContDiffAt ℝ n (fun y => (f y).dst (g y)) x :=
  hf.fst.prodMk (hg.snd.snd.prodMk hf.snd.snd)

end

/-- The linearized crossed map. -/
abbrev tangent (F : Cross d) (z : Port d) : Cross d := fderiv ℝ F z

theorem Dx_src (h : DifferentiableAt ℝ F z) (v : Port d) :
    Dx z v F.src ((F.tangent z).src v) :=
  have hi := Dx.id z v
  hi.fst.prodMk (hi.snd.fst.prodMk (Dx.fderiv h v).snd.fst)

theorem Dx_dst (h : DifferentiableAt ℝ F z) (v : Port d) :
    Dx z v F.dst ((F.tangent z).dst v) :=
  have hf := Dx.fderiv h v
  hf.fst.prodMk ((Dx.id z v).snd.snd.prodMk hf.snd.snd)

theorem differentiableAt_src (h : DifferentiableAt ℝ F z) :
    DifferentiableAt ℝ F.src z := (Dx_src h 0).diff

theorem differentiableAt_dst (h : DifferentiableAt ℝ F z) :
    DifferentiableAt ℝ F.dst z := (Dx_dst h 0).diff

theorem fderiv_src (h : DifferentiableAt ℝ F z) (v : Port d) :
    fderiv ℝ F.src z v = (F.tangent z).src v := (Dx_src h v).eq

theorem fderiv_dst (h : DifferentiableAt ℝ F z) (v : Port d) :
    fderiv ℝ F.dst z v = (F.tangent z).dst v := (Dx_dst h v).eq

/-! ## Symplectic identities -/

theorem SympAt.tangent (h : F.SympAt α z) (u v : Port d) :
    scaledPortForm d α ((F.tangent z).dst u) ((F.tangent z).dst v) =
      scaledPortForm d α ((F.tangent z).src u) ((F.tangent z).src v) := by
  simpa only [fderiv_src h.diff, fderiv_dst h.diff] using h.form u v

theorem sympAt_of_tangent (hd : DifferentiableAt ℝ F z)
    (ht : ∀ u v, scaledPortForm d α ((F.tangent z).dst u) ((F.tangent z).dst v) =
      scaledPortForm d α ((F.tangent z).src u) ((F.tangent z).src v)) :
    F.SympAt α z := by
  refine ⟨hd, fun u v => ?_⟩
  simpa only [fderiv_src hd, fderiv_dst hd] using ht u v

theorem SympAt.congr (h : F.SympAt α z) (he : G =ᶠ[𝓝 z] F) : G.SympAt α z := by
  apply sympAt_of_tangent (h.diff.congr_of_eventuallyEq he)
  have he' : G.tangent z = F.tangent z := by
    unfold Cross.tangent; rw [he.fderiv_eq]
  rw [he']
  exact h.tangent

theorem transit_congr (he : F =ᶠ[𝓝 z] G) : F.transit z = G.transit z := by
  unfold transit; rw [he.fderiv_eq]

theorem block_congr (he : F =ᶠ[𝓝 z] G) : F.block z = G.block z := by
  unfold block; rw [he.fderiv_eq]

theorem SympAt.expanded (h : F.SympAt α z) (u v : Port d) :
    α ^ 2 * centerForm d (F.tangent z u).1 (F.tangent z v).1 +
      (u.2.2 * (F.tangent z v).2.2 - v.2.2 * (F.tangent z u).2.2) =
    α ^ 2 * centerForm d u.1 v.1 +
      (u.2.1 * (F.tangent z v).2.1 - v.2.1 * (F.tangent z u).2.1) := by
  simpa only [scaledPortForm_apply] using! h.tangent u v

/-- With bindings fixed, the center derivative is symplectic. -/
theorem SympAt.block (h : F.SympAt α z) (hα : α ≠ 0) :
    Preserves (centerForm d) (centerForm d) (F.block z) := by
  intro u v
  apply mul_left_cancel₀ (pow_ne_zero 2 hα)
  have he := h.expanded (u, 0, 0) (v, 0, 0)
  simp only [zero_mul, sub_self, add_zero] at he
  exact he

theorem SympAt.isInvertible (h : F.SympAt α z) (hα : α ≠ 0) :
    (F.block z).IsInvertible :=
  (h.block hα).isInvertible (isSymp_centerForm d)

/-- Variation of the outlet momentum, when the final binding is held fixed. -/
theorem SympAt.variation (h : F.SympAt α z) (v : Port d) (hv : v.2.2 = 0) :
    (fderiv ℝ F z v).2.2 =
      -(v.2.1 * F.transit z) -
      α ^ 2 * centerForm d (fderiv ℝ F z (0, 0, 1)).1 (fderiv ℝ F z v).1 := by
  have he := h.expanded (0, 0, 1) v
  simp only [hv, one_mul, zero_mul, sub_zero, map_zero, zero_apply,
    mul_zero, zero_add, zero_sub] at he
  exact eq_sub_of_add_eq' he

theorem hasFDerivAt_block (h : DifferentiableAt ℝ F z) :
    HasFDerivAt (fun x => (F (x, z.2)).1) (F.block z) z.1 :=
  Dx.hasFDerivAt fun v =>
    ((Dx.fderiv h (v, 0)).comp ((Dx.id ..).prodMk (Dx.const z.1 v z.2))).fst

theorem hasDerivAt_transit (h : DifferentiableAt ℝ F z) :
    HasDerivAt (fun t => (F (z.1, z.2.1, t)).2.1) (F.transit z) z.2.2 :=
  ((Dx.fderiv h (0, 0, 1)).comp ((Dx.const _ _ z.1).prodMk ((Dx.const _ _ z.2.1).prodMk
    (Dx.id z.2.2 1)))).snd.fst.hasDerivAt

theorem transit_mul (F : Cross d) (z : Port d) (t : ℝ) :
    F.transit z * t = (F.tangent z (0, 0, t)).2.1 := by
  have he : ((0, 0, t) : Port d) = t • (0, 0, 1) := by
    simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_zero, mul_one]
  rw [he, tangent, map_smul, mul_comm]
  rfl

theorem isInvertible_src (h : DifferentiableAt ℝ F z) (ht : F.transit z ≠ 0) :
    (fderiv ℝ F.src z).IsInvertible := by
  refine isInvertible_of_injective ((injective_iff_map_eq_zero _).mpr ?_) rfl
  rintro ⟨x, b, c⟩ he
  rw [fderiv_src h] at he
  have hx : x = 0 := congrArg Prod.fst he
  have hb : b = 0 := congrArg (·.2.1) he
  subst x b
  have : F.transit z * c = 0 :=
    (F.transit_mul z c).trans (congrArg (·.2.2) he)
  rw [Or.resolve_left (mul_eq_zero.mp this) ht]
  rfl

theorem SympAt.isInvertible_dst (h : F.SympAt α z) (hα : α ≠ 0)
    (ht : F.transit z ≠ 0) : (fderiv ℝ F.dst z).IsInvertible := by
  have hi := isInvertible_src h.diff ht
  have hs := (isSymp_scaledPortForm hα).pull hi.bijective
  refine Preserves.isInvertible (Ω' := scaledPortForm d α) ?_ hs
  intro u v
  rw [pull_apply, h.form]

/-! ## Change of center scale -/

variable {β : ℝ}

@[simp] theorem rescale_one (F : Cross d) : F.rescale 1 = F := by
  funext z
  simp only [rescale, inv_one, portScale_one]

theorem rescale_mul (F : Cross d) (α β : ℝ) :
    F.rescale (α * β) = (F.rescale β).rescale α := by
  funext z
  simp only [rescale, portScale_mul, mul_inv_rev]

theorem rescale_inv (F : Cross d) (hβ : β ≠ 0) :
    (F.rescale β).rescale β⁻¹ = F := by
  rw [← rescale_mul, inv_mul_cancel₀ hβ, rescale_one]

theorem rescale_apply (F : Cross d) (hβ : β ≠ 0) (z : Port d) :
    F.rescale β (portScale β z) = portScale β (F z) := by
  rw [rescale, portScale_inv hβ]

theorem rescale_src (F : Cross d) (hβ : β ≠ 0) (z : Port d) :
    (F.rescale β).src z = portScale β (F.src (portScale β⁻¹ z)) :=
  Prod.ext (congrArg Prod.fst (portScale_inv' hβ z)).symm rfl

theorem rescale_dst (F : Cross d) (β : ℝ) (z : Port d) :
    (F.rescale β).dst z = portScale β (F.dst (portScale β⁻¹ z)) := rfl

theorem Dx_rescale (h : DifferentiableAt ℝ F (portScale β⁻¹ z)) (v : Port d) :
    Dx z v (F.rescale β) ((F.tangent (portScale β⁻¹ z)).rescale β v) :=
  Dx_portScale β ((Dx.fderiv h _).comp (Dx_portScale β⁻¹ (Dx.id z v)))

theorem tangent_rescale (h : DifferentiableAt ℝ F (portScale β⁻¹ z)) :
    (F.rescale β).tangent z = (F.tangent (portScale β⁻¹ z)).rescale β :=
  funext fun v => (Dx_rescale h v).eq

theorem transit_rescale (h : DifferentiableAt ℝ F (portScale β⁻¹ z)) :
    (F.rescale β).transit z = F.transit (portScale β⁻¹ z) := by
  unfold transit
  rw [(Dx_rescale h _).eq, rescale,
    show portScale β⁻¹ ((0, 0, 1) : Port d) = (0, 0, 1) from Prod.ext (smul_zero _) rfl]
  rfl

theorem block_rescale (hβ : β ≠ 0) (h : DifferentiableAt ℝ F (portScale β⁻¹ z)) :
    (F.rescale β).block z = F.block (portScale β⁻¹ z) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [block_apply, (Dx_rescale h _).eq]
  change β • F.block _ (β⁻¹ • v) = _
  rw [map_smul, smul_inv_smul₀ hβ]

theorem SympAt.rescale (h : F.SympAt (α * β) (portScale β⁻¹ z)) (hβ : β ≠ 0) :
    (F.rescale β).SympAt α z := by
  refine sympAt_of_tangent (Dx_rescale h.diff 0).diff fun u v => ?_
  have he (x y : Port d) :
      scaledPortForm d α (portScale β x) (portScale β y) =
      scaledPortForm d (α * β) x y := by
    rw [← portScale_form, ← portScale_form x y, portScale_mul, portScale_mul α β y]
  rw [tangent_rescale h.diff, rescale_dst, rescale_dst, rescale_src _ hβ,
    rescale_src _ hβ, he, he]
  exact h.tangent ..

/-! ## Higher smoothness -/

open ContinuousLinearMap

/-- Block extractor on derivative space. -/
def pickBlock (d : ℕ) :
    (Port d →L[ℝ] Port d) →L[ℝ] Center d →L[ℝ] Center d :=
  let pre := (compL ℝ (Center d) (Port d) (Port d)).flip (inl ..)
  let post := compL ℝ (Center d) (Port d) (Center d) (fst ..)
  post.comp pre

/-- Transmission extractor on derivative space. -/
def pickTransit (d : ℕ) : (Port d →L[ℝ] Port d) →L[ℝ] ℝ :=
  (fst ..).comp ((snd ..).comp (apply ℝ (Port d) (0, 0, 1)))

theorem block_eq (F : Cross d) (z : Port d) :
    F.block z = pickBlock d (fderiv ℝ F z) := rfl

theorem transit_eq (F : Cross d) (z : Port d) :
    F.transit z = pickTransit d (fderiv ℝ F z) := rfl

variable {f : E → Cross d} {m : ℕ∞ω}

/-- Joint partial derivative in port variables. -/
theorem contDiffAt_fderiv_joint {y : E × Port d}
    (hf : ContDiffAt ℝ n (fun x : E × Port d => f x.1 x.2) y) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun x : E × Port d => fderiv ℝ (f x.1) x.2) y := by
  apply ContDiffAt.fderiv (f := fun x : E × Port d => f x.1) _ contDiffAt_id.snd hm
  have hc := hf.comp (y, y.2) (contDiffAt_id.fst.fst.prodMk contDiffAt_id.snd)
  exact hc

theorem contDiffAt_block (h : ContDiffAt ℝ n F z) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m F.block z :=
  (pickBlock d).contDiff.comp_contDiffAt _ (h.fderiv_right hm)

theorem contDiffAt_block_joint {y : E × Port d}
    (hf : ContDiffAt ℝ n (fun x : E × Port d => f x.1 x.2) y) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun x : E × Port d => (f x.1).block x.2) y :=
  (pickBlock d).contDiff.comp_contDiffAt _ (contDiffAt_fderiv_joint hf hm)

theorem contDiffAt_transit (h : ContDiffAt ℝ n F z) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m F.transit z :=
  (pickTransit d).contDiff.comp_contDiffAt _ (h.fderiv_right hm)

theorem contDiffAt_transit_joint {y : E × Port d}
    (hf : ContDiffAt ℝ n (fun x : E × Port d => f x.1 x.2) y) (hm : m + 1 ≤ n) :
    ContDiffAt ℝ m (fun x : E × Port d => (f x.1).transit x.2) y :=
  (pickTransit d).contDiff.comp_contDiffAt _ (contDiffAt_fderiv_joint hf hm)

end Cross
end OAI.MathematicalPhysics.NewtonianGravity.Two

/-!
## Planar restriction of spatial passages

The two center pairs in space are called east and north. A spatial port point
or crossed input is planar if its north pair (normal component) is zero.
This condition is preserved for genuine passages: see `Path`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter
open scoped Topology ContDiff FastNormed Pair PortCache FrameCache

namespace Port
open ContinuousLinearMap

/-- Drop the north pair. -/
def plane : Port 3 →L[ℝ] Port 2 := prodMap (fst ..) (.id ..)

theorem plane_incl (z : Port 2) : plane (incl z) = z := rfl

theorem incl_plane {z : Port 3} (hz : z.1.2 = 0) : incl (plane z) = z :=
  Prod.ext (Prod.ext rfl hz.symm) rfl
end Port

theorem portScale_plane (α : ℝ) (z : Port 3) :
    portScale α (Port.plane z) = Port.plane (portScale α z) := rfl

theorem portScale_incl (α : ℝ) (z : Port 2) :
    portScale α (Port.incl z) = Port.incl (portScale α z) :=
  Prod.ext (map_smul Center.incl α z.1).symm rfl

namespace Cross

/-- Maps planar points to planar points, locally. -/
def PlanarAt (F : Cross 3) (z : Port 3) : Prop :=
  ∀ᶠ w in 𝓝 z, w.1.2 = 0 → (F w).1.2 = 0

/-- Restriction. -/
def plane (F : Cross 3) : Cross 2 := fun w => Port.plane (F (Port.incl w))

variable {α : ℝ} {F : Cross 3} {z : Port 3} {w : Port 2}

theorem plane_src (F : Cross 3) (w : Port 2) :
    Port.incl (F.plane.src w) = F.src (Port.incl w) := rfl

theorem plane_dst (hw : (F (Port.incl w)).1.2 = 0) :
    Port.incl (F.plane.dst w) = F.dst (Port.incl w) :=
  Prod.ext (Prod.ext rfl hw.symm) rfl

theorem PlanarAt.self (hz : F.PlanarAt z) : z.1.2 = 0 → (F z).1.2 = 0 :=
  hz.self_of_nhds

theorem PlanarAt.eventually (hz : F.PlanarAt z) : ∀ᶠ y in 𝓝 z, F.PlanarAt y :=
  hz.eventually_nhds

theorem PlanarAt.incl_plane (hw : F.PlanarAt (Port.incl w)) :
    Port.incl (F.plane w) = F (Port.incl w) :=
  Port.incl_plane (hw.self rfl)

theorem Dx_plane (hw : DifferentiableAt ℝ F (Port.incl w)) (v : Port 2) :
    Dx w v F.plane ((F.tangent (Port.incl w)).plane v) :=
  ((Dx.fderiv hw _).comp (Dx.clm w v Port.incl)).clm_comp Port.plane

theorem tangent_plane (hw : DifferentiableAt ℝ F (Port.incl w)) :
    F.plane.tangent w = (F.tangent (Port.incl w)).plane :=
  funext fun v => (Dx_plane hw v).eq

theorem transit_plane (hw : DifferentiableAt ℝ F (Port.incl w)) :
    F.plane.transit w = F.transit (Port.incl w) :=
  congrArg (·.2.1) (Dx_plane hw (0, 0, 1)).eq

theorem block_plane (hw : DifferentiableAt ℝ F (Port.incl w)) :
    F.plane.block w = (FrmLin.restrict (F.block (Port.incl w))).1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [block_apply, (Dx_plane hw _).eq, FrmLin.east, block_apply]
  rfl

theorem PlanarAt.incl_tangent_plane (hw : F.PlanarAt (Port.incl w))
    (hd : DifferentiableAt ℝ F (Port.incl w)) (v : Port 2) :
    Port.incl (F.plane.tangent w v) = F.tangent (Port.incl w) (Port.incl v) := by
  have hl := (Dx.fderiv (Dx_plane hd v).diff v).clm_comp Port.incl
  have hr := (Dx.fderiv hd _).comp (Dx.clm w v Port.incl)
  have he : (fun y => Port.incl (F.plane y)) =ᶠ[𝓝 w] fun y => F (Port.incl y) :=
    (Port.incl.continuous.continuousAt.eventually hw.eventually).mono fun _ h => h.incl_plane
  exact hl.eq.symm.trans (hr.congr_of_eventuallyEq he).eq

/-- The center derivative splits into two unimodular blocks at planar points
if the passage respects the plane. -/
theorem SympAt.diag (hz : F.SympAt α z) (hα : α ≠ 0)
    (hp : F.PlanarAt z) (hz0 : z.1.2 = 0) :
    FrmLin.IsDiag (F.block z) ∧ (FrmLin.restrict (F.block z)).Good := by
  apply FrmLin.diag_of_planar (hz.block hα)
  rw [← Port.incl_plane hz0] at hp hz ⊢
  intro x
  have he := congrArg (·.1.2) (hp.incl_tangent_plane hz.diff (x, 0)).symm
  exact he

theorem SympAt.push {p : Frm} {b : Pair} (h : F.SympAt α (p.pt b))
    (hα : α ≠ 0) (hp : F.PlanarAt (p.pt b)) (hg : p.Good) : (F.push p b).Good :=
  (h.diag hα hp rfl).2.mul hg

theorem PlanarAt.rescale {β : ℝ} (hp : F.PlanarAt (portScale β⁻¹ z)) :
    (F.rescale β).PlanarAt z := by
  unfold PlanarAt
  filter_upwards [continuous_portScale.continuousAt.eventually hp] with w hw h
  have h' : (portScale β⁻¹ w).1.2 = 0 := by
    change β⁻¹ • w.1.2 = 0
    rw [h, smul_zero]
  change β • (F (portScale β⁻¹ w)).1.2 = 0
  rw [hw h', smul_zero]

end Cross
end OAI.MathematicalPhysics.NewtonianGravity.Two
