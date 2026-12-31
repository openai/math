module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SlabsInTransverseCoordinate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldIntegral
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Integral

/-!
# Vertical primitives and discrete averaging

See §A16.4. We encode a column of labeled cells by a smooth family of virtual
cells depending on a vertical coordinate `y`, and sample the physical stack along
an η lattice. The whole-cell primitive for cell data `f` must satisfy

`g(y+η) - g(y) = η f(y)`.

Rather than explicitly summing and extending from the lattice, we invert the
forward averaging operator on the space of symbols, then take an ordinary
vertical primitive; this is the Euler-Maclaurin correction. It is convenient
to treat the *density* correction as a small operator. Thus the continuum
formulas on `y` **do not change**, only the data fed back as densities.

All operators are total; `integ` clips
endpoints to `b.dom`. In `avg` use `‖η‖ ≤ b.radius`, in `em` use
`‖η‖ < b.radius`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set
open scoped FastPack

variable [Scale]

namespace Band

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable (b : Band) {a : Tile X}
variable {x : X} {y : 𝓡}

local notation "E" => TrigonometricField (a.prod b.tile)

def baseAxis : Axis b.tile :=
  Axis.base _ b.ordConnected ⟨1, fun _ => b.norm_le⟩ (fun _ hv _ ht => um_mul_left ht hv)

def axis (a : Tile X) : Axis (a.prod b.tile) := b.baseAxis.right a

theorem axis_set (z : X × 𝓡) (s : 𝓡) : (b.axis a).set z s = (z.1, s) := by
  erw [axis, Axis.right_set, baseAxis, Axis.base_set]

theorem axis_prim_apply (f : E) {l} (hl : l ∈ b.dom) (hx : x ∈ a.dom) (hy : y ∈ b.dom) :
    (b.axis a).prim l f (x, y) = intervalIntegral l y (fun z => f (x, z)) := by
  rw [(b.axis a).prim_apply hl f (x := (x, y)) ⟨hx, hy⟩]
  simp only [axis_set]
  rfl

theorem intervalIntegral_agree {u v : 𝓡 → 𝓒} (h : ∀ z ∈ b.dom, u z = v z)
    {l r} (hl : l ∈ b.dom) (hr : r ∈ b.dom) : intervalIntegral l r u = intervalIntegral l r v :=
  intervalIntegral_congr fun _ hz => h _ (b.ordConnected.uIcc_subset hl hr hz)

theorem ni_line (f : E) (hx : x ∈ a.dom) : NearlyInternalOn (fun z => f (x, z)) b.dom := by
  let := (a.prod b.tile).model
  exact f.reg.ni.comp ((NearlyInternalOn.const x).prod NearlyInternalOn.id) (fun _ hz => ⟨hx, hz⟩)

theorem ni_interval (f : E) (hx : x ∈ a.dom) {l r}
    (hl : l ∈ b.dom) (hr : r ∈ b.dom) :
    NearlyInternalOn (fun z => f (x, z)) (uIcc l r) :=
  (b.ni_line f hx).mono (b.ordConnected.uIcc_subset hl hr)

/-! ## Primitives and definite integrals -/

/-- Vertical primitive from the lower endpoint. -/
@[no_expose] def prim : E →L[𝓒] E :=
  (b.axis a).prim b.lo

/-- Vertical primitive to the upper endpoint. -/
@[no_expose] def upper : E →L[𝓒] E :=
  -(b.axis a).prim b.hi

/-- Vertical integral (with clipping outside the band). -/
@[no_expose] def integ (l r : 𝓡) : E →L[𝓒] TrigonometricField a :=
  TrigonometricField.stripe (b.ordConnected.uIcc_subset (b.tile.clip_mem l) (b.tile.clip_mem r))

/-- Vertical definite integral across the band. -/
abbrev total : E →L[𝓒] TrigonometricField a :=
  b.integ b.lo b.hi

theorem prim_apply (f : E) (hx : x ∈ a.dom) (hy : y ∈ b.dom) :
    b.prim f (x, y) = intervalIntegral b.lo y (fun z => f (x, z)) :=
  b.axis_prim_apply f b.lo_mem hx hy

theorem upper_apply (f : E) (hx : x ∈ a.dom) (hy : y ∈ b.dom) :
    b.upper f (x, y) = intervalIntegral y b.hi (fun z => f (x, z)) := by
  rw [intervalIntegral_symm (b.ni_interval f hx b.hi_mem hy), ← b.axis_prim_apply f b.hi_mem hx hy]
  rfl

theorem integ_apply' (f : E) (l r : 𝓡) (hx : x ∈ a.dom) :
    b.integ l r f x = intervalIntegral (b.tile.clip l) (b.tile.clip r) (fun z => f (x, z)) :=
  TrigonometricField.stripe_apply _ f hx

private theorem integ_stripe {l r} (hl : l ∈ b.dom) (hr : r ∈ b.dom) :
    b.integ (a := a) l r = TrigonometricField.stripe (b.ordConnected.uIcc_subset hl hr) := by
  simp [integ, b.tile.clip_eq hl, b.tile.clip_eq hr]

theorem integ_apply (f : E) {l r : 𝓡} (hl : l ∈ b.dom)
    (hr : r ∈ b.dom) (hx : x ∈ a.dom) :
    b.integ l r f x = intervalIntegral l r (fun z => f (x, z)) := by
  rw [b.integ_apply' f l r hx, b.tile.clip_eq hl, b.tile.clip_eq hr]

theorem total_apply (f : E) (hx : x ∈ a.dom) :
    b.total f x = intervalIntegral b.lo b.hi (fun z => f (x, z)) :=
  b.integ_apply f b.lo_mem b.hi_mem hx

theorem prim_pd (v : X) (f : E) :
    b.prim (TrigonometricField.pd (v, 0) f) = TrigonometricField.pd (v, 0) (b.prim f) :=
  ((b.axis a).pd_prim_perp b.lo_mem f rfl).symm

theorem integ_pd (v : X) (l r : 𝓡) (f : E) :
    b.integ l r (TrigonometricField.pd (v, 0) f) = TrigonometricField.pd v (b.integ l r f) :=
  (TrigonometricField.pd_stripe _ v f).symm

theorem upper_pd (v : X) (f : E) :
    b.upper (TrigonometricField.pd (v, 0) f) = TrigonometricField.pd (v, 0) (b.upper f) := by
  rw [upper, neg_apply, neg_apply, map_neg,
    (b.axis a).pd_prim_perp b.hi_mem f (v := (v, 0)) rfl]

theorem total_pd (v : X) (f : E) :
    b.total (TrigonometricField.pd (v, 0) f) =
      TrigonometricField.pd v (b.total f) := b.integ_pd _ _ _ _

theorem pd_prim (f : E) : TrigonometricField.pd (0, 1) (b.prim f) = f :=
  (b.axis a).pd_prim b.lo_mem f

theorem pd_upper (f : E) : TrigonometricField.pd (0, 1) (b.upper f) = -f := by
  rw [upper, neg_apply, map_neg]
  exact congrArg Neg.neg ((b.axis a).pd_prim b.hi_mem f)

theorem prim_star (f : E) :
    b.prim (star f) = star (b.prim f) :=
  (b.axis a).prim_star b.lo_mem f

theorem integ_star (l r : 𝓡) (f : E) :
    b.integ l r (star f) = star (b.integ l r f) :=
  TrigonometricField.stripe_star _ f

theorem upper_star (f : E) :
    b.upper (star f) = star (b.upper f) := by
  rw [upper, neg_apply, (b.axis a).prim_star b.hi_mem,
    neg_apply, star_neg]

theorem total_star (f : E) :
    b.total (star f) = star (b.total f) := b.integ_star _ _ _

/-! ## Bounds -/

section

variable (f : TrigonometricField (a.prod b.tile)) (hx : x ∈ a.dom)
  {R : ℝ} (hf : ∀ y ∈ b.dom, ‖f (x, y)‖ ≤ R)

include hx hf

theorem point_intervalIntegral_le {l r} (hl : l ∈ b.dom) (hr : r ∈ b.dom) :
    ‖intervalIntegral l r (fun z => f (x, z))‖ ≤ ‖r - l‖ * R :=
  norm_intervalIntegral_le (b.ni_interval f hx hl hr)
    (fun _ hz => hf _ (b.ordConnected.uIcc_subset hl hr hz))

theorem point_intervalIntegral {l r} (hl : l ∈ b.dom) (hr : r ∈ b.dom) :
    ‖intervalIntegral l r (fun z => f (x, z))‖ ≤ R :=
  norm_intervalIntegral_le_short (b.ni_interval f hx hl hr) (b.diam hl hr)
    (fun _ hz => hf _ (b.ordConnected.uIcc_subset hl hr hz))

theorem point_prim {y} (hy : y ∈ b.dom) : ‖b.prim f (x, y)‖ ≤ R := by
  rw [b.prim_apply f hx hy]; exact b.point_intervalIntegral f hx hf b.lo_mem hy

theorem point_upper {y} (hy : y ∈ b.dom) : ‖b.upper f (x, y)‖ ≤ R := by
  rw [b.upper_apply f hx hy]; exact b.point_intervalIntegral f hx hf hy b.hi_mem

theorem point_integ (l r : 𝓡) : ‖b.integ l r f x‖ ≤ R := by
  rw [b.integ_apply' f l r hx]
  exact b.point_intervalIntegral f hx hf (b.tile.clip_mem l) (b.tile.clip_mem r)

end

theorem norm_prim (f : E) : ‖b.prim f‖ ≤ ‖f‖ :=
  TrigonometricField.norm_le fun _ hx => b.point_prim _ hx.1 (fun _ _ => f.norm_apply_le _) hx.2

theorem norm_upper (f : E) : ‖b.upper f‖ ≤ ‖f‖ :=
  TrigonometricField.norm_le fun _ hx => b.point_upper _ hx.1 (fun _ _ => f.norm_apply_le _) hx.2

theorem norm_integ (l r : 𝓡) (f : E) :
    ‖b.integ l r f‖ ≤ ‖f‖ :=
  TrigonometricField.norm_le fun _ hx => b.point_integ _ hx (fun _ _ => f.norm_apply_le _) l r

theorem norm_integ_le {l r : 𝓡} (hl : l ∈ b.dom) (hr : r ∈ b.dom)
    (f : E) :
    ‖b.integ l r f‖ ≤ ‖r - l‖ * ‖f‖ := by
  rw [b.integ_stripe hl hr]
  exact TrigonometricField.norm_stripe_le _ f

theorem norm_total (f : E) : ‖b.total f‖ ≤ ‖f‖ := b.norm_integ _ _ _

variable {η : 𝓡}

/-! ## The short average -/

theorem add_mem_radius (hy : y ∈ b.dom) (hη : ‖η‖ ≤ b.radius) :
    y + η ∈ b.dom :=
  b.add_mem hy (hη.trans b.radius_le)

private theorem norm_shorter (η : 𝓡) {s : 𝓡} (hs : s ∈ uIcc 0 1) :
    ‖η * s‖ ≤ ‖η‖ := um_mul_right le_rfl ((dc_norm_step hs).trans norm_one.le)

theorem avg_mem (hy : y ∈ b.dom) (hη : ‖η‖ ≤ b.radius) {s} (hs : s ∈ uIcc 0 1) :
    y + η * s ∈ b.dom :=
  b.add_mem_radius hy ((norm_shorter η hs).trans hη)

theorem avg_ni (f : E) (hx : x ∈ a.dom) (hy : y ∈ b.dom) (hη : ‖η‖ ≤ b.radius) :
    NearlyInternalOn (fun s => f (x, y + η * s)) (uIcc 0 1) :=
  (b.ni_line f hx).comp (.add (.const y) (.mul (.const η) .id))
    (fun _ => b.avg_mem hy hη)

private def shift (hη : ‖η‖ ≤ b.radius) : TrigonometricField.Convolution (a.prod b.tile) where
  hi := 1
  weight _ := 1
  le_on _ _ := norm_one.le
  shift t := (0, η * t)
  ni_weight := .const _
  ni_shift := (NearlyInternalOn.const _).prod ((NearlyInternalOn.const _).mul .id)
  mem ht _ hx := ⟨by simpa using hx.1, b.avg_mem hx.2 hη ht⟩

/-- Average over one cell. -/
@[no_expose] def avg (η : 𝓡) : E →L[𝓒] E :=
  if h : ‖η‖ ≤ b.radius then (b.shift h).run else 0

theorem avg_apply (hη : ‖η‖ ≤ b.radius) (f : E) (hx : x ∈ a.dom) (hy : y ∈ b.dom) :
    b.avg η f (x, y) = intervalIntegral 0 1 (fun s => f (x, y + η * s)) := by
  rw [avg, dite_eq_left hη, (b.shift hη).run_apply f (x := (x, y)) ⟨hx, hy⟩]
  simp only [shift, one_mul, Prod.mk_add_mk, add_zero]

theorem avg_pd (hη : ‖η‖ ≤ b.radius) (v : X × 𝓡) (f : E) :
    b.avg η (TrigonometricField.pd v f) = TrigonometricField.pd v (b.avg η f) := by
  rw [avg, dite_eq_left hη, TrigonometricField.Convolution.pd_run]

private theorem avg_star (hη : ‖η‖ ≤ b.radius) (f : E) :
    b.avg η (star f) = star (b.avg η f) := by
  rw [avg, dite_eq_left hη]
  exact (b.shift hη).run_star f (fun _ _ => star_one _)

/-! ## Inverting the average -/

theorem norm_diff (f : TrigonometricField b.tile) (hy : y ∈ b.dom) (hη : ‖η‖ ≤ b.radius) :
    ‖f (y + η) - f y‖ ≤ ‖η‖ / b.radius * ‖f‖ := by
  have h := f.reg.lip_of_cjet b.isOpen_dom
    (fun _ ht => b.ordConnected.convex.add_smul_sub_mem hy (b.add_mem_radius hy hη) ht)
    b.radius_pos (fun _ hz => by rw [← um_box_eq]; exact f.jet hz)
  rw [add_sub_cancel_left, ← mul_div_assoc, ← div_mul_eq_mul_div] at h
  exact h

theorem norm_avg_sub_lslice (hη : ‖η‖ ≤ b.radius) (f : E) (hx : x ∈ a.dom) :
    ‖TrigonometricField.lslice x (b.avg η f - f)‖ ≤
      ‖η‖ / b.radius * ‖TrigonometricField.lslice x f‖ := by
  refine TrigonometricField.norm_le (fun y hy => ?_)
  rw [TrigonometricField.lslice_apply _ hx hy, TrigonometricField.sub_apply, b.avg_apply hη _ hx hy]
  have he : intervalIntegral 0 1 (fun _ => f (x, y)) = f (x, y) := by
    rw [intervalIntegral_const, sub_zero, one_smul]
  have hn := b.avg_ni f hx hy hη
  have hc : NearlyInternalOn (fun _ => f (x, y)) (uIcc (0 : 𝓡) 1) := .const _
  rw [← he, ← intervalIntegral_sub hn hc]
  refine norm_intervalIntegral_le_unit (hn.sub hc) (fun s hs => ?_)
  have hs' := norm_shorter η hs
  have h := b.norm_diff (TrigonometricField.lslice x f) hy (hs'.trans hη)
  rw [TrigonometricField.lslice_apply f hx hy,
    TrigonometricField.lslice_apply f hx (b.avg_mem hy hη hs)] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hs' b.radius_pos.le) (norm_nonneg _))

theorem norm_avg_sub (hη : ‖η‖ ≤ b.radius) (f : E) :
    ‖b.avg η f - f‖ ≤ ‖η‖ / b.radius * ‖f‖ := by
  refine TrigonometricField.norm_le (fun ⟨x, y⟩ hz => ?_)
  rw [← TrigonometricField.lslice_apply _ hz.1 hz.2]
  exact ((TrigonometricField.norm_apply_le _ _).trans (b.norm_avg_sub_lslice hη f hz.1)).trans
    (mul_le_mul_of_nonneg_left (TrigonometricField.norm_lslice_le f x)
      (div_nonneg (norm_nonneg _) b.radius_pos.le))

/-- Density with Euler–Maclaurin correction. The forward averaging
operator is a strict perturbation of identity (estimate above), so this
is an honest inverse if the stride is smaller than the cap. -/
@[no_expose] def em (η : 𝓡) : E →L[𝓒] E :=
  Ring.inverse (b.avg η)

private theorem ratio_nonneg : 0 ≤ ‖η‖ / b.radius :=
  div_nonneg (norm_nonneg _) b.radius_pos.le

private theorem ratio (hη : ‖η‖ < b.radius) : ‖η‖ / b.radius < 1 :=
  (div_lt_one b.radius_pos).mpr hη

private theorem avg_unit (hη : ‖η‖ < b.radius) : IsUnit (b.avg (a := a) η) := by
  have h := (b.avg (a := a) η - 1).opNorm_le_bound b.ratio_nonneg (b.norm_avg_sub hη.le)
  rw [norm_sub_rev] at h
  simpa using isUnit_one_sub_of_norm_lt_one (h.trans_lt (b.ratio hη))

theorem avg_em (hη : ‖η‖ < b.radius) (f : E) :
    b.avg η (b.em η f) = f :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel _ (b.avg_unit hη)) f

theorem em_avg (hη : ‖η‖ < b.radius) (f : E) :
    b.em η (b.avg η f) = f :=
  DFunLike.congr_fun (Ring.inverse_mul_cancel _ (b.avg_unit hη)) f

theorem avg_injective (hη : ‖η‖ < b.radius) : Function.Injective (b.avg (a := a) η) :=
  Function.LeftInverse.injective (b.em_avg hη)

theorem em_pd (hη : ‖η‖ < b.radius) (v : X × 𝓡) (f : E) :
    b.em η (TrigonometricField.pd v f) = TrigonometricField.pd v (b.em η f) := by
  apply b.avg_injective hη
  rw [b.avg_pd hη.le, b.avg_em hη, b.avg_em hη]

theorem em_star (hη : ‖η‖ < b.radius) (f : E) :
    b.em η (star f) = star (b.em η f) := by
  apply b.avg_injective hη
  rw [b.avg_star hη.le, b.avg_em hη, b.avg_em hη]

section
variable (f : TrigonometricField (a.prod b.tile))
  (hx : x ∈ a.dom) {R : ℝ} (hf : ∀ y ∈ b.dom, ‖f (x, y)‖ ≤ R)
include hx hf

theorem point_em_sub (hη : ‖η‖ < b.radius) (hy : y ∈ b.dom) :
    ‖b.em η f (x, y) - f (x, y)‖ ≤ ‖η‖ / b.radius * R := by
  have hf' : ‖TrigonometricField.lslice x f‖ ≤ R :=
    TrigonometricField.norm_le fun y
      hy => by rw [TrigonometricField.lslice_apply f hx hy]; exact hf y hy
  have h := b.norm_avg_sub_lslice hη.le (b.em η f) hx
  rw [b.avg_em hη, map_sub] at h
  rw [← um_eq_rel (b.ratio hη) h] at h
  rw [norm_sub_rev, ← TrigonometricField.lslice_apply
    f hx hy, ← TrigonometricField.lslice_apply _ hx hy,
    ← TrigonometricField.sub_apply]
  exact (TrigonometricField.norm_apply_le ..).trans
    (h.trans (mul_le_mul_of_nonneg_left hf' b.ratio_nonneg))

theorem point_em (hη : ‖η‖ < b.radius) (hy : y ∈ b.dom) :
    ‖b.em η f (x, y)‖ ≤ R :=
  um_pass ((b.point_em_sub f hx hf hη hy).trans
    (mul_le_of_le_one_left ((norm_nonneg _).trans (hf y hy)) (b.ratio hη).le)) (hf y hy)
end

theorem norm_em_sub (hη : ‖η‖ < b.radius) (f : E) :
    ‖b.em η f - f‖ ≤ ‖η‖ / b.radius * ‖f‖ :=
  TrigonometricField.norm_le fun _ h => b.point_em_sub f h.1 (fun _ _ => f.norm_apply_le _) hη h.2

theorem norm_em (hη : ‖η‖ < b.radius) (f : E) : ‖b.em η f‖ = ‖f‖ :=
  um_eq_rel (b.ratio hη) (b.norm_em_sub hη f)

section
variable {X' : Type} {X₀' : ℕ → Type}
  [Model X' X₀'] [NormedAddCommGroup X'] [NormedSpace 𝓡 X']
  {a' : Tile X'} {x' : X'}

/-- Averaging is vertical: it commutes with substituting a fixed base point. -/
private theorem avg_slice (hη : ‖η‖ ≤ b.radius)
    (f : TrigonometricField (a.prod b.tile)) (hx : x ∈ a.dom) :
    b.avg η (TrigonometricField.snd (a := a') (TrigonometricField.lslice x f)) =
      TrigonometricField.snd (TrigonometricField.lslice x (b.avg η f)) := by
  refine TrigonometricField.ext ?_
  rintro ⟨p, y⟩ h
  rw [TrigonometricField.snd_apply _ h,
    TrigonometricField.lslice_apply _ hx h.2, avg_apply b hη _ h.1 h.2,
    avg_apply b hη _ hx h.2]
  exact intervalIntegral_congr fun s hs => by
    have hy := b.avg_mem h.2 hη hs
    have e : (p, y + η * s) ∈ (a'.prod b.tile).dom := ⟨h.1, hy⟩
    rw [TrigonometricField.snd_apply _ e, TrigonometricField.lslice_apply _ hx hy]

theorem em_congr (hη : ‖η‖ < b.radius)
    (hx : x ∈ a.dom) (hx' : x' ∈ a'.dom)
    {f : TrigonometricField (a.prod b.tile)} {g : TrigonometricField (a'.prod b.tile)}
    (h : ∀ y ∈ b.dom, f (x, y) = g (x', y)) :
    ∀ y ∈ b.dom, b.em η f (x, y) = b.em η g (x', y) := by
  have hs : TrigonometricField.lslice x f = TrigonometricField.lslice x' g :=
    TrigonometricField.ext fun y hy => by rw [TrigonometricField.lslice_apply _ hx hy,
      TrigonometricField.lslice_apply _ hx' hy, h y hy]
  have eq : TrigonometricField.snd (a := a) (TrigonometricField.lslice x (b.em η f)) =
      TrigonometricField.snd (TrigonometricField.lslice x' (b.em η g)) := by
    apply avg_injective b hη
    rw [avg_slice b hη.le _ hx, avg_slice b hη.le _ hx',
      avg_em b hη, avg_em b hη, hs]
  apply_fun TrigonometricField.lslice x at eq
  rw [TrigonometricField.lslice_snd, TrigonometricField.lslice_snd] at eq
  intro y hy
  rw [← TrigonometricField.lslice_apply _ hx hy, ← TrigonometricField.lslice_apply _ hx' hy, eq]

end

/-! ## Products and boundary identities -/

variable (f : TrigonometricField (a.prod b.tile)) (g : TrigonometricField a) {l r : 𝓡}

theorem integ_mul_fst (l r : 𝓡) :
    b.integ l r (f * TrigonometricField.fst g) = b.integ l r f * g := by
  refine TrigonometricField.ext fun x hx => ?_
  rw [TrigonometricField.mul_apply, b.integ_apply' _ _ _ hx, b.integ_apply' _ _ _ hx]
  have hl := b.tile.clip_mem l
  have hr := b.tile.clip_mem r
  refine (b.intervalIntegral_agree ?_ hl hr).trans
    (intervalIntegral_mul_const (b.ni_interval f hx hl hr) (g x))
  intro z hz
  simp only [TrigonometricField.mul_apply]
  rw [TrigonometricField.fst_apply g (b := b.tile) (x := (x, z)) ⟨hx, hz⟩]

theorem integ_one (hl : l ∈ b.dom) (hr : r ∈ b.dom) :
    b.integ l r 1 = (r - l) • (1 : TrigonometricField a) := by
  refine TrigonometricField.ext (fun x h => ?_)
  simp only [b.integ_apply _ hl hr h, TrigonometricField.smul_apply,
    TrigonometricField.one_apply, intervalIntegral_const]

theorem integ_vertical (hl : l ∈ b.dom) (hr : r ∈ b.dom) :
    b.integ l r (TrigonometricField.pd (0, 1) f) =
      TrigonometricField.slice r f - TrigonometricField.slice l f := by
  rw [b.integ_stripe hl hr]
  exact TrigonometricField.stripe_pd _ f

theorem slice_prim {y} (hy : y ∈ b.dom) :
    TrigonometricField.slice y (b.prim f) = b.integ b.lo y f := by
  refine TrigonometricField.ext (fun x hx => ?_)
  rw [TrigonometricField.slice_apply _ hy hx, b.prim_apply f hx hy, b.integ_apply _ b.lo_mem hy hx]

theorem slice_prim_self : TrigonometricField.slice b.lo (b.prim f) = 0 := by
  refine TrigonometricField.ext (fun x hx => ?_)
  rw [TrigonometricField.slice_apply _ b.lo_mem hx, b.prim_apply f hx b.lo_mem, intervalIntegral_same]
  rfl

theorem prim_mul_fst :
    b.prim (f * TrigonometricField.fst g) = b.prim f * TrigonometricField.fst g :=
  TrigonometricField.ext_slice fun y hy => by
    rw [TrigonometricField.slice_mul, b.slice_prim _ hy,
      b.slice_prim _ hy, b.integ_mul_fst, TrigonometricField.slice_fst]

theorem slice_upper {y} (hy : y ∈ b.dom) :
    TrigonometricField.slice y (b.upper f) = b.integ y b.hi f := by
  refine TrigonometricField.ext (fun x hx => ?_)
  rw [TrigonometricField.slice_apply _ hy hx, b.upper_apply f hx hy, b.integ_apply _ hy b.hi_mem hx]

theorem slice_upper_self : TrigonometricField.slice b.hi (b.upper f) = 0 := by
  refine TrigonometricField.ext (fun x hx => ?_)
  rw [TrigonometricField.slice_apply _ b.hi_mem hx,
    b.upper_apply f hx b.hi_mem, intervalIntegral_same]
  rfl

/-! ## Differences and periodicity -/

theorem const_of_pd (hx : x ∈ a.dom) (h : ∀ y ∈ b.dom, TrigonometricField.pd (0, 1) f (x, y) = 0)
    (hl : l ∈ b.dom) (hr : r ∈ b.dom) : f (x, l) = f (x, r) := by
  symm
  rw [← sub_eq_zero, ← TrigonometricField.slice_apply
    f hr hx, ← TrigonometricField.slice_apply f hl hx,
    ← TrigonometricField.sub_apply, ← b.integ_vertical _ hl hr, b.integ_apply _ hl hr hx]
  exact (b.intervalIntegral_agree h hl hr).trans ((intervalIntegral_const _ _ 0).trans (smul_zero _))

theorem avg_pd_slope (hη : ‖η‖ < b.radius) (hx : x ∈ a.dom) (hy : y ∈ b.dom) :
    f (x, y + η) - f (x, y) = η • b.avg η (TrigonometricField.pd (0, 1) f) (x, y) := by
  have hy' := b.add_mem_radius hy hη.le
  conv_lhs =>
    rw [← TrigonometricField.slice_apply f hy' hx, ← TrigonometricField.slice_apply f hy hx,
      ← TrigonometricField.sub_apply, ← b.integ_vertical f hy hy']
  rw [b.integ_apply _ hy hy' hx, b.avg_apply hη.le _ hx hy,
    intervalIntegral_unit (b.ni_interval _ hx hy hy'), add_sub_cancel_left]
  simp only [mul_comm η]

/-- Euler-Maclaurin primitive has the required increments exactly. -/
theorem prim_em_step (hη : ‖η‖ < b.radius) (f : E) (hx : x ∈ a.dom) (hy : y ∈ b.dom) :
    b.prim (b.em η f) (x, y + η) - b.prim (b.em η f) (x, y) = η • f (x, y) := by
  rw [b.avg_pd_slope _ hη hx hy, pd_prim, b.avg_em hη]

/-- Uniqueness on a fiber given increments and initial value:
invariance under a short step implies constancy. -/
theorem periodic_const (hη : ‖η‖ < b.radius) (hn : η ≠ 0) (hx : x ∈ a.dom)
    (h : ∀ y ∈ b.dom, f (x, y + η) = f (x, y)) :
    ∀ {l r}, l ∈ b.dom → r ∈ b.dom → f (x, l) = f (x, r) := by
  have h0 (y) (hy : y ∈ b.dom) : ‖b.avg η (TrigonometricField.pd (0, 1) f) (x, y)‖ ≤ 0 := by
    rw [norm_le_zero_iff, ← smul_eq_zero_iff_right hn,
      ← b.avg_pd_slope _ hη hx hy, h y hy, sub_self]
  refine fun {l r} => b.const_of_pd _ hx fun y hy => ?_
  rw [← norm_le_zero_iff, ← b.em_avg hη (TrigonometricField.pd _ f)]
  exact b.point_em _ hx h0 hη hy

theorem slice_prim_em_step (hη : ‖η‖ < b.radius) {y} (hy : y ∈ b.dom) :
    TrigonometricField.slice (y + η) (b.prim (b.em η f)) -
      TrigonometricField.slice y (b.prim (b.em η f)) =
      η • TrigonometricField.slice y f := by
  refine TrigonometricField.ext (fun x hx => ?_)
  simp only [TrigonometricField.sub_apply, TrigonometricField.smul_apply,
    TrigonometricField.slice_apply (b := b.tile) _ hy hx,
    TrigonometricField.slice_apply (b := b.tile) _ (b.add_mem_radius hy hη.le) hx]
  exact b.prim_em_step hη f hx hy

end Band
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
