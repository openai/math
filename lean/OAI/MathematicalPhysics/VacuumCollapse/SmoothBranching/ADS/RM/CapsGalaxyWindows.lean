module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoAlgebra

/-!
# Windows, geometry and cutoffs

Part of the interface assembled in Galaxy.API (`[GalaxyAPI]`). See Galaxy.Defs.
Introduces unions `quilt` (compact) and `mosaic` (bandlimited),
then gives:

* elementary operations on windows, packaged via `Shutter`, `NarrowShutter`;
* analytic facts: partition of unity, smooth estimates and rapid decay,
  narrow frequency shifts, etc.;
* galaxy geometry;
* after diagonalization (`BrightSky`), very small tails for bandlimited windows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra MeasureTheory
open scoped ContDiff

/-! ## Unions -/

section
variable [Period] {I : Type}

def quiltFn (s : Finset Pane) (t : ℝ) : ℝ := ∑ i ∈ s, tileFn i t
def quilt (s : Finset Pane) : COp I I := scalarOp fun x => quiltFn s x.1

def mosaicFn (s : Finset Pane) (t : ℝ) : ℝ := ∑ i ∈ s, paneFn i t
def mosaic (s : Finset Pane) : COp I I := scalarOp fun x => mosaicFn s x.1

end

/-! ## Common window properties -/

/-- Multiplication by a smooth window: `X` at any fiber type
is the operator for the function `f`. -/
structure Shutter [Period] (f : ℝ → ℝ) (X : ∀ I, COp I I) : Prop where
  periodic : Function.Periodic f Period.len
  smooth : ContDiff ℝ ∞ f
  bound (t : ℝ) : |f t| ≤ 1
  eq_scalar {I : Type} : X I = scalarOp (fun x => f x.1)

/-- Also shifts temporal frequency by at most 10⁻⁷. -/
structure NarrowShutter [Period] (f : ℝ → ℝ) (X : ∀ I, COp I I)
    : Prop extends Shutter f X where
  band {I : Type} [Fintype I] {p q} (h : (X I).get q p ≠ 0) :
    |tau q.1.1 - tau p.1.1| ≤ 1e-7 ∧ q.1.2 = p.1.2 ∧ q.2 = p.2

class StarFacts.Shutters : Prop where
  per [Period] {f X} (h : Shutter f X) : Per (fun x => (f x.1 : ℂ))
  memLp [Period] {f X} (h : Shutter f X) {p} : MemLp (fun x => (f x.1 : ℂ)) p cylVol
  dag [Period] {f X} (h : Shutter f X) {I} : (X I)† = X I
  mbd [Period] {f X} (h : Shutter f X) {I} [Fintype I] : MBd 1 1 (X I) 1
  barMat_eq [Period] {f X} (h : Shutter f X) {I} [Fintype I] : barMat (X I) = X I
  spatial [Period] {f X} (h : Shutter f X) {I J} [Fintype I] [Fintype J] (T : SOp I J) :
    fiberOp (fun _ => T) ⊚ X I = X J ⊚ fiberOp (fun _ => T)
  comm [Period] {f X} (h : Shutter f X) {g Y} (j : Shutter g Y) {I} [Fintype I] :
    X I ⊚ Y I = Y I ⊚ X I
  full_maps [Period] {f X} (h : Shutter f X) {I} [Fintype I] (s) :
    MMaps (full s) (full s) (X I)
  temp_maps [Period] {f X} (h : Shutter f X) {I} [Fintype I] (s) :
    MMaps (temp s) (temp s) (X I)

  rowFin [Period] {f X} (h : NarrowShutter f X) {I} [Fintype I] : (X I).RowFin
  colFin [Period] {f X} (h : NarrowShutter f X) {I} [Fintype I] : (X I).ColFin
  ap_band [Period] {f X} (h : NarrowShutter f X) {I} [Fintype I]
      {x} {q} (hx : X I x q ≠ 0) :
    ∃ l : ℤ, |tau q.1.1 - tau l| ≤ 1e-7 ∧ x ((l,q.1.2),q.2) ≠ 0
  fiber [Period] {f X} (h : NarrowShutter f X) (k : ℤ) :
    ∃ (s : Finset ℤ) (c : ℤ → ℂ), (∀ l ∈ s, |tau k - tau l| ≤ 1e-7) ∧
      ∀ {I} [Fintype I] (x), RM.fiber k (X I x) = ∑ l ∈ s, c l • RM.fiber l x

namespace Shutter
export StarFacts.Shutters (per memLp dag mbd barMat_eq spatial comm full_maps temp_maps)
end Shutter

namespace NarrowShutter
export StarFacts.Shutters (rowFin colFin ap_band fiber)
end NarrowShutter

/-! ## The window partitions -/

class StarFacts.Partitions : Prop where
  window_shutter [Period] (i) : Shutter (window i) (fun _ => windowOp i)
  tile_shutter [Period] (i) : Shutter (tileFn i) (fun _ => tile i)
  film_narrow [Period] (i) : NarrowShutter (filmFn i) (fun _ => film i)
  pane_narrow [Period] (i) : NarrowShutter (paneFn i) (fun _ => pane i)
  tileFn_nonneg [Period] (i t) : 0 ≤ tileFn i t
  paneFn_nonneg [Period] (i t) : 0 ≤ paneFn i t
  sum_paneFn [Period] (t) : ∑ i, paneFn i t = 1
  sum_pane [Period] {I} : ∑ i, pane (I := I) i = 1
  sum_tile [Period] {I} : ∑ i, tile (I := I) i = 1
  film_sq [Period] {I} [Fintype I] (i) : film (I := I) i ⊚ film i = pane i
  windowOp_sq [Period] {I} [Fintype I] (i) : windowOp (I := I) i ⊚ windowOp i = tile i

  filmFn_decay (n k : ℕ) : ∃ C : ℝ, ∀ [Period] (i) (t),
    (1 + arc t (mark i)) ^ n * |iteratedDeriv k (filmFn i) t| ≤ C
  paneFn_decay (n k : ℕ) : ∃ C : ℝ, ∀ [Period] (i) (t),
    (1 + arc t (mark i)) ^ n * |iteratedDeriv k (paneFn i) t| ≤ C
  paneFn_lower : ∃ c > 0, ∀ [Period] {i} {t}, arc t (mark i) ≤ 1 → c ≤ paneFn i t
  paneFn_shift [Period] (i j t) : paneFn i (t + (mark i - mark j)) = paneFn j t
  integral_paneFn [Period] (i s) :
    (∫ t in Set.Ioc s (s + Period.len), paneFn i t) = paneStep

  tileFn_zero [Period] {i} {t} (h : 3 / 4 ≤ arc t (mark i)) : tileFn i t = 0
  tile_disjoint [Period] {I} [Fintype I] {i j} (h : 3 / 2 ≤ arc (mark i) (mark j)) :
    tile (I := I) i ⊚ tile j = 0

export StarFacts.Partitions
  (window_shutter tile_shutter film_narrow pane_narrow tileFn_nonneg paneFn_nonneg
   sum_paneFn sum_pane sum_tile film_sq windowOp_sq filmFn_decay paneFn_decay paneFn_lower
   paneFn_shift integral_paneFn tileFn_zero tile_disjoint)

class StarFacts.Unions : Prop where
  quilt_shutter [Period] (s) : Shutter (quiltFn s) (fun _ => quilt s)
  quiltFn_nonneg [Period] (s t) : 0 ≤ quiltFn s t
  quiltFn_est (k : ℕ) : ∃ C : ℝ, ∀ [Period] (s) (t), |iteratedDeriv k (quiltFn s) t| ≤ C
  quiltFn_zero [Period] {s} {t}
    (h : ∀ i, arc t (mark i) < 1 → i ∉ s) : quiltFn s t = 0
  quiltFn_one [Period] {s} {t}
    (h : ∀ i, arc t (mark i) < 1 → i ∈ s) : quiltFn s t = 1
  quilt_sum [Period] {I} (s) : quilt (I := I) s = ∑ i ∈ s, tile i
  quilt_compl [Period] {I} (s) : quilt (I := I) sᶜ = 1 - quilt s

  mosaic_narrow [Period] (s) : NarrowShutter (mosaicFn s) (fun _ => mosaic s)
  mosaicFn_nonneg [Period] (s t) : 0 ≤ mosaicFn s t
  mosaicFn_est (k : ℕ) : ∃ C : ℝ, ∀ [Period] (s) (t), |iteratedDeriv k (mosaicFn s) t| ≤ C
  mosaic_sum [Period] {I} (s) : mosaic (I := I) s = ∑ i ∈ s, pane i
  mosaic_compl [Period] {I} (s) : mosaic (I := I) sᶜ = 1 - mosaic s

export StarFacts.Unions (quilt_shutter quiltFn_nonneg quiltFn_est quiltFn_zero quiltFn_one
  quilt_sum quilt_compl mosaic_narrow mosaicFn_nonneg mosaicFn_est mosaic_sum mosaic_compl)

class StarFacts.WideOps : Prop where
  mem_wideSet [Request] [Design] [Moment] (i j) :
    j ∈ wideSet i ↔ arc (mark i) (mark j) ≤ d⁻¹
  Wide_narrow [Request] [Design] [Moment] (i) :
    NarrowShutter (WideFn i) (fun _ => Wide i)
  WideFn_nonneg [Request] [Design] [Moment] (i t) : 0 ≤ WideFn i t
  WideFn_est (k : ℕ) : ∃ C : ℝ, ∀ [Request] [Design] [Moment] (i t),
    |iteratedDeriv k (WideFn i) t| ≤ C
  Wide_sum [Request] [Design] [Moment] {I} (i) :
    Wide (I := I) i = ∑ j ∈ wideSet i, pane j

export StarFacts.WideOps (mem_wideSet Wide_narrow WideFn_nonneg WideFn_est Wide_sum)

/-! ## Uniform smoothness -/

class StarFacts.Uniform : Prop where
  coeff_window [HPeriod] (b) (i : [UIdx] → Pane) :
    Coeff b 1 (fun x => (window i x.1 : ℂ))
  coeff_tileFn [HPeriod] (b) (i : [UIdx] → Pane) :
    Coeff b 1 (fun x => (tileFn i x.1 : ℂ))
  coeff_filmFn [HPeriod] (b) (i : [UIdx] → Pane) :
    Coeff b 1 (fun x => (filmFn i x.1 : ℂ))
  coeff_paneFn [HPeriod] (b) (i : [UIdx] → Pane) :
    Coeff b 1 (fun x => (paneFn i x.1 : ℂ))
  coeff_quiltFn [HPeriod] (b) (s : [UIdx] → Finset Pane) :
    Coeff b 1 (fun x => (quiltFn s x.1 : ℂ))
  coeff_mosaicFn [HPeriod] (b) (s : [UIdx] → Finset Pane) :
    Coeff b 1 (fun x => (mosaicFn s x.1 : ℂ))
  coeff_WideFn [Request] [Design] [Scene] (b) (i : HPane) :
    Coeff b 1 (fun x => (WideFn i x.1 : ℂ))

  smooth_windowOp [HPeriod] {I} [Fintype I] (b) (i : [UIdx] → Pane) :
    Smooth b 1 0 (windowOp (I := I) i)
  smooth_tile [HPeriod] {I} [Fintype I] (b) (i : [UIdx] → Pane) :
    Smooth b 1 0 (tile (I := I) i)
  smooth_film [HPeriod] {I} [Fintype I] (b) (i : [UIdx] → Pane) :
    Smooth b 1 0 (film (I := I) i)
  smooth_pane [HPeriod] {I} [Fintype I] (b) (i : [UIdx] → Pane) :
    Smooth b 1 0 (pane (I := I) i)
  smooth_quilt [HPeriod] {I} [Fintype I] (b) (s : [UIdx] → Finset Pane) :
    Smooth b 1 0 (quilt (I := I) s)
  smooth_mosaic [HPeriod] {I} [Fintype I] (b) (s : [UIdx] → Finset Pane) :
    Smooth b 1 0 (mosaic (I := I) s)
  smooth_Wide [Request] [Design] [Scene] {I} [Fintype I] (b) (i : HPane) :
    Smooth b 1 0 (Wide (I := I) i)

export StarFacts.Uniform
  (coeff_window coeff_tileFn coeff_filmFn coeff_paneFn coeff_quiltFn coeff_mosaicFn
   coeff_WideFn smooth_windowOp smooth_tile smooth_film smooth_pane smooth_quilt
   smooth_mosaic smooth_Wide)

/-! ## Elementary geometry -/

section

variable [Request] [Design] [Scene] {i j k : HPane}
variable {s t u r : Hy ℝ}

open Filter

theorem arc_tri_bound (s t u : Hy ℝ) : arc s u ≲ arc s t + arc t u :=
  .of_le (.of_forall (arc_nonneg ..)) (.of_forall (arc_triangle ..))

@[refl] theorem Galaxy.refl (i : HPane) : Galaxy i i := by
  simp only [Galaxy, arc_self]
  exact Bound.zero

@[refl] theorem Halo.refl (i : HPane) : Halo i i := by
  simp only [Halo, arc_self]
  exact Bound.zero

theorem Galaxy.rfl : Galaxy i i := .refl _
theorem Halo.rfl : Halo i i := .refl _

theorem Galaxy.symm (h : Galaxy i j) : Galaxy j i :=
  (Bound.of_ev_eq (.of_forall (arc_comm (mark j) (mark i)))).trans h

theorem Halo.symm (h : Halo i j) : Halo j i :=
  (Bound.of_ev_eq (.of_forall (arc_comm (mark j) (mark i)))).trans h

theorem Galaxy.trans (h : Galaxy i j) (g : Galaxy j k) : Galaxy i k :=
  (arc_tri_bound ..).trans (Bound.add h g)

theorem Halo.trans (h : Halo i j) (g : Halo j k) : Halo i k :=
  (arc_tri_bound ..).trans (Bound.add h g)

theorem win_pow {a b : ℝ} (h : a < b) : d ^ b ≺ d ^ a := by
  rintro ⟨C, hp, he⟩
  have ev := log_infinite ((Real.log C + 1) / (b-a))
  obtain ⟨i, h₁, h₂⟩ := (ev.and he).exists_point
  rw [abs_of_pos (Real.rpow_pos_of_pos d_pos _), abs_of_pos (Real.rpow_pos_of_pos d_pos _)] at h₂
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos d_pos _) h₂
  rw [Real.log_mul hp.ne' (Real.rpow_pos_of_pos d_pos _).ne',
    Real.log_rpow d_pos, Real.log_rpow d_pos] at hlog
  linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp h₁, hlog]

theorem Galaxy.halo (h : Galaxy i j) : Halo i j :=
  Bound.trans h (win_pow (by norm_num : (-2 : ℝ) < -0.5)).bound

theorem Galaxy.wide (h : Galaxy i j) : Ev (j ∈ wideSet i) := by
  have hp : d ^ (-0.5 : ℝ) ≺ d⁻¹ := by
    simpa only [Real.rpow_neg_one] using win_pow (by norm_num : (-1 : ℝ) < -0.5)
  filter_upwards [(Bound.trans_strict h hp).lt] with k hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (le_abs_self _).trans (hk.le.trans (abs_of_pos (inv_pos.mpr d_pos)).le)⟩

theorem halo_of_wide (h : Ev (j ∈ wideSet i)) : Halo i j := by
  have hp : d⁻¹ ≺ d ^ (-2 : ℝ) := by
    simpa only [Real.rpow_neg_one] using win_pow (by norm_num : (-2 : ℝ) < -1)
  apply Bound.trans _ hp.bound
  apply Bound.of_le (.of_forall (arc_nonneg ..))
  exact h.mono fun g => (Finset.mem_filter.mp g).2

theorem FarArc.symm (h : FarArc s t) : FarArc t s := by
  obtain ⟨ε, hp, he⟩ := h
  exact ⟨ε, hp, he.mono fun j => j.trans_eq (arc_comm ..)⟩

theorem farArc_of_bound {ε : ℝ} (hp : 0 < ε) (h : d ^ (-ε) ≲ arc s t) : FarArc s t := by
  have j := (win_pow (by linarith only [hp] : -ε < -(ε/2))).trans_bound h
  exact ⟨ε/2, half_pos hp, j.lt.mono fun hi =>
    (le_abs_self _).trans (hi.le.trans (abs_of_nonneg (arc_nonneg ..)).le)⟩

theorem FarArc.large (h : FarArc s t) (C : ℝ) : Ev (C < arc s t) := by
  obtain ⟨ε, hp, he⟩ := h
  have j : 1 ≺ d ^ (-ε) := by simpa only [Real.rpow_zero] using win_pow (neg_neg_of_pos hp)
  have k := (Bound.const C).trans_strict (j.trans_bound
      (Bound.of_le (.of_forall (Real.rpow_pos_of_pos d_pos _).le) he))
  exact k.lt.mono fun hi => (le_abs_self _).trans_lt (hi.trans_le (abs_of_nonneg (arc_nonneg ..)).le)

theorem FarArc.mono (h : FarArc s t) (g : arc s t ≲ arc u r) : FarArc u r := by
  obtain ⟨_, hp, he⟩ := h
  apply farArc_of_bound hp
  exact (Bound.of_le (.of_forall (Real.rpow_pos_of_pos d_pos _).le) he).trans g

theorem FarArc.split (h : FarArc s t) (u : Hy ℝ) : FarArc s u ∨ FarArc u t := by
  rcases bound_total (arc s u) (arc u t) with a | b
  · exact .inr (h.mono ((arc_tri_bound ..).trans (a.add .rfl)))
  · exact .inl (h.mono ((arc_tri_bound ..).trans (Bound.add .rfl b)))

theorem Distant.symm (h : Distant i j) : Distant j i := FarArc.symm h

theorem Distant.split (h : Distant i j) (k : HPane) : Distant i k ∨ Distant k j := FarArc.split h _

theorem Distant.large (h : Distant i j) (C : ℝ) : Ev (C < arc (mark i) (mark j)) :=
  FarArc.large h C

theorem distant_of_not_galaxy (h : ¬ Galaxy i j) : Distant i j :=
  farArc_of_bound (by norm_num : (0 : ℝ) < 0.5)
    ((bound_total ..).resolve_right h)

theorem distant_of_not_halo (h : ¬ Halo i j) : Distant i j :=
  distant_of_not_galaxy fun g => h g.halo

end

class StarFacts.Scales : Prop where
  paneCount_coarse [Request] [Design] [Scene] : Nat.cast paneCount ≲[coarse] 1
  paneCount_faint [Request] [Design] [Scene] [Sparse] : Nat.cast paneCount ≲[faint] 1

export StarFacts.Scales (paneCount_coarse paneCount_faint)

/-! ## Tails -/

/-- Very rapid tails for windows, ensured when passing to the diagonal.
Mere Schwartz bounds in arc wouldn't suffice, because
`m` can be smaller than any standard power of `d`. -/
class BrightSky [Request] [Design] [Scene] : Prop where
  filmFn_tail (k : ℕ) {i : HPane} {t : Hy ℝ} (h : FarArc t (mark i)) :
    iteratedDeriv k (filmFn i) t ≺[coarse] 1
  paneFn_tail (k : ℕ) {i : HPane} {t : Hy ℝ} (h : FarArc t (mark i)) :
    iteratedDeriv k (paneFn i) t ≺[coarse] 1

export BrightSky (filmFn_tail paneFn_tail)

class StarFacts.Tails : Prop where
  mosaicFn_tail [Request] [Design] [Scene] [BrightSky] (k : ℕ)
    (s : [UIdx] → Finset Pane) {t : Hy ℝ}
    (h : ∀ i : HPane, Ev (i ∈ s) → FarArc t (mark i)) :
    iteratedDeriv k (mosaicFn s) t ≺[coarse] 1
  mosaicFn_center [Request] [Design] [Scene] [BrightSky] (k : ℕ)
    (s : [UIdx] → Finset Pane) {t : Hy ℝ}
    (h : ∀ i : HPane, Ev (i ∉ s) → FarArc t (mark i)) :
    iteratedDeriv k (1 - mosaicFn s) t ≺[coarse] 1
  WideFn_tail [Request] [Design] [Scene] [BrightSky] (k : ℕ)
    {i : HPane} {t : Hy ℝ} (h : Ev (2 * d⁻¹ ≤ arc t (mark i))) :
    iteratedDeriv k (WideFn i) t ≺[coarse] 1
  WideFn_center [Request] [Design] [Scene] [BrightSky] (k : ℕ)
    {i : HPane} {t : Hy ℝ} (h : Ev (arc t (mark i) ≤ d⁻¹ / 2)) :
    iteratedDeriv k (1 - WideFn i) t ≺[coarse] 1

export StarFacts.Tails (mosaicFn_tail mosaicFn_center WideFn_tail WideFn_center)

/-! ## Kernel bounds, also at other frequencies

Purely temporal smooth filter. At unit scale as in the bandlimited
windows, but we also need larger frequency radii.
-/

section
variable [Period] {I : Type}

def clipKernel (f : ℝ → ℂ) (r t : ℝ) : ℂ :=
  (∑' k, f (tau k / r) * tchar k t) / Period.len

def clipTime (f : ℝ → ℂ) (r : ℝ) : COp I I :=
  MatOp.diag fun p => f (tau p.1.1 / r)

end

class StarFacts.Kernel : Prop where
  clipKernel_decay {f : ℝ → ℂ} (hc : ContDiff ℝ ∞ f) (hf : HasCompactSupport f) (n : ℕ) :
    ∃ C : ℝ, ∀ [Period] {r : ℝ}, 1 ≤ r → ∀ t,
      (1 + r * arc t 0) ^ n * ‖clipKernel f r t‖ ≤ C * r
  clipKernel_mass {f : ℝ → ℂ} (hc : ContDiff ℝ ∞ f) (hf : HasCompactSupport f) (n : ℕ) :
    ∃ C : ℝ, ∀ [Period] {r : ℝ}, 1 ≤ r → ∀ t,
      (∫ s, (1 + r * arc t s) ^ n * ‖clipKernel f r (t - s)‖ ∂timeVol) ≤ C
  clipTime_rep [Period] {f : ℝ → ℂ} (hf : HasCompactSupport f) {r : ℝ} (hr : 1 ≤ r)
    {I : Type} [Fintype I] {u : CField I} {g} (hg : CRep u g) :
    CRep (clipTime f r u) (fun p =>
      ∫ s, clipKernel f r (p.1 - s) • g (s, p.2) ∂timeVol)
  clipTime_bound {f : ℝ → ℂ} (hc : ContDiff ℝ ∞ f) (hf : HasCompactSupport f) (n : ℕ) :
    ∃ C : ℝ, ∀ [Period] {r : ℝ}, 1 ≤ r →
      ∀ {I : Type} [Fintype I] {u : CField I} {g}, CRep u g →
      ∀ (t : ℝ) {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      (∀ᵐ p ∂cylVol, arc p.1 t ≤ 2 → ‖g p‖ ≤ A) →
      (∀ᵐ p ∂cylVol, ‖g p‖ ≤ B) →
      ∀ p : ESU, arc p.1 t ≤ 1 →
        ‖toFn (clipTime f r u) p‖ ≤ C * (A + B / r ^ n)

export StarFacts.Kernel (clipKernel_decay clipKernel_mass clipTime_rep clipTime_bound)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
