module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Stationary exterior wedge

The coordinates used for past exterior evolution and matching to the
prepared dispersive reference (CLK L4, W6).

Write `p=(Y,ζ)` with `ζ=Dθ`. Still use the double-null conformal scale
`y=Y/D`, optical `-log D`, but now choose the radius-label so `Y=1` on
the stationary bottom. Related to the earlier choice `ρ` (in
`Static`, isotropic radius on the bottom) by `D=ρ/F`.

Also pass to Cartesian coordinates `q=(T+s,rθ)`. Here

```
s = r+u,       u = retarded time = -2 Star D.
```

`r` equals `1/y-u/2` for small `Y`, corrected for larger `Y` so that
`s=0` on the bottom. Thus we can use a fixed cone as interface between
interior and exterior, even in the perturbed development; later
incoming-flow reparametrization near the interface will serve the dispersive
estimates, in particular gauge estimates in this chart.

`T` is a translation, eventually chosen to put the seam two units from
the standard light cone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Wedge

set_option autoImplicit false
@[expose] public section
noncomputable section

open Set Filter Topology Static.Raw
open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-- Cutoff zero up to `1/4`, one above `1/2`. -/
def χ : ℝ → ℝ := lat

/-- A margin constant; no quantitative threshold for the seam is needed. -/
def factor : ℝ :=
  let K := sSup ((fun t => |deriv χ t|) '' Icc (0:ℝ) 2)
  10^8 * (1 + |K|)^2

def base (m : ℝ) : ℝ := factor * m

def D (p : V 4) : ℝ := rad (sp p)

def cut (m : ℝ) : ℝ := -2 * star m (base m)

def End (m : ℝ) (ζ : V 3) : Prop := 0 ≤ m ∧ base m < rad ζ

def Zone (m : ℝ) (p : V 4) : Prop :=
  End m (sp p) ∧ p 0 ∈ Ioo (-(1/20)) (21/20)

/-- Retarded time. -/
def u (m : ℝ) (p : V 4) : ℝ := -2 * star m (D p)

def Dof (m u : ℝ) : ℝ :=
  Classical.epsilon fun d => 2*m < d ∧ -2 * star m d = u

/-- Construct a wedge point with given `u,y,θ`. -/
def w (m u y : ℝ) (θ : V 3) : V 4 :=
  tx (Dof m u * y) (Dof m u • θ)

/-- Ratio `ρ/D`, as a function of `2m/D`. -/
def ratio (z : ℝ) : ℝ :=
  let b := 1 + z * Real.log (1 - z) + entropy z
  let a := z + root z (2*b - entropy z - z)
  Static.isoRadius (z/2) a

/-- From D to ρ, with angles. -/
def mark (m : ℝ) (ζ : V 3) : V 3 :=
  ratio (2*m / rad ζ) • ζ

/-- From ρ to D. -/
def unmark (m : ℝ) (x : V 3) : V 3 :=
  (Static.F m x)⁻¹ • x

/-- Map to the `Static` chart: a multiple of the radius vector in spacetime. -/
def raw (m : ℝ) (p : V 4) : V 4 :=
  ratio (2*m / D p) • p

def rawInv (m : ℝ) (p : V 4) : V 4 :=
  (Static.F m (sp p))⁻¹ • p

/-- Reference DN metric in the wedge. -/
def h (m : ℝ) : V 4 → Mat 4 4 :=
  Coord.pullback (raw m) (Static.h m)

/-- Conformal areal radius. -/
def L (m : ℝ) (p : V 4) : ℝ := Static.L m (raw m p)

/-- Lapse with respect to `u,y` variables. -/
def f (m : ℝ) (p : V 4) : ℝ :=
  (1 - 2*m * Far.y p / L m p) / (1 - 2*m * Far.y p)

/-- Radius of outer Cartesian chart. -/
def r (m : ℝ) (p : V 4) : ℝ :=
  1 / Far.y p - u m p / 2 + χ (p 0) * (star m (D p) - D p)

/-- Time measured from bottom. -/
def s (m : ℝ) (p : V 4) : ℝ := r m p + u m p

def cart (m T : ℝ) (p : V 4) : V 4 :=
  tx (T + s m p) (r m p • dir (sp p))

def ret (T : ℝ) (q : V 4) : ℝ := q 0 - rad (sp q) - T

/-- Cartesian outer region of the halfspace. -/
def Outer (m T : ℝ) (q : V 4) : Prop :=
  0 ≤ m ∧ T ≤ q 0 ∧ ret T q < cut m

/-- Inverse outer chart on the image, including across the bottom. -/
def inv (m T : ℝ) (q : V 4) : V 4 :=
  Classical.epsilon fun p => Zone m p ∧ 0 < p 0 ∧ cart m T p = q

/-- Stationary physical exterior metric in the Cartesian chart. -/
def exterior (m T : ℝ) : V 4 → Mat 4 4 :=
  Coord.pullback (inv m T) (Far.phys (h m))

/-- Spatial relabeling to isotropic coordinates on outer part of Cartesian bottom. -/
def label (m : ℝ) (x : V 3) : V 3 :=
  mark m (Dof m (-(rad x)) • dir x)

/-- Far logarithmic coordinate at given retarded time. -/
def tA (m a : ℝ) : ℝ := -Real.log (Dof m a)

/-- Incoming reparametrization coefficient (`f` as a function of `u,y`). -/
def c (m a y : ℝ) : ℝ := f m (w m a y (Pi.single 0 1))

/-- Smooth time multiplier: `s` divided by `F -` the original `Y`. -/
def gain (m : ℝ) (p : V 4) : ℝ :=
  (1 / Far.y p -
    (star m (D p) - D p) * ((1 - χ (p 0)) / (1 - p 0))) /
      Static.F m (mark m (sp p))

/-! ### Basic properties -/

variable {m T : ℝ} {p : V 4} {ζ : V 3}

lemma factor_lower : 20000 ≤ factor := by
  let K := sSup ((fun t => |deriv χ t|) '' Icc (0:ℝ) 2)
  have h : 1 ≤ (1 + |K|)^2 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  change (20000:ℝ) ≤ 10^8 * (1 + |K|)^2
  linarith

lemma base_lower (hm : 0 ≤ m) : 20000 * m ≤ base m :=
  mul_le_mul_of_nonneg_right factor_lower hm

lemma base_nonneg (hm : 0 ≤ m) : 0 ≤ base m :=
  mul_nonneg (le_trans (by norm_num) factor_lower) hm

lemma End.outer (hζ : End m ζ) : Static.Outer m ζ :=
  ⟨hζ.1, lt_of_le_of_lt (base_lower hζ.1) hζ.2⟩

lemma End.rad_pos (hζ : End m ζ) : 0 < rad ζ := hζ.outer.rad_pos

lemma End.ne_zero (hζ : End m ζ) : ζ ≠ 0 := hζ.outer.ne_zero

lemma End.eventually (hζ : End m ζ) : ∀ᶠ ζ' in 𝓝 ζ, End m ζ' :=
  (continuous_rad.continuousAt.eventually (lt_mem_nhds hζ.2)).mono fun _ hy => ⟨hζ.1, hy⟩

lemma End.bottom_zone (hζ : End m ζ) : Zone m (tx 1 ζ) :=
  ⟨by rw [sp_tx]; exact hζ, by norm_num⟩

lemma Zone.D_pos (hp : Zone m p) : 0 < D p := hp.1.rad_pos

lemma Zone.sp_ne (hp : Zone m p) : sp p ≠ 0 := hp.1.ne_zero

lemma Zone.eventually (hp : Zone m p) : ∀ᶠ p' in 𝓝 p, Zone m p' :=
  (continuous_sp.continuousAt.eventually hp.1.eventually).and
    ((continuous_apply _).continuousAt.eventually (isOpen_Ioo.mem_nhds hp.2))

lemma χ_zero {x : ℝ} (hx : x ≤ 1/4) : χ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma χ_one {x : ℝ} (hx : 1/2 ≤ x) : χ x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma r_eq (hp : p 0 ≤ 1/4) : r m p = 1 / Far.y p - u m p / 2 := by
  rw [r, χ_zero hp, zero_mul, add_zero]

lemma s_eq (hp : p 0 ≤ 1/4) : s m p = 1 / Far.y p + u m p / 2 := by
  rw [s, r_eq hp]; ring

lemma y_eq (hp : sp p ≠ 0) : Far.y p = p 0 / D p := by
  rw [Far.y, D, ← Far.exp_neg_t hp, Real.exp_neg, div_inv_eq_mul, mul_comm]

lemma D_mul_y (hp : sp p ≠ 0) : D p * Far.y p = p 0 := by
  rw [y_eq hp, mul_div_cancel₀ _ (show D p ≠ 0 from (rad_pos_iff.mpr hp).ne')]

section
variable (m T) (p : V 4)

lemma sp_raw : sp (raw m p) = mark m (sp p) := rfl

lemma sp_rawInv : sp (rawInv m p) = unmark m (sp p) := rfl

lemma cart_zero : cart m T p 0 = T + s m p := rfl

lemma sp_cart : sp (cart m T p) = r m p • dir (sp p) := sp_tx ..

end

section Scaling

variable {c : ℝ}

lemma ratio_smul (hc : 0 < c) :
    ratio (2*(c*m) / rad (c • ζ)) = ratio (2*m / rad ζ) :=
  congrArg ratio (Static.z_smul hc)

lemma mark_smul (hc : 0 < c) : mark (c*m) (c • ζ) = c • mark m ζ := by
  rw [mark, mark, ratio_smul hc, smul_comm]

lemma unmark_smul (hc : 0 < c) : unmark (c*m) (c • ζ) = c • unmark m ζ := by
  rw [unmark, unmark, Static.F_smul hc, smul_comm]

lemma end_smul (hc : 0 < c) : End (c*m) (c • ζ) ↔ End m ζ := by
  rw [End, End, base, mul_left_comm factor c, rad_smul, abs_of_pos hc,
    mul_lt_mul_iff_right₀ hc, mul_nonneg_iff_of_pos_left hc, base]

lemma zone_dil (hc : 0 < c) : Zone (c*m) (Static.dil c p) ↔ Zone m p := by
  rw [Zone, Zone, Static.dil_zero, Static.sp_dil, end_smul hc]

lemma raw_dil (hc : 0 < c) : raw (c*m) (Static.dil c p) = Static.dil c (raw m p) := by
  let q := raw (c*m) (Static.dil c p)
  have hzero : q 0 = raw m p 0 := by
    simp only [q, raw, D, Static.sp_dil, ratio_smul hc]
    rfl
  change q = _
  rw [← tx_sp q, hzero]
  unfold q
  rw [sp_raw, Static.sp_dil, mark_smul hc]
  rfl

end Scaling

/-! ### Chart interface -/

structure MarkFacts (m : ℝ) (ζ : V 3) : Prop where
  smooth : Static.SmoothMass mark m ζ
  det : (jacmat (mark m) ζ).det ≠ 0
  outer : Static.Outer m (mark m ζ)
  unmark_mark : unmark m (mark m ζ) = ζ
  F : Static.F m (mark m ζ) = ratio (2*m / rad ζ)
  raw_bottom : raw m (tx 1 ζ) = Static.bottom m (mark m ζ)
  lower : rad ζ < rad (mark m ζ)
  upper : rad (mark m ζ) < 3 * rad ζ

structure DofFacts (m a : ℝ) : Prop where
  lower : base m < Dof m a
  lower_bound : -a/3 < Dof m a
  pos : 0 < Dof m a
  cd : ContDiffAt ℝ ∞ (Dof m) a
  star : -2 * star m (Dof m a) = a
  w_D (y : ℝ) {θ : V 3} : rad θ = 1 → D (w m a y θ) = Dof m a
  w_u (y : ℝ) {θ : V 3} : rad θ = 1 → u m (w m a y θ) = a
  w_y (y : ℝ) {θ : V 3} : rad θ = 1 → Far.y (w m a y θ) = y
  w_dir (y : ℝ) {θ : V 3} : rad θ = 1 → dir (sp (w m a y θ)) = θ

structure RetFacts (m : ℝ) (p : V 4) : Prop where
  cut : u m p < cut m
  bound : -u m p ∈ Ioo (D p) (3 * D p)
  Dof_u : Dof m (u m p) = D p
  cd : ContDiffAt ℝ ∞ (u m) p
  t : Far.t p = tA m (u m p)
  w_id : w m (u m p) (Far.y p) (dir (sp p)) = p
  H_pos : 0 < 1 - 2*m / D p
  d_u (v : V 4) :
    fderiv ℝ (u m) p v = (2 * D p / (1 - 2*m / D p)) * (Far.dt p ⬝ᵥ v)

structure RawFacts (m : ℝ) (p : V 4) : Prop where
  smooth : Static.SmoothMass raw m p
  det : (jacmat (raw m) p).det ≠ 0
  zone : Static.Zone m (raw m p)
  inv_raw : rawInv m (raw m p) = p
  y : Far.y (raw m p) = Far.y p
  dir : dir (sp (raw m p)) = dir (sp p)
  ret : Static.ret m (sp (raw m p)) = u m p
  pull : Coord.pullback (raw m) (Far.phys (Static.h m)) p = Far.phys (h m) p

structure MetricFacts (m : ℝ) (p : V 4) : Prop where
  smooth : Static.SmoothMass h m p
  L_smooth : Static.SmoothMass L m p
  f_smooth : Static.SmoothMass f m p
  f_eq : f m p = c m (u m p) (Far.y p)
  L_pos : 0 < L m p
  f_pos : 0 < f m p
  L_scri : p 0 = 0 → L m p = 1
  f_lift : ∃ g : V 4 → ℝ, ContDiffAt ℝ ∞ g p ∧
    ∀ᶠ q in 𝓝 p, f m q = 1 + Far.y q ^ 2 * g q
  dn : Far.DN (h m p) p
  N : Far.N (h m p) p = -p
  grad_y : Coord.gradUp (h m) Far.y p =
    ((1 - 2*m / D p) / (2 * D p * f m p)) • (-p)
  ricci : 0 < p 0 → Coord.ricci (Far.phys (h m)) p = 0
  bil_h (v w : V 4) :
    let dU := fderiv ℝ (u m) p
    let dy := fderiv ℝ Far.y p
    let dθ := fderiv ℝ ang p
    bil (h m p) v w =
      f m p * (dU v * dy w + dy v * dU w) + (L m p)^2 * (dθ v ⬝ᵥ dθ w)
  pull_dil {c : ℝ} : 0 < c → Coord.pullback (Static.dil c) (h (c*m)) p = h m p
  weyl : p 0 = 0 → Coord.weyl (h m) p = 0

structure CartFacts (m T : ℝ) (p : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ (cart m T) p
  s_cd : ContDiffAt ℝ ∞ (s m) p
  r_cd : ContDiffAt ℝ ∞ (r m) p
  r_lower : D p < r m p
  r_pos : 0 < r m p
  gain_cd : ContDiffAt ℝ ∞ (gain m) p
  gain_lower : D p / 4 < gain m p
  gain_eq : s m p = gain m p * (Static.F m (sp (raw m p)) - raw m p 0)
  y_r_bound : Far.y p * r m p < 4
  s_nonneg : 0 ≤ s m p ↔ p 0 ≤ 1
  s_zero : s m p = 0 ↔ p 0 = 1
  radius : rad (sp (cart m T p)) = r m p
  dir : dir (sp (cart m T p)) = dir (sp p)
  ret : ret T (cart m T p) = u m p
  det : (jacmat (cart m T) p).det ≠ 0
  inv_cart : inv m T (cart m T p) = p
  cart_inv : ∀ᶠ q in 𝓝 (cart m T p), cart m T (inv m T q) = q
  inv_cd : ContDiffAt ℝ ∞ (inv m T) (cart m T p)
  inv_det : (jacmat (inv m T) (cart m T p)).det ≠ 0
  dt : ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), jacmat (cart m T) p 0 = a • Far.dt p - b • Far.dy p
  outer : p 0 ≤ 1 → Outer m T (cart m T p)

structure InvFacts (m T : ℝ) (q : V 4) : Prop where
  zone : Zone m (inv m T q)
  pos : 0 < inv m T q 0
  high : inv m T q 0 ≤ 1
  cart_inv : cart m T (inv m T q) = q
  bottom : q 0 = T → inv m T q 0 = 1 ∧ mark m (sp (inv m T q)) = label m (sp q)

class Chart : Prop where
  cut_nonpos {m : ℝ} : 0 ≤ m → cut m ≤ 0
  DofFacts {m a : ℝ} : 0 ≤ m → a < cut m → DofFacts m a
  tA_tendsto {m : ℝ} : 0 ≤ m → Tendsto (tA m) atBot atBot
  tA_strictMonoOn {m : ℝ} : 0 ≤ m → StrictMonoOn (tA m) (Iio (cut m))
  markFacts {m : ℝ} {ζ : V 3} : End m ζ → MarkFacts m ζ
  mark_unmark {m : ℝ} {x : V 3} : Static.Outer m x → End m (unmark m x) →
    mark m (unmark m x) = x
  rawInv_cd {m : ℝ} {p : V 4} :
    Static.Outer m (sp p) → ContDiffAt ℝ ∞ (rawInv m) p
  raw_rawInv {m : ℝ} {p : V 4} :
    Static.Outer m (sp p) → End m (sp (rawInv m p)) → raw m (rawInv m p) = p
  retFacts {m : ℝ} {p : V 4} : End m (sp p) → RetFacts m p
  rawFacts {m : ℝ} {p : V 4} : Zone m p → RawFacts m p
  metricFacts {m : ℝ} {p : V 4} : Zone m p → MetricFacts m p
  cartFacts {m : ℝ} {p : V 4} : Zone m p → 0 < p 0 → ∀ T, CartFacts m T p
  invFacts {m T : ℝ} {q : V 4} : Outer m T q → InvFacts m T q
  tendsto_y_inv (m T : ℝ) :
    Tendsto (fun q => Far.y (inv m T q))
      (cocompact (V 4) ⊓ 𝓟 {q | Outer m T q}) (𝓝 0)
  c_lift {m a : ℝ} :
    0 ≤ m → a < cut m →
    ∃ g : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g (a, 0) ∧
      ∀ᶠ z in 𝓝 (a, 0), c m z.1 z.2 = 1 + z.2 ^ 2 * g z
  w_deriv {m a y : ℝ} {θ : V 3} :
    0 ≤ m → a < cut m → rad θ = 1 → Dof m a * y ∈ Ioo (-(1/20)) (21/20) →
    HasDerivAt (fun a => w m a y θ) (c m a y • Coord.gradUp (h m) Far.y (w m a y θ)) a
  mark_flat : mark 0 = fun ζ => (2:ℝ) • ζ
  /-- Cartesian metric tends to the Minkowski metric, at fixed finite Scri. -/
  exterior_tends {m : ℝ} {p : V 4} : Zone m p → p 0 = 0 → ∀ T,
    Tendsto (fun p => exterior m T (cart m T p)) (𝓝[{p | 0 < p 0}] p) (𝓝 (eta 4))

namespace Zone
export Chart (rawFacts metricFacts cartFacts exterior_tends)
end Zone
namespace End
export Chart (retFacts markFacts)
end End
namespace Outer
export Chart (invFacts)
end Outer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Wedge
