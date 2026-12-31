module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Rows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Brightness
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt

/-!
# Gravitational half-wave polarizations (V.D1)

For the reduced principal symbol ℓ, let v denote the smooth numerator
of its inverse v/p where p is the metric quadratic form. At a nonzero
null covector we have v positive semidefinite and vSv=v for DeWitt form S.
Factoring v with a smooth redundant frame removes any need for angular
patching.

We also give:

* transverse splittings for the matrix characteristic crossing,
* flux identities for the frame, used to obtain skew subprincipal evolution,
* the exact leading quadratic stress from a trace over the frame,
* the double angular null cancellation specialized to this polarization.

All algebra is real. We include an interface with complex jet products.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave

set_option autoImplicit false

public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix SmoothAt

open Matrix EAlg Render Render.Gravity Bichar Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => V 4
local notation "G" => Ten ℝ
local notation "N" => Mat 10 10

/-- Admissible metric/gauge. -/
structure GoodPair (g : G) (b : Block) : Prop where
  sliced : Sliced (mat g)
  pos : b.Pos

/-- Nonzero null covector. -/
structure Root (g : G) (b : Block) (ζ : T) : Prop extends GoodPair g b where
  ne : ζ ≠ 0
  null : quadChar g ζ = 0

section

variable {g : G} {b : Block} {ζ : T} {ξ : V 3}

/-- Algebraic and cone facts supplying the polarization argument. -/
class PolarBase : Prop where
  open_pair : IsOpen {x : G × Block | GoodPair x.1 x.2}
  wav_spec {g : G} {ξ : V 3} :
    Sliced (mat g) → ξ ≠ 0 → Wav (mat g) (wav (mat g) ξ)
  raise_wav {g : G} {ξ : V 3} :
    Sliced (mat g) → ξ ≠ 0 →
      (mat g)⁻¹ *ᵥ wav (mat g) ξ = aff (mat g) ξ • tang (mat g) ξ
  wav_smul {g : G} {ξ : V 3} {r : ℝ} :
    Sliced (mat g) → ξ ≠ 0 → 0 < r → wav (mat g) (r • ξ) = r • wav (mat g) ξ
  cd_wav {g : G} {ξ : V 3} :
    Sliced (mat g) → ξ ≠ 0 →
      ContDiffAt ℝ ω (fun x : G × V 3 => wav (mat x.1) x.2) (g, ξ)
  cd_A : ContDiff ℝ ω Block.A
  cd_gauge : ContDiff ℝ ω (Function.uncurry gaugeSymbol)
  transverse {b : Block} {ζ : T} :
    b.Pos → ζ ≠ 0 → (gaugeSymbol b ζ * symGauge ζ).det ≠ 0
  sym_tt (g : G) (b : Block) (ζ : T) :
    sym g b ζ = TT.symbol g ζ (gaugeSymbol b ζ) b.A
  semidef {g : G} {b : Block} {ζ : T} :
    Root g b ζ → (res g b ζ).PosSemidef

theorem GoodPair.regular (h : GoodPair g b) : (mat g).det ≠ 0 := by
  intro e
  have i := h.sliced.inv_neg
  rw [Matrix.nonsing_inv_apply_not_isUnit _ (fun u => u.ne_zero e)] at i
  exact lt_irrefl _ i

theorem admissible_iff (r : RowArg) : r.Admissible ↔ GoodPair r.g0 r.b0 :=
  ⟨fun h => ⟨h.sliced, h.pos⟩, fun h => ⟨h.sliced, h.pos⟩⟩

theorem res_eq (g : G) (b : Block) (ζ : T) :
    res g b ζ = TT.residue g ζ (gaugeSymbol b ζ) b.A := by rw [res]

private theorem pos_ker {v : N} (sv : vᵀ = v) (pv : v.PosSemidef)
    (x : G) (hx : x ⬝ᵥ (v *ᵥ x) = 0) : v *ᵥ x = 0 := by
  let y := v *ᵥ x
  have xy : x ⬝ᵥ (v *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, sv]
  have h (t : ℝ) : 0 ≤ y ⬝ᵥ (v *ᵥ y) + t * (2 * (y ⬝ᵥ y)) := by
    have i := pv.dotProduct_mulVec_nonneg (y + t • x)
    rw [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_smul,
      smul_dotProduct, dotProduct_add, dotProduct_smul, hx, smul_zero, add_zero, xy,
      smul_eq_mul, add_assoc] at i
    rw [two_mul, mul_add]
    exact i
  change y = 0
  apply dotProduct_self_eq_zero.mp
  by_contra hy
  have i := h ((-1 - y ⬝ᵥ (v *ᵥ y)) / (2 * (y ⬝ᵥ y)))
  rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hy), add_comm, sub_add_cancel] at i
  exact (by norm_num : ¬ (0:ℝ) ≤ -1) i

private theorem carry {v s : N} (sv : vᵀ = v) (pv : v.PosSemidef) (ss : sᵀ = s) :
    let d := 1 - v * s
    (s * v * s + dᵀ * d).PosDef := by
  intro d
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add]
    simp only [transpose_mul, ss, sv, transpose_transpose, Matrix.mul_assoc]
  · intro x hx
    rw [star_trivial, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, ← mulVec_transpose, ss, ← mulVec_mulVec, dotProduct_mulVec x,
      vecMul_transpose]
    have h := pv.dotProduct_mulVec_nonneg (s *ᵥ x)
    rw [star_trivial] at h
    have hd : 0 ≤ d *ᵥ x ⬝ᵥ (d *ᵥ x) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    refine (add_nonneg h hd).lt_of_ne' fun e => ?_
    obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg h hd).mp e
    have hx0 := dotProduct_self_eq_zero.mp e2
    unfold d at hx0
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, pos_ker sv pv _ e1, sub_zero] at hx0
    exact hx hx0

theorem GoodPair.det_A (h : GoodPair g b) : b.A.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp h.pos.1.isUnit).ne_zero

theorem GoodPair.transpose_A (h : GoodPair g b) : b.Aᵀ = b.A := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact h.pos.1.isHermitian

theorem GoodPair.transpose_res (h : GoodPair g b) (ζ : T) : (res g b ζ)ᵀ = res g b ζ := by
  rw [res_eq, TT.transpose_residue h.regular, h.transpose_A]

theorem Root.smul (h : Root g b ζ) {r : ℝ} (hr : r ≠ 0) : Root g b (r • ζ) :=
  ⟨h.toGoodPair, smul_ne_zero hr h.ne, by rw [quadChar_smul, h.null, mul_zero]⟩

/-- Orthogonal projector for the redundancy. -/
@[expose] def proj (g : G) (b : Block) (ζ : T) : N :=
  (raw g b ζ)ᵀ * dewitt g * raw g b ζ

theorem proj_smul {r : ℝ} (hr : r ≠ 0) : proj g b (r • ζ) = proj g b ζ := by
  rw [proj, proj, raw_smul _ _ hr]

theorem GoodPair.transpose_proj (h : GoodPair g b) (ζ : T) : (proj g b ζ)ᵀ = proj g b ζ := by
  rw [proj, transpose_mul, transpose_mul, transpose_transpose, (dewitt_sym h.regular).eq,
    Matrix.mul_assoc]

section

variable [PolarBase]

namespace GoodPair

theorem transpose_sym (h : GoodPair g b) (ζ : T) : (sym g b ζ)ᵀ = sym g b ζ := by
  rw [PolarBase.sym_tt, TT.transpose_symbol h.regular, h.transpose_A]

theorem sym_res (h : GoodPair g b) (hζ : ζ ≠ 0) :
    sym g b ζ * res g b ζ = quadChar g ζ • (1 : N) := by
  rw [PolarBase.sym_tt, res_eq]
  exact TT.symbol_residue h.regular (PolarBase.transverse h.pos hζ) h.det_A

theorem res_sym (h : GoodPair g b) (hζ : ζ ≠ 0) :
    res g b ζ * sym g b ζ = quadChar g ζ • (1 : N) := by
  rw [res_eq, PolarBase.sym_tt]
  exact TT.residue_symbol h.regular (PolarBase.transverse h.pos hζ) h.det_A

theorem transpose_flux (h : GoodPair g b) (ζ n : T) : (flux g b ζ n)ᵀ = flux g b ζ n := by
  have i := h.transpose_sym (ζ + n)
  rw [sym_add, transpose_add, transpose_add, h.transpose_sym,
    h.transpose_sym, add_left_inj, add_right_inj] at i
  exact i

theorem transpose_fluxSec (h : GoodPair g b) (ζ n : T) (t : ℝ) :
    (fluxSec g b ζ n t)ᵀ = fluxSec g b ζ n t := by
  rw [fluxSec, transpose_add, transpose_smul, h.transpose_flux, h.transpose_sym]

end GoodPair

namespace Root

variable (h : Root g b ζ)
include h

theorem carrier_pos : (carrier g b ζ).PosDef := by
  rw [carrier]
  exact carry (h.transpose_res ζ) (PolarBase.semidef h) (dewitt_sym h.regular).eq

theorem res_project : res g b ζ * dewitt g * res g b ζ = res g b ζ := by
  rw [res_eq]
  exact TT.residue_project h.regular (PolarBase.transverse h.pos h.ne) h.det_A h.null

theorem carrier_res : carrier g b ζ * res g b ζ = dewitt g * res g b ζ := by
  rw [carrier]
  rw [Matrix.add_mul, Matrix.mul_assoc (transpose _), Matrix.sub_mul, h.res_project,
    Matrix.one_mul, sub_self, Matrix.mul_zero, add_zero, Matrix.mul_assoc (dewitt g),
    Matrix.mul_assoc (dewitt g), h.res_project]

theorem sym_raw : sym g b ζ * raw g b ζ = 0 := by
  rw [raw, ← Matrix.mul_assoc, h.sym_res h.ne, h.null, zero_smul, Matrix.zero_mul]

theorem raw_sq : raw g b ζ * (raw g b ζ)ᵀ = res g b ζ := by
  rw [raw, transpose_mul, transpose_transpose, h.transpose_res, Matrix.mul_assoc,
    ← Matrix.mul_assoc (transpose _), cholesky_spec h.carrier_pos,
    h.carrier_res, ← Matrix.mul_assoc, h.res_project]

theorem raw_project : res g b ζ * dewitt g * raw g b ζ = raw g b ζ := by
  rw [raw, ← Matrix.mul_assoc, h.res_project]

theorem raw_proj : raw g b ζ * proj g b ζ = raw g b ζ := by
  rw [proj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.raw_sq, h.raw_project]

theorem proj_sq : proj g b ζ * proj g b ζ = proj g b ζ := by
  change (_ * raw g b ζ) * proj g b ζ = _
  rw [Matrix.mul_assoc, h.raw_proj]
  rfl

theorem trace_proj : (proj g b ζ).trace = 2 := by
  rw [proj, trace_mul_comm, ← Matrix.mul_assoc, h.raw_sq, res_eq]
  exact TT.residue_trace h.regular (PolarBase.transverse h.pos h.ne) h.null _

theorem kernel (u : G) :
    sym g b ζ *ᵥ u = 0 ↔ gaugeSymbol b ζ *ᵥ u = 0 ∧ lorenz g ζ *ᵥ u = 0 := by
  rw [PolarBase.sym_tt]
  exact TT.kernel h.regular (PolarBase.transverse h.pos h.ne) h.det_A h.null u

/-- The columns span the full kernel. -/
theorem kernel_frame {u : G} (hu : sym g b ζ *ᵥ u = 0) :
    raw g b ζ *ᵥ (raw g b ζ)ᵀ *ᵥ dewitt g *ᵥ u = u := by
  rw [mulVec_mulVec, h.raw_sq, res_eq]
  rw [PolarBase.sym_tt] at hu
  exact TT.residue_dewitt_kernel h.regular (PolarBase.transverse h.pos h.ne)
    h.det_A h.null hu

theorem lorenz_raw (u : G) : lorenz g ζ *ᵥ raw g b ζ *ᵥ u = 0 :=
  ((h.kernel _).mp (by rw [mulVec_mulVec, h.sym_raw, zero_mulVec])).2

theorem restrict_deriv (dℓ dv : N) (dp : ℝ)
    (he : dℓ * res g b ζ + sym g b ζ * dv = dp • (1 : N)) :
    (raw g b ζ)ᵀ * dℓ * raw g b ζ = dp • proj g b ζ := by
  have m := congrArg transpose h.sym_raw
  rw [transpose_mul, h.transpose_sym, transpose_zero] at m
  have i := congrArg (fun x => (raw g b ζ)ᵀ * x) he
  rw [Matrix.mul_add, ← Matrix.mul_assoc _ (sym g b ζ), m, Matrix.zero_mul, add_zero,
    ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_one] at i
  calc
    _ = (raw g b ζ)ᵀ * dℓ * (res g b ζ * dewitt g * raw g b ζ) := by rw [h.raw_project]
    _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, i,
      Matrix.smul_mul, Matrix.smul_mul, proj]

end Root
end

theorem flux_sub (g : G) (b : Block) (ζ n : T) :
    flux g b ζ n = sym g b (ζ + n) - sym g b n - sym g b ζ := by
  rw [sym_add, add_sub_cancel_right, add_sub_cancel_left]

theorem GoodPair.eventually [PolarBase] (h : GoodPair g b) :
    ∀ᶠ g' in 𝓝 g, GoodPair g' b :=
  (continuousAt_id.prodMk_nhds continuousAt_const)
    (PolarBase.open_pair.mem_nhds h)

end

/-! ## Smooth symbols -/

section
open SmoothBranching.Extensions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {g : X → G} {b : X → Block} {ζ n : X → T}
  {t : X → ℝ} {k : ℕ∞ω}

theorem crossing_cd (hg : ContDiffAt ℝ k g x)
    (hz : ContDiffAt ℝ k ζ x) (hn : ContDiffAt ℝ k n x)
    (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ k (fun y => crossing (g y) (ζ y) (n y)) x := by
  unfold crossing
  smooth_at
  exact h

theorem crossingSec_cd (hg : ContDiffAt ℝ k g x)
    (hz : ContDiffAt ℝ k ζ x) (hn : ContDiffAt ℝ k n x)
    (ht : ContDiffAt ℝ k t x) (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ k (fun y => crossingSec (g y) (ζ y) (n y) (t y)) x :=
  (crossing_cd hg hz hn h).add (ht.mul (quadChar_cd hg hn h))

variable [PolarBase]
variable (hg : ContDiffAt ℝ k g x) (hb : ContDiffAt ℝ k b x) (hz : ContDiffAt ℝ k ζ x)
  (hn : ContDiffAt ℝ k n x) (ht : ContDiffAt ℝ k t x)

include hg hb hz

theorem sym_cd (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ k (fun y => sym (g y) (b y) (ζ y)) x := by
  simp only [PolarBase.sym_tt]
  exact TT.symbol_cd hg hz
    ((PolarBase.cd_gauge.of_le le_top).contDiffAt.comp x (hb.prodMk hz))
    ((PolarBase.cd_A.of_le le_top).contDiffAt.comp x hb) h

include hn in
theorem flux_cd (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ k (fun y => flux (g y) (b y) (ζ y) (n y)) x := by
  simp only [flux_sub]
  exact ((sym_cd hg hb (hz.add hn) h).sub (sym_cd hg hb hn h)).sub (sym_cd hg hb hz h)

include hn ht in
theorem fluxSec_cd (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ k (fun y => fluxSec (g y) (b y) (ζ y) (n y) (t y)) x :=
  (flux_cd hg hb hz hn h).add (ht.smul (sym_cd hg hb hn h))

theorem res_cd (h : GoodPair (g x) (b x)) (ne : ζ x ≠ 0) :
    ContDiffAt ℝ k (fun y => res (g y) (b y) (ζ y)) x := by
  unfold res
  exact TT.residue_cd hg hz
    ((PolarBase.cd_gauge.of_le le_top).contDiffAt.comp x (hb.prodMk hz))
    ((PolarBase.cd_A.of_le le_top).contDiffAt.comp x hb) h.regular
    (PolarBase.transverse h.pos ne) h.det_A

theorem carrier_cd (h : GoodPair (g x) (b x)) (ne : ζ x ≠ 0) :
    ContDiffAt ℝ k (fun y => carrier (g y) (b y) (ζ y)) x := by
  have hv := res_cd hg hb hz h ne
  have hs := dewitt_cd hg h.regular
  unfold carrier
  smooth_at

theorem raw_cd (h : Root (g x) (b x) (ζ x)) :
    ContDiffAt ℝ k (fun y => raw (g y) (b y) (ζ y)) x := by
  have hv := res_cd hg hb hz h.toGoodPair h.ne
  have hc : ContDiffAt ℝ k (fun y => cholesky (carrier (g y) (b y) (ζ y))) x :=
    (contDiffAt_cholesky h.carrier_pos).comp x (carrier_cd hg hb hz h.toGoodPair h.ne)
  unfold raw
  smooth_at

theorem proj_cd (h : Root (g x) (b x) (ζ x)) :
    ContDiffAt ℝ k (fun y => proj (g y) (b y) (ζ y)) x := by
  have hu := raw_cd hg hb hz h
  have hs := dewitt_cd hg h.regular
  unfold proj
  smooth_at

include hn

theorem complement_cd (h : GoodPair (g x) (b x)) (ne : ζ x ≠ 0)
    (hc : crossing (g x) (ζ x) (n x) ≠ 0) :
    ContDiffAt ℝ k (fun y => complement (g y) (b y) (ζ y) (n y)) x := by
  let f (z : G × Block × T) := res z.1 z.2.1
  let z := (g x, b x, ζ x)
  have hr : ContDiffAt ℝ ω (Function.uncurry f) (z, z.2.2) :=
    res_cd contDiffAt_fst.fst contDiffAt_fst.snd.fst contDiffAt_snd h ne
  have hd : ContDiffAt ℝ k (fun z => fderiv ℝ (f z) z.2.2) z :=
    hr.fderiv contDiffAt_snd.snd le_top
  have hi := hd.comp x (hg.prodMk (hb.prodMk hz))
  unfold complement
  exact ((crossing_cd hg hz hn h.regular).inv hc).smul
    (hi.clm_apply hn)

include ht

theorem split_cd (h : GoodPair (g x) (b x)) (ne : ζ x ≠ 0)
    (hc : crossing (g x) (ζ x) (n x) ≠ 0)
    (ne' : ζ x + t x • n x ≠ 0)
    (hc' : crossingSec (g x) (ζ x) (n x) (t x) ≠ 0) :
    ContDiffAt ℝ k (fun y => split (g y) (b y) (ζ y) (n y) (t y)) x := by
  have hs := complement_cd hg hb hz hn h ne hc
  unfold split
  exact hs.sub (((crossingSec_cd hg hz hn ht h.regular).inv hc').smul
    ((res_cd hg hb (hz.add (ht.smul hn)) h ne').matrix_mul
      ((((crossing_cd hg hz hn h.regular).inv hc).smul
        ((sym_cd hg hb hn h.regular).matrix_mul (res_cd hg hb hz h ne))).add
          ((fluxSec_cd hg hb hz hn ht h.regular).matrix_mul hs))))

end

/-! ## Transverse splitting -/

theorem factor_deriv {ℓ v : ℝ → N} {p : ℝ → ℝ} {dℓ dv : N} {dp : ℝ}
    (hl : HasDerivAt ℓ dℓ 0) (hv : HasDerivAt v dv 0) (hp : HasDerivAt p dp 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), ℓ t * v t = p t • (1 : N)) :
    dℓ * v 0 + ℓ 0 * dv = dp • (1 : N) := by
  let B : N →L[ℝ] N →L[ℝ] N :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ N)).toContinuousLinearMap
  have d : HasDerivAt (fun t => ℓ t * v t) (ℓ 0 * dv + dℓ * v 0) 0 :=
    ContinuousLinearMap.hasDerivAt_of_bilinear (B := B) (fun _ => hl) (fun _ => hv)
  exact (add_comm ..).trans (d.unique ((hp.smul_const _).congr_of_eventuallyEq h))

private theorem line_hasDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

private theorem chain_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → N} {x : E} (hf : ContDiffAt ℝ 1 f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have d : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (hf.differentiableAt one_ne_zero).hasFDerivAt
  exact d.comp_hasDerivAt 0 (line_hasDeriv x v)

section

variable [PolarBase]
variable {g : G} {b : Block} {ζ : T} {ξ : V 3}

theorem GoodPair.flux_res (h : GoodPair g b) (ne : ζ ≠ 0) (n : T) :
    flux g b ζ n * res g b ζ + sym g b ζ * fderiv ℝ (res g b) ζ n =
    crossing g ζ n • (1 : N) := by
  have hv := chain_line (res_cd contDiffAt_const contDiffAt_const contDiffAt_id h ne) n
  have d := factor_deriv (sym_hasDeriv g b ζ n) hv (quadChar_hasDeriv g ζ n)
    (((line_hasDeriv ζ n).continuousAt.eventually_ne
      (show ζ + (0:ℝ) • n ≠ 0 by rwa [zero_smul, add_zero])).mono fun _ h' => h.sym_res h')
  rwa [zero_smul, add_zero] at d

theorem GoodPair.factor (h : GoodPair g b) (ne : ζ ≠ 0)
    {n : T} (hc : crossing g ζ n ≠ 0) :
    sym g b ζ * complement g b ζ n + (crossing g ζ n)⁻¹ • (flux g b ζ n * res g b ζ)
      = (1 : N) := by
  rw [complement, Matrix.mul_smul, ← smul_add, add_comm, h.flux_res ne, inv_smul_smul₀ hc]

namespace Root

variable (h : Root g b ζ) {n : T}
include h

theorem flux_proj (n : T) :
    (raw g b ζ)ᵀ * flux g b ζ n * raw g b ζ = crossing g ζ n • proj g b ζ :=
  h.restrict_deriv _ _ _ (h.flux_res h.ne n)

theorem factor_raw (hc : crossing g ζ n ≠ 0) :
    sym g b ζ * complement g b ζ n +
      (crossing g ζ n)⁻¹ • (flux g b ζ n * raw g b ζ * (raw g b ζ)ᵀ) = (1 : N) := by
  rw [Matrix.mul_assoc, h.raw_sq, h.factor h.ne hc]

omit [PolarBase] in
theorem sec_ne {t : ℝ} (hc : crossingSec g ζ n t ≠ 0) :
    ζ + t • n ≠ 0 := by
  intro he
  have i := quadChar_sec g ζ n t
  rw [h.null, zero_add, he, quadChar, zero_dotProduct] at i
  rw [(mul_eq_zero.mp i.symm).resolve_right hc, zero_smul, add_zero] at he
  exact h.ne he

private theorem split_cancel {t : ℝ} (hc' : crossingSec g ζ n t ≠ 0) (a : N) :
    sym g b (ζ + t • n) * ((crossingSec g ζ n t)⁻¹ • (res g b (ζ + t • n) * a)) =
      t • a := by
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, h.sym_res (h.sec_ne hc'), Matrix.smul_mul,
    Matrix.one_mul, quadChar_sec, h.null, zero_add, mul_comm t, mul_smul, inv_smul_smul₀ hc']

theorem split_identity {t : ℝ} (hc : crossing g ζ n ≠ 0)
    (hc' : crossingSec g ζ n t ≠ 0) :
    sym g b (ζ + t • n) * split g b ζ n t +
      (crossing g ζ n)⁻¹ • (fluxSec g b ζ n t * raw g b ζ * (raw g b ζ)ᵀ) = (1 : N) := by
  rw [Matrix.mul_assoc, h.raw_sq, split, Matrix.mul_sub, h.split_cancel hc', sym_sec,
    Matrix.add_mul, Matrix.smul_mul, smul_add, add_sub_add_right_eq_sub, fluxSec,
    Matrix.add_mul, Matrix.smul_mul, smul_add, smul_comm t, ← add_assoc,
    sub_add_eq_add_sub, sub_add_cancel, h.factor h.ne hc]

end Root

/-! ## Time-frequency normalization -/

theorem GoodPair.pos_cross (h : GoodPair g b) (hξ : ξ ≠ 0) :
    0 < -2 * aff (mat g) ξ :=
  mul_pos_of_neg_of_neg (by norm_num) (PolarBase.wav_spec h.sliced hξ).neg

theorem GoodPair.root (h : GoodPair g b) (hξ : ξ ≠ 0) : Root g b (wav (mat g) ξ) := by
  have i := PolarBase.wav_spec h.sliced hξ
  refine ⟨h, ?_, i.null⟩
  intro e
  have n := i.neg
  rw [e, mulVec_zero] at n
  exact lt_irrefl _ n

theorem amplitude_smul (hg : Sliced (mat g)) (hξ : ξ ≠ 0) {r : ℝ} (hr : 0 < r) :
    amplitude g b (r • ξ) = (√r)⁻¹ • amplitude g b ξ :=
  amplitude_smul_of _ _ hr _ (PolarBase.wav_smul hg hξ hr)

namespace GoodPair

variable (h : GoodPair g b) (hξ : ξ ≠ 0)

local notation "ζw" => wav (mat g) ξ
local notation "q" => (-2 * aff (mat g) ξ)
local notation "u" => amplitude g b ξ

include h hξ

theorem crossing_wav (n : T) : crossing g ζw n = -q * (n ⬝ᵥ tang (mat g) ξ) := by
  rw [crossing, PolarBase.raise_wav h.sliced hξ, dotProduct_smul, smul_eq_mul, neg_mul 2,
    neg_neg, mul_assoc]

theorem sym_amp : sym g b ζw * u = 0 := by
  rw [amplitude_eq, Matrix.mul_smul, (h.root hξ).sym_raw, smul_zero]

theorem amp_sq : u * uᵀ = q⁻¹ • res g b ζw := by
  rw [amplitude_eq, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
    inv_pow, Real.sq_sqrt (h.pos_cross hξ).le, (h.root hξ).raw_sq]

theorem amp_proj : u * proj g b ζw = u := by
  rw [amplitude_eq, Matrix.smul_mul, (h.root hξ).raw_proj]

theorem amp_restrict {d : N} {dp : ℝ}
    (he : (raw g b ζw)ᵀ * d * raw g b ζw = dp • proj g b ζw) :
    uᵀ * d * u = (q⁻¹ * dp) • proj g b ζw := by
  rw [amplitude_eq, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← sq, inv_pow, Real.sq_sqrt (h.pos_cross hξ).le, he, mul_smul]

theorem amp_flux (n : T) :
    uᵀ * flux g b ζw n * u = -(n ⬝ᵥ tang (mat g) ξ) • proj g b ζw := by
  rw [h.amp_restrict hξ ((h.root hξ).flux_proj n), h.crossing_wav hξ, neg_mul q, mul_neg,
    inv_mul_cancel_left₀ (h.pos_cross hξ).ne']

theorem amp_flux_slot (i : Ix) :
    uᵀ * flux g b ζw (Pi.single i 1) * u = -(tang (mat g) ξ i) • proj g b ζw := by
  rw [h.amp_flux hξ, single_dotProduct, one_mul]

local notation "τ" => Pi.single 0 (1:ℝ)

theorem amp_flux_zero :
    uᵀ * flux g b ζw τ * u = -proj g b ζw := by
  rw [h.amp_flux_slot hξ, show tang (mat g) ξ 0 = 1 by rfl, neg_smul, one_smul]

theorem crossing_zero : crossing g ζw τ = -q := by
  rw [h.crossing_wav hξ, single_dotProduct, show tang (mat g) ξ 0 = 1 by rfl, one_mul, mul_one]

theorem crossing_zero_neg : crossing g ζw τ < 0 := by
  rw [h.crossing_zero hξ]
  exact neg_neg_of_pos (h.pos_cross hξ)

theorem amp_factor :
    sym g b ζw * complement g b ζw τ - flux g b ζw τ * u * uᵀ = (1 : N) := by
  have i := h.factor (h.root hξ).ne (h.crossing_zero_neg hξ).ne
  rw [h.crossing_zero hξ, inv_neg, neg_smul, ← sub_eq_add_neg] at i
  rw [Matrix.mul_assoc, h.amp_sq hξ, Matrix.mul_smul]
  exact i

theorem amp_factor_sec (t : ℝ) (hc : crossingSec g ζw τ t ≠ 0) :
    sym g b (ζw + t • τ) * split g b ζw τ t - fluxSec g b ζw τ t * u * uᵀ = (1 : N) := by
  have i := (h.root hξ).split_identity (h.crossing_zero_neg hξ).ne hc
  rw [h.crossing_zero hξ, inv_neg, neg_smul, ← sub_eq_add_neg, Matrix.mul_assoc,
    (h.root hξ).raw_sq] at i
  rw [Matrix.mul_assoc, h.amp_sq hξ, Matrix.mul_smul]
  exact i

end GoodPair

end

theorem amplitude_cd [PolarBase]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {g : X → G} {b : X → Block} {ξ : X → V 3} {k : ℕ∞ω}
    (hg : ContDiffAt ℝ k g x) (hb : ContDiffAt ℝ k b x) (hk : ContDiffAt ℝ k ξ x)
    (h : GoodPair (g x) (b x)) (ne : ξ x ≠ 0) :
    ContDiffAt ℝ k (fun y => amplitude (g y) (b y) (ξ y)) x := by
  have hz : ContDiffAt ℝ k (fun y => wav (mat (g y)) (ξ y)) x :=
    ContDiffAt.fun_comp (f := fun y => (g y, ξ y))
      (g := fun z : G × V 3 => wav (mat z.1) z.2) x
      ((PolarBase.cd_wav h.sliced ne).of_le le_top) (hg.prodMk hk)
  have ha : ContDiffAt ℝ k (fun y => -2 * aff (mat (g y)) (ξ y)) x := by
    unfold aff
    smooth_at
    exact h.regular
  unfold amplitude
  exact ((ha.sqrt (h.pos_cross ne).ne').inv (Real.sqrt_pos.mpr (h.pos_cross ne)).ne').smul
    (raw_cd hg hb hz (h.root ne))

/-! ## Trace stress -/

section

variable {g : G} {b : Block} {ζ : T} {ξ : V 3}

private theorem p_deriv (hg : (mat g).det ≠ 0) (ζ : T) (e : G) :
    HasDerivAt (fun t : ℝ => quadChar (g + t • e) ζ)
      (-(((mat g)⁻¹ *ᵥ ζ) ⬝ᵥ (mat e *ᵥ (mat g)⁻¹ *ᵥ ζ))) 0 := by
  let p (t : ℝ) := mat (g + t • e)
  have a : HasDerivAt p (mat e) 0 := mat.hasFDerivAt.comp_hasDerivAt 0 (line_hasDeriv g e)
  have e0 : p 0 = mat g := by unfold p; rw [zero_smul, add_zero]
  have h : (p 0).det ≠ 0 := by rwa [e0]
  have d := (differentiableAt_matrix_inv h).hasFDerivAt.comp_hasDerivAt 0 a
  rw [fderiv_matrix_inv h, e0] at d
  let L : Mat 4 4 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun m => ζ ⬝ᵥ (m *ᵥ ζ)
      map_add' := fun _ _ => by rw [add_mulVec, dotProduct_add]
      map_smul' := fun _ _ => by rw [smul_mulVec, dotProduct_smul]; rfl }
  have i := L.hasFDerivAt.comp_hasDerivAt 0 d
  change HasDerivAt (fun t => quadChar (g + t • e) ζ)
    (ζ ⬝ᵥ (-((mat g)⁻¹ * mat e * (mat g)⁻¹) *ᵥ ζ)) 0 at i
  rwa [neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, (isSymm_mat g).inv.eq] at i

variable [PolarBase]

private theorem Root.dMix_proj (h : Root g b ζ) (e : G) :
    (raw g b ζ)ᵀ * Quad.dMix g ζ ζ e * raw g b ζ =
      (-(((mat g)⁻¹ *ᵥ ζ) ⬝ᵥ (mat e *ᵥ (mat g)⁻¹ *ᵥ ζ))) • proj g b ζ := by
  have hd : HasDerivAt (fun t : ℝ => sym (g + t • e) b ζ) (Quad.dMix g ζ ζ e) 0 := by
    simp only [PolarBase.sym_tt, TT.symbol, ← Quad.mix_diag]
    exact (Quad.hasDerivAt_mix h.regular ζ ζ e).add_const _
  have hv := chain_line
    (res_cd contDiffAt_id contDiffAt_const contDiffAt_const h.toGoodPair h.ne) e
  have hg : Tendsto (fun t : ℝ => g + t • e) (𝓝 0) (𝓝 g) := by
    simpa only [zero_smul, add_zero] using (line_hasDeriv g e).continuousAt.tendsto
  have i := factor_deriv hd hv (p_deriv h.regular ζ e)
    ((hg.eventually h.eventually).mono fun _ h' => h'.sym_res h.ne)
  rw [zero_smul, add_zero] at i
  exact h.restrict_deriv _ _ _ i

omit [PolarBase] in
private theorem bare_dot (g : G) (ξ : V 3) (e : G) :
    dualTen (Gas.bare (mat g) ξ) ⬝ᵥ e =
      -aff (mat g) ξ * (tang (mat g) ξ ⬝ᵥ (mat e *ᵥ tang (mat g) ξ)) := by
  rw [Gas.bare, map_smul, smul_dotProduct, dualTen_dot, smul_eq_mul]
  simp only [vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  simp only [mul_assoc]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [mul_comm (tang _ _ _) (e _)]
    rfl

namespace GoodPair

variable (h : GoodPair g b) (hξ : ξ ≠ 0)
include h hξ

local notation "ζw" => wav (mat g) ξ
local notation "q" => (-2 * aff (mat g) ξ)
local notation "u" => amplitude g b ξ
local notation "s" => dualTen (Gas.bare (mat g) ξ)

theorem trace_amp (e : G) :
    (uᵀ * Quad.dMix g ζw ζw e * u).trace = -(s ⬝ᵥ e) := by
  rw [h.amp_restrict hξ ((h.root hξ).dMix_proj e), trace_smul, (h.root hξ).trace_proj,
    smul_eq_mul, bare_dot, PolarBase.raise_wav h.sliced hξ, mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [mul_assoc q⁻¹, inv_mul_eq_iff_eq_mul₀ (h.pos_cross hξ).ne']
  ring

theorem stress_real :
    (2 : ℝ) • (∑ j, act₂ (quadTop g) (Jets.plane ζw ((u).col j))
      (Jets.plane (-ζw) ((u).col j))) = s := by
  suffices ∀ e : G, e ⬝ᵥ ((2 : ℝ) • (∑ j, act₂ (quadTop g) (Jets.plane ζw ((u).col j))
      (Jets.plane (-ζw) ((u).col j)))) = e ⬝ᵥ s from
    funext fun i => by simpa only [single_dotProduct, one_mul] using this (Pi.single i 1)
  intro e
  rw [dotProduct_smul, dotProduct_sum, smul_eq_mul, Finset.mul_sum, dotProduct_comm e s]
  simp only [quadTop_plane_opposite h.regular, Finset.sum_neg_distrib]
  have i := h.trace_amp hξ e
  rw [Matrix.mul_assoc] at i
  exact (congrArg Neg.neg i).trans (neg_neg _)

end GoodPair
end

@[expose] def oscJet (ζ : T) (v : G) : Jets ℂ :=
  Jets.plane (Complex.I • injectVec ℂ ζ) (injectVec ℂ v)

theorem oscJet_eq (ζ : T) (v : G) :
    oscJet ζ v = Jets.scale Complex.I (injectVec ℂ (Jets.plane ζ v)) := by
  rw [injectVec_plane, Jets.scale_plane]
  rfl

theorem oscJet_smul (r : ℝ) (ζ : T) (v : G) :
    oscJet (r • ζ) v = Jets.scale r (oscJet ζ v) := by
  rw [oscJet, oscJet, map_smul, smul_comm Complex.I, ← Jets.scale_ofReal, Jets.scale_plane]
  rw [IsScalarTower.algebraMap_smul]

theorem oscJet_neg (ζ : T) (v : G) : oscJet (-ζ) v = star (oscJet ζ v) := by
  rw [oscJet_eq, oscJet_eq]
  have p : Jets.plane (-ζ) v = Jets.scale (-1 : ℝ) (Jets.plane ζ v) := by
    rw [Jets.scale_plane, neg_one_smul]
  rw [p, injectVec_scale, ← Jets.scale_ofReal, ← Jets.scale_mul]
  funext i
  simp only [Pi.star_apply, Jets.scale, injectVec_apply,
    star_smul, star_pow, Complex.star_def, Complex.conj_I]
  rw [RCLike.ofReal_neg, RCLike.ofReal_one, mul_neg_one, RCLike.conj_ofReal]

theorem quad_osc (g : G) (ζ η : T) (u v : G) :
    act₂ (quadTop g) (oscJet ζ u) (oscJet η v) =
    -injectVec ℂ (act₂ (quadTop g) (Jets.plane ζ u) (Jets.plane η v)) := by
  rw [oscJet_eq, oscJet_eq, (quadTop_homogeneous _).act_scale, Complex.I_sq, neg_one_smul,
    injectVec_act₂]

theorem GoodPair.stress [PolarBase] {g : G} {b : Block} (h : GoodPair g b)
    {ξ : V 3} (hξ : ξ ≠ 0) (ρ : ℝ) :
    let J := fun j => oscJet (ρ • wav (mat g) ξ) ((amplitude g b ξ).col j)
    (2 : ℝ) • (∑ j, act₂ (quadTop g) (J j) (star (J j))) =
      -ρ ^ 2 • injectVec ℂ (dualTen (Gas.bare (mat g) ξ)) := by
  dsimp only
  simp only [← oscJet_neg, ← smul_neg]
  simp only [oscJet_smul,
    (quadTop_homogeneous _).act_scale, quad_osc, ← Finset.smul_sum, Finset.sum_neg_distrib]
  rw [← map_sum, smul_comm (2 : ℝ), smul_neg, ← map_smul, h.stress_real hξ, smul_neg,
    neg_smul]

/-! ## Aligned vertex -/

section

variable [PolarBase]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x : X} {g : X → G} {b : X → Block} {ζ η θ n : X → T}

theorem nullWave_raw
    (hg : ContDiffAt ℝ 1 g x) (hb : ContDiffAt ℝ 1 b x) (hz : ContDiffAt ℝ 1 ζ x)
    (hn : ∀ᶠ y in 𝓝 x, Root (g y) (b y) (ζ y))
    (hc : ∃ c : ℝ, c ≠ 0 ∧ ζ x = c • n x)
    {u : X → G} (hu : ContDiffAt ℝ 1 u x) :
    Quad.NullWave g n ζ (fun y => raw (g y) (b y) (ζ y) *ᵥ u y) x where
  cx := hz
  cu := by
    have hr := raw_cd hg hb hz hn.self_of_nhds
    smooth_at
  null := hn.mono fun _ h => h.null
  lor := hn.mono fun _ h => h.lorenz_raw _
  col := hc

theorem raw_null
    (hg : ContDiffAt ℝ 1 g x) (hb : ContDiffAt ℝ 1 b x)
    (hz : ContDiffAt ℝ 1 ζ x) (he : ContDiffAt ℝ 1 η x) (ht : ContDiffAt ℝ 1 θ x)
    (nz : ∀ᶠ y in 𝓝 x, Root (g y) (b y) (ζ y))
    (ne : ∀ᶠ y in 𝓝 x, Root (g y) (b y) (η y))
    (nt : ∀ᶠ y in 𝓝 x, Root (g y) (b y) (θ y))
    (ce : ∃ c : ℝ, c ≠ 0 ∧ η x = c • ζ x)
    (ct : ∃ c : ℝ, c ≠ 0 ∧ θ x = c • ζ x)
    {σ τ : X → ℝ} (hs : ContDiffAt ℝ 1 σ x) (hr : ContDiffAt ℝ 1 τ x)
    (i j k : SymIx) :
    Quad.Vanishes (fun y =>
      (raw (g y) (b y) (θ y)).col k ⬝ᵥ act₂ (quadTop (g y))
        (Jets.plane (σ y • ζ y) ((raw (g y) (b y) (ζ y)).col i))
        (Jets.plane (τ y • η y) ((raw (g y) (b y) (η y)).col j))) x := by
  let e (i : SymIx) : G := Pi.single i 1
  have h := quadTop_null_scaled hg nz.self_of_nhds.regular
    (nullWave_raw hg hb hz nz ⟨1, one_ne_zero, (one_smul ℝ _).symm⟩
      (contDiffAt_const (c := e i)))
    (nullWave_raw hg hb he ne ce (contDiffAt_const (c := e j)))
    (nullWave_raw hg hb ht nt ct (contDiffAt_const (c := e k))) hs hr
  simpa only [e, mulVec_single_one] using h

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave
