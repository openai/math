module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root.HalfRootDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorOp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorDensity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbolAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts

-- internal

/-!
# The reduced principal symbol ([V] C2, D1)

The symbol is `Tay.lsym`. Main results (final section):

* kernel, crossing, null identities on the cone (lemmas on `Char`);
* `polar_spec` (smooth polarizations);
* `res_spec` (both left and right inverse numerator),
  with `Char.res_eq` giving the numerator on the cone via polarizations.

Here we use the Einstein symbol identities and screen frame theory
(see `Tay.crossing`, `Tay.qsym_null`, `ER.Raw.readTT` etc.).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root

set_option autoImplicit false

open scoped ER.Tensor Est TensRing

open ER ER.Raw
open Tay hiding quad

/-! ## Basic properties of `q` -/

public section

lemma q_smul (g : Mat 4) (t : ℝ) (ξ : X 4) : q g (t • ξ) = t^2 * q g ξ := /-impl-/ by
  ein_tensor [q, Mat.bil]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ∞}
  {g : E → Mat 4} {ξ : E → X 4}

lemma q_c (hg : CAt k g x) (hx : CAt k ξ x) (hd : (g x).det ≠ 0) :
    CAt k (fun t => q (g t) (ξ t)) x := /-impl-/
  (hg.matInv hd).bil hx hx

end

public section
open StableAttractors.Extensions

variable {g : Mat 4} {ξ : X 4}

/-- Joint derivative of `q`. -/
abbrev dq (g : Mat 4) (ξ : X 4) := fderiv ℝ (Function.uncurry q) (g, ξ)

lemma diff_q (hg : g.IsMetric) :
    DifferentiableAt ℝ (Function.uncurry q) (g, ξ) := /-impl-/
  (q_c (x := (g, ξ)) contDiffAt_fst contDiffAt_snd hg.det).diff1

lemma dq_eq (hg : g.IsMetric) (h : Mat 4) (η : X 4) :
    dq g ξ (h, η) = -h.bil (g.inv.mv ξ) (g.inv.mv ξ) + 2 * g.inv.bil η ξ := /-impl-/ by
  have i := ((Mat.smoothAt_inv hg.det).diff le_top).along_line h
  have x := hasDerivAt_affine ξ η 0
  have p := (diff_q (ξ := ξ) hg).along_line (h, η)
  refine (p.unique (i.matBil x x)).trans ?_
  rw [Mat.fderiv_inv hg.det, zero_smul, zero_smul, add_zero, add_zero, hg.inv.symm.bil ξ η,
    two_mul, add_assoc, Mat.dInv, Mat.neg_bil, ← Mat.pull_bil, Mat.pull, hg.inv.symm.tp_eq]

lemma dqk (hg : g.IsMetric) (η : X 4) :
    dq g ξ (0, η) = 2 * g.inv.bil η ξ := /-impl-/ by
  simp [dq_eq hg]

end

-- begin internal

section
open scoped Accelerate

section

/-!
## Symbol decomposition and kernel

Use symmetric tensors packed as `Ten ℝ` (`U` for packed inverse metric).
At nonzero frequency there are two orthogonal subspaces there:

* Gauge: image of `symMul` with first argument the frequency.
* Transverse: kernel of the adjoint `m` of that map.

Here both orthogonality and adjoint use plain Euclidean products. Write
`strip` for stripping the gauge component (projecting to transverse).

Inspecting the symbol on these subspaces recovers the transverse Einstein
part, and all gauge input (`strip_ls` and `bt_ls`). The kernel falls
out readily (`ker_of`).
-/

abbrev S := Ten ℝ

lemma packL : Linear ℝ (pack (R := ℝ)) := by constructor <;> ein_tensor

lemma unpackL : Linear ℝ (unpack (R := ℝ)) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

def m (ξ : X 4) (h : S) := mv h ξ

lemma mL (ξ : X 4) : Linear ℝ (m ξ) := by constructor <;> ein_tensor [m, mv]

lemma jL (ξ : X 4) : Linear ℝ (symMul ξ) := by constructor <;> ein_tensor [symMul]

lemma raiseL (u : S) : Linear ℝ (raiseBoth u) := by
  constructor <;> ein_tensor [raiseBoth_pair]

lemma raise_inv {g u : S} (h : IsInv g u) (k : S) :
    raiseBoth g (raiseBoth u k) = k := by
  ein_tensor [raiseBoth_pair] with [h]

lemma sym_eq (u : Mat 4) : sym u = unpack (pack u) := by ein_tensor [sym]

lemma skew_unpack (h : S) : skew (unpack h) = 0 := by
  rw [skew, sym_eq, pack_unpack, sub_self]

lemma skew_skew (u : Mat 4) : skew (skew u) = skew u := by
  rw [skew, sym_skew, sub_zero]

lemma pack_skew (u : Mat 4) : pack (skew u) = 0 := by
  rw [skew, sym_eq, packL.map_sub, pack_unpack, sub_self]

abbrev U (g : Mat 4) := invTen (pack g)

variable {g : Mat 4} {ξ : X 4}

section
variable (hg : Temporal g)
include hg

lemma pack_g : unpack (pack g) = g := unpack_pack_eq hg.isMetric.symm

lemma U_unpack : unpack (U g) = g.inv := by rw [U, invTen_unpack, pack_g hg]

lemma U_inv : IsInv (pack g) (U g) :=
  invTen_isInv_temporal (by rw [pack_g hg]; exact hg)

lemma q_eq (ξ : X 4) : q g ξ = quad (U g) ξ := by
  unfold q Mat.bil
  rw [← U_unpack hg]
  rfl

lemma dw_eq (h k : S) :
    dw g (unpack h) (unpack k) = deWitt (U g) h k := by
  unfold dw Mat.trace Mat.pair deWitt pair tr
  rw [← U_unpack hg]
  ein_tensor [raiseBoth_pair]

end

lemma raw_null (hx : Char g ξ) : quad (U g) ξ = 0 := (q_eq hx.temp ξ).symm.trans hx.null

lemma spatial (hx : Char g ξ) :
    mv (U g) ξ 0 ≠ 0 ∧ ξ.tail ≠ 0 := by
  obtain ⟨h, j, hj⟩ := null_spatial (by rw [pack_g hx.temp]; exact hx.temp) (raw_null hx) hx.ne
  exact ⟨h, fun h => hj (congrFun h j)⟩

lemma partner_pair (hx : Char g ξ) :
    PairNull (U g) ξ (timePartner (U g) ξ) :=
  timePartner_pair (raw_null hx) (spatial hx).1

/-! ### Gauge -/

/-- Inverse of `m ξ ∘ symMul ξ`, i.e. of contracting the gauge. -/
def bt (ξ w : X 4) : X 4 :=
  let d := (ξ ⬝ᵥ ξ)⁻¹
  d • ((2 : ℝ) • w - (d * (ξ ⬝ᵥ w)) • ξ)

lemma btL (ξ : X 4) : Linear ℝ (bt ξ) := by constructor <;> ein_tensor [bt, dotProduct]

lemma sq_pos {d} {x : X d} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  rw [← len_sq_dot]
  exact pow_pos (len_pos.mpr hx) _

lemma bt_left (hx : ξ ≠ 0) (w : X 4) :
    bt ξ (m ξ (symMul ξ w)) = w := by
  ein_tensor [m, mv, symMul, bt, dotProduct] with [mul_inv_cancel₀ (sq_pos hx).ne']

lemma bt_right (hx : ξ ≠ 0) (w : X 4) :
    m ξ (symMul ξ (bt ξ w)) = w := by
  ein_tensor [m, mv, symMul, bt, dotProduct] with [mul_inv_cancel₀ (sq_pos hx).ne']

/-- Euclidean gauge stripping. -/
def strip (ξ : X 4) (h : S) : S :=
  h - symMul ξ (bt ξ (m ξ h))

lemma stripL (ξ : X 4) : Linear ℝ (strip ξ) := by
  have j := (jL ξ).comp ((btL ξ).comp (mL ξ))
  exact (LinearMap.id - j.mk' _).isLinear

lemma strip_j (hx : ξ ≠ 0) (w : X 4) : strip ξ (symMul ξ w) = 0 := by
  rw [strip, bt_left hx, sub_self]

lemma strip_J (hx : ξ ≠ 0) (g : S) (w : X 4) : strip ξ (symJ g ξ w) = 0 := by
  rw [symJ, (stripL _).map_smul, strip_j hx, smul_zero]

lemma m_strip (hx : ξ ≠ 0) (h : S) : m ξ (strip ξ h) = 0 := by
  rw [strip, (mL _).map_sub, bt_right hx, sub_self]

lemma strip_eq {h : S} (hm : m ξ h = 0) : strip ξ h = h := by
  rw [strip, hm, (btL _).map_zero, (jL _).map_zero, sub_zero]

lemma m_scale (ξ : X 4) (t : ℝ) (h : S) :
    m (t • ξ) h = t • m ξ h := by
  ein_tensor [m, mv]

lemma j_scale (ξ : X 4) (t : ℝ) (w : X 4) :
    symMul (t • ξ) w = t • symMul ξ w := by
  ein_tensor [symMul]

lemma bt_scale (ξ : X 4) {t : ℝ} (ht : t ≠ 0) (w : X 4) :
    bt (t • ξ) w = (t⁻¹*t⁻¹) • bt ξ w := by
  ein_tensor [bt, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_inv] with
    [mul_inv_cancel₀ ht]

lemma strip_scale (ξ : X 4) {t : ℝ} (ht : t ≠ 0) : strip (t • ξ) = strip ξ := by
  funext h
  rw [strip, strip, m_scale, bt_scale ξ ht, j_scale, (btL _).map_smul,
    (jL _).map_smul, (jL _).map_smul]
  ein_tensor with [mul_inv_cancel₀ ht]

lemma j_eq (hg : Temporal g) (ξ w : X 4) :
    symMul ξ w = symJ (pack g) ξ ((1/2 : ℝ) • mv (U g) w) := by
  ein_tensor [symJ, mv, symMul] with [U_inv hg]

/-! ### Densitized symbol on symmetric tensors -/

abbrev ein (g : Mat 4) (ξ : X 4) := symEin (pack g) (U g) ξ

def einD (g : Mat 4) (ξ : X 4) (h : S) : S :=
  g.dens • raiseBoth (U g) (ein g ξ h)

section
variable (hg : Temporal g)
include hg

lemma ds_eq (ξ : X 4) (u : Mat 4) :
    dsym g ξ u = unpack (einD g ξ (pack u)) :=
  dsym_eq hg.isMetric ξ u

lemma einD_j (ξ w : X 4) : einD g ξ (symMul ξ w) = 0 := by
  rw [j_eq hg, einD, ein, symEin_symJ (U_inv hg), (raiseL _).map_zero, smul_zero]

omit hg in
lemma test_j (ξ w : X 4) (h : S) :
    dot (unpack (symMul ξ w)) (unpack h) = w ⬝ᵥ m ξ h := by
  ein_tensor [dot, symMul, m, mv, dotProduct]

lemma m_einD (ξ : X 4) (h : S) : m ξ (einD g ξ h) = 0 := by
  by_contra hm
  let w := m ξ (einD g ξ h)
  have h' := dot_dsym hg.isMetric ξ (unpack (symMul ξ w)) (unpack h)
  rw [ds_eq hg, ds_eq hg, pack_unpack, pack_unpack, einD_j hg, unpackL.map_zero, test_j,
    (dot_linear₂ _).map_zero] at h'
  exact (sq_pos hm).ne' h'

lemma ls_eq (ξ : X 4) (u : Mat 4) :
    lsym g ξ u =
      unpack (einD g ξ (pack u) + symMul ξ (m ξ (pack u))) + (ξ ⬝ᵥ ξ) • skew u := by
  rw [lsym_eq, ds_eq hg, len_sq_dot]
  rfl

lemma skew_ls (ξ : X 4) (u : Mat 4) :
    skew (lsym g ξ u) = (ξ ⬝ᵥ ξ) • skew u := by
  rw [ls_eq hg, skew_linear.map_add, skew_unpack, zero_add, skew_linear.map_smul, skew_skew]

lemma pack_ls (ξ : X 4) (u : Mat 4) :
    pack (lsym g ξ u) = einD g ξ (pack u) + symMul ξ (m ξ (pack u)) := by
  rw [ls_eq hg, packL.map_add, pack_unpack, packL.map_smul, pack_skew, smul_zero, add_zero]

lemma strip_ls (hx : ξ ≠ 0) (u : Mat 4) :
    strip ξ (pack (lsym g ξ u)) = einD g ξ (pack u) := by
  rw [pack_ls hg, (stripL _).map_add, strip_j hx, add_zero,
    strip_eq (m_einD hg ξ _)]

lemma bt_ls (hx : ξ ≠ 0) (u : Mat 4) :
    bt ξ (m ξ (pack (lsym g ξ u))) = m ξ (pack u) := by
  rw [pack_ls hg, (mL _).map_add, m_einD hg, zero_add, bt_left hx]

lemma lower_einD (ξ : X 4) (h : S) :
    g.dens⁻¹ • raiseBoth (pack g) (einD g ξ h) = ein g ξ h := by
  rw [einD, (raiseL _).map_smul, raise_inv (U_inv hg),
    inv_smul_smul₀ (Mat.dens_pos hg.isMetric.det).ne']

end

/-! ### Kernel -/

/-- The reduced kernel, on characteristics: transverse and satisfying Einstein. -/
structure Ker (g : Mat 4) (ξ : X 4) (h : S) : Prop where
  meq : m ξ h = 0
  c : symC (U g) ξ h = 0

variable {u : Mat 4}

lemma ker_of (hx : Char g ξ) (hu : lsym g ξ u = 0) :
    u = unpack (pack u) ∧ Ker g ξ (pack u) := by
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · have hs := skew_ls hx.temp ξ u
    rw [hu, skew_linear.map_zero] at hs
    have hz := (smul_eq_zero.mp hs.symm).resolve_left (sq_pos hx.ne).ne'
    rw [skew, sym_eq, sub_eq_zero] at hz
    exact hz
  · rw [← bt_ls hx.temp hx.ne, hu, packL.map_zero, (mL _).map_zero, (btL _).map_zero]
  · apply (symEin_eq_zero (U_inv hx.temp) (partner_pair hx) _).mp
    change ein g ξ _ = 0
    rw [← lower_einD hx.temp, ← strip_ls hx.temp hx.ne, hu, packL.map_zero,
      (stripL _).map_zero, (raiseL _).map_zero, smul_zero]

lemma ker_ex (hx : Char g ξ) (hu : lsym g ξ u = 0) :
    ∃ h, u = unpack h ∧ Ker g ξ h := ⟨_, ker_of hx hu⟩

variable {h : S}

lemma Ker.ls (k : Ker g ξ h) (hx : Char g ξ) :
    lsym g ξ (unpack h) = 0 := by
  rw [ls_eq hx.temp, skew_unpack, smul_zero, add_zero, pack_unpack, k.meq, (jL _).map_zero,
    add_zero, einD, ein, (symEin_eq_zero (U_inv hx.temp) (partner_pair hx) _).mpr k.c,
    (raiseL _).map_zero, smul_zero, unpackL.map_zero]

lemma Ker.trace (k : Ker g ξ h) (hx : Char g ξ) :
    tr (U g) h = 0 := by
  have hv : mv h (mv (U g) ξ) = (half * tr (U g) h) • ξ := sub_eq_zero.mp k.c
  have hz : (half * tr (U g) h) * (ξ ⬝ᵥ ξ) = 0 := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← hv, dot_mv, bil_comm, ← dot_mv,
      show mv h ξ = 0 from k.meq, dotProduct_zero]
  have hz' := (mul_eq_zero.mp hz).resolve_right (sq_pos hx.ne).ne'
  exact (mul_eq_zero.mp hz').resolve_left (by simp [half])

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ∞}
  {y z : E → X 4} {a : E → S}

@[local est] lemma pack_c {m : E → Mat 4} (h : CAt k m x) :
    CAt k (fun t => pack (m t)) x := by
  exact (packL.mk' _).toContinuousLinearMap.contDiff.contDiffAt.comp x h

@[local est] lemma unpack_c (ha : CAt k a x) :
    CAt k (fun t => unpack (a t)) x := by unfold unpack; est

@[local est] lemma m_c (hy : CAt k y x) (ha : CAt k a x) :
    CAt k (fun t => m (y t) (a t)) x := by unfold m mv; est

@[local est] lemma j_c (hy : CAt k y x) (hz : CAt k z x) :
    CAt k (fun t => symMul (y t) (z t)) x := by unfold symMul; est

@[local est] lemma bt_c (hy : CAt k y x) (hz : CAt k z x) (h : y x ≠ 0) :
    CAt k (fun t => bt (y t) (z t)) x := by dsimp only [bt]; est <;> exact (sq_pos h).ne'

@[local est] lemma strip_c (hy : CAt k y x) (ha : CAt k a x) (h : y x ≠ 0) :
    CAt k (fun t => strip (y t) (a t)) x := by unfold strip; est

end

attribute [local est] pack_c unpack_c m_c j_c bt_c strip_c q_c

section

/-!
## Polarization via screen frames

Use overlapping local spatial Gram frames and a square partition. The
screen identities identify deWitt on the kernel as twice the Euclidean
dot product of the two TT coordinates.
-/

variable {g : Mat 4} {ξ : X 4} {e : Basis2 ℝ} {h : S}

/-- Identify kernel with TT plane. -/
def sectionTT (g : Mat 4) (ξ : X 4) (e : Basis2 ℝ) (v : X 2) : S :=
  strip ξ (liftTT (pack g) e v)

lemma sectionL (g : Mat 4) (ξ : X 4) (e : Basis2 ℝ) : Linear ℝ (sectionTT g ξ e) :=
  (stripL ξ).comp (liftTT_linear _ _)

section
variable (hx : Char g ξ) (he : Screen (pack g) ξ e)
include hx he

lemma section_ker (v : X 2) : Ker g ξ (sectionTT g ξ e v) where
  meq := m_strip hx.ne _
  c := by
    rw [sectionTT, strip, Linear.map_sub (symC_linear (U g) ξ), symC_lift (U_inv hx.temp) he,
      j_eq hx.temp, symC_symJ (U_inv hx.temp), raw_null hx, zero_smul, sub_zero]

lemma read_section (v : X 2) : readTT e (sectionTT g ξ e v) = v := by
  rw [sectionTT, strip, Linear.map_sub (readTT_linear e), readTT_lift he, j_eq hx.temp,
    readTT_symJ he, sub_zero]

lemma read_inj (k : Ker g ξ h) (hr : readTT e h = 0) : h = 0 := by
  calc
    h = strip ξ h := (strip_eq k.meq).symm
    _ = 0 := by
      rw [gauge_of_read_zero (U_inv hx.temp) (partner_pair hx) he k.c hr, strip_J hx.ne]

lemma section_read (k : Ker g ξ h) : sectionTT g ξ e (readTT e h) = h := by
  have k' := section_ker hx he (readTT e h)
  apply sub_eq_zero.mp
  apply read_inj hx he
  · exact ⟨by rw [(mL _).map_sub, k'.meq, k.meq, sub_self],
           by rw [Linear.map_sub (symC_linear (U g) ξ), k'.c, k.c, sub_self]⟩
  · rw [Linear.map_sub (readTT_linear e), read_section hx he, sub_self]

lemma dw_read {k : S} (hh : Ker g ξ h) (hk : Ker g ξ k) :
    dw g (unpack h) (unpack k) = 2 * (readTT e h ⬝ᵥ readTT e k) := by
  rw [dw_eq hx.temp]
  exact deWitt_screen (U_inv hx.temp) (partner_pair hx) he hh.c hk.c

end

def chartScr (g : Mat 4) (ξ : X 4) (i : Fin 3) :=
  gramScreen i (pack g) ξ.tail

lemma chart_screen (hg : Temporal g) {i : Fin 3} (hi : ξ.tail i ≠ 0) :
    Screen (pack g) ξ (chartScr g ξ i) :=
  gramScreen_screen (by rw [pack_g hg]; exact hg) hi

/-- TT slots, one zero slot convenient for indexing. -/
def slot : Fin 3 → X 2 := ![Pi.single 0 1, Pi.single 1 1, 0]

lemma slot_frame (w : ℝ) (x : X 2) :
    (∑ j, (2 * ((w • slot j) ⬝ᵥ x)) • w • slot j) = (2*w^2) • x := by
  funext i
  fin_cases i <;>
    simp [Fin.sum_univ_three, slot, smul_dotProduct] <;> ring

lemma slot_trace (w : ℝ) :
    (∑ j, 2 * ((w • slot j) ⬝ᵥ (w • slot j))) = (2*w^2) * 2 := by
  simp [Fin.sum_univ_three, slot, smul_dotProduct]
  ring

open Filter Topology

/-! ### Weights `w` for combining charts, normalized also for TT factor of 2 -/

namespace Part
variable {y : X 3}

def mark (i : Fin 3) (y : X 3) : ℝ := y i ^ 2 / (y ⬝ᵥ y) - 1/4

def a (i : Fin 3) (y : X 3) : ℝ := Real.smoothTransition (mark i y)

def b (y : X 3) : ℝ := ∑ i, 2 * a i y ^ 2

def w (i : Fin 3) (y : X 3) : ℝ := a i y / Real.sqrt (b y)

lemma b_pos (h : y ≠ 0) : 0 < b y := by
  apply Finset.sum_pos'
  · intro i _; positivity
  have hm : 0 < ∑ i, mark i y := by
    unfold mark
    rw [Finset.sum_sub_distrib, ← Finset.sum_div,
      show ∑ i, y i ^ 2 = y ⬝ᵥ y from by simp only [sq, dotProduct],
      div_self (sq_pos h).ne']
    norm_num
  obtain ⟨i, hi, hp⟩ : ∃ i ∈ Finset.univ, 0 < mark i y := by
    by_contra! h'
    exact hm.not_ge (Finset.sum_nonpos h')
  exact ⟨i, hi, mul_pos two_pos (pow_pos (Real.smoothTransition.pos_of_pos hp) _)⟩

lemma square (h : y ≠ 0) : ∑ i, 2 * w i y ^ 2 = 1 := by
  have hp := b_pos h
  simp only [w, div_pow, Real.sq_sqrt hp.le, ← mul_div_assoc, ← Finset.sum_div]
  exact div_self hp.ne'

lemma mark_c (i : Fin 3) (h : y ≠ 0) : CAt ⊤ (mark i) y := by
  unfold mark; est; exact (sq_pos h).ne'

lemma w_c (i : Fin 3) (h : y ≠ 0) : CAt ⊤ (w i) y := by
  have ha (i) : CAt ⊤ (a i) y :=
    Real.smoothTransition.contDiffAt.comp y (mark_c i h)
  have hb : CAt ⊤ b y := by unfold b; est
  exact (ha i).div (hb.sqrt (b_pos h).ne') (Real.sqrt_pos.2 (b_pos h)).ne'

lemma w_zero (i : Fin 3) (h : y ≠ 0) (hi : y i = 0) : ∀ᶠ z in 𝓝 y, w i z = 0 := by
  have hn : mark i y < 0 := by unfold mark; rw [hi]; norm_num
  filter_upwards [(mark_c i h).continuousAt.eventually (gt_mem_nhds hn)] with z hz
  change mark i z < 0 at hz
  rw [w, a, Real.smoothTransition.zero_of_nonpos hz.le, zero_div]

lemma w_smul (i : Fin 3) (y : X 3) {t : ℝ} (ht : t ≠ 0) : w i (t • y) = w i y := by
  have hm (i) : mark i (t • y) = mark i y := by
    simp only [mark, smul_dotProduct, dotProduct_smul, Pi.smul_apply, smul_eq_mul,
      div_eq_mul_inv, mul_inv]
    tens_ring [mul_inv_cancel₀ ht]
  simp only [w, b, a, hm]

end Part

open Root.Part

/-! ### Final frame -/

/-- Patched polarizer. -/
def proj (g : Mat 4) (ξ : X 4) (k : Polar) : Mat 4 :=
  unpack (sectionTT g ξ (chartScr g ξ k.1) (w k.1 ξ.tail • slot k.2))

lemma proj_zero {i : Fin 3} (h : w i ξ.tail = 0) (j) :
    proj g ξ (i, j) = 0 := by
  dsimp only [proj]
  rw [h, zero_smul, (sectionL ..).map_zero, unpackL.map_zero]

lemma proj_patch (hx : Char g ξ) (i) :
    (∀ j, lsym g ξ (proj g ξ (i, j)) = 0) ∧
    (∑ j, dw g (proj g ξ (i, j)) (proj g ξ (i, j))) = (2 * w i ξ.tail ^ 2) * 2 ∧
    (∀ u, lsym g ξ u = 0 →
        (∑ j, dw g (proj g ξ (i, j)) u • proj g ξ (i, j)) = (2 * w i ξ.tail ^ 2) • u) := by
  by_cases hn : ξ.tail i = 0
  · have z := (w_zero i (spatial hx).2 hn).self_of_nhds
    have d : dw g 0 0 = 0 := by
      ein_tensor [dw, Mat.trace, Mat.pair]
    simp [proj_zero z, z, d, (lsym_linear (R := ℝ) g ξ).map_zero]
  have he := chart_screen hx.temp hn
  dsimp only [proj]
  refine ⟨fun _ => (section_ker hx he _).ls hx, ?_, ?_⟩
  · rw [← slot_trace]
    exact Finset.sum_congr rfl fun j _ => by
      rw [dw_read hx he (section_ker hx he _) (section_ker hx he _), read_section hx he]
  · intro u hu
    obtain ⟨h, rfl, k⟩ := ker_ex hx hu
    simp only [dw_read hx he (section_ker hx he _) k, read_section hx he]
    simp only [← unpackL.map_smul, ← (sectionL ..).map_smul]
    rw [← unpackL.map_sum, ← (sectionL ..).map_sum, slot_frame,
      (sectionL ..).map_smul, section_read hx he k]

lemma proj_smul (g : Mat 4) (ξ : X 4) {t : ℝ} (ht : t ≠ 0) :
    proj g (t • ξ) = proj g ξ := by
  funext k
  unfold proj sectionTT chartScr
  rw [show (t • ξ).tail = t • ξ.tail from rfl, w_smul _ _ ht,
    gramScreen_smul _ _ _ ht, strip_scale ξ ht]

lemma lift_c {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → S} {e : E → Basis2 ℝ} {v : E → X 2} {x : E}
    (hg : CAt ⊤ g x) (he : CAt ⊤ e x) (hv : CAt ⊤ v x) :
    CAt ⊤ (fun t => liftTT (g t) (e t) (v t)) x := by
  have hm (i) : CAt ⊤ (fun t => mv (g t) (e t i)) x :=
    m_c (CAt.Rules.apply he) hg
  dsimp only [liftTT]
  est

lemma proj_c (hg : Temporal g) (h : ξ.tail ≠ 0) :
    CAt ⊤ (Function.uncurry proj) (g, ξ) := by
  have ht : CAt ⊤ (fun p : Mat 4 × X 4 => p.2.tail) (g, ξ) := by est
  apply contDiffAt_pi.mpr
  rintro ⟨i, j⟩
  by_cases hi : ξ.tail i = 0
  · apply contDiffAt_const (c := (0 : Mat 4)) |>.congr_of_eventuallyEq
    filter_upwards [ht.continuousAt.eventually (w_zero i h hi)] with p hp
    exact proj_zero hp j
  have hp : CAt ⊤ (fun p : Mat 4 × X 4 => pack p.1) (g, ξ) := by est
  have hgr := gramScreen_smooth (g := pack g) (by rw [pack_g hg]; exact hg) hi
  have hc := hgr.comp (g, ξ) (hp.prodMk ht)
  have hw := (w_c i h).comp (g, ξ) ht
  have hl := lift_c hp hc (hw.smul (contDiffAt_const (c := slot j)))
  have hs := strip_c contDiffAt_snd hl (show ξ ≠ 0 from fun e => h (by rw [e]; rfl))
  exact unpack_c hs

lemma proj_spec : PolarSpec proj where
  smooth := proj_c
  homo := proj_smul
  kernel hx k := (proj_patch hx k.1).1 k.2
  parseval hx hu := by
    rw [Fintype.sum_prod_type]
    simp only [(proj_patch hx _).2.2 _ hu, ← Finset.sum_smul, square (spatial hx).2, one_smul]
  two hx := by
    rw [Fintype.sum_prod_type]
    simp only [(proj_patch hx _).2.1, ← Finset.sum_mul, square (spatial hx).2, one_mul]

end

section

/-!
## Smooth inverse numerator

`numer` constructs the inverse of the reduced symbol, after multiplying by
`q` to cancel the simple pole. On transverse tensors, up to gauge stripping
and lowering indices, this is just twice densitized inverse weight times
trace reversal ([V] C2/D1). `Char.res_eq` identifies its value on the cone.
-/

def transN (g : Mat 4) (ξ : X 4) (h : S) : S :=
  strip ξ ((2 : ℝ) • rev (pack g) (U g)
    (g.dens⁻¹ • raiseBoth (pack g) (strip ξ h)))

def gaugeN (g : Mat 4) (ξ : X 4) (h : S) : S :=
  q g ξ • symMul ξ (bt ξ (bt ξ (m ξ h)))

def numer (g : Mat 4) (ξ : X 4) (u : Mat 4) : Mat 4 :=
  unpack (transN g ξ (pack u) + gaugeN g ξ (pack u)) +
    (q g ξ * (ξ ⬝ᵥ ξ)⁻¹) • skew u

lemma smulL {E : Type} [AddCommGroup E] [Module ℝ E] (a : ℝ) :
    Linear ℝ (fun x : E => a • x) :=
  IsLinearMap.isLinearMap_smul _

lemma addL {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    {f g : E → F} (hf : Linear ℝ f) (hg : Linear ℝ g) :
    Linear ℝ (fun x => f x + g x) :=
  (hf.mk' _ + hg.mk' _).isLinear

lemma numerL (g : Mat 4) (ξ : X 4) : Linear ℝ (numer g ξ) := by
  have t : Linear ℝ (transN g ξ) :=
    (stripL _).comp <| (smulL _).comp <| Linear.comp (rev_linear ..) <| (smulL _).comp <|
      (raiseL _).comp <| stripL _
  have j : Linear ℝ (gaugeN g ξ) :=
    (smulL _).comp <| (jL _).comp <| (btL _).comp <| (btL _).comp <| mL _
  exact addL (unpackL.comp ((addL t j).comp packL)) ((smulL _).comp skew_linear)

lemma gaugeN_smul (g : Mat 4) (ξ : X 4) {t : ℝ} (ht : t ≠ 0) (h : S) :
    gaugeN g (t • ξ) h = gaugeN g ξ h := by
  unfold gaugeN
  rw [q_smul, j_scale, bt_scale ξ ht, bt_scale ξ ht, m_scale]
  simp only [(btL _).map_smul, (jL _).map_smul]
  ein_tensor with [mul_inv_cancel₀ ht]

lemma numer_smul (g : Mat 4) (ξ : X 4) {t : ℝ} (ht : t ≠ 0) :
    numer g (t • ξ) = numer g ξ := by
  funext u
  unfold numer transN
  rw [strip_scale ξ ht, gaugeN_smul g ξ ht, q_smul]
  congr 2
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_inv]
  tens_ring [mul_inv_cancel₀ ht]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {k : ℕ∞}
  {g : E → Mat 4} {ξ : E → X 4} {a b c : E → S}

@[local est] lemma U_c (hg : CAt k g x) (hd : Temporal (g x)) :
    CAt k (fun t => U (g t)) x :=
  pack_c <| (unpack_c <| pack_c hg).matInv (by rw [pack_g hd]; exact hd.isMetric.det)

@[local est] lemma skew_c (hg : CAt k g x) :
    CAt k (fun t => skew (g t)) x := by unfold skew sym; est

@[local est] lemma rev_c (ha : CAt k a x) (hb : CAt k b x) (hc : CAt k c x) :
    CAt k (fun t => rev (a t) (b t) (c t)) x := by unfold rev tr; est

@[local est] lemma raise_c (ha : CAt k a x) (hb : CAt k b x) :
    CAt k (fun t => raiseBoth (a t) (b t)) x := by unfold raiseBoth; est

end

attribute [local est] U_c skew_c rev_c raise_c

variable {g : Mat 4} {ξ : X 4}

lemma numer_c (u : Mat 4) (hg : Temporal g) (hx : ξ ≠ 0) :
    CAt ⊤ (fun t : Mat 4 × X 4 × Mat 4 => numer t.1 t.2.1 t.2.2) (g, ξ, u) := by
  have hd := hg.isMetric.det
  have hv := (Mat.dens_pos hg.isMetric.det).ne'
  have h := (sq_pos hx).ne'
  unfold numer transN gaugeN
  est <;> assumption

/-! ### Inversion -/

lemma transN_ls (hg : Temporal g) (hx : ξ ≠ 0) (u : Mat 4) :
    transN g ξ (pack (lsym g ξ u)) = q g ξ • strip ξ (pack u) := by
  unfold transN
  rw [strip_ls hg hx, lower_einD hg, q_eq hg, ← (stripL _).map_smul,
    symEin_rev (U_inv hg), (stripL _).map_add, strip_J hx, zero_add]

lemma numer_left (hg : Temporal g) (hx : ξ ≠ 0) (u : Mat 4) :
    numer g ξ (lsym g ξ u) = q g ξ • u := by
  rw [numer, transN_ls hg hx, gaugeN, bt_ls hg hx, ← smul_add, strip, sub_add_cancel,
    skew_ls hg, smul_smul, mul_assoc, inv_mul_cancel₀ (sq_pos hx).ne', mul_one, unpackL.map_smul,
    ← smul_add, ← sym_eq, skew, add_sub_cancel]

open Filter Topology

lemma q_reg (hg : Temporal g) (ξ : X 4) : CAt 1 (q g) ξ :=
  q_c contDiffAt_const contDiffAt_id hg.isMetric.det

lemma time_transverse (hx : Char g ξ) :
    g.inv.bil ξ (axis (X 4) 0) ≠ 0 := by
  rw [hx.temp.isMetric.inv.symm.bil, Mat.bil_axis_left, ← U_unpack hx.temp]
  exact (spatial hx).1

lemma q_pd (hg : Temporal g) (ξ : X 4) :
    pd (0 : Fin 4) (q g) ξ = 2 * g.inv.bil ξ (axis (X 4) 0) := by
  rw [hg.isMetric.inv.symm.bil, ← dqk hg.isMetric]
  exact fderiv_right (diff_q hg.isMetric) _

lemma numer_right_off (hg : Temporal g) (hx : ξ ≠ 0) (hq : q g ξ ≠ 0) (u : Mat 4) :
    lsym g ξ (numer g ξ u) = q g ξ • u := by
  have hs : Function.Surjective (lsym (R := ℝ) g ξ) := by
    refine LinearMap.surjective_of_injective (f := (lsym_linear (R := ℝ) g ξ).mk' _) ?_
    intro a b hab
    change lsym g ξ a = lsym g ξ b at hab
    rw [← inv_smul_smul₀ hq a, ← inv_smul_smul₀ hq b]
    rw [← numer_left hg hx, ← numer_left hg hx, hab]
  obtain ⟨v, rfl⟩ := hs u
  rw [numer_left hg hx, (lsym_linear g ξ).map_smul]

lemma numer_right (hg : Temporal g) (hx : ξ ≠ 0) (u : Mat 4) :
    lsym g ξ (numer g ξ u) = q g ξ • u := by
  -- By continuity it suffices to work off the cone.
  by_contra bad
  have hn : ContinuousAt (fun y => numer g y u) ξ :=
    (numer_c u hg hx).continuousAt.comp
      (f := fun y => (g, y, u))
      (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const))
  have h : ContinuousAt (fun y => lsym g y (numer g y u)) ξ :=
    (lsym_smooth (det_base hg.isMetric) ξ _).continuousAt.comp
      (f := fun y => (g, y, numer g y u))
      (continuousAt_const.prodMk (continuousAt_id.prodMk hn))
  have he : q g =ᶠ[𝓝 ξ] fun _ => 0 := by
    have h' : ContinuousAt (fun y => q g y • u) ξ :=
      (q_reg hg ξ).continuousAt.smul continuousAt_const
    filter_upwards [eventually_ne_nhds hx, (h.ne_iff_eventually_ne h').mp bad] with y hy hne
    exact not_ne_iff.mp fun ho => hne (numer_right_off hg hy ho u)
  apply mul_ne_zero (show (2 : ℝ) ≠ 0 from two_ne_zero)
    (time_transverse ⟨hg, hx, he.eq_of_nhds⟩)
  rw [← q_pd hg, pd_congr _ he, pd_const]

end

end

-- end internal

/-! ## Results -/

public section
variable {g : Mat 4} {ξ : X 4} {u v : Mat 4}

namespace Char

lemma tail_ne (hx : Char g ξ) : ξ.tail ≠ 0 := /-impl-/ (spatial hx).2

lemma height_ne (hx : Char g ξ) : g.inv.mv ξ 0 ≠ 0 := /-impl-/ by
  rw [← U_unpack hx.temp]
  exact (spatial hx).1

/-- Description of the reduced kernel. -/
lemma kernel_iff (hx : Char g ξ) :
    lsym g ξ u = 0 ↔
      u.Symm ∧ u.mv ξ = 0 ∧ u.mv (g.inv.mv ξ) = 0 ∧ g.trace u = 0 := /-impl-/ by
  unfold Mat.trace
  rw [← U_unpack hx.temp]
  constructor
  · intro hu
    obtain ⟨h, rfl, k⟩ := ker_ex hx hu
    refine ⟨unpack_swap _, k.meq, ?_, k.trace hx⟩
    have hc := k.c
    rw [symC, k.trace hx, mul_zero, zero_smul, sub_zero] at hc
    exact hc
  · rintro ⟨hs, h1, h2, h3⟩
    obtain ⟨h, rfl⟩ : ∃ h, u = unpack h := ⟨_, (unpack_pack_eq hs).symm⟩
    refine Ker.ls ⟨h1, ?_⟩ hx
    rw [symC, show tr (U g) h = 0 from h3, mul_zero, zero_smul, sub_zero]
    exact h2

/-- Reduced kernel elements lie in the Einstein kernel and satisfy the elliptic gauge. -/
lemma constraints (hx : Char g ξ) (hu : lsym g ξ u = 0) :
    u.Symm ∧ u.mv ξ = 0 ∧ dsym g ξ u = 0 := /-impl-/ by
  obtain ⟨h, rfl, k⟩ := ker_ex hx hu
  refine ⟨unpack_swap _, k.meq, ?_⟩
  rw [ds_eq hx.temp, ← strip_ls hx.temp hx.ne, hu, packL.map_zero, (stripL _).map_zero,
    unpackL.map_zero]

/-- On a root polarization, the first-order (one-letter) part of the
linearization gets no contribution from gauge fixing. -/
lemma lin_vel (hx : Char g ξ) (hu : lsym g ξ u = 0) (B G : Jt ℝ) :
    lin B G (vel ξ u) = dE G (vel ξ u) := /-impl-/ by
  obtain ⟨hs, hn, _⟩ := hx.constraints hu
  rw [lin_eq, add_eq_left]
  funext i j
  simp only [gc, p1, p2, Tay.skew, unpack_ten, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply]
  simp only [Tay.sym, mat, vel]
  have h (i : Fin 4) : ∑ k, u i k * ξ k = 0 := congrFun hn i
  tens_ring [hs, h]

/-- Crossing form on the kernel. -/
lemma cross (hx : Char g ξ) (hu : lsym g ξ u = 0) (hv : lsym g ξ v = 0) (ζ : X 4) :
    dot u (fderiv ℝ (fun y => lsym g y v) ξ ζ) =
      g.dens * g.inv.bil ξ ζ * dw g u v := /-impl-/ by
  obtain ⟨eu, ku⟩ := ker_of hx hu
  obtain ⟨ev, kv⟩ := ker_of hx hv
  conv => rhs; rw [eu, ev, dw_eq hx.temp]
  exact Tay.crossing hx.temp.isMetric ku.c kv.c ku.meq kv.meq (constraints hx hu).1 ζ

/-- DeWitt positivity on physical components. -/
lemma dw_pos (hx : Char g ξ) (hu : lsym g ξ u = 0) (hn : u ≠ 0) :
    0 < dw g u u := /-impl-/ by
  obtain ⟨h, rfl, k⟩ := ker_ex hx hu
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx.tail_ne
  have he := chart_screen hx.temp (ξ := ξ) (i := i) hi
  have hr : readTT (chartScr g ξ i) h ≠ 0 := fun hf =>
    hn (by rw [read_inj hx he k hf, unpackL.map_zero])
  rw [dw_read hx he k k, ← len_sq_dot]
  exact mul_pos two_pos (pow_pos (len_pos.mpr hr) _)

/-- Pure polarization quadratic stress on opposite frequencies. -/
lemma qsym_null (hx : Char g ξ) (hu : lsym g ξ u = 0) :
    qsym g ξ u (-ξ) u =
      fun i j => -(g.dens / 4 * dw g u u) * (g.inv.mv ξ i * g.inv.mv ξ j) := /-impl-/ by
  obtain ⟨eu, ku⟩ := ker_of hx hu
  have eq : dw g u u = deWitt (U g) (pack u) (pack u) := by
    rw [← dw_eq hx.temp, ← eu]
  simp only [eq]
  exact Tay.qsym_null hx.temp.isMetric hx.null ku.c

end Char

lemma polar_spec : PolarSpec pol := /-impl-/
  Classical.epsilon_spec (p := PolarSpec) ⟨proj, proj_spec⟩

lemma res_spec : ResSpec res := /-impl-/
  Classical.epsilon_spec (p := ResSpec) ⟨numer, {
    smooth := numer_c
    homo := numer_smul
    add := fun g ξ => (numerL g ξ).map_add
    smul := fun g ξ => (numerL g ξ).map_smul
    left := numer_left
    right := numer_right }⟩

open Filter Topology

/-- Differentiate the numerator identity in time frequency. -/
lemma pd_res (hg : Temporal g) (hx : ξ ≠ 0) (u : Mat 4) :
    pd (0 : Fin 4) (fun y => lsym g y (res g ξ u)) ξ +
      lsym g ξ (pd (0 : Fin 4) (fun y => res g y u) ξ) =
    (2 * g.inv.bil ξ (axis (X 4) 0)) • u := /-impl-/ open scoped Accelerate in by
  have hl : CAt ⊤ (fun z => lsym g z.1 z.2) (ξ, res g ξ u) :=
    (lsym_smooth (det_base hg.isMetric) ξ (res g ξ u)).chain
      (f := fun z => (g, z)) (by est)
  have hr : CAt ⊤ (fun y => res g y u) ξ :=
    (res_spec.smooth u hg hx).chain (f := fun y => (g, y, u)) (by est)
  have hfd (x v) : fderiv ℝ (lsym g ξ) x v = lsym g ξ v :=
    DFunLike.congr_fun (((lsym_linear (R := ℝ) g ξ).mk' _).toContinuousLinearMap.fderiv) v
  have hd := pd_chain₂ (lsym g) (a := fun x => x) (b := fun y => res g y u)
    (hl.diff le_top) differentiableAt_id (hr.diff le_top) (0 : Fin 4)
  rw [pd_id, hfd, ← pd] at hd
  have he : (fun y => lsym g y (res g y u)) =ᶠ[𝓝 ξ] fun y => q g y • u :=
    (eventually_ne_nhds hx).mono fun _ hy => res_spec.right hg hy u
  rw [← hd, pd_congr _ he, pd_smul _ (q_reg hg ξ).diff1 (differentiableAt_const u),
    pd_const, smul_zero, add_zero, q_pd hg]

namespace Char

lemma res_ker (hx : Char g ξ) (u : Mat 4) :
    lsym g ξ (res g ξ u) = 0 := /-impl-/ by
  rw [res_spec.right hx.temp hx.ne, hx.null, zero_smul]

lemma dw_res (hx : Char g ξ) (u : Mat 4) (hv : lsym g ξ v = 0) :
    dw g v (res g ξ u) = 2 / g.dens * dot v u := /-impl-/ by
  have h := congrArg (dot v) (pd_res hx.temp hx.ne u)
  rw [(dot_linear₂ _).map_add, dot_lsym hx.temp.isMetric, hv, (dot_linear₂ _).map_zero,
    add_zero, (dot_linear₂ _).map_smul, smul_eq_mul] at h
  rw [pd, cross hx hv (res_ker hx u)] at h
  apply mul_left_cancel₀ (mul_ne_zero (Mat.dens_pos hx.temp.isMetric.det).ne' (time_transverse hx))
  rw [h]
  field_simp [(Mat.dens_pos hx.temp.isMetric.det).ne']

/-- Residue quadratic form: positive unless the residue vanishes on this input. -/
lemma res_pos (hx : Char g ξ) (u : Mat 4) :
    0 < dot (res g ξ u) u ∨ res g ξ u = 0 := /-impl-/ by
  refine or_iff_not_imp_right.mpr fun h => ?_
  have k := hx.res_ker u
  have p := hx.dw_pos k h
  rw [hx.dw_res u k] at p
  exact pos_of_mul_pos_right p (div_nonneg two_pos.le (Mat.dens_pos hx.temp.isMetric.det).le)

/-- Residue formula on characteristics. -/
lemma res_eq (hx : Char g ξ) (u : Mat 4) :
    res g ξ u = (2 / g.dens) • ∑ i, dot (pol g ξ i) u • pol g ξ i := /-impl-/ by
  rw [← polar_spec.parseval hx (res_ker hx u), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dw_res hx u (polar_spec.kernel hx i), smul_smul]

end Char

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root
