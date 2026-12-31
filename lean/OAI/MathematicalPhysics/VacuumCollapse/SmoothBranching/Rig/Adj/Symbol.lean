module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Adj.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom

/-!
# The positive commutator symbol

Here we give estimates conditional on
escape and algebraic identities; the verification using the physics
comes later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Adj

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.Grow

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open Ultra _root_.Filter _root_.Set
open Complex (I)
open scoped Topology _root_.ContDiff RealInnerProductSpace
open scoped FastInstances FastInstances.Normed Matrix Matrix.Norms.Elementwise
open scoped FastInstances.Elementwise Speed

sb_fix_matrix

/-- Embed a scalar into imaginary multiple of identity. -/
def ix : ℝ →L[ℝ] CM :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip (I • (1 : CM))

theorem ix_eq (r : ℝ) : ix r = r • I • (1 : CM) := rfl

abbrev Scalar := Phase → ℝ

structure SymData where
  P : Op
  χ : X4 → ℝ
  A : Scalar
  off : Scalar
  inv : Code
  pen : Scalar

namespace SymData

variable (d : SymData)

/-- Imaginary multiple of the scalar escape symbol. -/
def iA (z : Phase) : CM := ix (d.A z)

/-- Derivative part of `iA # m`, where `m` is full differential symbol. -/
def D : Code := cap d.iA d.P.sym

/-- Correction. Here `inv · lead = off · Id` away from coordinate boundaries.
Outside the cone region `off` is 1; `D · inv` eliminates
large terms there. In addition we pay for `pen · lead`, to give
an elliptic penalty in the final positivity argument. -/
def C (z : Phase) : CM :=
  d.D z * d.inv z + d.pen z • d.P.lead z

def T (z : Phase) : CM := d.χ z.1 • d.iA z

def U (z : Phase) : CM := d.χ z.1 • (d.C z - d.iA z)

/-- Target density without penalty. -/
def H (z : Phase) : CM :=
  oneTerm d.P.lead d.iA z - (1 - d.off z) • d.D z

def density (z : Phase) : CM :=
  d.H z + d.pen z • (d.P.lead z * d.P.lead z)

/-- Flux term which ultimately cancels when summing over recenterings. -/
def flux (z : Phase) : CM :=
  d.A z • ∑ i : Ix4, pd i d.χ z.1 • dv i d.P.lead z

/-- Expansion of commutator pairing, minus flux. -/
def J (z : Phase) : CM :=
  sharp d.P.sym d.T z + sharp d.U d.P.sym z - d.flux z

/-- Error amount by which `J` differs from `χ density`. -/
def error (z : Phase) : CM :=
  (oneTerm d.P.low d.T z + twoTerm d.P.sym d.T z)
  + d.χ z.1 • (d.C z * d.P.low z + cap d.C d.P.sym z)

end SymData

theorem Op.diffFreq (P : Op) (z : Phase) :
    DifferentiableAt ℝ (fun ξ => P.sym (z.1, ξ)) z.2 := by
  unfold Op.sym
  apply DifferentiableAt.fun_neg
  apply DifferentiableAt.fun_sum
  intro w _
  exact ((cd_mon (n := 1) w).differentiable (by decide) _).smul (differentiableAt_const (P.c w z.1))

theorem Op.splitFreq (P : Op) (i : Ix4) (z : Phase) :
    dv i P.sym z = dv i P.lead z + dv i P.low z :=
  (add_sub_cancel (dv i P.lead z) _).symm.trans (congrArg (_ + ·)
    (pd_sub (i := i) (P.diffFreq z) (P.leading.diffFreq z)).symm)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {z : Phase} {n : ℕ∞ω}

theorem cd_dxslice {f : Phase → F} (h : ContDiffAt ℝ n f z) :
    ContDiffAt ℝ n (fun x => f (x, z.2)) z.1 :=
  ContDiffAt.comp z.1 (g := f) h (contDiffAt_id.prodMk contDiffAt_const)

theorem cd_dvslice {f : Phase → F} (h : ContDiffAt ℝ n f z) :
    ContDiffAt ℝ n (fun ξ => f (z.1, ξ)) z.2 :=
  ContDiffAt.comp z.2 (g := f) h (contDiffAt_const.prodMk contDiffAt_id)

namespace SymData

variable {d : SymData}

theorem dx_T (hχ : ContDiffAt ℝ 1 d.χ z.1) (ha : ContDiffAt ℝ 1 d.iA z) (i : Ix4) :
    dx i d.T z = pd i d.χ z.1 • d.iA z + d.χ z.1 • dx i d.iA z :=
  pd_fun_smul (hχ.differentiableAt (by decide)) ((cd_dxslice ha).differentiableAt (by decide))

theorem one_T (hχ : ContDiffAt ℝ 1 d.χ z.1) (ha : ContDiffAt ℝ 1 d.iA z) :
    oneTerm d.P.sym d.T z =
      oneTerm d.P.low d.T z + d.flux z + d.χ z.1 • oneTerm d.P.lead d.iA z := by
  unfold oneTerm flux
  simp only [d.P.splitFreq, dx_T hχ ha]
  have e : d.iA z = d.A z • I • (1 : CM) := rfl
  rw [e]
  cm_ring

theorem J_formula (hχ : ContDiffAt ℝ 1 d.χ z.1) (ha : ContDiffAt ℝ 2 d.iA z)
    (hc : ContDiffAt ℝ 2 d.C z) (hi : d.inv z * d.P.lead z = d.off z • 1) :
    d.J z = d.χ z.1 • d.density z + d.error z := by
  have ec : d.C z * d.P.lead z = d.off z • d.D z
      + d.pen z • (d.P.lead z * d.P.lead z) := by
    rw [C, add_mul, mul_assoc, hi, mul_smul_comm, mul_one, smul_mul_assoc]
  have eu : cap d.U d.P.sym z = d.χ z.1 • (cap d.C d.P.sym z - d.D z) := by
    unfold U
    rw [cap_smul_left, cap_sub_left (cd_dvslice hc) (cd_dvslice ha)]
    rfl
  rw [J, sharp, sharp, eu, cap, one_T hχ (ha.of_le (by decide)), density, H, error,
    T, U, ← d.P.plus_low z]
  rw [smul_mul_assoc, sub_mul, mul_add, ec, iA, ix_eq]
  cm_ring

theorem T_zero (h : d.χ z.1 = 0) : d.T z = 0 := by simp [T, h]
theorem U_zero (h : d.χ z.1 = 0) : d.U z = 0 := by simp [U, h]

theorem J_zero (h : d.χ =ᶠ[𝓝 z.1] fun _ => 0) : d.J z = 0 := by
  have hf (i : Ix4) : pd i d.χ z.1 = 0 := h.pd_eq.trans (pd_const _)
  have hT : (fun x => d.T (x, z.2)) =ᶠ[𝓝 z.1] fun _ => 0 := h.mono fun _ hx => T_zero hx
  have hU : (fun ξ => d.U (z.1, ξ)) =ᶠ[𝓝 z.2] fun _ => 0 :=
    .of_forall fun _ => U_zero h.eq_of_nhds
  rw [J, sharp_congr_x (q := fun _ => 0) hT, sharp_zero_right,
    sharp_congr_v (p := fun _ => 0) hU, sharp_zero_left]
  simp [flux, hf]

end SymData

/-! ## Quantitative setup

At a phase point `z` with characteristic frequency `k`, use spatial
scale `δ`, escape weight `W`, energy weight `s`. `q` is our basic
gain unit, like `(δ*k) ^ .01`. `L` controls the elliptic penalty,
`E` the oversize derivatives of the metric, `ε` the actual
scaled derivative size at this point in space. -/

structure Scales (B : Budget) (δ k q E L s : Hy ℝ) : Prop where
  pos : Ev (0 < δ ∧ 0 < k ∧ 0 < q ∧ 0 < E ∧ 0 < L ∧ 0 < s)
  tau : q ^ 100 ≐[B] δ * k
  e : 1 ≲[B] E ∧ E ≲[B] q ^ 180
  l : 1 ≺[B] L ∧ L ≲[B] q

/-- Bounds on coefficients after nondimensionalizing at frequency scale. -/
structure OpAt (B : Budget) (δ k q E L s W ε : Hy ℝ) (x : Hy X4)
    (P : Hy Op) : Prop extends Scales B δ k q E L s where
  w : Ev (0 < W) ∧ 1 ≲[B] W ∧ δ * W ≲[B] 1
  eps : ε ≲[B] 1 ∧ ε ≲[B] E*δ*W ∧ ε*E ≲[B] q ^ 70
  c : ∀ w : Wd, SJ B 200 (sc δ) x (k^2 / k ^ w.len) (P.c w)
  dc : ∀ (w : Wd) i, SJ B 200 (sc δ) x ((ε/δ * k^2) / k ^ w.len) (pd i (P.c w))
  lower : ∀ w : Wd, w.len < 2 →
    SJ B 200 (sc δ) x ((ε/δ * k) / k ^ w.len) (P.c w)

structure SymAt (B : Budget) (δ k q E L s W ε : Hy ℝ) (z : Hy Phase)
    (d : Hy SymData) : Prop extends OpAt B δ k q E L s W ε z.1 d.P where
  freq : ‖z.2‖ ≲[B] k
  χ : JetAt B 200 1 d.χ z.1
  A : SJ B 200 (sc2 δ k) z (s^2) d.A
  dxA : ∀ i, SJ B 200 (sc2 δ k) z (W * s^2) (dx i d.A)
  inv : SJ B 200 (sc2 δ k) z (1/k^2) d.inv
  off : SJ B 200 (sc2 δ k) z 1 d.off
  cancel : Ev ((fun y => d.inv y * d.P.lead y) =ᶠ[𝓝 z] fun y => d.off y • 1)
  pen : SJ B 200 (sc2 δ k) z (k * s^2 * W * L / k^4) d.pen

variable {B : Budget} {δ k q E L s W ε : Hy ℝ} {z : Hy Phase} {d : Hy SymData}

local notation:max "𝒥" n:arg => SJ B n (sc2 δ k) z
local notation "𝔇" => k * s^2 * W

namespace Scales

variable (h : Scales B δ k q E L s)
include h

lemma δne : Ev (δ ≠ 0) := h.pos.mono fun t => t.1.ne'
lemma kne : Ev (k ≠ 0) := h.pos.mono fun t => t.2.1.ne'
lemma gain : 1 ≺[B] q := by ugrow [h.l]
lemma one : 1 ≲[B] δ * k := by ugrow [h.tau, h.l]

end Scales

/-! ## Jet operations with first derivatives -/

section

variable {n : ℕ} {R R' S S' M : Hy ℝ} {p : Hy Scalar} {f : Hy (Phase → F)}

theorem rp_dx (hp : 𝒥 (n+1) R p) (hf : 𝒥 (n+1) S f)
    (i : Ix4) (hd : 𝒥 (n+1) R' (dx i p)) (he : 𝒥 (n+1) S' (dx i f))
    (hr : R' * S ≲[B] M) (hs : R * S' ≲[B] M) :
    𝒥 (n+1) M (dx i (fun y => p y • f y)) := by
  refine (((hd.smul hf).mono hr).add ((hp.smul he).mono hs)).congr ?_
  filter_upwards [hp.cd, hf.cd] with _ hp hf
  filter_upwards [hp.eventually (by simp), hf.eventually (by simp)] with y gp gf
  exact pd_fun_smul ((cd_dxslice gp).differentiableAt (by simp))
    ((cd_dxslice gf).differentiableAt (by simp))

end

/-! ## Symbol bounds -/

namespace SymAt

variable (h : SymAt B δ k q E L s W ε z d)
include h

theorem m : 𝒥 200 (k^2) d.P.sym := sj_sym h.kne h.freq h.c

theorem lead : 𝒥 200 (k^2) d.P.lead :=
  sj_lead h.kne h.freq fun w _ => h.c w

theorem low : 𝒥 200 (ε/δ * k) d.P.low := sj_low h.kne h.freq h.lower

theorem dxm (i : Ix4) : 𝒥 200 (ε/δ * k^2) (dx i d.P.sym) :=
  sj_dx_sym h.kne h.freq i (eventually_all.mpr fun w =>
    (h.c w).cd.mono fun g => g.of_le (by decide)) (fun w => h.dc w i)

theorem iA : 𝒥 200 (s^2) d.iA := h.A.map ix

theorem dxiA (i : Ix4) : 𝒥 200 (W * s^2) (dx i d.iA) := by
  refine ((h.dxA i).map ix).congr ?_
  filter_upwards [h.A.cd] with _ g
  filter_upwards [g.eventually (by decide)] with y gy
  exact pd_clm_comp ix ((cd_dxslice gy).differentiableAt (by decide))

theorem chi : 𝒥 200 1 (fun z => d.χ z.1) :=
  (SJ.sc_macro h.χ h.δne (by ugrow [h.w])).of_fst

theorem dchi (i : Ix4) : 𝒥 199 1 (fun z => pd i d.χ z.1) :=
  (SJ.sc_macro (h.χ.pd i) h.δne (by ugrow [h.w])).of_fst

theorem T : 𝒥 200 (s^2) d.T :=
  (h.chi.smul h.iA).mono (by ugrow [])

theorem dxT (i : Ix4) : 𝒥 199 (W * s^2) (dx i d.T) :=
  rp_dx h.chi.lower h.iA.lower i (h.dchi i) (h.dxiA i).lower (by ugrow [h.w]) (by ugrow [])

theorem D : 𝒥 198 ((k⁻¹ * s^2) * (ε/δ * k^2)) d.D :=
  sj_cap h.one (fun i => h.iA.dv h.kne i) (fun i => (h.dxm i).lower)

theorem D_E : 𝒥 198 (𝔇 * E) d.D :=
  h.D.mono (by ugrow [h.eps])

theorem C : 𝒥 198 (s^2) d.C := by
  exact ((h.D.mul h.inv.lower).mono (by ugrow [h.eps, h.one])).add
    ((h.pen.smul h.lead).lower.mono (by ugrow [h.w, h.l, h.tau]))

theorem C_gain : 𝒥 198 (𝔇 * (E+L) / k^2) d.C := by
  exact ((h.D_E.mul h.inv.lower).mono (by ugrow [h.pos])).add
    ((h.pen.smul h.lead).lower.mono (by ugrow [h.pos]))

theorem U : 𝒥 198 (s^2) d.U :=
  (h.chi.lower.smul (h.C.sub h.iA.lower)).mono (by ugrow [])

theorem dxU (i : Ix4) : 𝒥 197 (W * s^2 * (1+E/(δ*k))) (dx i d.U) := by
  let p : Hy Code := fun z => d.χ z.1 • d.C z
  have hp : 𝒥 198 (1 * (𝔇 * (E+L) / k^2)) p := h.chi.lower.smul h.C_gain
  refine (((hp.dx h.δne i).mono (by ugrow [h.pos, h.tau, h.l])).sub
    ((h.dxT i).lower.mono (by ugrow [h.pos]))).congr ?_
  filter_upwards [hp.cd, h.T.cd] with _ g t
  have e : d.U = fun y => p y - d.T y := by funext y; rw [SymData.U, smul_sub]; rfl
  rw [e]
  filter_upwards [g.eventually (by decide), t.eventually (by decide)] with y g t
  exact pd_sub ((cd_dxslice g).differentiableAt (by decide))
    ((cd_dxslice t).differentiableAt (by decide))

theorem cheap : (E+L) * ε / (δ*k) ≲[B] 1/q^10 := by
  ugrow [h.eps, h.l, h.tau]

theorem error : 𝒥 196 (𝔇 / q^10) d.error := by
  apply SJ.add
  · exact ((sj_oneTerm (fun i => h.low.dv h.kne i) h.dxT).lower.mono
      (by ugrow [h.eps, h.tau, h.gain])).add
      ((sj_twoTerm h.δne h.kne (fun i => h.m.dv h.kne i) h.dxT).lower.mono
        (by ugrow [h.tau, h.gain]))
  · refine (h.chi.lower.smul (B := 𝔇 / q^10) ?_).mono (by ugrow [])
    exact (((h.C_gain.mul h.low.lower).lower).mono (by ugrow [h.cheap])).add
      ((sj_cap h.one (fun i => h.C_gain.dv h.kne i)
        (fun i => (h.dxm i).lower)).mono (by ugrow [h.cheap]))

theorem flux : 𝒥 199 (s^2 * k) d.flux := by
  apply h.A.lower.smul
  apply SJ.total
  intro i
  exact ((h.dchi i).smul (h.lead.dv h.kne i)).mono (by ugrow [])

theorem formula : Ev (d.J =ᶠ[𝓝 z] fun y => d.χ y.1 • d.density y + d.error y) := by
  filter_upwards [h.χ.cd, h.iA.cd, h.C.cd, h.cancel] with _ g a c e
  filter_upwards [continuous_fst.continuousAt.eventually (g.eventually (by decide)),
    a.eventually (by decide), c.eventually (by decide), e] with y g a c e
  exact d.J_formula (g.of_le (by decide)) (a.of_le (by decide))
    (c.of_le (by decide)) e

theorem firstH : 𝒥 198 𝔇 (oneTerm d.P.lead d.iA) :=
  (sj_oneTerm (fun i => h.lead.dv h.kne i) (fun i => (h.dxiA i).lower)).lower.mono
    (by ugrow [])

theorem H : 𝒥 198 (𝔇 * E) d.H := by
  refine (h.firstH.mono (by ugrow [h.e])).sub ?_
  exact (((SJ.const (.const _)).sub h.off).lower.smul h.D_E).mono (by ugrow [])

theorem J_of {N : Hy ℝ} (hn : L ≲[B] N) (hh : 𝒥 198 (𝔇 * N) d.H) :
    𝒥 196 (𝔇 * N) d.J := by
  have s : 𝒥 198 (𝔇 * N) d.density :=
    hh.add ((h.pen.smul (h.lead.mul h.lead)).lower.mono (by ugrow [hn]))
  exact (((h.chi.lower.smul s).lower.mono (by ugrow [])).add
    (h.error.mono (by ugrow [hn, h.l]))).congr h.formula

theorem J : 𝒥 196 (𝔇 * (E + L)) d.J :=
  h.J_of (by ugrow [h.pos]) (h.H.mono (by ugrow [h.pos]))

end SymAt

/-! ## Bracket -/

def ham (f : Scalar) (z : Phase) : Phase :=
  (fun i => dv i f z, fun i => -dx i f z)

/-- Poisson bracket; vector-valued in left slot. -/
def pb (f : Phase → F) (a : Scalar) (z : Phase) : F :=
  fderiv ℝ f z (-ham a z)

theorem phase_fderiv {z : Phase} {f : Phase → F} (hf : DifferentiableAt ℝ f z) (v : Phase) :
    fderiv ℝ f z v = ∑ i : Ix4, v.1 i • dx i f z + ∑ i : Ix4, v.2 i • dv i f z := by
  have e : v = ∑ i : Ix4, v.1 i • ((basisV i, 0) : Phase) +
      ∑ i : Ix4, v.2 i • ((0, basisV i) : Phase) := by
    ext <;> simp [basisV, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [e]
  simp only [dx_eq hf, dv_eq hf, map_add, map_sum, map_smul]

theorem pb_formula {z : Phase} {f : Phase → F} (hf : DifferentiableAt ℝ f z) (a : Scalar) :
    pb f a z = ∑ i : Ix4, dx i a z • dv i f z - ∑ i : Ix4, dv i a z • dx i f z := by
  rw [pb, phase_fderiv hf]
  simp [ham, Finset.sum_neg_distrib, sub_eq_neg_add]

theorem pb_eq {z : Phase} {f a : Scalar} (hf : DifferentiableAt ℝ f z)
    (ha : DifferentiableAt ℝ a z) :
    pb f a z = fderiv ℝ a z (ham f z) := by
  rw [pb_formula hf, phase_fderiv ha]
  simp [ham, smul_eq_mul, Finset.sum_neg_distrib, mul_comm, sub_eq_add_neg]

theorem pb_oneTerm {z : Phase} {d : SymData} (ha : ContDiffAt ℝ 1 d.A z)
    {p : Code} (hp : DifferentiableAt ℝ p z) :
    pb p d.A z = oneTerm p d.iA z - oneTerm d.iA p z := by
  have hx (i) : dx i d.iA z = ix (dx i d.A z) :=
    pd_clm_comp ix ((cd_dxslice ha).differentiableAt (by decide))
  have hv (i) : dv i d.iA z = ix (dv i d.A z) :=
    pd_clm_comp ix ((cd_dvslice ha).differentiableAt (by decide))
  rw [pb_formula hp]
  simp only [oneTerm, hx, hv, ix_eq]
  cm_ring

theorem pb_product {z : Phase} {p a : Scalar} {l V : Code}
    (hp : DifferentiableAt ℝ p z) (hl : DifferentiableAt ℝ l z)
    (hv : DifferentiableAt ℝ V z)
    (he : (fun y => V y * l y) =ᶠ[𝓝 z] fun y => p y • 1) :
    pb V a z * l z + V z * pb l a z = pb p a z • 1 := by
  have h := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (-ham a z)
  rw [fderiv_fun_mul' hv hl, (hp.hasFDerivAt.smul_const 1).fderiv] at h
  rw [add_comm]
  exact h

/-! ## Positivity on the cone -/

structure Nonneg (V : CM) : Prop where
  self : star V = V
  quad : ∀ v, 0 ≤ ⟪v, V v⟫

theorem Nonneg.cs {V : CM} (h : Nonneg V) (v y : CV) :
    ⟪v, V y⟫ ^ 2 ≤ ⟪v, V v⟫ * ⟪y, V y⟫ := by
  have hd : discrim ⟪v, V v⟫ (2 * ⟪v, V y⟫) ⟪y, V y⟫ ≤ 0 := by
    refine discrim_le_zero fun t => (h.quad (t • v + y)).trans (le_of_eq ?_)
    have he : ⟪y, V v⟫ = ⟪v, V y⟫ := by rw [← star_left, h.self, real_inner_comm]
    simp only [CM.apply_add, CM.apply_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, he]
    ring
  unfold discrim at hd
  linarith

def Positive (B : Budget) (D r : Hy ℝ) : Prop :=
  Ev (0 < r) ∧ D ≲[B] r

variable {S : Budget} {v : Hy CV}

theorem Positive.stable {r t D : Hy ℝ} (h : Positive S D r)
    (he : t - r ≺[B] D) (hs : S ≤ B) : Positive S D t := by
  unfold Positive
  ugrow [h.1, h.2, hs, he]

theorem Positive.up {r t D : Hy ℝ} (h : Positive S D r)
    (he : Ev (r ≤ t)) : Positive S D t := by
  unfold Positive
  ugrow [h.1, h.2, he]

theorem rel_apply (A : Hy CM) (v : Hy CV) : ‖A v‖ ≲[B] ‖A‖ * ‖v‖ :=
  mag_le (.of_forall (A.norm_apply v))

theorem rel_inner (v y : Hy CV) : ⟪v, y⟫ ≲[B] ‖v‖ * ‖y‖ :=
  .of_abs_le (.of_forall ((abs_real_inner_le_norm _ _).trans (le_abs_self _)))

theorem rel_q (hv : Ev (‖v‖ = 1)) (A : Hy CM) : ⟪v, A v⟫ ≲[B] ‖A‖ :=
  (rel_inner _ _).trans (by ugrow [rel_apply (B:=B) A v, hv])

theorem Positive.matrix {A A' : Hy CM} {D : Hy ℝ} (h : Positive S D ⟪v, A v⟫)
    (hs : S ≤ B) (hv : Ev (‖v‖ = 1)) (he : ‖A' - A‖ ≺[B] D) :
    Positive S D ⟪v, A' v⟫ := by
  have f := rel_q (B := B) hv (A' - A)
  simp only [CM.sub_apply, inner_sub_right] at f
  exact h.stable (by ugrow [f, he]) hs

/-- Quantitative matrix argument: `V y = t v + error`. -/
theorem via_psd {t D : Hy ℝ} {V : Hy CM} {y : Hy CV}
    (hs : S ≤ B) (hv : Ev (‖v‖ = 1)) (ht : Positive S D t)
    (hn : Ev (Nonneg V)) (hV : ‖V‖ ≲[S] 1)
    (hy : ‖y‖ ≲[B] D) (he : ‖V y - t • v‖ ≺[B] D) :
    Positive S D ⟪v, y⟫ := by
  have h1 : Positive S t ⟪v, V y⟫ := by
    refine Positive.stable ⟨ht.1, .refl _⟩ ?_ hs
    have e : Ev (⟪v, V y - t • v⟫ = ⟪v, V y⟫ - t) :=
      hv.mono fun h => by rw [inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, h, one_pow, mul_one]
    ugrow [e, rel_inner (B := B) v (V y - t • v), hv, he, hs, ht.2]
  have h2 : Positive S (t ^ 2) ⟪y, V y⟫ := by
    have e : Ev (0 ≤ ⟪y, V y⟫ ∧ ⟪v, V y⟫ ^ 2 ≤ ⟪v, V v⟫ * ⟪y, V y⟫) :=
      hn.mono fun h => ⟨h.quad _, h.cs ..⟩
    unfold Positive
    ugrow [h1.1, h1.2, e, (rel_q hv V).trans hV]
  have h3 : Positive S (t ^ 2) (t * ⟪v, y⟫) := by
    refine h2.stable ?_ hs
    have f := rel_inner (B := B) y (V y - t • v)
    have e : Ev (⟪y, V y - t • v⟫ = -(t * ⟪v, y⟫ - ⟪y, V y⟫)) :=
      .of_forall (by intro; rw [inner_sub_right, real_inner_smul_right, neg_sub, real_inner_comm v])
    ugrow [e, f, he, hy, hs, ht.2]
  unfold Positive
  ugrow [h3.1, h3.2, ht.1, ht.2]

/-- Near this point the escape amplitude has no ξ dependence. -/
def FlatFreq (a : Scalar) (z : Phase) : Prop :=
  a =ᶠ[𝓝 z] fun y => a (y.1, z.2)

structure CoreAt (S B : Budget) (δ k q E L s W ε : Hy ℝ) (z : Hy Phase)
    (d : Hy SymData) (p : Hy Scalar) (V : Hy Code) : Prop
    extends SymAt B δ k q E L s W ε z d where
  budget : S ≤ B
  star_lead : Ev (star (d.P.lead z) = d.P.lead z)
  p_diff : Ev (DifferentiableAt ℝ p z)
  factor : Ev ((fun y => V y * d.P.lead y) =ᶠ[𝓝 z] fun y => p y • 1)
  V_sub : ‖V z‖ ≲[S] 1
  V_bound : SJ B 2 (sc2 δ k) z 1 V
  dxV : ∀ i, SJ B 1 (sc2 δ k) z (ε / δ) (dx i V)
  penalty : Positive B (k * s^2 * W * L / k^4) (d.pen z)
  cone : Ev (p z = 0) →
    Ev (d.off z = 0 ∧ Nonneg (V z)) ∧ Positive S (k * s^2 * W) (pb p d.A z)
  adjust : p z ≺[B] k^2 →
    ∃ ξ : Hy X4, ‖ξ - z.2‖ ≺[B] k ∧ Ev (p (z.1, ξ) = 0)
  region : E ≲[B] 1 ∨ Ev (d.off =ᶠ[𝓝 z] fun _ => 1) ∨ Ev (FlatFreq d.A z)

namespace FlatFreq
variable {d : SymData} {z : Phase}

theorem dv_zero (hf : FlatFreq d.A z) (i : Ix4) : dv i d.iA =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [(eventually_eventually_nhds.mpr hf)] with y hy
  have e : (fun ξ => d.iA (y.1, ξ)) =ᶠ[𝓝 y.2] fun _ => d.iA (y.1, z.2) :=
    ((continuous_const.prodMk continuous_id' :
        Continuous (fun ξ => (y.1, ξ))).continuousAt.eventually hy).mono
      fun _ hy => congrArg ix hy
  exact e.pd_eq.trans (pd_const _)

end FlatFreq

namespace CoreAt

variable {p : Hy Scalar} {V : Hy Code}
variable (h : CoreAt S B δ k q E L s W ε z d p V)
include h

/-- In the core away from frequency endpoints we have a better bound on `H`. -/
theorem main : 𝒥 198 𝔇 d.H := by
  rcases h.region with he | hoff | hf
  · exact h.H.mono (by ugrow [he])
  · refine h.firstH.congr ?_
    filter_upwards [hoff] with _ g
    filter_upwards [g] with y hy
    rw [SymData.H, hy, sub_self, zero_smul, sub_zero]
  · apply h.firstH.sub
    have hz (i) : 𝒥 199 0 (dv i d.iA) :=
      SJ.zero.congr (hf.mono fun g => g.dv_zero i)
    exact (((SJ.const (.const _)).sub h.off).lower.smul
      (sj_cap h.one hz (fun i => (h.dxm i).lower))).mono (by ugrow [])

theorem mainJ : 𝒥 196 (𝔇 * L) d.J :=
  h.J_of (.refl _) (h.main.mono (by ugrow [h.l]))

section Cone

variable (hc : Ev (p z = 0))
include hc

theorem cone_dv (i : Ix4) : 𝒥 199 (s^2 / (k * E)) (dv i d.iA) := by
  rcases h.region with he | hoff | hf
  · exact (h.iA.dv h.kne i).mono (by ugrow [he, h.e])
  · obtain ⟨_, ⟨ho, _⟩, he⟩ := (((h.cone hc).1).and hoff).exists
    exact False.elim (zero_ne_one (ho.symm.trans he.eq_of_nhds))
  · exact SJ.zero.congr (hf.mono fun g => g.dv_zero i)

theorem pb_V : ‖pb V d.A z‖ ≲[B] 𝔇 / k^2 := by
  refine mag_eq (v := oneTerm V d.iA z - oneTerm d.iA V z) ?_ (mag_sub ?_ ?_)
  · filter_upwards [h.A.cd, h.V_bound.cd] with _ a g
    exact pb_oneTerm (a.of_le (by decide)) (g.differentiableAt (by decide))
  · exact (sj_oneTerm (fun i => h.V_bound.dv h.kne i)
      (fun i => (h.dxiA i).lower)).val.trans (by ugrow [])
  · exact (sj_oneTerm (fun i => (h.cone_dv hc i).lower) h.dxV).val.trans
      (by ugrow [h.eps])

theorem approx_pb : ‖d.H z - pb d.P.lead d.A z‖ ≲[B] 𝔇 / (δ*k) := by
  refine mag_eq (v := -(oneTerm d.iA d.P.low z + twoTerm d.iA d.P.sym z)) ?_ ?_
  · filter_upwards [(h.cone hc).1, h.A.cd, h.m.cd, h.lead.cd] with _ o a m l
    rw [pb_oneTerm (a.of_le (by decide)) (l.differentiableAt (by decide)),
      SymData.H, SymData.D, o.1, sub_zero, one_smul, cap]
    have e (i : Ix4) : dx i d.P.low z = dx i d.P.sym z - dx i d.P.lead z :=
      pd_sub ((cd_dxslice m).differentiableAt (by decide))
        ((cd_dxslice l).differentiableAt (by decide))
    have el : oneTerm d.iA d.P.low z =
        oneTerm d.iA d.P.sym z - oneTerm d.iA d.P.lead z := by
      simp only [oneTerm, e, mul_sub, Finset.sum_sub_distrib, smul_sub]
    rw [el]
    abel
  simp only [norm_neg]
  exact mag_add
    ((sj_oneTerm (h.cone_dv hc) (fun i => h.low.dx h.δne i)).val.trans (by ugrow [h.eps]))
    ((sj_twoTerm h.δne h.kne (h.cone_dv hc) (fun i => (h.dxm i).lower)).val.trans
      (by ugrow [h.eps]))

theorem pos_cone (hv : Ev (‖v‖ = 1)) (hl : ‖d.P.lead z v‖ ≺[B] k^2) :
    Positive S 𝔇 ⟪v, d.H z v⟫ := by
  have ea := h.approx_pb hc
  have sm : ‖d.H z - pb d.P.lead d.A z‖ ≺[B] 𝔇 :=
    by ugrow [ea, h.tau, h.gain, h.pos, h.w]
  refine Positive.matrix ?_ h.budget hv sm
  have bd : ‖pb d.P.lead d.A z‖ ≲[B] 𝔇 := by vgrow! [sm, h.main.val]
  refine via_psd h.budget hv (h.cone hc).2 ((h.cone hc).1.mono fun r => r.2)
    h.V_sub ((rel_apply _ _).trans (by ugrow [bd, hv])) ?_
  have f := rel_apply (B := B) (pb V d.A z) (d.P.lead z v)
  have e : Ev (‖V z (pb d.P.lead d.A z v) - pb p d.A z • v‖ =
      ‖pb V d.A z (d.P.lead z v)‖) := by
    filter_upwards [h.p_diff, h.lead.cd, h.V_bound.cd, h.factor] with _ hp g j ef
    have r := pb_product (a := d.A) hp (g.differentiableAt (by decide))
      (j.differentiableAt (by decide)) ef
    have t := congrArg (fun M : CM => M v) r
    simp only [CM.add_apply, CM.mul_apply, CM.smul_apply, CM.one_apply] at t
    rw [← t, sub_add_eq_sub_sub_swap, sub_self, zero_sub, norm_neg]
  ugrow [e, f, h.pb_V hc, hl, h.pos, h.w]

end Cone

end CoreAt

theorem line_small (hk : Ev (k ≠ 0)) {x y : Hy X4} {f : Hy (X4 → F)} {A : Hy ℝ}
    (hA : Ev (A ≠ 0)) (hd : ‖y - x‖ ≺[B] k)
    (hf : ∀ t : Hy X4, ‖t - x‖ ≺[B] k → SJ B 1 (sc k) t A f) :
    ‖f y - f x‖ ≺[B] A := by
  have e : ‖f (x + (1:ℝ) • (y - x)) - f x‖ ≲[B] ‖y - x‖ * (k⁻¹ * A) := by
    refine line_le ?_ (.of_forall (right_mem_Icc.mpr zero_le_one))
    intro t ht
    have h : ‖x + t • (y - x) - x‖ ≺[B] k := by
      simp only [add_sub_cancel_left]
      change Ev (0 ≤ t ∧ t ≤ 1) at ht
      vgrow [ht, hd]
    exact ⟨(hf _ h).cd.mono fun g => g.differentiableAt (by decide),
      fun i => ((hf _ h).pd hk i).val⟩
  simp only [one_smul, add_sub_cancel] at e
  ugrow [e, hd, hA]

namespace CoreAt

variable {p : Hy Scalar} {V : Hy Code}
variable (h : CoreAt S B δ k q E L s W ε z d p V)
include h

theorem tiny_p (hv : Ev (‖v‖ = 1)) (hl : ‖d.P.lead z v‖ ≺[B] k^2) :
    p z ≺[B] k^2 := by
  have e : Ev (‖V z (d.P.lead z v)‖ = |p z|) := by
    filter_upwards [hv, h.factor] with _ hv hf
    have g : V z * d.P.lead z = p z • 1 := hf.eq_of_nhds
    rw [← CM.mul_apply, g, CM.smul_apply, CM.one_apply, norm_smul, Real.norm_eq_abs, hv, mul_one]
  ugrow [rel_apply (B:=B) (V z) (d.P.lead z v), e, h.V_bound.val, hl]

theorem near_cone
    (hall : ∀ ξ : Hy X4, ‖ξ - z.2‖ ≺[B] k →
      CoreAt S B δ k q E L s W ε (z.1, ξ) d p V)
    (hv : Ev (‖v‖ = 1)) (hl : ‖d.P.lead z v‖ ≺[B] k^2) :
    Positive S 𝔇 ⟪v, d.H z v⟫ := by
  obtain ⟨ξ, hξ, hc⟩ := h.adjust (h.tiny_p hv hl)
  have t : ‖d.P.lead (z.1, ξ) - d.P.lead z‖ ≺[B] k^2 :=
    line_small (f := fun y => d.P.lead (z.1, y)) (A := k^2) h.kne (by ugrow [h.pos]) hξ
      (fun y hy => (hall y hy).lead.slice_snd.lower)
  have s : ‖d.H (z.1, ξ) - d.H z‖ ≺[B] 𝔇 :=
    line_small (f := fun y => d.H (z.1, y)) (A := 𝔇) h.kne (by ugrow [h.pos, h.w]) hξ
      (fun y hy => (hall y hy).main.slice_snd.lower)
  refine ((hall ξ hξ).pos_cone hc hv ?_).matrix h.budget hv ?_
  · have f := rel_apply (B := B) (d.P.lead (z.1, ξ) - d.P.lead z) v
    simp only [CM.sub_apply] at f
    vgrow! [f, t, hl, hv]
  · have e : Ev (‖d.H z - d.H (z.1, ξ)‖ = ‖d.H (z.1, ξ) - d.H z‖) :=
      .of_forall (norm_sub_rev ..)
    ugrow [s, e]

theorem pos_main
    (hall : ∀ ξ : Hy X4, ‖ξ - z.2‖ ≺[B] k →
      CoreAt S B δ k q E L s W ε (z.1, ξ) d p V)
    (hv : Ev (‖v‖ = 1)) :
    Positive S 𝔇 ⟪v, d.density z v⟫ := by
  have e : Ev (⟪v, d.density z v⟫ =
      ⟪v, d.H z v⟫ + d.pen z * ‖d.P.lead z v‖ ^ 2) := by
    filter_upwards [h.star_lead] with _ hs
    rw [SymData.density, CM.add_apply, CM.smul_apply, CM.mul_apply,
      inner_add_right, real_inner_smul_right]
    have r := star_left (d.P.lead z) v (d.P.lead z v)
    rw [hs] at r
    rw [← r, real_inner_self_eq_norm_sq]
  by_cases ht : ‖d.P.lead z v‖ ≺[B] k^2
  · refine (h.near_cone hall hv ht).up ?_
    filter_upwards [e, h.penalty.1] with _ he hp
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  · have f := (rel_q hv _).trans h.main.val
    have g : 𝔇 ≺[B] d.pen z * ‖d.P.lead z v‖ ^ 2 := by
      ugrow [ht, h.penalty.2, h.pos, h.w, h.l]
    unfold Positive
    ugrow [g, h.penalty.1, f, e, h.budget]

theorem pos_J
    (hall : ∀ ξ : Hy X4, ‖ξ - z.2‖ ≺[B] k →
      CoreAt S B δ k q E L s W ε (z.1, ξ) d p V)
    (hχ : Ev (0 ≤ d.χ z.1)) (hv : Ev (‖v‖ = 1)) :
    Positive S (d.χ z.1 * 𝔇) (⟪v, d.J z v⟫ + 𝔇/q^9) := by
  have e : Ev (⟪v, d.J z v⟫ = d.χ z.1 * ⟪v, d.density z v⟫ + ⟪v, d.error z v⟫) := by
    filter_upwards [h.formula] with _ g
    have eq : d.J z = d.χ z.1 • d.density z + d.error z := g.eq_of_nhds
    rw [eq, CM.add_apply, CM.smul_apply, inner_add_right, real_inner_smul_right]
  have f := (rel_q hv _).trans h.error.val
  have e' : Ev (0 < ⟪v, d.error z v⟫ + 𝔇/q^9) := by ugrow [f, h.gain, h.pos, h.w]
  have eu : Ev (⟪v, d.J z v⟫ + 𝔇/q^9 =
      d.χ z.1 * ⟪v, d.density z v⟫ + (⟪v, d.error z v⟫ + 𝔇/q^9)) :=
    e.mono fun g => by rw [g, add_assoc]
  obtain ⟨t, g⟩ := h.pos_main hall hv
  unfold Positive
  ugrow [eu, e', t, g, hχ]

end CoreAt

end

open Ultra Zoom

/-! ## Choice of parameters for each application of the commutator argument -/

inductive Mode
  | mild
  | wild

namespace Mode

variable [Zoom] [Depth]

/-- Spatial metric variation scale; 1 (smooth) or r (rough). -/
def δ : Mode → Hy ℝ
  | .mild => 1
  | .wild => r

def E : Mode → Hy ℝ
  | .mild => 1
  | .wild => b ^ (-0.61:ℝ)

/-- Joint small derivative parameter. -/
def eps : Mode → Hy (ℝ → ℝ)
  | .mild => fun _ => 1
  | .wild => fun W => min (b ^ (0.39:ℝ)) (b ^ (-0.61:ℝ) * r * W)

def q (c : Mode) : Hy (ℝ → ℝ) :=
  fun k => (c.δ * k) ^ (0.01:ℝ)

def L : Mode → Hy (ℝ → ℝ)
  | .mild => fun _ => b ^ (-0.01:ℝ)
  | .wild => wild.q

/-- Coarse budget, maximum losses allowed in weak tests. -/
def coarse : Mode → Budget
  | .mild => subp
  | .wild => poly

open Classical in
/-- In wild mode, switch to polynomial budget at very high frequencies.
Only here will we allow the frequency factor to differentiate
the rough escape frequency. -/
def cost : Mode → Hy ℝ → Budget
  | .mild, _ => subp
  | .wild, k => if r * k ≲[poly] 1 then subp else poly

structure High (c : Mode) (k : Hy ℝ) : Prop where
  pos : Ev (0 < k)
  huge : 1 ≺[poly] k
  high : b ^ (-0.34:ℝ) ≲[subp] c.δ * k

theorem subp_cost (c : Mode) (k : Hy ℝ) : subp ≤ c.cost k := by
  cases c with
  | mild => exact le_rfl
  | wild => rw [cost]; split; exact le_rfl; exact subp_poly

theorem cost_coarse (c : Mode) (k : Hy ℝ) : c.cost k ≤ c.coarse := by
  cases c with
  | mild => exact le_rfl
  | wild => rw [cost]; split; exact subp_poly; exact le_rfl

omit [Depth] in
theorem coarse_poly (c : Mode) : c.coarse ≤ poly := by
  cases c
  · exact subp_poly
  · exact le_rfl

variable {c : Mode} {k t W : Hy ℝ}

theorem High.mono (h : c.High k) (ht : Ev (0 < t)) (he : k ≲[subp] t) : c.High t :=
  ⟨ht, by ugrow [he, h.huge, subp_poly], by ugrow [he, h.high]⟩

theorem cost_eq (c : Mode) (he : t ≐[poly] k) : c.cost t = c.cost k := by
  cases c with
  | mild => rfl
  | wild =>
    rw [cost, cost]
    congr! 1
    constructor <;> intro h <;> ugrow [h, he]

theorem cost_split (c : Mode) (k : Hy ℝ) :
    c.cost k = subp ∨ (c = wild ∧ c.cost k = poly ∧ 1 ≺[poly] r * k) := by
  cases c with
  | mild => exact .inl rfl
  | wild =>
    rw [cost]
    split
    · exact .inl rfl
    · exact .inr ⟨rfl, rfl, by assumption⟩

variable [Early]

theorem mild_high (hk : Ev (0 < k)) (h : 1 ≺[poly] k) : mild.High k :=
  ⟨hk, h, by simp only [δ]; tempoB [h]⟩

theorem δpos (c : Mode) : Ev (0 < c.δ) := by
  cases c
  · exact .of_forall zero_lt_one
  · exact r_pos

omit [Depth] in
theorem E_tick (c : Mode) : Ev (0 < c.E) ∧ 1 ≲[subp] c.E ∧ c.E ≲[c.coarse] 1 := by
  cases c <;> simp only [E, coarse] <;> tempoB []

theorem qpos (c : Mode) (hk : Ev (0 < k)) : Ev (0 < c.q k) := by
  unfold q; ugrow [hk, c.δpos]

theorem Lpos (c : Mode) (hk : Ev (0 < k)) : Ev (0 < c.L k) := by
  cases c
  · simp only [L]; tempoB []
  · exact wild.qpos hk

theorem q_same (c : Mode) (hk : Ev (0 < k)) (ht : Ev (0 < t))
    (he : k ≐[subp] t) : c.q k ≐[subp] c.q t := by
  unfold q; ugrow [hk, ht, he, c.δpos]

theorem L_same (c : Mode) (hk : Ev (0 < k)) (ht : Ev (0 < t))
    (he : k ≐[subp] t) : c.L k ≐[subp] c.L t := by
  cases c
  · simp only [L]; ugrow []
  · exact wild.q_same hk ht he

namespace High

variable (h : c.High k)
include h

theorem tune : b ^ (-0.0034:ℝ) ≲[subp] c.q k := by
  unfold q; tempoB [h.high, h.pos, c.δpos]

theorem l_sub :
    b ^ (-0.0034:ℝ) ≲[subp] c.L k ∧ c.L k ≲[subp] c.q k := by
  cases c
  · simp only [q, L, δ]; tempoB [h.pos, h.huge]
  · exact ⟨h.tune, .refl _⟩

theorem l : 1 ≺[c.cost k] c.L k := by
  rcases cost_split c k with g | ⟨rfl, g, v⟩
  · rw [g]; tempoB [h.l_sub]
  · rw [g]; simp only [L, q, δ]; ugrow [h.pos, r_pos, v]

theorem e : c.E ≲[subp] c.q k ^ 180 := by
  cases c <;> simp only [E] <;> tempoB [h.tune]

theorem scales {s : Hy ℝ} (hs : Ev (0 < s)) :
    Scales (c.cost k) c.δ k (c.q k) c.E (c.L k) s where
  pos := by ugrow [c.δpos, h.pos, c.qpos h.pos, c.E_tick, c.Lpos h.pos, hs]
  tau := by unfold q; ugrow [c.δpos, h.pos]
  e := by ugrow [c.E_tick, h.e, c.subp_cost k]
  l := by ugrow [h.l, h.l_sub, c.subp_cost k]

theorem q : 1 ≺[c.cost k] c.q k := (h.scales h.pos).gain

/-- A power of q absorbs losses. -/
theorem absorb {x y : Hy ℝ} (hx : x ≲[c.cost k] y) :
    x ≲ y * c.q k := by
  ugrow [hx, h.q]

end High

theorem wild_eps (h : Ev (0 < W)) :
    Ev (0 < wild.eps W ∧ wild.eps W ≤ b ^ (0.39:ℝ) ∧
      wild.eps W ≤ wild.E * wild.δ * W) := by
  have p : Ev (0 < b ^ (0.39:ℝ) ∧ 0 < wild.E * wild.δ * W) := by
    tempoB [wild.E_tick, wild.δpos, h]
  exact p.mono fun g => ⟨lt_min g.1 g.2, min_le_left .., min_le_right ..⟩

theorem eps_pos (c : Mode) (h : Ev (0 < W)) : Ev (0 < c.eps W) := by
  cases c
  · exact .of_forall zero_lt_one
  · exact (wild_eps h).mono And.left

theorem High.eps (h : c.High k) (hp : Ev (0 < W)) (hw : 1 ≲[c.cost k] W) :
    c.eps W ≲[c.cost k] 1 ∧ c.eps W ≲[c.cost k] c.E * c.δ * W ∧
    c.eps W * c.E ≲[c.cost k] c.q k ^ 70 := by
  cases c with
  | mild =>
    simp only [Mode.eps, E, δ]
    ugrow [hw, h.q]
  | wild =>
    have t : wild.E ≐ b ^ (-0.61:ℝ) := by simp only [E]; ugrow []
    tempoB [wild.subp_cost k, wild_eps hp, t, h.tune]

omit [Early] in
theorem eps_rule {x : Hy ℝ}
    (h : x ≲[subp] b ^ (0.39:ℝ)) (g : x ≲[subp] wild.E * wild.δ * W) :
    x ≲[subp] wild.eps W := by
  have e : Ev (wild.eps W = b ^ (0.39:ℝ) ∨ wild.eps W = wild.E * wild.δ * W) :=
    .of_forall (min_choice ..)
  ugrow [e, h, g]

theorem tame (h : 1 ≺[poly] r*k) : wild.E ≲[wild.cost k] 1 := by
  rw [cost, ite_eq_right h]
  exact wild.E_tick.2.2

variable [Slow]

theorem δ_eps (c : Mode) (hw : 1 ≲[subp] W) :
    c.δ ≲[subp] c.eps W := by
  cases c
  · exact .refl _
  · exact eps_rule (by simp only [δ]; tempoR []) (by ugrow [hw, wild.E_tick])

theorem δsmall (c : Mode) : Ev (c.δ ≤ 1) := by
  cases c
  · exact .of_forall le_rfl
  · exact r_lt.mono le_of_lt

theorem wild_high [Deep] (hk : Ev (0 < k)) (he : b ^ (-0.34:ℝ) ≲[subp] r * k) :
    wild.High k :=
  ⟨hk, by tempo [he], he⟩

end Mode

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Adj
