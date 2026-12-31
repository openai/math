module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.AuxAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Answer
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic

/-!
# Projecting the covariance transport defect

A WKB test-to-symbol identity. Includes the off-sign test (the two
projections on the covariance wave itself vanish, but the symbol
product transports derivatives of projections too).

The cancellation is especially simple modulo a commutator. Normalize
the principal symbol so that the wave eigenvalue is real. Then work
modulo `M * R - R * Mᴴ`, which is invisible when projecting the defect
to any single wave. This lets us do the entire calculation before
projection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

open Filter Matrix

namespace Project

variable {ι κ : Type} [Fintype ι] [Fintype κ]

local notation "Sq" => Matrix ι ι ℂ
local notation "Rect" => Matrix ι κ ℂ
local notation "ii" => Complex.I

def Gram (s : ℝ) (L : Rect) : Sq := s • (L * Lᴴ)

def side (L W : Rect) : Sq := W * Lᴴ + L * Wᴴ

def pushed (s : ℝ) (L : Rect) (r : ℝ) (W : Rect) : Sq :=
  Gram r L + s • side L W

lemma sand_zero {M P : Sq} {ψ : ℝ} (h : P * M = ψ • P) (R : Sq) :
    P * (M * R - R * Mᴴ) * Pᴴ = 0 := by
  rw [Matrix.mul_sub,Matrix.sub_mul, ← Matrix.mul_assoc, Matrix.mul_assoc P (R * Mᴴ),
    Matrix.mul_assoc R,← conjTranspose_mul,h,conjTranspose_smul, star_trivial,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_assoc,sub_self]

lemma cross {M Mf Mx Mfx P : Sq} {L Lf Lx Lfx : Rect}
    {φ φf φx φfx ψ : ℝ}
    (h : P * M = ψ • P) (e : M * L = φ • L)
    (ef : Mf * L + M * Lf = φf • L + φ • Lf)
    (ex : Mx * L + M * Lx = φx • L + φ • Lx)
    (efx : (Mfx * L + Mf * Lx) + (Mx * Lf + M * Lfx) =
      (φfx • L + φf • Lx) + (φx • Lf + φ • Lfx)) (s sf sx : ℝ) :
    P * (Mf * pushed s L sx Lx - pushed s L sf Lf * Mxᴴ - Gram s L * Mfxᴴ) * Pᴴ =
      P * pushed s L (φf * sx - φx * sf - φfx * s) (Mf * Lx - φx • Lf) * Pᴴ := by
  rw [← sub_eq_zero, ← Matrix.sub_mul, ← Matrix.mul_sub]
  let R := -(sx • (Lf * Lᴴ) + sf • (L * Lxᴴ) + s • (L * Lfxᴴ + Lf * Lxᴴ))
  refine (congrArg (fun T => P * T * Pᴴ) ?_).trans (sand_zero h R)
  rw [← add_assoc] at efx
  replace efx := eq_sub_of_add_eq (eq_sub_of_add_eq (eq_sub_of_add_eq efx))
  have r (A B : Rect) (C : Sq) : A * Bᴴ * Cᴴ = A * (C * B)ᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc]
  have t (C : Sq) (A B : Rect) : C * (A * Bᴴ) = C * A * Bᴴ := (Matrix.mul_assoc ..).symm
  simp only [pushed, Gram, side, R, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, r, t,
    e, eq_sub_of_add_eq ef, eq_sub_of_add_eq ex, efx,
    conjTranspose_add,conjTranspose_sub,conjTranspose_smul, star_trivial,
    Matrix.mul_sub, Matrix.sub_mul]
  module

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x v : E}

lemma unique {f g : E → F} {a b} (hf : HasTan x v f a)
    (hg : HasTan x v g b) (e : f =ᶠ[𝓝 x] g) : a = b := by
  rw [← hf.eq, e.fderiv_eq,hg.eq]

lemma tan_mm {ι' : Type} [Fintype ι'] {a : E → Matrix ι κ ℂ} {b : E → Matrix κ ι' ℂ}
    {A B} (da : HasTan x v a A) (db : HasTan x v b B) :
    HasTan x v (fun y => a y * b y) (A * b x + a x * B) :=
  by simpa only [mmB_apply] using (da.clm mmB).clm_apply db

lemma lin_ct : Lin (fun a : Rect => aᴴ) :=
  ⟨conjTranspose_add, fun s a => by rw [conjTranspose_smul,star_trivial]⟩

lemma lin_scale (c : ℂ) : Lin (fun a : Rect => c • a) :=
  ⟨smul_add _, fun r a => smul_comm c r a⟩

lemma tan_Gram {s : E → ℝ} {L : E → Rect} {r W} (ds : HasTan x v s r)
    (dL : HasTan x v L W) :
    HasTan x v (fun y => Gram (s y) (L y)) (pushed (s x) (L x) r W) :=
  ds.smul (tan_mm dL (dL.clm lin_ct.cl))

end

local notation "Z" => PS 3

def error (G q : Z → Sq) (z : Z) (i : Fin 3) : Sq :=
  let A := fun y => (G y)ᴴ
  ii⁻¹ • (pξ i G z * px i q z + pξ i q z * px i A z + q z * px i (pξ i A) z)

def charge (φ s : Z → ℝ) (z : Z) (i : Fin 3) :=
  pξ i φ z * px i s z - px i φ z * pξ i s z - px i (pξ i φ) z * s z

def part (φ : Z → ℝ) (G : Z → Sq) (L : Z → Rect) (z : Z) (i : Fin 3) : Rect :=
  ii⁻¹ • (pξ i G z * px i L z) - px i φ z • pξ i L z

lemma diff_freq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Z → E} {z}
    (hf : ContDiffAt ℝ 2 f z) (i) : DifferentiableAt ℝ (pξ i f) z :=
  ((hf.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt (by decide)

section
variable {M : Z → Matrix ι ι ℂ} {z : Z}

lemma normal_freq (dm : ContDiffAt ℝ 2 M z) (i : Fin 3) :
    pξ i (fun y => ii • M y) z = ii • pξ i M z :=
  ((HasTan.of_diff (dm.differentiableAt (by decide))).clm (lin_scale ii).cl).eq

lemma normal_error (dm : ContDiffAt ℝ 2 M z) (q : Z → Sq) (i) :
    error (fun y => ii • M y) q z i =
      pξ i M z * px i q z - pξ i q z * (px i M z)ᴴ - q z * (px i (pξ i M) z)ᴴ := by
  let f : Sq → Sq := fun x => (ii • x)ᴴ
  have l : Lin f := lin_ct.comp (lin_scale _)
  let A := fun y => f (M y)
  have ex : px i A z = f (px i M z) :=
    ((HasTan.of_diff (dm.differentiableAt (by decide))).clm l.cl).eq
  have ef : pξ i A =ᶠ[𝓝 z] fun y => f (pξ i M y) := by
    filter_upwards [dm.eventually (by decide)] with y d
    exact ((HasTan.of_diff (d.differentiableAt (by decide))).clm l.cl).eq
  have efx : px i (pξ i A) z = f (px i (pξ i M) z) := by
    rw [px,ef.fderiv_eq]
    exact ((HasTan.of_diff (diff_freq dm i)).clm l.cl).eq
  rw [error, normal_freq dm, ex, efx]
  simp only [f, conjTranspose_smul, Complex.star_def, Complex.conj_I,
    Matrix.smul_mul,Matrix.mul_smul,neg_smul,Matrix.mul_neg,smul_add,smul_neg,
    inv_smul_smul₀ Complex.I_ne_zero, sub_eq_add_neg]

variable {φ s : Z → ℝ} {L : Z → Matrix ι κ ℂ}

lemma projected_normal (dm : ContDiffAt ℝ 2 M z) (dp : ContDiffAt ℝ 2 φ z)
    (dl : ContDiffAt ℝ 2 L z) (ds : DifferentiableAt ℝ s z)
    (e : ∀ᶠ y in 𝓝 z, M y * L y = φ y • L y)
    {P : Sq} {ψ : ℝ} (hp : P * M z = ψ • P) (i) :
    let G := fun y => ii • M y
    P * error G (fun y => Gram (s y) (L y)) z i * Pᴴ =
      P * pushed (s z) (L z) (charge φ s z i) (part φ G L z i) * Pᴴ := by
  have hm := dm.differentiableAt (by decide)
  have hl := dl.differentiableAt (by decide)
  have hp' := dp.differentiableAt (by decide)
  let q := fun y => Gram (s y) (L y)
  have qx : px i q z = pushed (s z) (L z) (px i s z) (px i L z) :=
    (tan_Gram (.of_diff ds) (.of_diff hl)).eq
  have qf : pξ i q z = pushed (s z) (L z) (pξ i s z) (pξ i L z) :=
    (tan_Gram (.of_diff ds) (.of_diff hl)).eq
  have ef : ∀ᶠ y in 𝓝 z,
      pξ i M y * L y + M y * pξ i L y = pξ i φ y • L y + φ y • pξ i L y := by
    filter_upwards [e.eventually_nhds,dm.eventually (by decide),dp.eventually (by decide),
      dl.eventually (by decide)] with y h a b c
    exact unique (v := (0, Pi.single i 1))
      (tan_mm (.of_diff (a.differentiableAt (by decide))) (.of_diff (c.differentiableAt (by decide))))
      (HasTan.smul (.of_diff (b.differentiableAt (by decide)))
        (.of_diff (c.differentiableAt (by decide)))) h
  dsimp only
  rw [normal_error dm, qx, qf, part, normal_freq dm, Matrix.smul_mul,
    inv_smul_smul₀ Complex.I_ne_zero,charge]
  refine cross (Lfx := px i (pξ i L) z) hp e.self_of_nhds ef.self_of_nhds ?_ ?_ _ _ _
  · exact unique (v := (Pi.single i 1,0))
      (tan_mm (.of_diff hm) (.of_diff hl)) (HasTan.smul (.of_diff hp') (.of_diff hl)) e
  · exact unique (v := (Pi.single i 1,0))
      ((tan_mm (.of_diff (diff_freq dm i)) (.of_diff hl)).add
        (tan_mm (.of_diff hm) (.of_diff (diff_freq dl i))))
      ((HasTan.smul (.of_diff (diff_freq dp i)) (.of_diff hl)).add
        (HasTan.smul (.of_diff hp') (.of_diff (diff_freq dl i)))) ef

lemma projected {G : Z → Sq} (dg : ContDiffAt ℝ 2 G z) (dp : ContDiffAt ℝ 2 φ z)
    (dl : ContDiffAt ℝ 2 L z) (ds : DifferentiableAt ℝ s z)
    (e : ∀ᶠ y in 𝓝 z, G y * L y = (ii * (φ y : ℂ)) • L y)
    {P : Sq} {ψ : ℝ} (hp : P * G z = (ii * (ψ : ℂ)) • P) (i) :
    P * error G (fun y => Gram (s y) (L y)) z i * Pᴴ =
      P * pushed (s z) (L z) (charge φ s z i) (part φ G L z i) * Pᴴ := by
  rw [show G = (fun y => ii • ii⁻¹ • G y) by simp only [smul_inv_smul₀ Complex.I_ne_zero]]
  refine projected_normal (ψ := ψ) ((lin_scale ii⁻¹).cd dg) dp dl ds ?_ ?_ i
  · filter_upwards [e] with y hy
    rw [Matrix.smul_mul,hy,mul_smul, inv_smul_smul₀ Complex.I_ne_zero,
      Complex.coe_smul]
  · rw [Matrix.mul_smul,hp,mul_smul,inv_smul_smul₀ Complex.I_ne_zero,
      Complex.coe_smul]

end

lemma push_sub_sum (L : Rect) (s a : ℝ) (D : Rect) (H : Sq)
    (r : Fin 3 → ℝ) (T : Fin 3 → Rect) :
    pushed s L a D - H * Gram s L - Gram s L * Hᴴ -
        ∑ i, pushed s L (r i) (T i) =
      pushed s L (a - ∑ i, r i) (D - H * L - ∑ i, T i) := by
  simp only [pushed,side,Gram,conjTranspose_sub,conjTranspose_sum,conjTranspose_mul,
    Matrix.mul_sub,Matrix.sub_mul, Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,Matrix.sum_mul,Matrix.mul_sum,sub_smul, Finset.sum_smul,
    smul_add, smul_sub, Finset.sum_add_distrib, Finset.smul_sum]
  abel

lemma push_off {L : Rect} {P : Sq} (hp : P * L = 0) (s r W) :
    P * pushed s L r W * Pᴴ = 0 := by
  have e : Lᴴ * Pᴴ = 0 := by rw [← conjTranspose_mul,hp,conjTranspose_zero]
  rw [pushed,Gram,side,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    ← Matrix.mul_assoc,hp,Matrix.zero_mul,smul_zero,zero_add,Matrix.mul_add,
    ← Matrix.mul_assoc _ L,hp,Matrix.zero_mul,add_zero,Matrix.smul_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,e,Matrix.mul_zero,Matrix.mul_zero,smul_zero]

lemma push_on {L W : Rect} {P : Sq} (hp : P * L = L) {r s h : ℝ}
    (hw : side L (P * W) = Gram h L) (hs : r + s * h = 0) :
    P * pushed s L r W * Pᴴ = 0 := by
  have e (a b : Rect) : P * (a * bᴴ) * Pᴴ = (P * a) * (P * b)ᴴ := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc]
  rw [pushed,side,Gram]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,e,hp]
  rw [← side,hw,Gram,smul_smul, ← add_smul,hs, zero_smul]

def defect (G : Z → Sq) (H : Sq) (q : ℝ → Z → Sq) (t : ℝ) (z : Z) :=
  deriv (fun u => q u z) t - H * q t z - q t z * Hᴴ - ∑ i, error G (q t) z i

def rate (φ s : ℝ → Z → ℝ) (t : ℝ) (z : Z) :=
  deriv (fun u => s u z) t - ∑ i, charge (φ t) (s t) z i

structure Both {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → Z → E) (t : ℝ) (z : Z) : Prop where
  time : DifferentiableAt ℝ (fun u => f u z) t
  space : DifferentiableAt ℝ (f t) z

lemma Gram_diff {s : ℝ → Z → ℝ} {L : ℝ → Z → Rect} {t z} (ds : Both s t z) (dl : Both L t z) :
    Both (fun u y => Gram (s u y) (L u y)) t z :=
  ⟨(tan_Gram (v := 0) (.of_diff ds.time) (.of_diff dl.time)).diff,
    (tan_Gram (v := 0) (.of_diff ds.space) (.of_diff dl.space)).diff⟩

lemma defect_add (G H) {q r : ℝ → Z → Sq} {t z} (dq : Both q t z) (dr : Both r t z) :
    defect G H (q + r) t z = defect G H q t z + defect G H r t z := by
  have h (i) : error G (q t + r t) z i = error G (q t) z i + error G (r t) z i := by
    simp only [error,px,pξ,fderiv_add dq.space dr.space, _root_.add_apply,Pi.add_apply,
      Matrix.mul_add,Matrix.add_mul,smul_add]
    abel
  simp only [defect, Pi.add_apply, deriv_fun_add dq.time dr.time,h, Finset.sum_add_distrib,
    Matrix.mul_add,Matrix.add_mul]
  abel

lemma projected_defect {G : ℝ → Z → Sq} (H : ℝ → Z → Sq) {t z}
    {φ s : ℝ → Z → ℝ} {L : ℝ → Z → Rect}
    (dg : ContDiffAt ℝ 2 (G t) z) (dp : ContDiffAt ℝ 2 (φ t) z)
    (dl : ContDiffAt ℝ 2 (L t) z)
    (dt : DifferentiableAt ℝ (fun u => L u z) t) (ds : Both s t z)
    (e : ∀ᶠ y in 𝓝 z, G t y * L t y = (ii * (φ t y : ℂ)) • L t y)
    {P : Sq} {ψ : ℝ} (hp : P * G t z = (ii * (ψ : ℂ)) • P) :
    P * defect (G t) (H t z) (fun u y => Gram (s u y) (L u y)) t z * Pᴴ =
      P * pushed (s t z) (L t z) (rate φ s t z) (wkb φ G H L t z) * Pᴴ := by
  have h : wkb φ G H L t z =
      deriv (fun u => L u z) t - H t z * L t z - ∑ i, part (φ t) (G t) (L t) z i := by
    simp only [wkb,phaseDt,part, Finset.sum_sub_distrib,Finset.smul_sum]
    abel
  have d : deriv (fun u => Gram (s u z) (L u z)) t =
      pushed (s t z) (L t z) (deriv (fun u => s u z) t) (deriv (fun u => L u z) t) :=
    (tan_Gram (v := 1) (.of_diff ds.time) (.of_diff dt)).eq
  rw [defect,d,h,rate,← push_sub_sum]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sum,Matrix.sum_mul,
    projected dg dp dl ds.space e hp]

/-! ### Application to a qualified system -/

abbrev Ticket := Bool → ℝ → Z → ℝ

def sheets (c : Canvas) (a : Ticket) : Spectrum I :=
  fun i t z => Gram (a i t z) (c.lift i t z)

structure Paid (c : Canvas) (a : Ticket) (t : ℝ) (z : Z) : Prop where
  diff (i) : Both (a i) t z
  rate (i) : Project.rate (c.phase i) (a i) t z + a i t z * c.expansion i t z = 0

def smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → Z → E) (t : ℝ) (z : Z) :=
  ContDiffAt ℝ 2 (Function.uncurry f) (t,z)

lemma spatial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Z → E} {t z} (h : smooth f t z) :
    ContDiffAt ℝ 2 (f t) z :=
  ContDiffAt.comp (g := Function.uncurry f) z h (contDiffAt_const.prodMk contDiffAt_id)

lemma smooth.both {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Z → E} {t z} (h : smooth f t z) :
    Both f t z :=
  ⟨(ContDiffAt.comp (g := Function.uncurry f) (f := fun u => (u,z)) t h
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide),
    (spatial h).differentiableAt (by decide)⟩

lemma defect_eq {X : Indices} (s : Sys ι X) (H : ℝ → Z → Sq) (q t z) :
    s.covDefect H q t z = defect (s.G t 0) (H t z) q t z := by
  simp only [Sys.covDefect,Finset.smul_sum,defect,error]

/-- Covariance transport test for a Gram sheet on each branch. -/
lemma paid_projected {X : Indices} {s : Sys ι X}
    (φ : Bool → ℝ → Z → ℝ) (L : Bool → ℝ → Z → Rect) (a : Ticket)
    (E : Bool → ℝ) {q : Spectrum ι}
    (gram : ∀ i, q i = fun t z => Gram (a i t z) (L i t z))
    (H : ℝ → Z → Sq) {t z} (hz : z.2 ≠ 0)
    (da : ∀ i, Both (a i) t z)
    (rate : ∀ i, Project.rate (φ i) (a i) t z + a i t z * E i = 0)
    (diag : ∀ y : Z, y.2 ≠ 0 → Diagonal s t y)
    (phase : ∀ i (y : Z), y.2 ≠ 0 → s.phase i t 0 y = φ i t y)
    (lift : ∀ i (y : Z), y.2 ≠ 0 → s.wave i t 0 y * L i t y = L i t y)
    (dg : ContDiffAt ℝ 2 (s.G t 0) z)
    (dp : ∀ i, ContDiffAt ℝ 2 (φ i t) z)
    (dl : ∀ i, smooth (L i) t z)
    (hw : ∀ i, side (L i t z)
      (s.wave i t 0 z * wkb (φ i) (fun u => s.G u 0) H (L i) t z)
        = Gram (E i) (L i t z))
    (j) :
    s.wave j t 0 z * s.covDefect H (qsum q) t z * (s.wave j t 0 z)ᴴ = 0 := by
  let P := s.wave j t 0 z
  have left : P * s.G t 0 z = (ii * (s.phase j t 0 z : ℂ)) • P :=
    (diag z hz).proj_G (.inl j)
  have each (i) :
      P * defect (s.G t 0) (H t z) (q i) t z * Pᴴ = 0 := by
    have n := continuous_snd.continuousAt.eventually_ne hz
    have e : ∀ᶠ y in 𝓝 z, s.G t 0 y * L i t y = (ii * (φ i t y : ℂ)) • L i t y := by
      filter_upwards [n] with y hy
      have h : s.G t 0 y * s.wave i t 0 y =
          (ii * (s.phase i t 0 y : ℂ)) • s.wave i t 0 y := (diag y hy).G_proj (.inl i)
      rw [← lift i y hy, ← Matrix.mul_assoc,h,Matrix.smul_mul,phase i y hy]
    rw [gram i]
    rw [projected_defect (G := fun t => s.G t 0) H dg (dp i) (spatial (dl i)) (dl i).both.time
      (da i) e left]
    by_cases hij : j = i
    · subst i
      exact push_on (lift j z hz) (hw j) (rate j)
    · have ho : P * s.wave i t 0 z = 0 :=
        (diag z hz).orth (show Sum.inl j ≠ Sum.inl i from (hij <| Sum.inl.inj ·))
      exact push_off (by rw [← lift i z hz, ← Matrix.mul_assoc,ho,Matrix.zero_mul]) _ _ _
  have dq (i) : Both (q i) t z := by
    rw [gram i]
    exact Gram_diff (da i) (dl i).both
  rw [defect_eq,show qsum q = q true + q false by
    funext t; rw [qsum,Fintype.sum_bool]; rfl,
    defect_add _ _ (dq _) (dq _),Matrix.mul_add,Matrix.add_mul,each,each,add_zero]

open Ultra

variable {c : Hy Canvas} {s : Hy (Sys I layout)}

lemma transport (hs : Good s) (h : WaveTest c s) {a : Hy Ticket}
    (ha : Ev (∀ t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ z, z.2 ≠ 0 → Paid c a t z)) :
    ∃ H : Hy (ℝ → MSym 3 I I), Transport s (qsum (sheets c a)) H := by
  obtain ⟨H,hH,he,w⟩ := h.wkb
  refine ⟨H,hH,fun t _ => he t,?_⟩
  have d : Ev (∀ i t (z : Z), z.2 ≠ 0 →
      smooth (fun u => s.phase i u 0) t z ∧ smooth (c.lift i) t z) := by
    exact eventually_all.mpr fun i =>
      ((((hs.phase i).freeze 0).smooth 2).and ((h.lift_good i).smooth 2)).mono fun d t z nz =>
        ⟨d.1 (t,z) nz,d.2 (t,z) nz⟩
  filter_upwards [ha,hs.diagonal,h.phase,h.lift,(hs.G.freeze 0).smooth 2,d,w]
    with _ pa diag ph lift dg ds hw j t ht z hz
  have hp := pa t ht z hz
  refine paid_projected _ _ _ (fun i => c.expansion i t z) (fun _ => rfl) H hz hp.diff hp.rate
    (diag t) (fun i => ph i t) (fun i => lift i t)
    (spatial (f := fun t => s.G t 0) (dg (t,z) hz)) ?_
    (fun i => (ds i t z hz).2) (fun i => hw i t ht z hz) j
  exact fun i => (spatial (ds i t z hz).1).congr_of_eventuallyEq
    ((continuous_snd.continuousAt.eventually_ne hz).mono fun y hy => (ph i t y hy).symm)

lemma wave (h : WaveTest c s) (a : Hy Ticket) :
    Ev (∀ i t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ z : Z, z.2 ≠ 0 →
      s.wave i t 0 z * sheets c a i t z * (s.wave i t 0 z)ᴴ = sheets c a i t z) := by
  filter_upwards [h.lift] with _ hl i t _ z hz
  rw [sheets, Gram, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hl i t z hz,
    Matrix.mul_assoc, ← conjTranspose_mul, hl i t z hz]

/-! ## The scalar ticket

Its rate condition means that multiplied by densitized time flux,
it is constant along characteristics.
-/

def drift (φ : Z → ℝ) (z : Z) : Z :=
  (fun i => -pξ i φ z, fun i => px i φ z)

section
variable {φ : ℝ → Z → ℝ} {z : Z} {t : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def changeAlong (φ : ℝ → Z → ℝ) (f : ℝ → Z → E) (t : ℝ) (z : Z) : E :=
  phaseDt φ f t z - ∑ i, pξ i (φ t) z • px i (f t) z

lemma change_along {f : ℝ → Z → E}
    (df : DifferentiableAt ℝ (Function.uncurry f) (t,z))
    {p : ℝ → Z} (hp : p t = z) (dp : HasDerivAt p (drift (φ t) z) t) :
    HasDerivAt (fun u => f u (p u)) (changeAlong φ f t z) t := by
  subst z
  let D := fderiv ℝ (Function.uncurry f) (t,p t)
  have a : deriv (fun u => f u (p t)) t = D (1,0) :=
    (df.hasFDerivAt.comp_hasDerivAt (f := fun u => (u,p t)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ (p t)))).deriv
  have b (v) : fderiv ℝ (f t) (p t) v = D (0,v) :=
    (((HasTan.const (p t) v t).prod (.id ..)).comp (HasTan.of_diff df)).eq
  have e : changeAlong φ f t (p t) = D (1,drift (φ t) (p t)) := by
    rw [changeAlong,phaseDt,a]
    simp only [px,pξ,b, ← map_smul, ← map_sum, ← map_add, ← map_sub]
    congr 1
    ext <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,drift, Pi.single_apply,pξ,px]
  rw [e]
  exact df.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk dp)

lemma rate_change (φ s : ℝ → Z → ℝ) (t) (z) :
    rate φ s t z = changeAlong φ s t z + (∑ i, px i (pξ i (φ t)) z) * s t z := by
  simp only [rate,charge,changeAlong,phaseDt,Finset.sum_sub_distrib,
    Finset.sum_mul,smul_eq_mul]
  abel
end

lemma change_flux {φ : ℝ → Z → ℝ} {F : ℝ → Z → V 4} {t z}
    (d : DifferentiableAt ℝ (F t) z) (h : ContDiffAt ℝ 2 (φ t) z)
    (e : ∀ᶠ y in 𝓝 z, ∀ i : Fin 3, F t y i.succ = -(pξ i (φ t) y * F t y 0)) :
    phaseDt φ F t z 0 + (∑ i : Fin 3, px i (F t) z i.succ) =
      changeAlong φ F t z 0 - (∑ i, px i (pξ i (φ t)) z) * F t z 0 := by
  have he (i : Fin 3) : px i (F t) z i.succ =
      -(px i (pξ i (φ t)) z * F t z 0 + pξ i (φ t) z * px i (F t) z 0) :=
    unique (v := (Pi.single i 1,0)) ((HasTan.of_diff d).eval i.succ)
      (((HasTan.of_diff (diff_freq h i)).mul ((HasTan.of_diff d).eval 0)).neg)
      (e.mono fun _ a => a i)
  simp only [he,changeAlong,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_neg_distrib, Finset.sum_add_distrib,Finset.sum_mul]
  abel

lemma slice_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Z → E} {t z} (d : DifferentiableAt ℝ (Function.uncurry f) (t,z)) :
    Both f t z :=
  ⟨d.comp (f := fun u => (u,z)) t (differentiableAt_id.prodMk (differentiableAt_const z)),
    d.comp (f := fun y => (t,y)) z ((differentiableAt_const t).prodMk differentiableAt_id)⟩

lemma pay (φ : ℝ → Z → ℝ) (F : ℝ → Z → V 4) {ticket : ℝ → Z → ℝ} {t z}
    (d : DifferentiableAt ℝ (Function.uncurry ticket) (t,z))
    (df : DifferentiableAt ℝ (Function.uncurry F) (t,z))
    (nz : F t z 0 ≠ 0) (h : ContDiffAt ℝ 2 (φ t) z)
    (e : ∀ᶠ y in 𝓝 z, ∀ j : Fin 3,
      F t y j.succ = -(pξ j (φ t) y * F t y 0))
    {p : ℝ → Z} (hp : p t = z)
    (dp : HasDerivAt p (drift (φ t) z) t)
    (he : HasDerivAt (fun u => ticket u (p u) * F u (p u) 0) 0 t) :
    rate φ ticket t z + ticket t z *
      ((phaseDt φ F t z 0 + ∑ j : Fin 3, px j (F t) z j.succ) / F t z 0) = 0 := by
  have d₁ := change_along (φ := φ) df hp dp
  have a := (change_along (φ := φ) d hp dp).mul
    (hasDerivAt_pi.mp d₁ 0)
  have e' := a.unique he
  rw [hp] at e'
  rw [rate_change,change_flux (slice_diff df).space h e]
  apply (mul_left_inj' nz).mp
  rw [zero_mul,add_mul,mul_assoc (ticket t z), div_mul_cancel₀ _ nz]
  linear_combination e'

end Project

/-! ### Paying with transported ink -/

namespace Studio
open SmoothBranching.Extensions
open scoped Ultra.Grow

open Bichar DeckStat _root_.Set Project

local notation "P" => PS 3

lemma scale_back (s : Slab) (δ) (t z) {r : ℝ} (hr : 0 < r) :
    back s δ (t,rescale r z) = rescale r (back s δ (t,z)) :=
  ray_rescale hr

def dye (s : Slab) (δ : ℝ) (μ : Ink) (t : ℝ) : Ink :=
  fun x p => if p = 0 then 0 else Function.uncurry μ (back s δ (t,x,p))

def step (N : ℝ) (i : Bool) : ℝ := if i then N⁻¹ else - N⁻¹

def ticket (b : Canvas) (N : ℝ) (d : ℝ → Ink) : Ticket :=
  fun i t z =>
    (-(step N i) * (2 * Real.pi)^3 * d t z.1 (step N i • z.2)) / b.flux i t z 0

variable {N : ℝ}

lemma step_ne (h : 0 < N) (i) : step N i ≠ 0 := by
  cases i <;> simp [step,h.ne']

lemma signed_root (h : 0 < N) (m i p) :
    wav (metric m) (step N i • p) = step N i • root m i p := by
  cases i
  · simp only [step,root,Bool.false_eq_true,↓reduceIte]
    rw [neg_smul, ← smul_neg,wav_smul _ _ (inv_nonneg.mpr h.le), neg_smul_neg]
  · exact wav_smul _ _ (inv_nonneg.mpr h.le)

def phaseOf (m : V 3 → Mat 4 4) (i : Bool) (z : P) :=
  phi (m z.1) i z.2

def fluxOf (m : V 3 → Mat 4 4) (i : Bool) (z : P) :=
  (m z.1).det • raised (m z.1) i z.2

section
open scoped TangentTactic
variable (h : 0 < N) {g : Bichar.Met} (m : V 3 → Mat 4 4) {t : ℝ} {z : P}
    (r : ∀ x, Regular g (tx t x))
    (e : ∀ x, g (tx t x) = metric (m x))
    (nz : z.2 ≠ 0) (i : Bool)
include h m r e nz

lemma phase_jet (v : P) :
    -(step N i) * (fderiv ℝ (phaseOf m i) z v) =
      -(force g (tx t z.1) (step N i • z.2) ⬝ᵥ v.1) +
        step N i * (v.2 ⬝ᵥ Bichar.vel (g (tx t z.1)) (step N i • z.2)) := by
  have w : phaseOf m i = fun y =>
      (-(step N i))⁻¹ * ham (g (tx t y.1)) (step N i • y.2) := by
    funext y
    rw [e, ← neg_neg (ham ..), ← wav_time,signed_root h,Pi.smul_apply, smul_eq_mul,
      ← neg_mul,inv_mul_cancel_left₀ (neg_ne_zero.mpr (step_ne h i))]
    rfl
  have td : HasTan z v (fun y => g (tx t y.1)) (fderiv ℝ g (tx t z.1) (tx 0 v.1)) :=
    ((HasTan.const z v t).tx (HasTan.id z v).fst).comp
      (HasTan.of_diff ((r _).cd.differentiableAt (by decide)))
  have tp : HasTan z v (fun y => step N i • y.2) (step N i • v.2) := by
    tangent_deriv; rw [zero_smul,zero_add]
  have hn := smul_ne_zero (step_ne h i) nz
  change _ = (-step N i)⁻¹ • (fun y : P => ham (g (tx t y.1)) (step N i • y.2)) at w
  rw [w,fderiv_const_smul_field,Pi.smul_apply,_root_.smul_apply,smul_eq_mul,
    mul_inv_cancel_left₀ (neg_ne_zero.mpr (step_ne h i)),
    fderiv_ham_apply td.diff tp.diff (.of_forall fun _ => (r _).sliced) hn,td.eq,tp.eq,
    (r _).force hn,neg_neg,smul_dotProduct, smul_eq_mul]

lemma phase_vel (j) :
    -pξ j (phaseOf m i) z = Bichar.vel (g (tx t z.1)) (step N i • z.2) j := by
  apply mul_left_cancel₀ (step_ne h i)
  rw [pξ,mul_neg, ← neg_mul,phase_jet h m r e nz,dotProduct_zero,neg_zero,zero_add,
    single_dotProduct,one_mul]

lemma field_eq :
    rescale (step N i)⁻¹ (field g (t,rescale (step N i) z)) = drift (phaseOf m i) z := by
  refine Prod.ext (funext fun j => (phase_vel h m r e nz i j).symm) ?_
  funext j
  change _⁻¹ * force g (tx t z.1) _ j = px j _ _
  apply mul_left_cancel₀ (neg_ne_zero.mpr (step_ne h i))
  rw [px,phase_jet h m r e nz,dotProduct_single,mul_one,zero_dotProduct,mul_zero,add_zero,
    neg_mul,mul_inv_cancel_left₀ (step_ne h i)]
  rfl

lemma flux_velocity (j : Fin 3) :
    fluxOf m i z j.succ = -(pξ j (phaseOf m i) z * fluxOf m i z 0) := by
  rw [← neg_mul,phase_vel h m r e nz]
  have a : step N i • raised (m z.1) i z.2 =
      aff (g (tx t z.1)) (step N i • z.2) • tang (g (tx t z.1)) (step N i • z.2) := by
    rw [← raise_wav (r _).sliced (smul_ne_zero (step_ne h i) nz),e,signed_root h,
      mulVec_smul,raised]
  have ar := congrArg ((step N i)⁻¹ • ·) a
  rw [inv_smul_smul₀ (step_ne h i)] at ar
  simp only [fluxOf,ar,tang,Pi.smul_apply,smul_eq_mul,tx_succ,tx_zero]
  ring

end

lemma flux_ne {b : Canvas} {t : ℝ} {z : P} (h : (b.slice t z.1).Regular) (hz : z.2 ≠ 0)
    (i : Bool) : b.flux i t z 0 ≠ 0 :=
  mul_ne_zero h.frame.det (raised_ne h.frame hz)

lemma paid {s : Slab} {δ : ℝ} (hs : s.Good 2 δ)
    {b : Canvas} {a} (fit : b.Fits s δ a)
    (regular : ∀ t x, (b.slice t x).Regular)
    (db : ContDiff ℝ 2 (Function.uncurry b.slice))
    (μ : Ink) (dd : ∀ y : ℝ × P, y.2.2 ≠ 0 →
      DifferentiableAt ℝ (fun w : ℝ × P => dye s δ μ w.1 w.2.1 w.2.2) y)
    (h : 0 < N) {t} (ht : t ∈ Icc (0:ℝ) 1) {z : P} (hz : z.2 ≠ 0) :
    Paid b (ticket b N (dye s δ μ)) t z := by
  have ct : clock δ t = t := (clock_near hs.pos ht).self_of_nhds
  have wt : t ∈ window δ := ct ▸ window_clock hs.pos t
  have T := torus hs
  have r := T.reg wt
  have e (x) : s.g (tx t x) = metric (b.slice t x).cof :=
    congrArg Raw.metric (fit.bg (z := tx t x) ht).symm.self_of_nhds
  have n (i) : (rescale (step N i) z).2 ≠ 0 := smul_ne_zero (step_ne h i) hz
  have dco : ContDiffAt ℝ 2 (fun y : ℝ × P => (b.slice y.1 y.2.1).cof) (t,z) :=
    Backdrop.lin_cof.cd (db.contDiffAt.comp (t,z) (contDiffAt_fst.prodMk contDiffAt_snd.fst))
  have df (i) : DifferentiableAt ℝ (Function.uncurry (b.flux i)) (t,z) :=
    (dco.matrix_det.smul (cd_raised i dco contDiffAt_snd.snd
      (regular _ _).frame hz)).differentiableAt (by decide)
  have d (i) : DifferentiableAt ℝ
      (Function.uncurry (ticket b N (dye s δ μ) i)) (t,z) := by
    have da : DifferentiableAt ℝ (fun y : ℝ × P => (y.1,rescale (step N i) y.2)) (t,z) :=
      differentiableAt_fst.prodMk
        (differentiableAt_snd.fst.prodMk ((show DifferentiableAt ℝ (fun y : ℝ × P => y.2.2)
          (t,z) from differentiableAt_snd.snd).const_smul (step N i)))
    have num := (differentiableAt_const ((-step N i) * (2 * Real.pi)^3)).mul
      ((dd (t,_) (n i)).comp (f := fun y => (y.1,rescale (step N i) y.2)) (t,z) da)
    have den := differentiableAt_pi.mp (df i) 0
    exact num.mul (den.inv (by exact flux_ne (regular t _) hz i))
  refine ⟨fun i => slice_diff (d i), fun i => ?_⟩
  let y := rescale (step N i) z
  let p := fun u => rescale (step N i)⁻¹ (Bichar.ray s.g t y u)
  have rp (u) : rescale (step N i) (p u) = Bichar.ray s.g t y u := by
    unfold p
    rw [ ← rescale_mul,mul_inv_cancel₀ (step_ne h i),rescale_one]
  refine pay (b.phase i) (b.flux i) (p := p)
    (d i) (df i) (flux_ne (regular _ _) hz i) ?_ ?_ ?_ ?_ ?_
  · exact spatial (cd_phi i dco contDiffAt_snd.snd (regular _ _).frame hz)
  · exact (continuous_snd.continuousAt.eventually_ne hz).mono fun _ hy =>
      flux_velocity h (fun x => (b.slice t x).cof) r e hy i
  · unfold p y
    rw [ray_self, ← rescale_mul,inv_mul_cancel₀ (step_ne h i),rescale_one]
  · have dy := (T.lives wt wt (n i)).deriv
    rw [ray_self] at dy
    change HasDerivAt _ (drift (phaseOf (fun x => (b.slice t x).cof) i) z) t
    rw [← field_eq h _ r e hz]
    exact (Bichar.deriv_fst dy).prodMk ((Bichar.deriv_snd dy).const_smul (step N i)⁻¹)
  · apply (hasDerivAt_const t ((-step N i) * (2 * Real.pi)^3 *
      Function.uncurry μ (Bichar.ray s.g t y 0))).congr_of_eventuallyEq
    filter_upwards [clock_near hs.pos ht] with u cu
    change clock δ u = u at cu
    have hu := T.lives wt (cu ▸ window_clock hs.pos u) (n i)
    have hn : step N i • (p u).2 ≠ 0 := by
      change (rescale (step N i) (p u)).2 ≠ 0; rw [rp]; exact hu.finish.2
    rw [ticket, div_mul_cancel₀ _ (flux_ne (regular _ _) (right_ne_zero_of_smul hn) i),
      dye, ite_eq_right hn]
    change _ * Function.uncurry μ (back s δ (u,rescale (step N i) (p u))) = _
    rw [rp,back,returnRay,cu, hu.comp (T.lives wt (window_zero hs.pos) (n i))]

/-! ### Unit-scale control gives rapid decay with zoomed derivatives -/

open Ultra

local notation "Z" => ℝ × P

lemma large_comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {b : Budget} {A R : Hy ℝ} (hR : 1 ≲[b] R) {k : ℕ} {x : Hy E}
    {f : Hy (E → F)} {g : Hy (F → G)}
    (hf : JetAt b k R (fun y => f y - f x) x) (hg : JetAt b k A g (f x)) :
    JetAt b k (A * R ^ k) (fun y => g (f y)) x := by
  have h : JetAt b k A (fun z => g (f x + z)) (f x - f x) :=
    JetAt.comp_add_left _ (hg.congr_point (.of_forall (by intro; rw [sub_self, add_zero])))
  suffices JetAt b k (A * R ^ k) (fun y => g (f x + (f y - f x))) x by
    simpa only [add_sub_cancel] using this
  apply JetAt.of_bound (((Budget.Bound.const (k.factorial:ℝ)).mul_left h.bound).mul
    ((hR.max hf.bound).pow k))
  filter_upwards [hf.cd,h.cd] with _ a b
  exact ⟨b.comp (g := fun z => g (f x + z)) (f := fun y => f y - f x) x a,
    jnorm_comp (g := fun z => g (f x + z)) (f := fun y => f y - f x) b a⟩

lemma rad_bound {p : Hy (V 3)} (hp : Halo 2 {p | p ≠ 0} p) :
    Ev (0 < rad p) ∧ rad p ≐[sharp] 1 := by
  have hr : Halo 2 (Ioi 0) (rad p) :=
    hp.map (fun _ _ => continuous_rad.continuousAt) fun _ => rad_pos_iff.mpr
  have a := hr.bound
  have b := (hr.map (fun _ hx => continuousAt_inv₀ (ne_of_gt hx))
    (mapsTo_univ ..)).bound
  have c : Ev (0 < rad p) := hr.mem isOpen_Ioi
  exact ⟨c, by ugrow [a,b,c]⟩

section
variable [Freq] {s : Hy Slab} {δ : Hy ℝ} {μ : Hy Ink}
    (h : Shop s δ) (d : Ink.Good μ)
include h d

lemma dye_jet {z : Hy Z} (hz : Ev (rad z.2.2 = 1)) {r : Hy ℝ} (hr : Ev (0 < r)) (m : ℝ) :
    AllJetAt sharp (r ^ m) (fun y : Z => dye s δ μ y.1 y.2.1 (r • y.2.2)) z := by
  obtain ⟨dj,hb⟩ := h.back_jet hz
  let f : Hy (Z → P) := fun y => rescale r (back s δ y)
  have hp : Ev (0 < rad (f z).2) ∧ rad (f z).2 ≐[sharp] r := by
    change Ev (0 < rad (r • _)) ∧ rad (r • _) ≐[sharp] r
    simp only [rad_smul]
    obtain ⟨a,b⟩ := rad_bound hb
    exact ⟨(hr.and a).mono fun e => mul_pos (abs_pos.mpr e.1.ne') e.2, by ugrow [b]⟩
  have ink (n) := (d.jet (f z) n (hp.1.mono fun e => rad_pos_iff.mp e)).mono
    (hp.2.rpow sharp_powers (.const n) hp.1 hr).1
  refine AllJetAt.congr (f := fun y => Function.uncurry μ (f y)) ?_ ?_
  · rcases sharp.total r 1 with b|b
    · exact (dj.fst.prodMk (dj.snd.csmul b)).post (ink _)
    intro k
    refine (large_comp (f := f) (g := Function.uncurry μ) b ?_ (ink (m-k) k)).mono ?_
    · refine ((dj.fst k).mono b).prodMk ?_
      refine (((dj.snd k).const_smul (.refl r)).mono (by ugrow [])).congr ?_
      exact .of_forall (.of_forall fun _ => (smul_sub ..).symm)
    · apply Budget.Bound.of_abs_le
      filter_upwards [hr] with _ hr'
      rw [← Real.rpow_natCast,← Real.rpow_add hr',sub_add_cancel]
  · filter_upwards [hr,hz] with _ a b
    filter_upwards [continuous_snd.snd.continuousAt.eventually_ne (ne_unit b)] with y hy
    rw [dye,ite_eq_right (smul_ne_zero a.ne' hy)]
    exact congrArg _ (scale_back s δ y.1 y.2 a)

local notation "ν" => Freq.N

lemma dye_hard [Later] :
    Ev (∀ t x p, dye s δ μ t x p ≠ 0 → 4 / ν < rad p ∧ rad p < ν) := by
  obtain ⟨S,a,b,c⟩ := d.hard
  refine ev_forall.mpr fun t => ev_forall.mpr fun x => ev_forall.mpr fun p =>
    ev_imp.mpr fun g => ?_
  have hp : Ev (p ≠ 0) := by
    filter_upwards [g] with _ g' using fun he => g' (by rw [dye,ite_eq_left he])
  let z : Hy Z := (t,x,dir p)
  obtain ⟨r,m⟩ := rad_bound (h.back_jet (z := z) (hp.mono fun h' => rad_dir h')).2
  have e : Ev (S⁻¹ ≤ rad p * rad (back s δ z).2 ∧ rad p * rad (back s δ z).2 ≤ S) := by
    filter_upwards [g,hp,c] with _ g' n c'
    have u := rad_pos_iff.mpr n
    have he := scale_back s δ t (x,dir p) u
    rw [show rescale (rad p) (x,dir p) = (x,p) by simp [rescale,dir,smul_smul,u.ne']] at he
    rw [dye,ite_eq_right n,he] at g'
    simpa only [rescale,rad_smul,abs_of_pos u] using c' _ _ g'
  have mp : rad p ≐[subpow] 1 := by
    ugrow [a,b,r,m.1.mono sharp_le,m.2.mono sharp_le,e.mono And.left,e.mono And.right,
      hp.mono (fun h' => rad_pos_iff.mpr h')]
  exact (show Ev (4 / ν < rad p) by ugrow [mp,Freq.large,hp.mono (fun h' => rad_pos_iff.mpr h')]).and
    (by ugrow [mp,Freq.large,Freq.huge.pos])

lemma dye_diff :
    Ev (∀ y : Z, y.2.2 ≠ 0 →
      DifferentiableAt ℝ (fun w : Z => dye s δ μ w.1 w.2.1 w.2.2) y) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  have dj := dye_jet h d (z := (y.1, y.2.1, dir y.2.2)) (hy.mono fun n => rad_dir n)
    (hy.mono fun n => rad_pos_iff.mpr n) 0 1
  filter_upwards [dj.cd, hy] with _ j n
  have f : DifferentiableAt ℝ (fun w : Z => (w.1,w.2.1,(rad y.2.2)⁻¹ • w.2.2)) y := by
    fun_prop
  have := (j.differentiableAt (by simp)).comp (f := fun w : Z =>
    (w.1,w.2.1,(rad y.2.2)⁻¹ • w.2.2)) y f
  simpa only [Function.comp_def,smul_inv_smul₀ (rad_pos_iff.mpr n).ne'] using this

lemma dye_per : Ev (∀ t p, TPer fun x => dye s δ μ t x p) := by
  filter_upwards [d.per,h.good 2] with _ a b
  intro t p x k
  by_cases n : p = 0
  · simp [dye,n]
  dsimp only
  rw [dye,dye,ite_eq_right n,ite_eq_right n,back_add (p := (t,x,p)) b n,Prod.mk_add_mk,add_zero]
  exact a _ _ k

end

lemma eucl_eq (p : V 3) : eucl p = rad p := by simp [eucl,rad,dotProduct,sq]

lemma denom {b : Hy Canvas} {r} (h : Canvas.Valid r b) (i) :
    HomGood (-1) (fun t z => (b.flux i t z 0)⁻¹) where
  per := h.per.mono fun e t ξ _ x k => by simp only [Canvas.flux,e t x k]
  hom := .of_forall (by
    intro _ t x ξ _ r hr
    simp only [Canvas.flux,raised_scale _ _ _ hr.le, Pi.smul_apply,smul_eq_mul,
      Real.rpow_neg_one,mul_inv]
    ring)
  jet z hz := by
    have di := ShiftJet.id (x := z) (b := sharp)
    have db := (di.fst.prodMk di.snd.fst).post (g := fun y => b.slice y.1 y.2) (h.base_macro.jet _)
    simp only [Canvas.flux,Pi.smul_apply,smul_eq_mul]
    refine ((ShiftJet.of_jet db).prodMk di.snd.snd).post
      (g := fun p : Backdrop × V 3 => (p.1.cof.det * raised p.1.cof i p.2 0)⁻¹) ?_
    have he : Halo 2 {c : Backdrop | c.Regular} (b.slice z.1 z.2.1) := h.base_halo _
    refine (he.prod (Halo.of_isCompact sphere_compact hz)).allJetAt ?_
    rintro p ⟨hp,hq⟩
    have dm := Backdrop.lin_cof.cd (k := ∞) (x := p) contDiffAt_fst
    exact (dm.matrix_det.mul (contDiffAt_pi.mp
      (cd_raised i dm contDiffAt_snd hp.frame (unit_ne hq)) 0)).inv
        (mul_ne_zero hp.frame.det (raised_ne hp.frame (unit_ne hq)))

/-- Proposed model. -/
def printFilm (b : Canvas) (N : ℝ) (d : ℝ → Ink) : Spectrum I :=
  sheets b (ticket b N d)

section

local notation "ν" => Freq.N
variable [Freq] {s : Hy Slab} {δ : Hy ℝ} {μ : Hy Ink} {b : Hy Canvas}
    (h : Shop s δ) (d : Ink.Good μ)
include h d

lemma step_jet (i : Bool) {z : Hy Z} (hz : Ev (rad z.2.2 = 1)) {r : Hy ℝ}
    (hr : Ev (0 < r)) (m : ℝ) :
    AllJetAt sharp ((r / ν) ^ m)
      (fun y : Z => dye s δ μ y.1 y.2.1 (step ν i • r • y.2.2)) z := by
  have p := (hr.and Freq.huge.pos).mono fun p => div_pos p.1 p.2
  cases i
  · have di := ShiftJet.id (x := z) (b := sharp)
    have dj := di.fst.prodMk (di.snd.fst.prodMk (di.snd.snd.csmul (.const (-1))))
    have n : Ev (rad ((-1:ℝ) • z.2.2) = 1) := by simpa [rad_neg] using hz
    have dg := dye_jet h d (z := (z.1,z.2.1,(-1:ℝ) • z.2.2)) n p m
    simpa only [step,Bool.false_eq_true,↓reduceIte,neg_smul,one_smul,smul_neg,neg_mul,div_eq_inv_mul,
      smul_smul] using dj.post dg
  · simpa only [step,↓reduceIte,smul_smul,div_eq_inv_mul] using dye_jet h d hz p m

lemma low [Later] :
    Ev (∀ i t z, eucl z.2 ≤ 3 → printFilm b ν (dye s δ μ) i t z = 0) := by
  filter_upwards [dye_hard h d,Freq.huge.pos] with _ a p i t z hz
  rw [eucl_eq] at hz
  have f : dye s δ μ t z.1 (step ν i • z.2) = 0 := by
    by_contra e
    have abs : |step ν i| = ν⁻¹ := by cases i <;> simp [step,abs_of_pos p]
    apply (a _ _ _ e).1.not_ge
    rw [rad_smul,abs,div_eq_inv_mul]
    gcongr
    exact hz.trans (by norm_num)
  simp [printFilm,sheets,Gram,ticket,f]

variable {R} (v : Canvas.Valid R b) (i : Bool) (l : HomGood 1 (b.lift i))
include v l

lemma sheet_jet {z : Hy Z} (hz : Ev (eucl z.2.2 = 1)) {r : Hy ℝ}
    (hr : Ev (0 < r)) (m : ℝ) :
    AllJetAt sharp ((r / ν) ^ m)
      (fun y : Z => printFilm b ν (dye s δ μ) i y.1 (y.2.1, r • y.2.2)) z := by
  have dc : ‖-(step ν i) * (2 * Real.pi)^3‖ ≲[sharp] ν⁻¹ := by
    cases i <;> simp only [step,Bool.false_eq_true,↓reduceIte] <;>
      ugrow [Budget.Bound.const (b := sharp) ((2 * Real.pi)^3)]
  have dt := (AllJetAt.const dc).mul (step_jet h d i (z := z)
    (by simpa only [eucl_eq] using hz) hr (m-1))
  have dtk := dt.mul ((denom v i).scaled r hr z hz)
  have dl := l.scaled r hr z hz
  simp only [printFilm,sheets,Gram,ticket,div_eq_mul_inv]
  have w := dtk.smul (dl.bilinear mmB (dl.map adjL))
  simp only [mmB_apply,adjL_apply] at w
  apply w.mono
  apply Budget.Bound.of_abs_le
  filter_upwards [hr,Freq.huge.pos] with _ p q
  rw [Real.rpow_one,Real.rpow_neg_one,Real.rpow_sub_one (div_pos p q).ne',
    ← div_eq_mul_inv r]
  apply le_of_eq; congr 1
  field_simp

lemma rapid [Later] : TRapidSym 0 (printFilm b ν (dye s δ μ) i) where
  per := by
    filter_upwards [l.per,v.per,dye_per h d,low (b := b) h d] with _ p q r w t ξ x k
    dsimp only
    by_cases n : ξ = 0
    · have e : eucl ξ ≤ 3 := by simp [eucl,n]
      exact (w _ _ _ e).trans (w _ _ _ e).symm
    simp only [printFilm,sheets,ticket,Canvas.flux,q t x k,r t _ x k,p t ξ n x k]
  jet t z m := by
    simp only [symZoom,Micro.zoom,neg_zero,Real.rpow_zero,Real.rpow_one,one_mul,one_smul]
    have a : Ev (rad z.2 < 1) ∨ Ev (1 ≤ rad z.2) := ev_or.mp (.of_forall (lt_or_ge ..))
    rcases a with a|a
    · refine AllJetAt.zero.congr ?_
      filter_upwards [a,low (b := b) h d] with _ h' w
      have c : Continuous (fun y : Z => rad (z.2 + brk z.2 • y.2.2)) :=
        continuous_rad.comp (continuous_const.add (continuous_snd.snd.const_smul (brk z.2)))
      filter_upwards [c.continuousAt.eventually (ge_mem_nhds
        (show rad (z.2 + brk z.2 • (0:P).2) < 3 by
          simpa using h'.trans (by norm_num : (1:ℝ) < 3)))] with y hy
      exact w _ _ _ ((eucl_eq _).trans_le hy)
    let r : Hy ℝ := rad z.2
    let u : Hy ℝ := brk z.2
    have pr : Ev (0 < r) := a.mono (lt_of_lt_of_le zero_lt_one)
    have pu : Ev (0 < u) := .of_forall (brk_pos _)
    have e : r ≐[sharp] u := by
      have e₁ : Ev (u ≤ 1 + r) := .of_forall (by intro; unfold r; rw [← eucl_eq]; exact brk_le_one_add_eucl _)
      have e₂ : Ev (r ≤ u) := .of_forall (by intro; unfold r; rw [← eucl_eq]; exact eucl_le_brk _)
      change Ev (1 ≤ r) at a
      ugrow [e₁,e₂,a]
    let f : Hy (Z → Z) := fun y => (y.1,z.1+y.2.1,r⁻¹ • z.2 + (r⁻¹ * u) • y.2.2)
    have unit : Ev (eucl (f (t,0)).2.2 = 1) := by
      simp only [eucl_eq,f,Prod.snd_zero,smul_zero,add_zero]
      exact pr.mono fun p => rad_dir (rad_pos_iff.mp p)
    have df : ShiftJet sharp f (t,0) :=
      .prodMk (.fst .id) (.prodMk (.add .const (.fst (.snd .id)))
        (.add .const (.csmul (.snd (.snd .id)) (by ugrow [e]))))
    have rj := sheet_jet h d v i l unit pr m
    have pj := df.post (g := fun y : Z =>
      printFilm b ν (dye s δ μ) i y.1 (y.2.1, r • y.2.2)) rj
    refine (pj.mono ?_).congr ?_
    · have s : r / ν ≐[sharp] u / ν := by ugrow [e]
      exact (s.rpow sharp_powers (.const m) (by ugrow [pr,Freq.huge.pos])
        (by ugrow [pu,Freq.huge.pos])).1
    · filter_upwards [pr] with _ p
      exact .of_forall fun y => by
        simp only [f,← smul_smul,← smul_add,smul_inv_smul₀ p.ne']; rfl
end

lemma ticket_reverse (b N d i t x ξ) :
    ticket b N d (!i) t (x,-ξ) = ticket b N d i t (x,ξ) := by
  have e : step N (!i) = -step N i := by cases i <;> simp [step]
  simp only [ticket,Canvas.flux,e,neg_smul,neg_neg,raised_reverse,smul_neg,Pi.neg_apply]
  ring

lemma print_reverse (b N d i t x ξ) :
    printFilm b N d (!i) t (x,-ξ) =
      (printFilm b N d i t (x,ξ)).map (starRingEnd ℂ) := by
  simp only [printFilm,sheets,Gram,ticket_reverse,Canvas.lift_reverse]
  ext j k : 2
  simp [mul_apply]

lemma ticket_price {N} (h : 0 < N) (b d t x ξ) :
    ticket b N d true t (x,ξ) =
      N⁻¹ ^ 2 * price (b.slice t x).cof (N⁻¹ • ξ) (d t x (N⁻¹ • ξ)) := by
  rw [price_scale _ _ _ (inv_pos.mpr h).le,pow_two,mul_assoc, mul_inv_cancel_left₀ (inv_pos.mpr h).ne']
  rw [price,ticket]
  simp only [Canvas.flux,Pi.smul_apply,smul_eq_mul,step,↓reduceIte]
  rw [show raised _ true ξ 0 = aff (metric _) ξ from rfl, mul_neg]
  ring

lemma day {N} (h : 0 < N) (b d t)
    (l : ∀ x ξ, ξ ≠ 0 → b.lift true t (x,N⁻¹ • ξ) = N⁻¹ • b.lift true t (x,ξ))
    (n : ∀ x, d t x 0 = 0) :
    qsum (printFilm b N d) t =
      qInit N (fun x => (b.slice t x).bg) b.long (d t) := by
  have w (x ξ) :
      printFilm b N d true t (x,ξ) =
        qDay N (fun x => (b.slice t x).bg) b.long (d t) (x,ξ) := by
    rw [printFilm,sheets,Gram,ticket_price h]
    change _ = price (b.slice t x).cof _ _ •
      (b.lift true t (x,N⁻¹ • ξ) * (b.lift true t (x,N⁻¹ • ξ))ᴴ)
    by_cases nz : ξ = 0
    · simp [nz,n,price]
    rw [l x ξ nz,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul]
    ring_nf
  funext ⟨x,ξ⟩
  simp only [qsum,Fintype.sum_bool,Pi.add_apply,qInit,← w]
  rw [← print_reverse,neg_neg]
  rfl

section
variable [Freq] {s : Hy Slab} {δ : Hy ℝ} {μ : Hy Ink} {b : Hy Canvas}
    (h : Shop s δ) (d : Ink.Good μ) {a : Hy Long} (fit : Ev (b.Fits s δ a))

local notation "ν" => Freq.N

include h d

lemma dye_initial : Ev (dye s δ μ 0 = μ) := by
  obtain ⟨S,hS,_,k⟩ := d.hard
  filter_upwards [k,hS,h.pos] with _ k' p j
  funext x ξ
  have c : clock δ 0 = 0 := (clock_near j (left_mem_Icc.mpr zero_le_one)).self_of_nhds
  rw [dye,back,returnRay,c,ray_self]
  split
  · next n =>
      by_contra e
      have := lt_of_lt_of_le (inv_pos.mpr p) (k' _ _ (Ne.symm e)).1
      exact rad_pos_iff.mp this n
  · rfl

include fit

lemma initial (l : HomGood 1 (b.lift true)) :
    Ev (qsum (printFilm b ν (dye s δ μ)) 0 =
      qInit ν (fun x => s.u (tx 0 x)) a μ) := by
  filter_upwards [fit,dye_initial h d,l.hom,Freq.huge.pos] with _ f e w p
  rw [day p _ _ _ (fun x ξ n => by
    rw [w _ _ _ n _ (inv_pos.mpr p),Real.rpow_one]) (by simp [dye]),e,f.long]
  have g : (fun x => (b.slice 0 x).bg) = fun x => s.u (tx 0 x) :=
    funext fun x => (f.bg (z := tx 0 x) ⟨le_rfl,zero_le_one⟩).self_of_nhds
  rw [g]

lemma transport {S : Hy (Sys I layout)} (hs : Good S) (w : WaveTest b S)
    {r} (v : Canvas.Valid r b) :
    ∃ H, Transport S (qsum (printFilm b ν (dye s δ μ))) H := by
  apply Project.transport hs w
  filter_upwards [fit,h.good 2,dye_diff h d,Freq.huge.pos,v.base_regular,v.base_macro.smooth 2]
    with _ f g dj p k j t ht z nz
  exact paid g f (fun _ _ => k _) j μ dj p ht nz

end

end Studio

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
