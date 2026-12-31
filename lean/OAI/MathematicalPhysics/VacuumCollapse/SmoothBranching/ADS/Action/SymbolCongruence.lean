module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.SymbolDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolFit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolMirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra

/-!
# Symbolic declaration and normalization of the reduction

Cf. ADS. First perturb the Hessian by a regular
Neumann inversion (the finite dimensional version of the NC resolvent
formulas). This yields a reduced dispersion P which still vanishes on
the right polarization space at the exact new roots, by a rank argument.
Then normalize it to the new scalar dispersion by a congruence near
the roots.

The correction acts on the TT block of the relevant sign, on which
the target dispersion is scalar. Thus it suffices to take a square
root, near identity. Its input is obtained by smooth division through
a simple zero; identities for the quotient extend
by density. We also prepare the symbolic data needed for the NC dressing
of operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace FitProof

open Action.Region SymProof

/-! ### Symbols -/

@[expose] public section
variable [Primitive] [Vac] [VacMono]

def U₀ : ASym WaveIx Ix.State := fun q _ => VacMono.u.choose q 1
def V₀ : ASym WaveIx Ix.State := fun q _ => VacMono.v.choose q 1
def E₀ : ASym Ix.State Ix.State := fun q _ => VacMono.e.choose q 1

def K₀ : ASym Ix.State Ix.State := fun q _ => pencilK q 1
def D : ASym WaveIx WaveIx := fun q _ => symPi q 1
def R : ASym Ix.State Ix.State := pencilK - K₀
def N : ASym Ix.State Ix.State := fun q e ζ => 1 + E₀ q e ζ * R q e ζ
def F : ASym Ix.State Ix.State := fun q e ζ => (N q e ζ)⁻¹
def E : ASym Ix.State Ix.State := fun q e ζ => F q e ζ * E₀ q e ζ
def L : ASym WaveIx Ix.State := fun q e ζ => F q e ζ * U₀ q e ζ
def gap : ASym WaveIx WaveIx := fun q e ζ => (U₀ q e ζ)ᴴ * R q e ζ * L q e ζ
def P : ASym WaveIx WaveIx := D + gap

def X := ttConeDiag 0.001 0.002
def Z := ttConeDiag 0.002 0.003
def W := ttConeDiag 0.004 0.005

def Y : ASym WaveIx WaveIx := fun q e ζ => (P q e ζ - symPi q e ζ) * Z ζ
def H : ASym WaveIx WaveIx := dividePi Y
def C : ASym WaveIx WaveIx := fun q e ζ => matHalf (H q e ζ)
def S : ASym WaveIx WaveIx := 1 + C
def T : ASym WaveIx WaveIx := fun q e ζ => (S q e ζ)⁻¹
def Us : ASym WaveIx Ix.State := fun q e ζ => L q e ζ * T q e ζ
def Vs : ASym WaveIx Ix.State := fun q e ζ => V₀ q e ζ * (S q e ζ)ᴴ

@[instance_reducible] def kitSymProof : KitSym where
  symK := pencilK
  symU := Us
  symV := Vs
  symE := E
  symPhase q _ ζ := Pencil.extract q (primitiveSym q ζ)

@[instance_reducible] def kitFitProof : KitFit where
  fitF := F
  fitC := C
  fitT := T

end

variable {I J K : Type} {q : S3} {e : Mat 4 4} {ζ : V 4} {s : Sense}
local notation:max A:max "⟡" => A q e ζ

/-! ### Rank argument -/

section
variable [Fintype I] [DecidableEq I]

lemma polarize [Fintype J] [DecidableEq J] {k e : Matrix I I ℂ}
    {u : Matrix I J ℂ} {v : Matrix J I ℂ} {p : Matrix J J ℂ}
    (hc : u * v + e * k = 1)
    (hu : u * p = u) (hv : p * v = v)
    (hd : Module.finrank ℂ (LinearMap.ker k.toLin') =
      Module.finrank ℂ (LinearMap.range p.toLin')) :
    k * u = 0 ∧ v * u = p := by
  have hb (x) (_ : x ∈ LinearMap.ker k.toLin') : v *ᵥ x ∈ LinearMap.range p.toLin' :=
    ⟨v *ᵥ x, by rw [toLin'_apply, mulVec_mulVec, hv]⟩
  have hl (x) (hx : x ∈ LinearMap.ker k.toLin') : u *ᵥ (v *ᵥ x) = x := by
    change k *ᵥ x = 0 at hx
    have h := congrArg (· *ᵥ x) hc
    rwa [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hx, mulVec_zero,
      add_zero, one_mulVec] at h
  have h (y) := rank_dual _ _ hd v u hb hl (p *ᵥ y) ⟨y, rfl⟩
  simp only [LinearMap.mem_ker, toLin'_apply, mulVec_mulVec, hu] at h
  exact ⟨Matrix.ext_of_mulVec_single fun i => (h _).1.trans (zero_mulVec _).symm,
    Matrix.ext_of_mulVec_single fun i => (h _).2⟩

end

/-! ### TT cone algebra -/

lemma sandwich_comm [Fintype I] {a b t : Matrix I I ℂ}
    (hat : a * t = a) (hta : t * a = a) (l : ℝ)
    (hbt : b * t = l • t) (htb : t * b = l • t) :
    Commute a b := by
  have hr := congrArg (a * ·) htb
  have hl := congrArg (· * a) hbt
  rw [← Matrix.mul_assoc, hat, Matrix.mul_smul, hat] at hr
  rw [Matrix.mul_assoc, hta, Matrix.smul_mul, hta] at hl
  exact hr.trans hl.symm

section

variable {a b c d : ℝ}

lemma cone_cone (hz : ζ ≠ 0) (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) (hd : d < 1) :
    ttConeDiag a b ζ * coneDiag c d ζ = ttConeDiag a b ζ := by
  by_cases hx : ttConeDiag a b ζ = 0
  · rw [hx, Matrix.zero_mul]
  obtain ⟨s,h⟩ := cone_support hab hx
  rw [(h.mono hbc).diag hcd hd hz, cone_sense hz hab (hbc.trans_lt (hcd.trans hd)) h]

variable [SpectralAPI]

lemma nest_cone (hz : ζ ≠ 0) (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) (hd : d < 1) :
    ttConeDiag a b ζ * ttConeDiag c d ζ = ttConeDiag a b ζ := by
  change _ * (ttMat (space ζ) * coneDiag c d ζ) = _
  rw [← Matrix.mul_assoc, cone_tt hz hab, cone_cone hz hab hbc hcd hd]

lemma pi_cone : Commute symPi⟡ (ttConeDiag a b ζ) := by
  have h := ttMat_comm (space ζ) (fun s => rootD s e ζ)
  rw [senseDiag] at h
  refine Commute.mul_right h.symm ?_
  unfold Commute SemiconjBy
  rw [symPi, coneDiag, diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg _ (funext fun _ => mul_comm ..)

lemma pi_scalar (hz : ζ ≠ 0) (hab : a < b) (hb : b < 1) (h : AxCone s b ζ) :
    symPi⟡ * ttConeDiag a b ζ = rootD s e ζ • ttConeDiag a b ζ := by
  have hc := cone_sense hz hab hb h
  rw [pi_cone.eq, ← hc, Matrix.mul_assoc, sense_pi, Matrix.mul_smul, rootD]

lemma comm_pi (hz : ζ ≠ 0) (hab : a < b) (hb : b < 1) {m : Sq WaveIx}
    (hm : m * ttConeDiag a b ζ = m) (mh : ttConeDiag a b ζ * m = m) :
    Commute m symPi⟡ := by
  by_cases hx : ttConeDiag a b ζ = 0
  · rw [← hm, hx, Matrix.mul_zero]
    exact Commute.zero_left _
  obtain ⟨_,h⟩ := cone_support hab hx
  exact sandwich_comm hm mh _ (pi_scalar hz hab hb h)
    (pi_cone.symm.eq.trans (pi_scalar hz hab hb h))

end

section
variable [SpectralAPI]

lemma Xadj : (X ζ)ᴴ = X ζ := cone_adj
lemma Zadj : (Z ζ)ᴴ = Z ζ := cone_adj
lemma Wadj : (W ζ)ᴴ = W ζ := cone_adj

lemma xz (hz : ζ ≠ 0) : X ζ * Z ζ = X ζ :=
  nest_cone hz (by norm_num) le_rfl (by norm_num) (by norm_num)

lemma zx (hz : ζ ≠ 0) : Z ζ * X ζ = X ζ := by
  have h := supportAdj (xz hz) Zadj
  rwa [Xadj] at h

lemma zw (hz : ζ ≠ 0) : Z ζ * W ζ = Z ζ :=
  nest_cone hz (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end

section
variable [Primitive] [Vac] [VacMono]

/-! ### Resolvent identities -/

section
variable (q e ζ)

structure Back : Prop where
  hz : ζ ≠ 0
  good : Good e
  dim {s : Sense} (h : Root e s ζ) :
    Module.finrank ℂ (LinearMap.ker pencilK⟡.toLin') = 2
  k : pencilK⟡ᴴ = pencilK⟡
  k₀ : K₀⟡ᴴ = K₀⟡
  e₀ : E₀⟡ᴴ = E₀⟡
  reduce₀ : K₀⟡ * U₀⟡ = V₀⟡ * D⟡
  resolve₀ : U₀⟡ * V₀⟡ᴴ + E₀⟡ * K₀⟡ = 1
  ux : U₀⟡ * X ζ = U₀⟡
  vx : V₀⟡ * X ζ = V₀⟡
  fn : F⟡ * N⟡ = 1

end

namespace Back

variable (b : Back q e ζ)
include b

omit b [Vac] [VacMono] in
lemma shift : pencilK⟡ = K₀⟡ + R⟡ := (add_sub_cancel _ _).symm

lemma radj : R⟡ᴴ = R⟡ := (conjTranspose_sub ..).trans (congrArg₂ _ b.k b.k₀)

lemma nadj : N⟡ᴴ = 1 + R⟡ * E₀⟡ := by
  rw [N, conjTranspose_add, conjTranspose_mul, conjTranspose_one, b.radj, b.e₀]

lemma nf : N⟡ * F⟡ = 1 := mul_eq_one_comm.mp b.fn

omit b [Primitive] [Vac] [VacMono] in
lemma pull {i : Type} [Fintype i] [DecidableEq i] {m n f g z : Sq i}
    (hm : m * f = 1) (hn : g * n = 1) (h : z * m = n * z) :
    z * f = g * z := by
  calc z * f = (g * n) * (z * f) := by rw [hn, Matrix.one_mul]
       _ = _ := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc n, ← h,
         Matrix.mul_assoc, hm, Matrix.mul_one]

lemma eadj : E⟡ᴴ = E⟡ := by
  rw [E, conjTranspose_mul, b.e₀]
  refine pull (?_ : N⟡ᴴ * _ = _) b.fn ?_
  · rw [← conjTranspose_mul, b.fn, conjTranspose_one]
  · rw [b.nadj, N, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc]

lemma pullR : R⟡ * F⟡ = F⟡ᴴ * R⟡ := by
  refine pull b.nf (?_ : _ * N⟡ᴴ = _) ?_
  · rw [← conjTranspose_mul, b.nf, conjTranspose_one]
  · rw [b.nadj, N, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc]

lemma gap_adj : gap⟡ᴴ = gap⟡ := by
  rw [gap, L, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
    b.radj, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc F⟡ᴴ, ← b.pullR, Matrix.mul_assoc]

lemma resolve : L⟡ * V₀⟡ᴴ + E⟡ * pencilK⟡ = 1 := by
  rw [L, E, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add,
    shift, Matrix.mul_add E₀⟡, ← add_assoc, b.resolve₀]
  exact b.fn

lemma factor : pencilK⟡ = K₀⟡ * N⟡ + V₀⟡ * U₀⟡ᴴ * R⟡ := by
  have h := congrArg conjTranspose b.resolve₀
  rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
    b.k₀, b.e₀, conjTranspose_one, conjTranspose_conjTranspose, add_comm] at h
  rw [shift, N, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, add_assoc,
    ← Matrix.add_mul, h, Matrix.one_mul]

lemma reduce : pencilK⟡ * L⟡ = V₀⟡ * P⟡ := by
  have hn : N⟡ * L⟡ = U₀⟡ := by
    rw [L, ← Matrix.mul_assoc, b.nf, Matrix.one_mul]
  change _ = V₀⟡ * (D⟡ + (U₀⟡ᴴ * R⟡ * L⟡))
  rw [b.factor, Matrix.add_mul, Matrix.mul_assoc, hn, b.reduce₀,
    Matrix.mul_assoc V₀⟡, Matrix.mul_assoc V₀⟡, Matrix.mul_add]

lemma lx : L⟡ * X ζ = L⟡ := by
  rw [L, Matrix.mul_assoc, b.ux]

lemma gap_x : gap⟡ * X ζ = gap⟡ := by
  rw [gap, Matrix.mul_assoc, b.lx]

lemma p_adj : P⟡ᴴ = P⟡ := by
  have h : D⟡ᴴ = D⟡ := pi_adj
  exact (conjTranspose_add ..).trans (congrArg₂ _ h b.gap_adj)

variable [SpectralAPI]

lemma pz : Commute P⟡ (Z ζ) := by
  have h : gap⟡ * Z ζ = gap⟡ := nest b.gap_x (xz b.hz)
  have g := supportAdj h Zadj
  rw [b.gap_adj] at g
  have d : Commute D⟡ (Z ζ) := pi_cone
  exact d.add_left (h.trans g.symm)

lemma yz : Y⟡ = Z ζ * (P⟡ - symPi⟡) := (b.pz.sub_left pi_cone).eq

lemma y_adj : Y⟡ᴴ = Y⟡ := by
  rw [b.yz, conjTranspose_mul, conjTranspose_sub, b.p_adj, pi_adj, Zadj]
  exact (b.pz.sub_left pi_cone).eq

lemma yw : Y⟡ * W ζ = Y⟡ := by
  rw [Y, Matrix.mul_assoc, zw b.hz]

lemma y_pi : Y⟡ * symPi⟡ = symPi⟡ * Y⟡ := by
  have h := supportAdj b.yw Wadj
  rw [b.y_adj] at h
  exact comm_pi b.hz (by norm_num) (by norm_num) b.yw h

lemma root_x (hr : Root e s ζ) : X ζ = singleTT s (space ζ) :=
  cone_tt_eq b.hz (by norm_num) (by norm_num) ((b.good.cone hr).mono (by norm_num))

lemma root_polar (hr : Root e s ζ) : pencilK⟡ * L⟡ = 0 ∧ V₀⟡ᴴ * L⟡ = X ζ :=
  polarize b.resolve b.lx (supportAdj b.vx Xadj) (by
    rw [b.dim hr, b.root_x hr, tt_rank ((b.good.cone hr).ne b.hz)])

lemma root_y (hd : rootD s e ζ = 0) : Y⟡ = 0 := by
  have hr : Root e s ζ := (b.good.disp.zero ..).mp hd
  have hc := b.good.cone hr
  have hzx : Z ζ = X ζ := by
    rw [b.root_x hr]
    exact cone_tt_eq b.hz (by norm_num) (by norm_num) (hc.mono (by norm_num))
  obtain ⟨hk,hp⟩ := b.root_polar hr
  rw [b.reduce] at hk
  have hpv := congrArg conjTranspose hk
  rw [conjTranspose_mul, b.p_adj, conjTranspose_zero] at hpv
  have hm : symPi⟡ * Z ζ = rootD s e ζ • Z ζ :=
    pi_scalar b.hz (by norm_num) (by norm_num) (hc.mono (by norm_num))
  rw [Y, Matrix.sub_mul, hm, hd, zero_smul, sub_zero, hzx, ← hp,
    ← Matrix.mul_assoc, hpv, Matrix.zero_mul]

end Back

/-! ### Normalized identities -/

section
variable (q e ζ)

structure Done : Prop extends Back q e ζ where
  split : H⟡ * symPi⟡ = Y⟡
  h_adj : H⟡ᴴ = H⟡
  support : H⟡ * W ζ = H⟡
  square : QuadraticFiber C⟡ H⟡
  ts : T⟡ * S⟡ = 1

end

namespace Done

variable (b : Done q e ζ)
include b

lemma st : S⟡ * T⟡ = 1 := mul_eq_one_comm.mp b.ts

lemma c_adj : C⟡ᴴ = C⟡ := b.square.adj b.h_adj

lemma s_adj : S⟡ᴴ = S⟡ := by
  change (1+C⟡)ᴴ = 1+C⟡
  rw [conjTranspose_add, conjTranspose_one, b.c_adj]

lemma resolve : Us⟡ * Vs⟡ᴴ + E⟡ * pencilK⟡ = 1 := by
  rw [Us, Vs, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc T⟡, b.ts, Matrix.one_mul]
  exact b.toBack.resolve

lemma cw : C⟡ * W ζ = C⟡ := b.square.support b.support

variable [SpectralAPI]

lemma wc : W ζ * C⟡ = C⟡ := by
  have h := supportAdj b.cw Wadj
  rwa [b.c_adj] at h

lemma sw : Commute S⟡ (W ζ) :=
  (Commute.one_left _).add_left (b.cw.trans b.wc.symm)

lemma s_pi : Commute S⟡ symPi⟡ :=
  (Commute.one_left _).add_left (comm_pi b.hz (by norm_num) (by norm_num) b.cw b.wc)

lemma norm : S⟡ᴴ * symPi⟡ * S⟡ = symPi⟡ + Y⟡ := by
  have hs : S⟡ * S⟡ = 1 + H⟡ := b.square.square
  rw [b.s_adj, Matrix.mul_assoc, ← b.s_pi.eq, ← Matrix.mul_assoc, hs,
    Matrix.add_mul, Matrix.one_mul, b.split]

lemma norm_x : (P⟡ - S⟡ᴴ * symPi⟡ * S⟡) * X ζ = 0 := by
  rw [b.norm, ← sub_sub, Matrix.sub_mul, Y, Matrix.mul_assoc, zx b.hz, sub_self]

lemma reduce : pencilK⟡ * Us⟡ = Vs⟡ * symPi⟡ := by
  have hv : V₀⟡ * Z ζ = V₀⟡ := nest b.vx (xz b.hz)
  have hh : Vs⟡ * symPi⟡ * S⟡ = V₀⟡ * P⟡ := by
    rw [Vs, Matrix.mul_assoc V₀⟡, Matrix.mul_assoc, b.norm, Matrix.mul_add,
      b.toBack.yz, ← Matrix.mul_assoc, hv, ← Matrix.mul_add, add_sub_cancel]
  rw [Us, ← Matrix.mul_assoc, b.toBack.reduce, ← hh,
    Matrix.mul_assoc, b.st, Matrix.mul_one]

lemma xw : X ζ * W ζ = X ζ := nest (xz b.hz) (zw b.hz)

lemma vw : Vs⟡ * W ζ = Vs⟡ := by
  rw [Vs, Matrix.mul_assoc, b.s_adj, b.sw.eq, ← Matrix.mul_assoc, nest b.vx b.xw]

lemma uw : Us⟡ * W ζ = Us⟡ := by
  have htw : W ζ * T⟡ = T⟡ * W ζ := Back.pull b.st b.ts b.sw.symm.eq
  rw [Us, Matrix.mul_assoc, ← htw, ← Matrix.mul_assoc, nest b.toBack.lx b.xw]

lemma root (hr : Root e s ζ) : Vs⟡ᴴ * Us⟡ = singleTT s (space ζ) := by
  have hw : W ζ = singleTT s (space ζ) :=
    cone_tt_eq b.hz (by norm_num) (by norm_num) ((b.good.cone hr).mono (by norm_num))
  rw [← hw]
  exact (polarize b.resolve b.uw (supportAdj b.vw Wadj) (by
    rw [b.dim hr, hw, tt_rank ((b.good.cone hr).ne b.hz)])).2

attribute [local instance] kitSymProof

lemma fiber : @SymbolFiber kitSymProof q e ζ :=
  ⟨b.k, b.toBack.eadj,
    nest b.uw (cone_cone b.hz (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
    nest b.vw (cone_cone b.hz (by norm_num) (by norm_num) (by norm_num) (by norm_num)),
    nest b.uw (cone_tt b.hz (by norm_num)), nest b.vw (cone_tt b.hz (by norm_num)),
    b.reduce, b.resolve, fun _ h => b.root h⟩

end Done

end

/-! ### Input of monochromatic symbols -/

public section

variable [Fintype I] [Fintype J] {m n : ℝ} {a : ASym I J}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Mono.ord {t : PerOp I J} (h : Mono m t a)
    (n : ℝ) (hm : m = n) : Mono n t a := hm ▸ h

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Mono.freeze {t : PerOp I J} (h : Mono m t a) :
    Mono m t (fun q _ => a q 1) := ⟨h.station, h.principal, h.compact⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.CompactSym.ord (h : CompactSym m a)
    (n : ℝ) (hm : m = n) : CompactSym n a := hm ▸ h

@[expose] def Everywhere [DecidableEq I] (a : ASym I I) :=
  ∀ᶠ e in 𝓝 1, ∀ q ζ, ζ ≠ 0 → (a q e ζ).det ≠ 0

lemma everywhere [DecidableEq I] {a : ASym I I} (ha : CompactSym 0 a)
    (h : ∀ q ζ, ζ ≠ 0 → a q 1 ζ = 1) : Everywhere a :=
  ha.uniform 1 h (continuous_id.matrix_det.continuousAt.eventually
    (eventually_ne_nhds (by dsimp only [id]; rw [det_one]; exact one_ne_zero)))

lemma u₀m [Vac] [VacMono] : Mono 0.5 freeU U₀ := VacMono.u.choose_spec.freeze
lemma v₀m [Vac] [VacMono] : Mono (-0.5) freeV V₀ := VacMono.v.choose_spec.freeze
lemma e₀m [Vac] [VacMono] : Mono 0 freeE E₀ := VacMono.e.choose_spec.freeze

lemma mono_x [JointAPI] [MonoAPI] [MonoSpectral] {t : PerOp WaveIx J}
    {a : ASym WaveIx J} (ha : Mono m t a)
    (ht : ∀ [Period], t ⊚ projectTT = t)
    (hx : ∀ [Period], t ⊚ coneCut 0.001 = t)
    (hz : ζ ≠ 0) : a q 1 ζ * X ζ = a q 1 ζ := by
  have hb := MonoSpectral.cone (a := 0.001) (b := 0.002) (by norm_num) (by norm_num) (by norm_num)
  refine ((ha.mul hb.tt).ord _ (add_zero m)).unique ha ?_ q hz
  intro
  change t ⊚ (projectTT ⊚ coneBump 0.001 0.002) = t
  have h := congrArg MatOp.dag (coneBump_inner (a := 0.001) (b := 0.002) (by norm_num))
  rw [MatOp.dag_mul, dag_coneCut, dag_coneBump] at h
  rw [← (colFin_coneBump _ _).mul_assoc, ht, ← hx, (colFin_coneBump _ _).mul_assoc, h]

end

/-! ### Uniform construction -/

attribute [local instance] kitSymProof

set_option backward.isDefEq.respectTransparency.types false in
lemma trim [Pencil.API] (m : Matrix Ix.Phase I ℂ) (j : Ix.Phase) (i : I) :
    (trimA * m) j i = match j with
      | .inl _ => 0
      | .inr _ => m j i := by
  rw [show trimA = 1 - Pencil.rowAᴴ * Pencil.rowA by rw [Pencil.API.rowA_left]; abel,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.sub_apply]
  cases j with
  | inl j =>
    rw [← Pencil.API.rowA_mul m, ← Pencil.API.rowA_mul (Pencil.rowAᴴ * _),
      ← Matrix.mul_assoc, Pencil.API.rowA_right, Matrix.one_mul, sub_self]
  | inr j =>
    have h (k) : Pencil.rowA k (.inr j) = 0 := by
      have he := Pencil.API.rowA_mul (J := Ix.Phase) 1 k (.inr j : Ix.Phase)
      rw [Matrix.mul_one] at he
      exact he.trans ((one_apply (n := Ix.Phase) ..).trans (ite_eq_right (by simp)))
    rw [Matrix.mul_apply]
    simp [conjTranspose_apply, h]

public theorem kitPencilProof [Primitive] [Vac] [VacMono] [Pencil.API] : KitPencil where
  k _ _ _ := rfl
  phase _ _ _ := rfl
  conn _ _ _ := rfl
  phase0 q e ζ := by
    rw [← Pencil.API.trim_extract q (primitiveSym q ζ)]
    ext j i
    change _ = (trimA * symPhase q e ζ) j i
    rw [trim, symPhase0, of_apply]
    cases j <;> rfl

variable [Primitive] [Vac] [VacMono]

omit [Vac] [VacMono] in
lemma r_one : R q 1 ζ = 0 := sub_self _

lemma n_one : N q 1 ζ = 1 := by rw [N, r_one, Matrix.mul_zero, add_zero]

lemma y_one : Y q 1 ζ = 0 := by
  have hp : P q 1 ζ = symPi q 1 ζ := by
    change D q 1 ζ + gap q 1 ζ = D q 1 ζ
    rw [gap, r_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  rw [Y, hp, sub_self, Matrix.zero_mul]

lemma f_one : F q 1 ζ = 1 := by rw [F, n_one]; simp

lemma e_one : symE q 1 ζ = E₀⟡ := by
  change E q 1 ζ = _
  rw [E, f_one, Matrix.one_mul]; rfl

omit [Primitive] in
lemma u₀c : CompactSym 0.5 U₀ := u₀m.compact
omit [Primitive] in
lemma v₀c : CompactSym (-0.5) V₀ := v₀m.compact
omit [Primitive] in
lemma e₀c : CompactSym 0 E₀ := e₀m.compact

variable [PencilCompact]

omit [Vac] [VacMono] in
lemma rc : CompactSym 0 R := PencilCompact.k.sub PencilCompact.k.freeze

lemma nc : CompactSym 0 N := CompactSym.one.add ((e₀c.mul rc).ord 0 (add_zero _))

public lemma nd : Everywhere N := everywhere nc (fun _ _ _ => n_one)

public lemma fc : CompactSym 0 F := nc.inv nd

public lemma ec : CompactSym 0 E := (fc.mul e₀c).ord _ (add_zero _)

lemma lc : CompactSym 0.5 L := (fc.mul u₀c).ord _ (zero_add _)

lemma gapc : CompactSym 1 gap := ((u₀c.adj.mul rc).mul lc).ord _ (by norm_num)

section

variable [ConeAPI] [DispersionAPI]

lemma yc : CompactSym 1 Y := by
  have hp : CompactSym 1 P := compact_pi.freeze.add gapc
  exact ((hp.sub compact_pi).mul
    (compact_ttConeDiag (by norm_num) (by norm_num) (by norm_num))).ord _ (add_zero _)

end

variable [DispersionAPI] [MonoAPI] [MonoSpectral] [JointAPI] [Pencil.API] [Pencil.KernelAPI]
variable [RawKit] [RawMono] [VacBasic]

lemma back : ∀ᶠ e in 𝓝 1, ∀ q ζ, ζ ≠ 0 → Back q e ζ := by
  filter_upwards [nd, good, PencilCompact.real_null, Pencil.KernelAPI.sound]
    with e hd hg hr hp
  intro q ζ hz
  exact {
    hz := hz
    good := hg
    dim := fun h => hp.on_null q hz (hg.null h) (PencilCompact.dot hz)
      (hr q ζ hz (hg.null h))
    k := Pencil.API.K_adj ..
    k₀ := Pencil.API.K_adj ..
    e₀ := e₀m.dag.unique e₀m (fun [Period] => VacBasic.e_dag) q hz
    reduce₀ := (RawMono.k.mul u₀m).unique
      ((v₀m.mul MonoSpectral.op_d).ord _ (by norm_num))
      (fun [Period] => VacBasic.reduction) q hz
    resolve₀ := (((u₀m.mul v₀m.dag).ord 0 (by norm_num)).add
      ((e₀m.mul RawMono.k).ord 0 (add_zero _))).unique
      Mono.one (fun [Period] => VacBasic.reconstruction) q hz
    ux := mono_x (q := q) (a := U₀) u₀m
      (fun [Period] => VacBasic.u_tt) (fun [Period] => VacBasic.u_cone) hz
    vx := mono_x (q := q) (a := V₀) v₀m
      (fun [Period] => VacBasic.v_tt) (fun [Period] => VacBasic.v_cone) hz
    fn := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd q ζ hz))
  }

variable [SpectralAPI]

lemma nullZero : ∀ᶠ e in 𝓝 1, NullZero Y e :=
  back.mono fun _ b q ζ hz _ h => (b q ζ hz).root_y h

public lemma divide : ∀ᶠ e in 𝓝 1, ∀ q ζ, ζ ≠ 0 → H q e ζ * symPi q e ζ = Y q e ζ :=
  nullZero.mono fun _ h q _ hz => dividePi_mul h q hz

variable [ConeAPI]

public lemma hc : CompactSym 0 H := compact_dividePi yc nullZero

lemma h_one (q ζ) (hz : ζ ≠ 0) : H q 1 ζ = 0 :=
  cancel good.self_of_nhds.disp q hz (hc.reg.self_of_nhds.slice q hz)
    continuousAt_const fun z hn => by
      rw [Matrix.zero_mul, divide.self_of_nhds q z hn, y_one]

public lemma cc : CompactSym 0 C := (compact_half hc h_one).1

lemma sc : CompactSym 0 S := CompactSym.one.add cc

public lemma quad : ∀ᶠ e in 𝓝 1, ∀ q ζ, ζ ≠ 0 →
    QuadraticFiber (C q e ζ) (H q e ζ) := (compact_half hc h_one).2

lemma c_one (hz : ζ ≠ 0) : C q 1 ζ = 0 := by rw [C, h_one q ζ hz, half_zero]

lemma s_one (hz : ζ ≠ 0) : S q 1 ζ = 1 := by
  change 1 + C q 1 ζ = _
  rw [c_one hz, add_zero]

public lemma sd : Everywhere S := everywhere sc (fun _ _ => s_one)

lemma tc : CompactSym 0 T := sc.inv sd

lemma t_one (hz : ζ ≠ 0) : T q 1 ζ = 1 := by rw [T, s_one hz]; simp

public lemma uc : CompactSym 0.5 Us := (lc.mul tc).ord _ (add_zero _)

public lemma vc : CompactSym (-0.5) Vs := (v₀c.mul sc.adj).ord _ (add_zero _)

lemma doneFiber : ∀ᶠ e in 𝓝 1, ∀ q ζ, ζ ≠ 0 → Done q e ζ := by
  have w := (compact_ttConeDiag (a := 0.004) (b := 0.005)
    (by norm_num) (by norm_num) (by norm_num)).reg
  filter_upwards [sd, back, divide, quad, compact_pi.reg, hc.reg, yc.reg, w]
    with e hd b div sqr hp hh hy hw
  intro q ζ hz
  have gd := (b q ζ hz).good.disp
  have piH (z) (hn : z ≠ 0) : symPi q e z * H q e z = Y q e z := by
    refine cancel gd q hn ((hp.slice q hn).mul (hh.slice q hn)) (hy.slice q hn)
      fun z' hn' => ?_
    rw [Pi.mul_apply, Matrix.mul_assoc, div _ _ hn', (b q z' hn').y_pi]
  refine {
    toBack := b q ζ hz
    split := div q ζ hz
    h_adj := ?_
    support := ?_
    square := sqr q ζ hz
    ts := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hd q ζ hz))
  }
  · have ha : ContinuousAt (fun z => (H q e z)ᴴ) ζ := (hh.slice q hz).star
    refine cancel gd q hz ha (hh.slice q hz) fun z hn => ?_
    rw [div _ _ hn]
    have he := congrArg conjTranspose (piH z hn)
    rwa [conjTranspose_mul, pi_adj, (b q z hn).y_adj] at he
  · have wc : ContinuousAt W ζ := hw.slice q hz
    refine cancel gd q hz ((hh.slice q hz).mul wc) (hh.slice q hz) fun z hn => ?_
    have hcomm : Commute (symPi q e z) (W z) := pi_cone
    rw [Pi.mul_apply, Matrix.mul_assoc, ← hcomm.eq, ← Matrix.mul_assoc, div _ _ hn, (b q z hn).yw]

attribute [local instance] kitFitProof

public lemma fiber : ∀ᶠ e in 𝓝 1, ∀ q ζ, ζ ≠ 0 → SymbolFiber q e ζ :=
  doneFiber.mono fun _ g _ _ hz => (g _ _ hz).fiber

lemma u_one (hz : ζ ≠ 0) : symU q 1 ζ = U₀⟡ := by
  change Us q 1 ζ = _
  rw [Us, L, f_one, t_one hz, Matrix.one_mul, Matrix.mul_one]; rfl

lemma v_one (hz : ζ ≠ 0) : symV q 1 ζ = V₀⟡ := by
  change Vs q 1 ζ = _
  rw [Vs, s_one hz, conjTranspose_one, Matrix.mul_one]; rfl

lemma fitFiber (b : Done q e ζ) : FitFiber q e ζ where
  c_herm := b.c_adj
  c_left := b.wc
  c_right := b.cw
  f_left := by rw [e_one (e := e)]; exact b.fn
  f_right := by rw [e_one (e := e)]; exact b.toBack.nf
  t_left := b.ts
  t_right := b.st
  e_eq := by rw [e_one (e := e)]; rfl
  u_eq := by rw [u_one (e := e) b.hz]; rfl
  v_eq := by rw [v_one (e := e) b.hz]; rfl
  normalize := by rw [u_one (e := e) b.hz]; exact b.norm_x

public lemma fitOK (he : EquivariantSym viaWaveMat viaWaveMat C) : KitFitOK where
  c := cc
  f := fc
  t := tc
  c_equiv := he
  c_one _ _ h := c_one h
  f_one _ _ _ := f_one
  t_one _ _ h := t_one h
  fiber := doneFiber.mono fun _ g _ _ hz => fitFiber (g _ _ hz)

attribute [local instance] kitPencilProof in
public theorem kitMonoProof : KitMono where
  k := RawMono.k
  conn := RawMono.conn
  phase := RawMono.phase.congr (fun [Period] => rfl) (fun q ζ _ => (KitPencil.phase0 q 1 ζ).symm)
  u := u₀m.congr (fun [Period] => rfl) (fun _ _ hz => (u_one (e := 1) hz).symm)
  v := v₀m.congr (fun [Period] => rfl) (fun _ _ hz => (v_one (e := 1) hz).symm)
  e := e₀m.congr (fun [Period] => rfl) (fun _ _ _ => (e_one (e := 1)).symm)

end FitProof

public theorem vacStationProof [Vac] [VacMono] : VacStation where
  u := FitProof.u₀m.station
  v := FitProof.v₀m.station
  e := FitProof.e₀m.station

section

variable [Request] [Design] [Scene] [KitSym] [RawKit] [Vac] [KitMono]

public theorem vacGlossProof : VacGloss where
  k := KitMono.k.principal
  u := KitMono.u.principal
  v := KitMono.v.principal
  e := KitMono.e.principal

public theorem extractionGlossProof : ExtractionGloss where
  phase := KitMono.phase.principal
  conn := KitMono.conn.principal

end

/-!
## Covariance of the symbolic congruence

Monochromatic symbols inherit reflection symmetry from operator identities.
In particular the empty seeds of the symbolic congruence are equivariant; this
propagates through its algebraic formulas, smooth divisions and quadratic
roots.
-/

namespace FitProof

open Action.Region SymProof Reflection

/-! ### Equivariant symbols -/

def conjugateFrame (q : S3) (e : Mat 4 4) := rot4 q * e * (rot4 q)ᵀ

variable {I J : Type} {q : S3} {ζ : V 4}

section
variable [ReflectionAPI]

lemma conjugate_one (q) : conjugateFrame q 1 = 1 := by
  rw [conjugateFrame, Matrix.mul_one, ReflectionAPI.rot4_orth']

lemma turn_back (q e) : turnSolder q (conjugateFrame q e) = e := by
  rw [turnSolder, conjugateFrame, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ReflectionAPI.rot4_orth, Matrix.one_mul, Matrix.mul_assoc,
    ReflectionAPI.rot4_orth, Matrix.mul_one]

lemma rot_ne (q) (hz : ζ ≠ 0) : rot4 q *ᵥ ζ ≠ 0 := by
  intro h
  have g := congrArg ((rot4 q)ᵀ *ᵥ ·) h
  rw [mulVec_mulVec, ReflectionAPI.rot4_orth, one_mulVec, mulVec_zero] at g
  exact hz g

lemma conjugate_ev {p : Mat 4 4 → Prop} (hp : ∀ᶠ e in 𝓝 1, p e) :
    ∀ᶠ e in 𝓝 1, ∀ q, p (conjugateFrame q e) := by
  suffices h : ∀ᶠ e in 𝓝 1, ∀ q ∈ Set.univ, p (conjugateFrame q e) from
    h.mono fun _ g q => g q (Set.mem_univ _)
  refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
  have r : Continuous (fun x : Mat 4 4 × S3 => rot4 x.2) :=
    ReflectionAPI.rot4_smooth.continuous.comp continuous_snd
  have c : ContinuousAt (fun x : Mat 4 4 × S3 => conjugateFrame x.2 x.1) (1,q) :=
    ((r.mul continuous_fst).mul r.matrix_transpose).continuousAt
  exact c.eventually (by simpa only [conjugate_one])

variable [Fintype I] [DecidableEq I] [Swap I] {i : Reflection → S3 → Matrix I I ℂ}

lemma eqv_inv {a : ASym I I} (ha : EquivariantSym i i a) (hd : Everywhere a) :
    EquivariantSym i i (fun q e ζ => (a q e ζ)⁻¹) := by
  filter_upwards [ha, hd, conjugate_ev hd] with e he hn hr
  intro q ζ hz
  have hl := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn q ζ hz))
  constructor
  · rw [(he q ζ hz).1]
    exact inv_eq_left_inv (by rw [← barFiber_mul, hl, barFiber_one])
  · intro r
    let B := a (r.space q) (conjugateFrame q e) (rot4 q *ᵥ ζ)
    have hrr : B * B⁻¹ = 1 := mul_nonsing_inv B
      (isUnit_iff_ne_zero.mpr (hr q _ _ (rot_ne q hz)))
    have h : a q e ζ * i r q = i r q * B := (he q ζ hz).2 r
    calc (a q e ζ)⁻¹ * i r q
        = (a q e ζ)⁻¹ * ((i r q * B) * B⁻¹) := by
          rw [Matrix.mul_assoc (i r q), hrr, Matrix.mul_one]
      _ = i r q * B⁻¹ := by rw [← h, Matrix.mul_assoc (a q e ζ),
        ← Matrix.mul_assoc, hl, Matrix.one_mul]

end

section
variable [DispersionAPI] [ReflectionAPI] [CovarianceAPI]

lemma pi_rot (q e ζ s) :
    dPi (solderMetric (conjugateFrame q e)) s (rot4 q *ᵥ ζ) =
      dPi (solderMetric e) s ζ := by
  let q' := wall.space q
  have ht (m) : conjugateFrame q m = turnSolder q' m := by
    rw [conjugateFrame, turnSolder, ReflectionAPI.rot4_space, transpose_transpose]
  rw [ht, CovarianceAPI.metric_turn, ← ht]
  exact dPi_rotate _ _ (ReflectionAPI.rot4_orth q)
    (ESU.spatialBlock_mulVec_vecT (rot q)) _ _ _

omit [ReflectionAPI] [CovarianceAPI] in
lemma pi_bar (q e ζ) : symPi q e (-ζ) = barFiber (symPi q e ζ) := by
  ext i j
  simp only [symPi, diagonal_apply, barFiber_apply,
    (Function.Involutive.injective (Swap.involutive (I := WaveIx))).eq_iff]
  split
  · change (dPi _ i.1 (-ζ) : ℂ) = star (dPi _ (-i.1) ζ : ℂ)
    rw [← dPi_neg _ (-i.1) ζ, Sense.neg_neg]
    exact (Complex.conj_ofReal _).symm
  · exact (star_zero _).symm

lemma pi_rot_eq (r : Reflection) (q e ζ) :
    symPi (r.space q) (conjugateFrame q e) (rot4 q *ᵥ ζ) = symPi q e ζ :=
  congrArg diagonal (funext fun _ => congrArg Complex.ofReal (pi_rot ..))

omit [DispersionAPI] [ReflectionAPI] [CovarianceAPI] in
lemma pi_comm (r q e ζ) :
    viaWaveMat r q * symPi q e ζ = symPi q e ζ * viaWaveMat r q := by
  ext i j
  rw [symPi, Matrix.diagonal_mul, Matrix.mul_diagonal, viaWaveMat, viaWave, of_apply]
  split
  · rename_i h; rw [h, mul_comm]
  · rw [zero_mul, mul_zero]

lemma pi_eqv : EquivariantSym viaWaveMat viaWaveMat symPi :=
  .of_forall fun e q ζ _ => ⟨pi_bar .., fun r => ((pi_comm r q e ζ).symm.trans
    (congrArg _ (pi_rot_eq r q e ζ).symm))⟩

lemma D_eqv : EquivariantSym viaWaveMat viaWaveMat D :=
  .of_forall fun _ q ζ _ => ⟨pi_bar .., fun r => by
    have h := pi_rot_eq r q 1 ζ
    rw [conjugate_one] at h
    exact ((pi_comm r q 1 ζ).symm.trans (congrArg _ h.symm))⟩

lemma quotient_eqv {h y : ASym WaveIx WaveIx} (hy : EquivariantSym viaWaveMat viaWaveMat y)
    (hc : CompactSym 0 h)
    (hd : ∀ᶠ e in 𝓝 1, ∀ q ζ, ζ ≠ 0 → h q e ζ * symPi q e ζ = y q e ζ) :
    EquivariantSym viaWaveMat viaWaveMat h := by
  filter_upwards [hy, good, hc.reg, hd, conjugate_ev hc.reg, conjugate_ev hd]
    with e hy g hc hd hr ht
  intro q ζ hz
  have u := hc.slice q hz
  constructor
  · have vb : ContinuousAt (fun z => h q e (-z)) ζ :=
      (hc.slice q (neg_ne_zero.mpr hz)).comp continuousAt_id.neg
    have v : ContinuousAt (fun z => barFiber (h q e (-z))) ζ :=
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
        (continuousAt_pi.mp (continuousAt_pi.mp vb (Swap.rev i)) (Swap.rev j)).star
    have a : barFiber (h q e (-ζ)) = h q e ζ := by
      refine cancel g.disp q hz v u fun z hn => ?_
      have ht := congrArg barFiber (hd q (-z) (neg_ne_zero.mpr hn))
      rw [pi_bar, (hy q z hn).1, barFiber_mul, barFiber_barFiber, barFiber_barFiber] at ht
      exact ht.trans (hd q z hn).symm
    rw [← a, barFiber_barFiber]
  · intro r
    have v : ContinuousAt
      (fun z => h (r.space q) (conjugateFrame q e) (rot4 q *ᵥ z)) ζ :=
        ((hr q).slice _ (rot_ne q hz)).comp
          (rot4 q).toLin'.continuous_of_finiteDimensional.continuousAt
    refine cancel g.disp q hz (u.mul (continuousAt_const (y := viaWaveMat r q)))
      ((continuousAt_const (y := viaWaveMat r q)).mul v) fun z hn => ?_
    simp only [Pi.mul_apply]
    have he := ht q (r.space q) _ (rot_ne q hn)
    rw [pi_rot_eq] at he
    rw [Matrix.mul_assoc, pi_comm, ← Matrix.mul_assoc, hd q _ hn,
      Matrix.mul_assoc, he]
    exact (hy q z hn).2 r

end

section

def mPhase : ASym Ix.Phase Ix.Phase := fun q e _ => Pencil.mass q e

variable [ReflectionAPI] [Pencil.API]

omit [ReflectionAPI] [Pencil.API] in
lemma mass_bar (q e) : barFiber (Pencil.mass q e) = Pencil.mass q e :=
  Matrix.ext fun _ _ => Complex.conj_ofReal _

lemma m_eqv : EquivariantSym viaPhaseMat viaPhaseMat mPhase := by
  refine .of_forall fun e q _ _ => ⟨(mass_bar ..).symm, fun r => ?_⟩
  have h := Pencil.API.mass_via r q (conjugateFrame q e)
  rw [turn_back] at h
  exact h

lemma m₀_eqv : EquivariantSym viaPhaseMat viaPhaseMat (fun q _ => mPhase q 1) := by
  refine .of_forall fun _ q _ _ => ⟨(mass_bar ..).symm, fun r => ?_⟩
  have h := Pencil.API.mass_via r q (conjugateFrame q 1)
  rw [turn_back, conjugate_one] at h
  exact h

lemma R_eqv [Primitive] (he : EquivariantSym viaStateMat viaPhaseMat pencilMain)
    (hs : ∀ r q, (viaStateMat r q)ᴴ * viaStateMat r q = 1)
    (hp : ∀ r q, (viaPhaseMat r q)ᴴ * viaPhaseMat r q = 1) :
    EquivariantSym viaStateMat viaStateMat R := by
  have h : R = fun q e ζ => (pencilMain q e ζ)ᴴ *
      (mPhase q e ζ - mPhase q 1 ζ) * pencilMain q e ζ :=
    funext fun _ => funext fun _ => funext fun _ => Pencil.API.K_sub ..
  rw [h]
  exact ((he.adj hs hp).mul (m_eqv.sub m₀_eqv)).mul he

end

section

lemma phase_eqv [Pencil.API] [Primitive] [KitSym] [KitPencil]
    (hm : EquivariantSym viaStateMat viaPhaseMat pencilMain)
    (hc : EquivariantSym viaStateMat viaConnMat pencilConn)
    (hp : ∀ r q, (viaPhaseMat r q)ᴴ * viaPhaseMat r q = 1)
    (ha : ∀ r q, (viaConnMat r q)ᴴ * viaConnMat r q = 1) :
    EquivariantSym viaStateMat viaPhaseMat symPhase := by
  have he : symPhase = fun q e ζ =>
      pencilMain q e ζ + Pencil.rowAᴴ * pencilConn q e ζ :=
    funext fun q => funext fun _ => funext fun ζ =>
      (KitPencil.phase ..).trans (Pencil.API.extract_eq q (primitiveSym q ζ))
  have hr : EquivariantSym viaPhaseMat viaConnMat (fun _ _ _ => Pencil.rowA) :=
    .of_forall fun _ _ _ _ =>
      ⟨(Matrix.ext fun _ _ => Complex.conj_ofReal _).symm, fun _ => Pencil.API.rowA_via ..⟩
  rw [he]
  exact hm.add ((hr.adj hp ha).mul hc)

attribute [local instance] kitSymProof kitFitProof kitPencilProof

variable [Primitive] [Vac] [VacMono]
variable [ReflectionAPI] [Pencil.API] [CovarianceAPI]
variable [PencilCompact] [DispersionAPI] [MonoAPI] [MonoSpectral]
variable [JointAPI] [Pencil.KernelAPI] [RawKit] [RawMono] [VacBasic] [SpectralAPI] [ConeAPI]

lemma all_eqv
    (hm : EquivariantSym viaStateMat viaPhaseMat pencilMain)
    (hn : EquivariantSym viaStateMat viaConnMat pencilConn)
    (hk : EquivariantSym viaStateMat viaStateMat K₀)
    (hu : EquivariantSym viaWaveMat viaStateMat U₀)
    (hv : EquivariantSym viaWaveMat viaStateMat V₀)
    (he : EquivariantSym viaStateMat viaStateMat E₀)
    (hz : EquivariantSym viaWaveMat viaWaveMat (fun _ _ => Z))
    (hs : ∀ r q, (viaStateMat r q)ᴴ * viaStateMat r q = 1)
    (hp : ∀ r q, (viaPhaseMat r q)ᴴ * viaPhaseMat r q = 1)
    (ha : ∀ r q, (viaConnMat r q)ᴴ * viaConnMat r q = 1)
    (hw : ∀ r q, (viaWaveMat r q)ᴴ * viaWaveMat r q = 1) :
    KitSymOK ∧ KitFitOK := by
  have hr := R_eqv hm hs hp
  have hf : EquivariantSym viaStateMat viaStateMat F :=
    eqv_inv (EquivariantSym.one.add (he.mul hr)) nd
  have hl : EquivariantSym viaWaveMat viaStateMat L := hf.mul hu
  have hd : EquivariantSym viaWaveMat viaWaveMat P :=
    D_eqv.add (((hu.adj hw hs).mul hr).mul hl)
  have hy : EquivariantSym viaWaveMat viaWaveMat Y := (hd.sub pi_eqv).mul hz
  have hc' := quotient_eqv hy hc divide
  have hC : EquivariantSym viaWaveMat viaWaveMat C := by
    filter_upwards [hc', quad, conjugate_ev quad] with e h g i
    intro q ζ hz
    obtain ⟨hb,hr⟩ := h q _ hz
    exact ⟨(g q ζ hz).bar (g q _ (neg_ne_zero.mpr hz)) hb,
      fun r => (g q ζ hz).intertwine (i q _ _ (rot_ne q hz)) (hr r)⟩
  have hS : EquivariantSym viaWaveMat viaWaveMat S := EquivariantSym.one.add hC
  have hT : EquivariantSym viaWaveMat viaWaveMat T := eqv_inv hS sd
  have p0 : symPhase0 = pencilMain :=
    funext fun _ => funext fun _ => funext fun _ => KitPencil.phase0 ..
  have ke : symK = R + K₀ := (sub_add_cancel ..).symm
  exact ⟨{
    k := PencilCompact.k
    u := uc
    v := vc
    e := ec
    pi := compact_pi
    phase0 := p0.symm ▸ PencilCompact.phase
    conn := PencilCompact.conn
    symPhase_const := fun _ _ => rfl
    k_equiv := ke.symm ▸ hr.add hk
    u_equiv := hl.mul hT
    v_equiv := hv.mul (hS.adj hw hw)
    e_equiv := hf.mul he
    pi_equiv := pi_eqv
    phase_equiv := phase_eqv hm hn hp ha
    fiber := fiber
  }, fitOK hC⟩

end

/-! ### The operator-symbol reflection rule -/

open Ultra

variable [Fintype I] [Fintype J]

section
variable [SymbolAPI] [BaseAPI] [HPeriod] {b : Budget} {A : Hy ℝ} {m : ℝ}
  {T : Hy (COp I J)} {a : Hy (FSym I J)}

lemma flip_principal (ht : Principal b A m T a) (hh : Ev (FrameHomog m a)) (r : Reflection) :
    Principal b A m (flipOp r ⊚ T ⊚ flipOp r)
      (fun p ζ => a (r.map p) (rot4 p.2 *ᵥ ζ)) := by
  cases r with
  | wall => exact ht.mirror_homog hh
  | inversion =>
    refine (ht.opposite.mirror_homog (hh.mono ?_)).congr ?_ ?_
    · exact fun [_] h p => h (p.1, -p.2)
    · refine .of_forall ?_
      intro
      rw [colFin_mirrorOp.mul_assoc, colFin_mirrorOp.mul_assoc,
        ← rowFin_mirrorOp.mul_assoc, mirrorOp_oppositeOp, flipOp_inversion,
        flipOp_inversion]
    · refine .of_forall ?_
      intro _ p ζ _
      have h : ((ESU.mirror p).1, -(ESU.mirror p).2) = inversion.map p :=
        Prod.ext rfl (Subtype.ext (neg_neg (p.2⁻¹).1))
      rw [h]

variable [DecidableEq I] [DecidableEq J] [Swap I] [Swap J]

lemma reflect_principal {R : Reflection → COp I I} {S : Reflection → COp J J}
    {d M} (hd : MirrorAction d M R) {e N} (he : MirrorAction e N S) (r : Reflection)
    (ht : Principal b A m T a) (hh : Ev (FrameHomog m a)) :
    Principal b A m (S r ⊚ T ⊚ R r)
      (fun p ζ => N r p.2 * a (r.map p) (rot4 p.2 *ᵥ ζ) * (M r p.2)ᴴ) := by
  have hi := (hd.coef r).principal_matrixOp.mono_budget (Budget.base_le b)
  have hj := (he.coef r).principal_matrixOp.mono_budget (Budget.base_le b)
  have hp := (hj.mul (flip_principal ht hh r)).mul hi.dag
  simp only [one_mul, mul_one, zero_add, add_zero] at hp
  refine hp.congr (.of_forall ?_) (.of_forall fun [_] _ _ _ => rfl)
  intro
  let U := matrixOp (fun p => M r p.2)
  let V := matrixOp (fun p => N r p.2)
  have hv : V = S r ⊚ flipOp r := by
    rw [he.factor, (colFin_flipOp r).mul_assoc, flipOp_mul_self, MatOp.mul_one]
  have vr : V.RowFin := hv.symm ▸ (he.rowFin _).mul (rowFin_flipOp _)
  have hu : U = R r ⊚ flipOp r := by
    rw [hd.factor, (colFin_flipOp r).mul_assoc, flipOp_mul_self, MatOp.mul_one]
  have uc : (U†).ColFin := by
    rw [hu]; exact ((hd.rowFin _).mul (rowFin_flipOp _)).dag
  have rr : flipOp r ⊚ U† = R r := by
    rw [hu, MatOp.dag_mul, dag_flipOp, hd.dag, ← (rowFin_flipOp r).mul_assoc,
      flipOp_mul_self, MatOp.one_mul]
  have ss : V ⊚ flipOp r = S r := (he.factor r).symm
  change (V ⊚ flipOp r ⊚ T ⊚ flipOp r) ⊚ U† = _
  rw [← vr.mul_assoc, ss, uc.mul_assoc, uc.mul_assoc, rr]

end

variable [DecidableEq I] [DecidableEq J] [Swap I] [Swap J]
  {R : Reflection → COp I I} {S : Reflection → COp J J}

lemma unitary {d M} (hd : MirrorAction d M R) (r q) :
    (M r q)ᴴ * M r q = 1 := by
  rw [hd.fiber_adj]
  exact mul_eq_one_comm.mp (hd.fiber_inv ..)

lemma reflect_equiv [ReflectionAPI] [SymbolAPI] [BaseAPI]
    {m : ℝ} {T : PerOp I J} {a : ASym I J} (ht : Mono m T a)
    {d M} (hd : MirrorAction d M R) {e N} (he : MirrorAction e N S)
    (hb : ∀ [Period], cbarMat T = T) (hr : ∀ [Period] r, T ⊚ R r = S r ⊚ T) :
    EquivariantSym M N (fun q _ => a q 1) := by
  let : HPeriod := ⟨⟨1, le_rfl⟩⟩
  let f := emptySym a
  have hh : FrameHomog m f := ht.compact.emptyHomog
  have pt : Principal .base 1 m T f := ht.principal
  refine .of_forall fun _ q ζ hz => ⟨?_, fun r => ?_⟩
  · let g (p : ESU) (z) := barFiber (f p (-z))
    have pg : Principal .base 1 m T g :=
      pt.cbar.congr (.of_forall fun [_] => hb) (.of_forall fun [_] _ _ _ => rfl)
    have hg : FrameHomog m g := by
      intro p z hn r hr
      change barFiber (f p _) = _ • barFiber (f p _)
      rw [← smul_neg, hh p _ (neg_ne_zero.mpr hn) _ hr, barFiber_smul_real]
    have h := ev_const.mp (pt.homog_unique pg (.of_forall hh) (.of_forall hg))
      (0,q) (-ζ) (neg_ne_zero.mpr hz)
    dsimp only [g] at h
    rwa [neg_neg] at h
  · let g (p : ESU) (z) := N r p.2 * f (r.map p) (rot4 p.2 *ᵥ z) * (M r p.2)ᴴ
    have pg : Principal .base 1 m T g := by
      refine (reflect_principal hd he r pt (.of_forall hh)).congr
        (.of_forall ?_) (.of_forall fun [_] _ _ _ => rfl)
      intro
      rw [hr, ← (he.rowFin r).mul_assoc, he.sq, MatOp.one_mul]
    have hg : FrameHomog m g := by
      intro p z hn t ht
      dsimp only [g]
      rw [mulVec_smul, hh _ _ (rot_ne _ hn) _ ht, Matrix.mul_smul, Matrix.smul_mul]
    have h := ev_const.mp (pt.homog_unique pg (.of_forall hh) (.of_forall hg)) (0,q) ζ hz
    change f (0,q) ζ * M r q = _
    rw [h]
    dsimp only [g]
    rw [Matrix.mul_assoc, unitary hd, Matrix.mul_one]
    rfl

public theorem monoMirrorProof [ReflectionAPI] [SymbolAPI] [BaseAPI] : MonoMirrorAPI where
  principal := fun hd _ _ he r _ _ _ _ _ ht hh => reflect_principal hd he r ht hh
  equivariant := reflect_equiv

/-! ### The equivariant seeds -/

variable [JointAPI] [MonoSpectral] [MirrorOK] [MonoMirrorAPI]

lemma Z_eqv : EquivariantSym viaWaveMat viaWaveMat (fun _ _ => Z) := by
  have cm := MonoSpectral.cone (a := 0.002) (b := 0.003) (by norm_num) (by norm_num) (by norm_num)
  refine cm.tt.equivariant MirrorOK.wave MirrorOK.wave ?_ ?_
  · intro
    unfold coneBump
    joint_norm
    apply cjoint_congr
    intro _ _ _ _ _
    simp only [coneSwitch, Sense.val_neg, tau_neg, neg_mul_neg, map_mul, Complex.conj_ofReal]
    split <;> simp
  · intro _ r
    rw [rowFin_projectTT.mul_assoc, ← reflectWave_mul_coneBump,
      ← rowFin_projectTT.mul_assoc, ← reflectWave_mul_projectTT,
      (rowFin_reflectWave _).mul_assoc]

attribute [local instance] kitSymProof kitFitProof

variable [Primitive] [Vac] [VacMono] [ReflectionAPI] [Pencil.API] [CovarianceAPI]
  [PencilCompact] [DispersionAPI] [MonoAPI] [Pencil.KernelAPI] [RawKit]
  [RawMono] [RawBasic] [VacBasic] [SpectralAPI] [ConeAPI]

lemma kit_both : KitSymOK ∧ KitFitOK :=
  all_eqv
    (RawMono.phase.equivariant MirrorOK.state MirrorOK.phase
      (fun [_] => RawBasic.phase_bar) (fun [_] => RawBasic.phase_reflect))
    (RawMono.conn.equivariant MirrorOK.state MirrorOK.conn
      (fun [_] => RawBasic.conn_bar) (fun [_] => RawBasic.conn_reflect))
    (RawMono.k.equivariant MirrorOK.state MirrorOK.state
      (fun [_] => RawBasic.k_bar) (fun [_] => RawBasic.k_reflect))
    (u₀m.equivariant MirrorOK.wave MirrorOK.state
      (fun [_] => VacBasic.u_bar) (fun [_] => VacBasic.u_reflect))
    (v₀m.equivariant MirrorOK.wave MirrorOK.state
      (fun [_] => VacBasic.v_bar) (fun [_] => VacBasic.v_reflect))
    (e₀m.equivariant MirrorOK.state MirrorOK.state
      (fun [_] => VacBasic.e_bar) (fun [_] => VacBasic.e_reflect))
    Z_eqv (unitary MirrorOK.state) (unitary MirrorOK.phase)
    (unitary MirrorOK.conn) (unitary MirrorOK.wave)

public theorem kitSymOKProof : KitSymOK := kit_both.1

public theorem kitFitOKProof : KitFitOK := kit_both.2

end FitProof

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Action.FitProof.kitSymProof
  SmoothBranching.ADS.Action.FitProof.kitFitProof
  SmoothBranching.ADS.Action.FitProof.kitMonoProof
  SmoothBranching.ADS.Action.FitProof.kitPencilProof
  SmoothBranching.ADS.Action.vacStationProof
  SmoothBranching.ADS.Action.vacGlossProof
  SmoothBranching.ADS.Action.extractionGlossProof
  SmoothBranching.ADS.Action.FitProof.monoMirrorProof
  SmoothBranching.ADS.Action.FitProof.kitSymOKProof
  SmoothBranching.ADS.Action.FitProof.kitFitOKProof

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
