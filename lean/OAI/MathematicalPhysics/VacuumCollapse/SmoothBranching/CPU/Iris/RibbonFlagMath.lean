module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonCcKick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cc.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Spin.Differential
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.WaveFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readings

/-!
# Flag algebra

We work at an event and a null covector. We express the Lorenz space and its
TT quotient in terms of the real projections from Ha2 and a positive choice
of transverse frame. Then we complexify (a negative phase will conjugate the
amplitude).

We calculate how the polarization coordinates on this quotient change when
we rotate the frame (spin two); we express the soft-graviton gate conclusion
in terms of these flags. These are all pointwise calculations.

This file is infrastructure for the clean gate and passage calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Iris

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Bichar _root_.Matrix EAlg EAlg.Reduced Cc
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise ComplexConjugate
sb_fix_matrix

section
variable {m n k : ℕ}

def cx : Mat m n →L[ℝ] Matrix (Fin m) (Fin n) ℂ :=
  Complex.ofRealAm.toLinearMap.mapMatrix.toContinuousLinearMap

lemma cx_apply (M : Mat m n) : cx M = M.map Complex.ofReal := rfl

lemma cx_one : cx (1 : Mat m m) = 1 :=
  Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

lemma cx_mul (M : Mat m n) (N : Mat n k) : cx (M * N) = cx M * cx N :=
  Matrix.map_mul (L := M) (M := N) (f := Complex.ofRealAm)

lemma cx_star (M : Mat m n) (x : Fin n → ℂ) :
    cx M *ᵥ star x = star (cx M *ᵥ x) := by
  funext i
  simp [mulVec, dotProduct, cx_apply]

end

abbrev ZM (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

def mm {m n k : ℕ} : ZM m n →L[ℝ] ZM n k →L[ℝ] ZM m k :=
  LinearMap.toContinuousLinearMap <|
    LinearMap.toContinuousLinearMap.toLinearMap.comp (mulLinearMap ℝ)

/-! ## A polarization flag -/

/-- Background, wave covector, positive transverse frame. -/
abbrev Prism := Ten ℝ × V 4 × Spin.Pair

namespace Prism
variable (p : Prism)

abbrev u := p.1
abbrev k := p.2.1
abbrev e := p.2.2
abbrev g := mat (body p.u)

structure Ok : Prop where
  good : Reduced.Good p.u
  wav : Wav p.g p.k
  pos : Spin.Pos p.g (sp p.k) p.e

/-- Cut to Lorenz amplitudes. -/
def cut : Mat 10 10 := 1 - proj2 p.u p.k

def axes : Mat 2 10 := screen p.e * lift p.u

def probes : Mat 10 2 := (lift p.u)⁻¹ * polar (body p.u) p.e

def sense : Mat 2 10 := p.axes * p.cut

def pulse : Mat 10 2 := proj1 p.u p.k * p.probes

def flag : PolFlag where
  good := cx p.cut
  see := helMatrix * cx p.sense
  put := cx p.pulse * unhelMatrix

theorem flag_smul (u : Ten ℝ) (k : V 4) (e : Spin.Pair) {r : ℝ} (hr : r ≠ 0) :
    flag (u, r • k, e) = flag (u, k, e) := by
  simp only [flag, sense, pulse, axes, probes, cut, Prism.u, Prism.k, Prism.e,
    proj2_smul u hr, proj1_smul u hr]

lemma lift_probes : lift p.u * p.probes = polar (body p.u) p.e := by
  rw [probes, ← Matrix.mul_assoc, mul_inv_mat (lift_det _), Matrix.one_mul]

namespace Ok

variable {p} (h : Ok p)
include h

lemma null : quadChar (body p.u) p.k = 0 := h.wav.null

lemma scr : IsScreen (body p.u) p.k p.e := by
  refine ⟨fun i => ?_, h.pos.gram⟩
  rw [h.wav.eq h.good.sliced]
  exact (h.pos.trans i).wav_dot _

lemma sC_cut : sC p.u p.k * p.cut = 0 := by
  rw [cut, Matrix.mul_sub, Matrix.mul_one, sC_proj2 h.good h.wav.ne, sub_self]

lemma idem : p.cut * p.cut = p.cut := by
  conv_lhs => lhs; rw [cut, proj2]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h.sC_cut, Matrix.mul_zero, sub_zero]

lemma cut_proj1 : p.cut * proj1 p.u p.k = proj1 p.u p.k := by
  rw [cut, Matrix.sub_mul, Matrix.one_mul, proj21 h.good h.wav.ne h.null, sub_zero]

lemma proj1_cut : proj1 p.u p.k * p.cut = proj1 p.u p.k := by
  rw [cut, Matrix.mul_sub, Matrix.mul_one, proj12 h.good h.wav.ne h.null, sub_zero]

lemma axes_probes : p.axes * p.probes = 1 := by
  rw [axes, Matrix.mul_assoc, lift_probes, h.scr.screen_polar]

lemma cut_probes : p.cut * p.probes = p.probes := by
  rw [cut, Matrix.sub_mul, Matrix.one_mul, proj2, Matrix.mul_assoc, sC, Matrix.mul_assoc,
    lift_probes, h.scr.lorenz_polar h.good.det_ne, Matrix.mul_zero, sub_zero]

lemma axes_proj0 : p.axes * proj0 p.u p.k = 0 := by
  rw [proj0, ← Matrix.mul_assoc, axes, Matrix.mul_assoc (screen p.e), lift_sJ,
    ← Matrix.mul_assoc, screen_symGauge h.scr.trans, Matrix.zero_mul, Matrix.zero_mul]

lemma axes_proj1 : p.axes * proj1 p.u p.k = p.sense := by
  rw [proj1, Matrix.mul_sub, Matrix.mul_sub, h.axes_proj0, sub_zero,
    ← Matrix.mul_sub, sense, cut]

lemma cut_pulse : p.cut * p.pulse = p.pulse := by
  rw [pulse, ← Matrix.mul_assoc, h.cut_proj1]

lemma axes_pulse : p.axes * p.pulse = 1 := by
  rw [pulse, ← Matrix.mul_assoc, h.axes_proj1, sense,
    Matrix.mul_assoc, h.cut_probes, h.axes_probes]

lemma sense_pulse : p.sense * p.pulse = 1 := by
  rw [sense, Matrix.mul_assoc, h.cut_pulse, h.axes_pulse]

lemma sense_cut : p.sense * p.cut = p.sense := by
  rw [sense, Matrix.mul_assoc, h.idem]

lemma pulse_sense : p.pulse * p.sense = proj1 p.u p.k := by
  -- On the cut, decomposition modulo gauge becomes exact after proj1.
  have gauge : proj1 p.u p.k * (lift p.u)⁻¹ * symGauge p.k = 0 := by
    set J := proj1 p.u p.k * (lift p.u)⁻¹ * symGauge p.k
    calc
      J = J * p.g * p.g⁻¹ := by rw [Matrix.mul_assoc, mul_inv_mat h.good.det_ne, Matrix.mul_one]
      _ = proj1 p.u p.k * sJ p.u p.k * p.g⁻¹ := by simp only [J, Matrix.mul_assoc, sJ, g]
      _ = 0 := by rw [proj1_sJ h.good h.wav.ne h.null, Matrix.zero_mul]
  refine ext_mulVec fun x => ?_
  have hc : lorenz (body p.u) p.k *ᵥ lift p.u *ᵥ p.cut *ᵥ x = 0 := by
    rw [mulVec_mulVec, ← sC, mulVec_mulVec, h.sC_cut, zero_mulVec]
  obtain ⟨v, hv⟩ := h.scr.decompose h.good.det_ne h.wav.ne h.null hc
  have hv' := congrArg (fun z => proj1 p.u p.k *ᵥ (lift p.u)⁻¹ *ᵥ z) hv
  simp only [mulVec_add, inv_mv (lift_det _)] at hv'
  rw [Matrix.mul_assoc] at gauge
  simp only [mulVec_mulVec, h.proj1_cut, gauge, zero_mulVec, zero_add] at hv'
  simpa only [pulse, probes, sense, axes, Matrix.mul_assoc] using hv'.symm

theorem ok : p.flag.Ok := by
  constructor <;> dsimp only [flag]
  · rw [← cx_mul, h.idem]
  · rw [← Matrix.mul_assoc, ← cx_mul, h.cut_pulse]
  · rw [Matrix.mul_assoc, ← cx_mul, h.sense_cut]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (cx _), ← cx_mul, h.sense_pulse,
      cx_one, Matrix.one_mul, hel_mul_unhel]

theorem put_see : p.flag.put * p.flag.see = cx (proj1 p.u p.k) := by
  dsimp only [flag]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc unhelMatrix, unhel_mul_hel,
    Matrix.one_mul, ← cx_mul, h.pulse_sense]

theorem good_iff (x : Ten ℂ) :
    p.flag.good *ᵥ x = x ↔ Lorenz p.u p.k x := by
  change _ ↔ cx (sC _ _) *ᵥ x = 0
  dsimp only [flag]
  constructor
  · intro hx
    rw [← hx, mulVec_mulVec, ← cx_mul, h.sC_cut, map_zero, zero_mulVec]
  · intro hx
    rw [cut, proj2, map_sub, cx_one, cx_mul, sub_mulVec, one_mulVec, ← mulVec_mulVec, hx,
      mulVec_zero, sub_zero]

end Ok

theorem view {x : Ten ℂ} (hx : p.flag.good *ᵥ x = x) :
    p.flag.see *ᵥ x = helMatrix *ᵥ readTT p.u p.e x := by
  dsimp only [flag] at hx ⊢
  rw [sense, cx_mul, ← mulVec_mulVec, ← mulVec_mulVec, hx]
  rfl

lemma axes_cd : ContDiffAt ℝ 1 axes p :=
  (screen_cd contDiffAt_id.snd.snd).matrix_mul (lift_cd contDiffAt_id.fst)

lemma probes_cd : ContDiffAt ℝ 1 probes p := by
  apply ContDiffAt.matrix_mul _ (polar_cd (body_cd contDiffAt_id.fst) contDiffAt_id.snd.snd)
  exact (lift_cd contDiffAt_id.fst).matrix_inv (lift_det _)

namespace Ok
variable {p} (h : Ok p)
include h

lemma cut_cd : ContDiffAt ℝ 1 cut p :=
  contDiffAt_const.sub (proj2_cd contDiffAt_id.fst contDiffAt_id.snd.fst h.good h.wav.ne)

lemma sense_cd : ContDiffAt ℝ 1 sense p :=
  (axes_cd p).matrix_mul h.cut_cd

lemma pulse_cd : ContDiffAt ℝ 1 pulse p :=
  (proj1_cd contDiffAt_id.fst contDiffAt_id.snd.fst h.good h.wav.ne).matrix_mul (probes_cd p)

lemma good_cd : ContDiffAt ℝ 1 (fun q : Prism => q.flag.good) p :=
  cx.contDiff.contDiffAt.comp _ h.cut_cd

lemma see_cd : ContDiffAt ℝ 1 (fun q : Prism => q.flag.see) p :=
  (mm helMatrix).contDiff.contDiffAt.comp _ (cx.contDiff.contDiffAt.comp _ h.sense_cd)

lemma put_cd : ContDiffAt ℝ 1 (fun q : Prism => q.flag.put) p :=
  (mm.flip unhelMatrix).contDiff.contDiffAt.comp _ (cx.contDiff.contDiffAt.comp _ h.pulse_cd)

end Ok
end Prism

/-! ## Spin two -/

theorem screen_rot (e : Spin.Pair) (z : ℂ) :
    screen (Spin.rot e z) = Spin.rotMat (conj z ^ 2) * screen e := by
  refine ext_mulVec fun x => ?_
  have sym : e 1 ⬝ᵥ (mat x *ᵥ e 0) = e 0 ⬝ᵥ (mat x *ᵥ e 1) := by
    rw [dot_mv, (isSymm_mat x).eq, dotProduct_comm]
  rw [← mulVec_mulVec, screen_mulVec, screen_mulVec]
  funext i
  conv_rhs => rw [mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i <;>
    simp [Spin.rot, Spin.vec, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, sym, Spin.rotMat, pow_two, -neg_smul]
  all_goals ring

lemma hel_rot (z : ℂ) :
    helMatrix * cx (Spin.rotMat z) = diagonal ![conj z, z] * helMatrix := by
  ext i j : 2
  rw [diagonal_mul, cx_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Spin.rotMat, helMatrix] <;> ring

/-! ## Gates

A `Lamp` prescribes flat-space kinematics. We evaluate it at a scaled physical
tetrad; we get five polarization prisms, one on each input arm and one output
(on the write gate, this output is for reading on red, not an outgoing arm).
Then we apply lighting strength, translating the gate law into these flags.
-/

/-- Physical data, with scaling of the frame for `body` (`Hb.Tetrad`). -/
abbrev Pod := Ten ℝ × Mat 4 4 × ℝ

namespace Pod
variable (s : Pod)

abbrev u := s.1
abbrev F := s.2.1
abbrev b := s.2.2
abbrev g := mat (body s.u)
abbrev R := s.b⁻¹ • s.F

structure Ok : Prop where
  good : Reduced.Good s.u
  tetrad : Hb.Tetrad s.g s.F s.b

lemma g_cd : ContDiffAt ℝ 1 g s :=
  mat.contDiff.contDiffAt.comp _ (body_cd contDiffAt_id.fst)

lemma Ok.R_cd {s : Pod} (h : s.Ok) : ContDiffAt ℝ 1 R s :=
  (contDiffAt_id.snd.snd.inv h.tetrad.scale.ne').smul contDiffAt_id.snd.fst

end Pod

structure Lamp where
  pattern : Pattern
  axis : Option (Fin 2)
  deriving Inhabited

abbrev PortIx := Option (Fin 4)

namespace Lamp
variable (l : Lamp)

abbrev write := l.axis.isSome
abbrev Good := l.pattern.Good l.write
abbrev Strong := Cc.Strong l.pattern l.axis

def lam : ℂ := Classical.epsilon fun z => z ≠ 0 ∧ Effective l.pattern l.axis z

lemma lam_spec (h : l.Strong) : l.lam ≠ 0 ∧ Effective l.pattern l.axis l.lam :=
  Classical.epsilon_spec h

variable (s : Pod)

def coef : ℂ := l.lam / Complex.ofReal (s.b ^ 2 * Reduced.den s.u)

def ξ (i : PortIx) := (s.F⁻¹)ᵀ *ᵥ l.pattern.phase i

def e (i : PortIx) : Spin.Pair :=
  Spin.sent s.g (sp (l.ξ s i)) s.R (l.pattern.scr i)

def prism (i : PortIx) : Prism := (s.u, l.ξ s i, l.e s i)

def flag (i : PortIx) := (l.prism s i).flag

def den := denom (psym s.u) (signedInputs (l.ξ s)) l.write (l.ξ s none)

def action := kernel (taylor form (Quad.vac s.u)) (signedInputs (l.ξ s)) (l.den s) l.write

structure Fit : Prop extends Pod.Ok s where
  lamp : l.Good

namespace Fit
variable {l s} (h : l.Fit s)
include h

lemma wave : WaveFrame (eta 4) s.g s.F :=
  .of_eta h.good.sliced (pow_pos h.tetrad.scale _) h.tetrad.pull h.tetrad.time

lemma past (i) : Wav (eta 4) (l.pattern.phase i) := by
  obtain ⟨ht, hk⟩ := h.lamp.null i
  constructor
  · rwa [inv_eta]
  · rwa [inv_eta, eta_mulVec_apply, ite_eq_left rfl, neg_neg_iff_pos]

lemma wav (i) : Wav s.g (l.ξ s i) := h.wave.map (h.past i)

lemma beam (i) : Spin.Beam s.g (sp (l.ξ s i)) :=
  ⟨h.good.sliced, (h.wav i).sp_ne h.good.sliced⟩

lemma link (i) :
    Spin.Link (eta 4) (sp (l.pattern.phase i)) s.g (sp (l.ξ s i)) s.R := by
  have src := h.wave.source
  have hp := (h.past i).sp_ne src
  have ht := h.wave.tang_push hp
  rw [WaveFrame.push, ← (h.past i).eq src] at ht
  refine .of_lift ⟨src, hp⟩ (h.beam i) ?_
    ((smul_mulVec ..).trans ((congrArg _ ht).trans (smul_smul ..)))
  rw [Pod.R, pull_smul, h.tetrad.pull, inv_pow, inv_smul_smul₀ (pow_pos h.tetrad.scale _).ne']

lemma pos (i) : Spin.Pos s.g (sp (l.ξ s i)) (l.e s i) := by
  obtain ⟨ht, hk, hg, hv⟩ := h.lamp.scr i
  apply (h.link i).pos ⟨⟨fun j => ⟨ht j, hk j⟩, hg⟩, hv⟩
  rw [Pod.R, det_smul]
  exact mul_pos (pow_pos (inv_pos.mpr h.tetrad.scale) _) h.tetrad.orient

lemma prism_ok (i) : (l.prism s i).Ok := ⟨h.good, h.wav i, h.pos i⟩

lemma flag_ok (i) : (l.flag s i).Ok := (h.prism_ok i).ok

lemma frameUse : FrameUse l.pattern s.u s.b s.F (l.ξ s) (l.e s) := by
  refine ⟨h.good, h.tetrad.scale, h.tetrad.pull, fun _ => rfl, fun i j => ?_⟩
  let p := sp (l.ξ s i)
  let v := s.R *ᵥ l.pattern.scr i j
  have raise : (mat (body s.u))⁻¹ *ᵥ l.ξ s i = aff s.g p • tang s.g p :=
    (congrArg _ ((h.wav i).eq h.good.sliced)).trans
      (raise_wav h.good.sliced (h.beam i).ne)
  refine ⟨-(v 0) / aff s.g p, ?_⟩
  rw [← smul_mulVec, raise, smul_smul, div_mul_cancel₀ _ (h.beam i).aff_neg.ne, neg_smul]
  rfl

lemma ξ_cd (i) : ContDiffAt ℝ 1 (fun y => l.ξ y i) s :=
  (contDiffAt_id.snd.fst.matrix_inv h.tetrad.orient.ne').matrix_transpose.matrix_mulVec
    contDiffAt_const

lemma prism_cd (i) : ContDiffAt ℝ 1 (fun y => l.prism y i) s :=
  contDiffAt_id.fst.prodMk ((h.ξ_cd i).prodMk
    (((h.beam i).cd_sent _ _).comp (f := fun y : Pod =>
      (y.g, sp (l.ξ y i), y.R, l.pattern.scr i)) s (s.g_cd.prodMk
      ((h.ξ_cd i).sp.prodMk (h.R_cd.prodMk contDiffAt_const)))))

lemma den_cd (S) : ContDiffAt ℝ 1 (fun y => l.den y S) s := by
  have a : ContDiffAt ℝ 1 (fun y : Pod => psym y.u) s :=
    psym_cd contDiffAt_id.fst h.good
  have f : ContDiffAt ℝ 1 (fun y => freq (signedInputs (l.ξ y)) S) s :=
    ContDiffAt.sum fun i _ => (contDiffAt_const (c := Hb.sign i)).smul (h.ξ_cd (some i))
  unfold Lamp.den denom
  split
  · exact contDiffAt_const.mul (a.bil f (h.ξ_cd _))
  · exact a.bil f f

lemma coef_den : Complex.ofReal (s.b ^ 2 * Reduced.den s.u) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (mul_pos (pow_pos h.tetrad.scale _) h.good.den_pos).ne'

lemma coef_cd : ContDiffAt ℝ 1 l.coef s := by
  unfold coef
  simp only [div_eq_mul_inv]
  refine contDiffAt_const.mul (ContDiffAt.inv ?_ h.coef_den)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp s
    ((contDiffAt_id.snd.snd.pow 2).mul (Reduced.den_cd contDiffAt_id.fst h.good))

variable (hs : l.Strong)
include hs

lemma coef_ne : l.coef s ≠ 0 := div_ne_zero (lam_spec l hs).1 h.coef_den

lemma law :
    (∀ S : Finset (Fin 4), 2 ≤ S.card → S.card ≤ 3 → l.den s S ≠ 0) ∧
    GateLaw l.axis s.u (l.ξ s) (l.e s) (l.action s) (l.coef s) := by
  have a := (lam_spec l hs).2 _ _ _ _ _ h.frameUse 1 one_ne_zero
  simp only [one_smul, Complex.ofReal_one, div_one, ite_self] at a
  exact ⟨a.1, a.2 (Quad.vac s.u) rfl⟩

end Fit

def signZ (z : Fin 4 → ℂ) (i : Fin 4) :=
  if i.val < 2 then z i else conj (z i)

lemma prod_signZ (z : Fin 4 → ℂ) : ∏ i, signZ z i = Spec.quad z := by
  rw [Fin.prod_univ_four]
  rfl

def In (v : Fin 4 → Ten ℂ) :=
  ∀ i, (l.flag s (some i)).good *ᵥ v i = v i

def Sees (v : Fin 4 → Ten ℂ) (z : Fin 4 → ℂ) :=
  ∀ i, (l.flag s (some i)).see *ᵥ v i = ![z i, 0]

variable {l s} {v : Fin 4 → Ten ℂ} {z : Fin 4 → ℂ}

lemma signed (hv : l.In s v) : l.In s (signSlots v) := by
  intro i
  unfold signSlots
  split
  · exact hv i
  · exact (cx_star (l.prism s (some i)).cut _).trans (congrArg star (hv i))

lemma read (hv : l.In s v) (hz : l.Sees s v z) (i : Fin 4) :
    readTT s.u (l.e s (some i)) (v i) = ![z i, Complex.I * z i] := by
  have e : helMatrix *ᵥ readTT s.u (l.e s (some i)) (v i) = _ :=
    ((l.prism s (some i)).view (hv i)).symm.trans (hz i)
  rw [← one_mulVec (readTT _ _ _), ← unhel_mul_hel, ← mulVec_mulVec, e, unhel_mulVec]
  simp

lemma read_sign (hv : l.In s v) (hz : l.Sees s v z) (i : Fin 4) :
    readTT s.u (l.e s (some i)) (signSlots v i) = spinIn i (signZ z i) := by
  unfold signSlots spinIn Hb.sign signZ
  split
  · simpa using read hv hz i
  have eq : readTT s.u (l.e s (some i)) (star (v i)) =
      star (readTT s.u (l.e s (some i)) (v i)) :=
    cx_star (l.prism s (some i)).axes _
  rw [eq, read hv hz]
  funext j
  fin_cases j <;> simp

namespace Fit
variable (h : l.Fit s)
include h

lemma lorenz_in (hv : l.In s v) (i : Fin 4) :
    Lorenz s.u (l.ξ s (some i)) (signSlots v i) :=
  ((h.prism_ok _).good_iff _).mp (signed hv i)

variable (hs : l.Strong)
include hs

lemma lorenz (hv : l.In s v) :
    Lorenz s.u (l.ξ s none) (l.action s (signSlots v)) :=
  (h.law hs).2.lorenz _ (h.lorenz_in hv)

lemma good_out (hv : l.In s v) :
    (l.flag s none).good *ᵥ l.action s (signSlots v) = l.action s (signSlots v) :=
  ((h.prism_ok _).good_iff _).mpr (h.lorenz hs hv)

lemma logic (ha : l.axis = none) (hv : l.In s v) (hz : l.Sees s v z) :
    ((l.flag s none).see *ᵥ l.action s (signSlots v)) 0 = l.coef s * Spec.quad z := by
  rw [flag, Prism.view _ (h.good_out hs hv), ← prod_signZ]
  exact (h.law hs).2.logic ha _ _ (h.lorenz_in hv) (read_sign hv hz)

lemma output {a} (ha : l.axis = some a) (hv : l.In s v) (hz : l.Sees s v z) :
    readTT s.u (l.e s none) (l.action s (signSlots v)) = Pi.single a (l.coef s * Spec.quad z) := by
  rw [← prod_signZ]
  exact (h.law hs).2.write _ ha _ _ (h.lorenz_in hv) (read_sign hv hz)

end Fit

end Lamp

/-! ## Polarization projection

Passage leading transport is polar to good accuracy, but we want matrices
that are *exactly* polar (the "ideal" ones). To move from one to the other,
we will use this linear projection `tint`, which we also use on the pair
matrix coming from differentiation in the sensor construction.

We remove, in turn,

* non-Lorenz output,
* the action on incoming gauge,
* the opposite-helicity entries.

This retains all diagonal TT information.
-/

section

def off : ZM 2 2 →L[ℝ] ZM 2 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => x - diagonal x.diag
    map_add' := by
      intro x y
      have h : diagonal (x.diag + y.diag) = _ := (diagonal_add x.diag y.diag).symm
      rw [diag_add, h]
      abel
    map_smul' := by
      intros
      rw [diag_smul, diagonal_smul, ← smul_sub]
      rfl }

lemma off_apply (M) : off M = M - diagonal M.diag := rfl

lemma off_diagonal (z) : off (diagonal z) = 0 := by
  rw [off_apply, diag_diagonal, sub_self]

/-- Project to gauge. -/
def waste (f : PolFlag) := f.good - f.put * f.see

def tint (f g : PolFlag) (M : Proc) : Proc :=
  g.good * M * (1 - waste f) - g.put * off (ttBlock f g M) * f.see

lemma gauge_iff (f : PolFlag) (M : Proc) :
    M * f.good = M * f.put * f.see ↔ M * waste f = 0 := by
  rw [waste, Matrix.mul_sub, sub_eq_zero, Matrix.mul_assoc]

lemma tint_sub (f g) (M N : Proc) : tint f g (M - N) = tint f g M - tint f g N := by
  simp only [tint, ttBlock, Matrix.mul_sub, Matrix.sub_mul, map_sub]
  abel

lemma tint_smul (f g) (c : ℝ) (M) : tint f g (c • M) = c • tint f g M := by
  simp only [tint, ttBlock, Matrix.mul_smul, Matrix.smul_mul, map_smul, smul_sub]

lemma tint_loss (f g) (M : Proc) :
    M - tint f g M =
      (1 - g.good) * M + g.good * (M * waste f) + g.put * off (ttBlock f g M) * f.see := by
  rw [tint, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  abel

variable {f g : PolFlag}

lemma tint_eq {M} (h : Polar f g M) : tint f g M = M := by
  rw [tint, h.good, Matrix.mul_sub, Matrix.mul_one, (gauge_iff ..).mp h.gauge, sub_zero,
      h.diag, off_diagonal, Matrix.mul_zero, Matrix.zero_mul, sub_zero]

variable (hf : f.Ok)
include hf

lemma waste_put : waste f * f.put = 0 := by
  rw [waste, Matrix.sub_mul, hf.rep, Matrix.mul_assoc, hf.full, Matrix.mul_one, sub_self]

lemma see_waste : f.see * waste f = 0 := by
  rw [waste, Matrix.mul_sub, hf.view, ← Matrix.mul_assoc, hf.full, Matrix.one_mul, sub_self]

lemma waste_mul : (1 - waste f) * waste f = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero]
  conv_rhs => lhs; rw [waste]
  rw [Matrix.sub_mul, Matrix.mul_assoc, see_waste hf, Matrix.mul_zero, sub_zero, waste,
      Matrix.mul_sub, hf.idem, ← Matrix.mul_assoc, hf.rep]

variable (hg : g.Ok)
include hg

lemma block_tint (M) : ttBlock f g (tint f g M) = diagonal (ttDiag f g M) := by
  rw [ttBlock, tint, Matrix.mul_sub, Matrix.sub_mul]
  simp only [← Matrix.mul_assoc, hg.view, hg.full, Matrix.one_mul]
  rw [Matrix.mul_assoc _ (1 - waste f), Matrix.sub_mul, Matrix.one_mul, waste_put hf, sub_zero,
      Matrix.mul_assoc _ f.see, hf.full, Matrix.mul_one]
  rw [off_apply, ← ttBlock, sub_sub_cancel]
  rfl

lemma diag_tint (M) : ttDiag f g (tint f g M) = ttDiag f g M := by
  rw [ttDiag, block_tint hf hg, diag_diagonal]

lemma polar_tint (M) : Polar f g (tint f g M) := by
  constructor
  · simp only [tint, Matrix.mul_sub, ← Matrix.mul_assoc, hg.idem, hg.rep]
  · rw [gauge_iff, tint, Matrix.sub_mul]
    simp only [Matrix.mul_assoc, waste_mul hf, see_waste hf, Matrix.mul_zero, sub_self]
  · rw [diag_tint hf hg, block_tint hf hg]

end

section
variable {f g i : PolFlag} {M N : Proc} (hM : Polar g i M) (hN : Polar f g N)
include hM hN

lemma block_mul : ttBlock f i (M * N) = diagonal (ttDiag g i M * ttDiag f g N) := by
  calc
    _ = ttBlock g i M * ttBlock f g N := by
      have e : M * N = M * g.put * g.see * N := by
        rw [← hM.gauge, Matrix.mul_assoc, hN.good]
      rw [e]
      simp only [ttBlock, Matrix.mul_assoc]
    _ = _ := by rw [hM.diag, hN.diag, diagonal_mul_diagonal]; rfl

lemma ttDiag_mul : ttDiag f i (M * N) = ttDiag g i M * ttDiag f g N := by
  rw [ttDiag, block_mul hM hN, diag_diagonal]

lemma polar_mul : Polar f i (M * N) where
  good := by rw [← Matrix.mul_assoc, hM.good]
  gauge := by rw [Matrix.mul_assoc, hN.gauge]; simp only [Matrix.mul_assoc]
  diag := by rw [block_mul hM hN, ttDiag_mul hM hN]

end

lemma tint_smul_complex (f g) (c : ℂ) (M) : tint f g (c • M) = c • tint f g M := by
  have h (a) : off (c • a) = c • off a := by
    rw [off_apply, diag_smul, diagonal_smul, off_apply, smul_sub]
  simp only [tint, ttBlock, Matrix.mul_smul, Matrix.smul_mul, h, smul_sub]

/-! ## Pointwise passage rule

Suppose the compensated transport is triangular for the Lorenz cut and is
scalar on TT in a moved frame (as it will be by the sharp transport theorem).
Then between prescribed frames we get the diagonal spin factors, and
the loss under tinting is precisely the sum of the two damped pieces.
-/

def doublet (z : ℂ) : Fin 2 → ℂ := ![conj (z ^ 2), z ^ 2]

lemma block_smul (f g) (c : ℂ) (M) :
    ttBlock f g (c • M) = c • ttBlock f g M := by
  rw [ttBlock, ttBlock, Matrix.mul_smul, Matrix.smul_mul]

namespace Prism
variable (q : Prism)

lemma outside : 1 - q.flag.good = cx (proj2 q.u q.k) := by
  dsimp only [flag, cut]
  rw [map_sub, cx_one, sub_sub_cancel]

lemma Ok.waste_flag {p : Prism} (hp : p.Ok) : waste p.flag = cx (proj0 p.u p.k) := by
  rw [waste, hp.put_see]
  dsimp only [flag, cut]
  rw [← map_sub, proj1, sub_sub_sub_cancel_right, sub_sub_cancel]

variable {p : Prism} (hp : p.Ok) {M : Mat 10 10}
variable (tri : proj2 q.u q.k * M * p.cut = 0)

include tri in
lemma triangular :
    q.cut * (M * p.cut) = M * p.cut := by
  rw [cut, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc _ M _, tri, sub_zero]

include hp tri

lemma gauge_cut :
    q.cut * (M * proj0 p.u p.k) = M * proj0 p.u p.k := by
  have h : p.cut * proj0 p.u p.k = proj0 p.u p.k := by
    rw [cut, Matrix.sub_mul, proj20 hp.good hp.null, sub_zero, Matrix.one_mul]
  rw [← h, ← Matrix.mul_assoc M, ← Matrix.mul_assoc, triangular q tri]

variable {r : ℝ} {z : ℂ} {f : Spin.Pair}
variable (turn : q.e = Spin.rot f (conj z))
variable (transport :
    screen f * lift q.u * M * proj1 p.u p.k = r • (p.axes * proj1 p.u p.k))

include turn transport

lemma real_block : q.sense * M * p.pulse = r • Spin.rotMat (z ^ 2) := by
  have e : screen f * lift q.u * M * p.pulse = r • (1 : Mat 2 2) := by
    rw [pulse, ← Matrix.mul_assoc, transport, Matrix.smul_mul, Matrix.mul_assoc,
        ← pulse, hp.axes_pulse]
  calc
    _ = q.axes * (q.cut * (M * (p.cut * p.pulse))) := by
      simp only [hp.cut_pulse, sense, Matrix.mul_assoc]
    _ = q.axes * (M * p.pulse) := by
      rw [← Matrix.mul_assoc M, ← Matrix.mul_assoc q.cut, triangular q tri,
          Matrix.mul_assoc M, hp.cut_pulse]
    _ = Spin.rotMat (z ^ 2) * (screen f * lift q.u * M * p.pulse) := by
      rw [axes, turn, screen_rot, starRingEnd_self_apply]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [e, Matrix.mul_smul, Matrix.mul_one]

theorem block (c : ℂ) :
    ttBlock p.flag q.flag (c • cx M) = diagonal ((c * r) • doublet z) := by
  calc
    _ = c • (helMatrix * cx (q.sense * M * p.pulse) * unhelMatrix) := by
      rw [block_smul]
      simp only [ttBlock, flag, cx_mul, Matrix.mul_assoc]
    _ = c • (r • diagonal (doublet z)) := by
      rw [real_block q hp tri turn transport, map_smul, Matrix.mul_smul, Matrix.smul_mul,
          hel_rot, Matrix.mul_assoc, hel_mul_unhel, Matrix.mul_one, doublet]
    _ = _ := by rw [diagonal_smul, mul_smul, Complex.coe_smul]

theorem loss (c : ℂ) :
    c • cx M - tint p.flag q.flag (c • cx M) =
      c • cx (proj2 q.u q.k * M) + c • cx (M * proj0 p.u p.k) := by
  rw [tint_loss, block q hp tri turn transport, off_diagonal, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, outside, hp.waste_flag]
  dsimp only [flag]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← cx_mul, gauge_cut q hp tri]

end Prism

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Iris
