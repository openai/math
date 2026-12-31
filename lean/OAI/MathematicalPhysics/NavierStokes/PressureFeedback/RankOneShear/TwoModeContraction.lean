module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.MorreyEstimate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.RMS

import OAI.Analysis.AsymptoticField.SpatialIntegral.Param

/-!
# Two-mode contraction
-/

open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.StandardScale
open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix FastRow

variable [Scale]

/-! ## Dirac operator and Hodge identity -/

section

def dirac (f : AsymptoticVector3 → Quat) (x : AsymptoticVector3) : Quat := symbol (cgrad univ f x)

variable {f : AsymptoticVector3 → Quat}

lemma regular_dirac (hf : Regular f) : Regular (dirac f) :=
  Lin.symbol.reg (hf.cgrad uniqueDiffOn_univ)

lemma dirDerivWithin_dirac (hf : Regular f) (v) :
    dirDerivWithin univ v (dirac f) = dirac (dirDerivWithin univ v f) := by
  funext x
  have h : RegularAt f x := hf.regAt Filter.univ_mem
  rw [dirac, ← h.dirDerivWithin_cgrad]
  exact ((h.cgrad.cdat v).clm Lin.symbol.clm).eqn

private lemma spin_hessian (H : Fin 3 → QRow) (hs : ∀ i j, H i j = H j i) :
    (∑ i, spin (asymptoticUnitVec i) (symbol (H i))) = -(∑ i, H i i) := by
  let S (i j) := spin (asymptoticUnitVec i) (spin (asymptoticUnitVec j) (H i j))
  simp only [symbol, Bi.spin.map_sum]
  change (∑ i, ∑ j, S i j) = _
  apply smul_right_injective Quat (show (2 : 𝓡) ≠ 0 by norm_num)
  beta_reduce
  rw [two_smul, smul_neg, ← neg_smul, Finset.smul_sum]
  nth_rw 2 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single_of_mem i hi]
  · unfold S
    rw [spin_anti, ← len_dot, len_asymptoticUnitVec, one_pow, mul_one]
  · intro j _ ne
    unfold S
    rw [hs, spin_anti]
    simp [asymptoticUnitVec, ne.symm]

lemma dirac_square (hf : Regular f) :
    dirac (dirac f) = -clap univ f := by
  funext x
  have h : RegularAt f x := hf.regAt Filter.univ_mem
  change (∑ i, spin (asymptoticUnitVec i) (dirDerivWithin univ (asymptoticUnitVec i) (dirac f) x)) = _
  simp only [dirDerivWithin_dirac hf]
  exact spin_hessian _ (fun i j => h.dirDerivWithin_comm ..)

/-- ∇f plus the spin of `dirac f` is divergence-free, so orthogonal to ∇f in L². -/
private def defect (f : AsymptoticVector3 → Quat) (i : Fin 3) (x : AsymptoticVector3) : Quat :=
  dirDerivWithin univ (asymptoticUnitVec i) f x + spin (asymptoticUnitVec i) (dirac f x)

private lemma defect_regular (hf : Regular f) (i) : Regular (defect f i) :=
  (hf.cd uniqueDiffOn_univ _).add ((Lin.spin i).reg (regular_dirac hf))

private lemma defect_div (hf : Regular f) (x) :
    (∑ i, dirDerivWithin univ (asymptoticUnitVec i) (defect f i) x) = 0 := by
  have h : RegularAt f x := hf.regAt Filter.univ_mem
  have g : RegularAt (dirac f) x := (regular_dirac hf).regAt Filter.univ_mem
  have e (i) : dirDerivWithin univ (asymptoticUnitVec i) (defect f i) x =
      dirDerivWithin univ (asymptoticUnitVec i) (dirDerivWithin univ (asymptoticUnitVec i) f) x +
        spin (asymptoticUnitVec i) (dirDerivWithin univ (asymptoticUnitVec i) (dirac f) x) :=
    (((h.cd _).cdat _).add ((g.cdat _).clm (Lin.spin i).clm)).eqn
  simp only [e, Finset.sum_add_distrib]
  change clap univ f x + dirac (dirac f) x = 0
  rw [dirac_square hf, Pi.neg_apply, add_neg_cancel]

private lemma defect_energy (f : AsymptoticVector3 → Quat) (x) :
    (∑ i, br (dirDerivWithin univ (asymptoticUnitVec i) f x) (defect f i x)) =
      br (cgrad univ f x) (cgrad univ f x) - br (dirac f x) (dirac f x) := by
  simp only [defect, Bi.br.add_right, ← neg_eq_iff_eq_neg.mpr (spin_skew ..),
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [← Bi.br.swap.map_sum]; rfl

private lemma dirDerivWithin_br {g : AsymptoticVector3 → Quat}
    (hf : Regular f) (hg : Regular g) (x v) :
    dirDerivWithin univ v (fun y => br (f y) (g y)) x =
      br (dirDerivWithin univ v f x) (g x) + br (f x) (dirDerivWithin univ v g x) := by
  have h := (hf.regAt (x := x) Filter.univ_mem).cdat v
  have k := (hg.regAt (x := x) Filter.univ_mem).cdat v
  simp only [br_quat, ((h.fst.mul k.fst).add (h.snd.dot k.snd)).eqn]
  exact add_add_add_comm ..

lemma cgrad_space (hf : Regular f) (hc : BoundedSupport f) :
    Spaceable (cgrad univ f) :=
  ⟨(hf.cgrad uniqueDiffOn_univ).ni, hc.cgrad _⟩

lemma dirac_space (hf : Regular f) (hc : BoundedSupport f) :
    Spaceable (dirac f) :=
  (cgrad_space hf hc).of_support (regular_dirac hf).ni
    (fun _ e => by rw [dirac, e, Lin.symbol.zero])

/-- L² isometry |∇f|₂ = |Dirac f|₂, by the divergence identity. -/
lemma hodge (hf : Regular f) (hc : BoundedSupport f) :
    ltwo (cgrad univ f) = ltwo (dirac f) := by
  let w i x := br (f x) (defect f i x)
  have r i : Regular (w i) := Bi.br.reg hf (defect_regular hf i)
  have c i : BoundedSupport (w i) :=
    hc.of_support (fun _ e => by simp [w, e, Bi.br.zero_left])
  have s i : Spaceable (dirDerivWithin univ (asymptoticUnitVec i) (w i)) :=
    ⟨((r i).cd uniqueDiffOn_univ _).ni, (c i).cd _⟩
  have d := dirac_space hf hc
  have g := cgrad_space hf hc
  apply congrArg csqrt
  have e x : (∑ i, dirDerivWithin univ (asymptoticUnitVec i) (w i) x) =
      br (cgrad univ f x) (cgrad univ f x) - br (dirac f x) (dirac f x) := by
    simp only [w, dirDerivWithin_br hf (defect_regular hf _), Finset.sum_add_distrib, defect_energy]
    rw [← Bi.br.map_sum, defect_div hf, Bi.br.zero_right, add_zero]
  rw [pair, pair, ← sub_eq_zero, ← spaceIntegral_sub (space_br g g) (space_br d d)]
  simp only [← e]
  rw [spaceIntegral_sum (fun i _ => s i)]
  exact Finset.sum_eq_zero fun i _ => spaceIntegral_dirDerivWithin (r i) (c i) _

end

/-! ## Localized Hodge inequality -/

section

/-- Commutator between cutting off and taking the gradient. -/
def edge (x : AsymptoticVector3) (r : 𝓡) (f : AsymptoticVector3 → Quat) :=
  cgrad univ (crop x r f) - crop x r (cgrad univ f)

/-- Boundary error from differentiating the cutoff. -/
def toll (x : AsymptoticVector3) (r : 𝓡) (f : AsymptoticVector3 → Quat) :=
  ((1 + len (1 : AsymptoticMatrix3)) * ltwo (edge x r f)) / bulk r

variable {f : AsymptoticVector3 → Quat} {x : AsymptoticVector3} {r : 𝓡}

lemma edge_space (hf : Regular f) (x) (hr : 0 < r) : Spaceable (edge x r f) :=
  (cgrad_space (crop_regular x r hf) (crop_space hr hf.ni).supp).sub
    (crop_space hr (hf.cgrad uniqueDiffOn_univ).ni)

lemma local_hodge (hf : Regular f) (x) (hr : 0 < r) :
    rms x r (cgrad univ f) ≤ rms x r (dirac f) + toll x r f := by
  let g := crop x r f
  have s : Regular g := crop_regular _ _ hf
  have c := (crop_space (x := x) hr hf.ni).supp
  let E := edge x r f
  have eqn : crop x r (cgrad univ f) = cgrad univ g - E := (sub_sub_cancel ..).symm
  have sd := (regular_dirac hf).ni
  have se := edge_space hf x hr
  let F := dirac g - crop x r (dirac f)
  have sf : Spaceable F := (dirac_space s c).sub (crop_space hr sd)
  have bd : ltwo F ≤ len (1 : AsymptoticMatrix3) * ltwo E := by
    refine ltwo_le_mul sf se (len_nn _) (fun y => ?_)
    have e : F y = symbol (E y) := by
      simp only [F, E, g, dirac, edge, Pi.sub_apply, crop, Lin.symbol.sub, Lin.symbol.smul]
    rw [e]; exact len_symbol _
  rw [← mul_le_mul_iff_right₀ (bulk_pos hr), mul_add, ← crop_ltwo x hr sd,
    ← crop_ltwo x hr (hf.cgrad uniqueDiffOn_univ).ni, toll,
    mul_div_cancel₀ _ (bulk_pos hr).ne', eqn]
  refine (ltwo_sub (cgrad_space s c) se).trans ?_
  rw [hodge s c, show dirac g = F + crop x r (dirac f) from (sub_add_cancel ..).symm]
  exact (add_le_add_left (ltwo_add sf (crop_space hr sd)) _).trans (by
    linarith only [bd])

lemma edge_eq (hf : Regular f) (x r y i) :
    edge x r f y i = cgrad univ (mask x r) y i • f y :=
  sub_eq_iff_eq_add.mpr
    ((((mask_regular x r).regAt Filter.univ_mem).cdat (asymptoticUnitVec i)).smul
      ((hf.regAt Filter.univ_mem).cdat _)).eqn

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [Form X] [FiniteDimensional 𝓡 X]

lemma toll_compare (hf : Regular f) (hr : 0 < r) {g : AsymptoticVector3 → X} (hg : NearlyInternal g)
    (h : ∀ y, r ≤ len (y - x) → len (y - x) ≤ 2 * r → len (f y) ≼ₐ len (g y)) :
    toll x r f ≼ₐ rms x (2 * r) g / r := by
  have ht : 0 < 2 * r := mul_pos (by norm_num) hr
  have cmp (y) :
      len (edge x r f y) ≼ₐ r⁻¹ * len (crop x (2 * r) g y) := by
    refine arch_pi fun i => ?_
    rw [edge_eq hf]
    by_cases he : cgrad univ (mask x r) y = 0
    · rw [he, Pi.zero_apply, zero_smul, len_zero]; exact Arch.zero _
    obtain ⟨l, u⟩ := mask_shell hr he
    rw [crop, mask_one ht u, one_smul, len_smul]
    ctrop [mask_slope x y hr, len_coord (cgrad univ (mask x r) y) i, h y l u]
  have bd := ltwo_arch (edge_space hf x hr) (crop_space ht hg) _ cmp
  rw [crop_ltwo x ht hg] at bd
  unfold toll
  ctrop [bd, hr, arch_one]

lemma toll_inner (hf : Regular f) (x) (hr : 0 < r) :
    toll x r f ≼ₐ rms x (2 * r) f / r := toll_compare hf hr hf.ni (by intros; apply Arch.refl)

lemma toll_shell (hf : Regular f) (hr : 0 < r) {A}
    (h : ∀ y, r ≤ len (y - x) → len (y - x) ≤ 2 * r → len (f y) ≼ₐ A) :
    toll x r f ≼ₐ A / r := by
  have e := toll_compare hf hr (NearlyInternalOn.const A) (x := x)
    (fun y l u => by rw [len_real]; ctrop [h y l u])
  rw [rms_const, len_real] at e
  ctrop [e]

end

/-! ## The two shifted modes give strict contraction -/

section

open MovingDomain

namespace Cap
section
omit [Scale]
variable (p : Cap)

def slack := (1 - p.radius) / 3
lemma slack_pos : 0 < p.slack := div_pos (sub_pos.mpr p.radius_lt) (by norm_num)

lemma gap : p.radius * (1 + p.slack) + p.slack < 1 := by
  have h := mul_lt_of_lt_one_left p.slack_pos p.radius_lt
  unfold slack at *
  linarith only [h, p.radius_lt]

end

/-- Absorption with standard gap. -/
lemma pay {a b : 𝓡} {d : ℝ} (hd : d < 1) (ha : 0 ≤ a)
    (h : a ≤ b + fixed d * a) :
    a ≼ₐ b := by
  have e : fixed (1 - d) * a ≤ b := by
    rw [fixed_sub, fixed_one]
    linarith only [h]
  have pos : 0 < fixed (1 - d) := fixed_pos_iff.mpr (sub_pos.mpr hd)
  ctrop [pos, Arch.fixed_right (sub_pos.mpr hd).ne', ha, e]

end Cap

namespace Lines.Good

variable {c : Lines} (h : c.Good)
include h

lemma J : Smooth slit c.J := h.smooth.jac
lemma B : Smooth slit c.B := Bi.cof.smooth h.J h.J

lemma op {f} (hf : Smooth slit f) : Smooth slit (c.op f) :=
  Lin.symbol.smooth (Bi.mm.smooth hf.grad h.B)

lemma adj : Regular (fun x => (c.G x).adjugate) := by
  simp only [← cof_self]
  exact Bi.cof.reg h.reg h.reg

lemma B_eq {s} (hs : s ∈ slit) (x) :
    c.B s x = 1 - s • c.G x + s • s • (c.G x).adjugate := by
  rw [Lines.B, cof_self, h.frame hs, CrossMatrix.adjugate_one_add, Matrix.trace_smul, h.trace,
    smul_zero, zero_smul, zero_sub, ← sub_eq_add_neg, ← cof_self, Bi.cof.smul_left,
    Bi.cof.smul_right, cof_self]

variable (p : Cap) (x : AsymptoticVector3) (r : 𝓡) {g : Sheet3 QRow}
local notation "H" => p.peak x r

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [Form X] [FiniteDimensional 𝓡 X]
variable {L : QRow → AsymptoticMatrix3 → X} (hl : Bi L) (hb : ∀ a M, len (L a M) ≤ len M * len a)
include hl hb

lemma shift (hg : Smooth slit g) :
    H (fun s y => s • L (g s y) (c.G y)) ≤ fixed (p.radius * (1 + p.slack)) * H g := by
  rw [fixed_mul, mul_assoc]
  refine (p.peak_time x r (hl.smooth hg (.static h.reg))).trans
    (mul_le_mul_of_nonneg_left ?_ (fixed_nonneg_iff.mpr p.radius_pos.le))
  have d : 1 < 1 + p.slack := lt_add_of_pos_right _ p.slack_pos
  refine hl.peak_bound p x r hg h.reg ?_ (fun a y =>
    (hb ..).trans (mul_le_mul_of_nonneg_right (h.bound _ d y) (len_nn _)))
  exact fixed_nonneg_iff.mpr (zero_lt_one.trans d).le

lemma second (hg : Smooth slit g) :
    H (fun s y => s • s • L (g s y) (c.G y).adjugate) ≤ fixed p.slack * H g := by
  have shift' {f : Sheet3 X} (hf : Smooth slit f) :
      H (fun s y => s • f s y) ≤ H f :=
    (p.peak_time x r hf).trans (mul_le_of_le_one_left (p.peak_nn ..) p.radius_small)
  have s := hl.smooth hg (.static h.adj)
  have hp : 0 < fixed p.slack := fixed_pos_iff.mpr p.slack_pos
  refine ((shift' (Smooth.time.smul s)).trans (shift' s)).trans
    (hl.peak_bound p x r hg h.adj hp.le (fun a y =>
      (hb ..).trans (mul_le_mul_of_nonneg_right ?_ (len_nn _))))
  ctrop [hp, Arch.fixed_right p.slack_pos.ne', h.flat y]

end

/-- Right multiplication on quaternionic rows by the Jacobian identifies
`∇` and the straight-coordinate gradient (see `zgrad_eq`). It preserves
each local weighted peak up to finite constants by contraction. -/
lemma twist {u : Sheet3 QRow} (hg : Smooth slit g)
    (e : ∀ s ∈ slit, ∀ y, u s y = mm (g s y) (c.J s y)) :
    H g ≼ₐ H u ∧ H u ≼ₐ H g := by
  let t s y := s • mm (g s y) (c.G y)
  have eu : EqOn u (g + t) slit := by
    intro s hs
    funext y
    rw [e s hs, h.frame hs, Bi.mm.add_right, mm_one, Bi.mm.smul_right]
    rfl
  have st : Smooth slit t := Smooth.time.smul (Bi.mm.smooth hg (.static h.reg))
  have bd : H t ≤ fixed (p.radius * (1 + p.slack)) * H g := h.shift p x r Bi.mm len_mm hg
  rw [p.peak_congr x r eu]
  constructor
  · apply Cap.pay ((lt_add_of_pos_right _ p.slack_pos).trans p.gap) (p.peak_nn ..)
    exact (show H g ≤ H (g + t) + H t by simpa using p.peak_sub x r (hg.add st) st).trans
      (by gcongr)
  · exact p.arch_add x r hg st (Arch.refl _)
      (Arch.trans (Arch.of_le (p.peak_nn ..) bd) (Arch.mul_unit (Arch.fixed_left _) (Arch.refl _)))

lemma symbol_untwist {u} (hu : Smooth slit u) :
    H (fun s y => symbol (grad u s y)) ≤ H (c.op u) +
      fixed (p.radius * (1 + p.slack) + p.slack) * H (grad u) := by
  let L a M := symbol (mm a M)
  have hl : Bi L := Bi.mm.after Lin.symbol
  let t s y := s • L (grad u s y) (c.G y)
  let q s y := s • s • L (grad u s y) (c.G y).adjugate
  have st : Smooth slit t := Smooth.time.smul (hl.smooth hu.grad (.static h.reg))
  have sq : Smooth slit q := Smooth.time.smul
    (Smooth.time.smul (hl.smooth hu.grad (.static h.adj)))
  have e : EqOn (fun s y => symbol (grad u s y)) (c.op u + (t - q)) slit := by
    intro s hs
    funext y
    beta_reduce
    conv_lhs => rw [← mm_one (grad u s y)]
    change L (grad u s y) 1 = L (grad u s y) (c.B s y) + (t s y - q s y)
    rw [h.B_eq hs, hl.add_right, hl.sub_right, hl.smul_right, hl.smul_right, hl.smul_right]
    unfold t q
    abel
  rw [p.peak_congr x r e, fixed_add, add_mul]
  exact (p.peak_add x r (h.op hu) (st.sub sq)).trans (add_le_add le_rfl
    ((p.peak_sub x r st sq).trans (add_le_add
      (h.shift p x r hl len_symbol_mm hu.grad)
      (h.second p x r hl len_symbol_mm hu.grad))))

variable {u : Sheet3 Quat} {r}

/-- Apply `local_hodge` to a maximizing mode; absorb the perturbation.
The boundary error keeps its shell localization (needed for the particular solution). -/
lemma hodge_peak (hu : Smooth slit u) (hr : 0 < r) :
    ∃ k ∈ cInt, H (grad u) ≼ₐ H (c.op u) + toll x r (p.profile u k) := by
  obtain ⟨k, hk, e⟩ := p.peak_mode x r hu.grad
  let d s y := symbol (grad u s y)
  have sd : Smooth slit d := Lin.symbol.smooth hu.grad
  have eqn : dirac (p.profile u k) = p.profile d k := by
    funext y
    rw [dirac, ← p.profile_grad hu]
    exact (Lin.symbol.mode p k (hu.grad.timeReg y)).symm
  have b : H (grad u) ≤ H d + toll x r (p.profile u k) := by
    rw [e, p.profile_grad hu]
    apply (local_hodge (p.profile_regular hu.joint k) x hr).trans
    rw [eqn]
    exact add_le_add (p.le_peak x r sd hk) le_rfl
  refine ⟨k, hk, Cap.pay p.gap (p.peak_nn ..) (b.trans ?_)⟩
  rw [add_right_comm (p.peak x r (c.op u))]
  exact add_le_add (h.symbol_untwist p x r hu) le_rfl

/-- Bound that error through the peak at twice the radius. -/
lemma interior (hu : Smooth slit u) (hr : 0 < r) :
    H (grad u) ≼ₐ H (c.op u) + p.peak x (2 * r) u / r := by
  obtain ⟨k, hk, e⟩ := h.hodge_peak p x hu hr
  ctrop [e, hr, toll_inner (p.profile_regular hu.joint k) x hr,
    p.le_peak x (2 * r) hu hk, rms_nn x (2 * r) (p.profile u k), p.peak_nn x r (c.op u)]

end Lines.Good

end

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
