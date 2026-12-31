module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreKernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseOscAPI

/-!
# From quartic form to pair operator

Proof of `KernelAPI`. We start with the quartic form on legs and the
assumptions of `IsQuartic`. The issue is not just tensorization to a
distribution, but showing the operator maps Schwartz to Schwartz, with
bounds.

* Use Hermite systems from the oscillator theory. Extend the two input
  legs to a single pair-input, by expanding just one variable.
* Derive that the total oscillator energy transfers across from the input
  pair to output pair on product tests, by differentiating the chirp symmetry
  and its Fourier conjugate.
* Thus when testing against a specific output mode we can trade arbitrarily
  many powers of frequency for hitting the input with the total energy.
  The resulting rapid bounds give the representation and its continuity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Reconstruct

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix

open Matrix Function Filter MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate Real
open scoped FastInstances FastInstances.Elementwise CartVolume

sb_fix_matrix

open scoped RealArith

open scoped FastComplex

attribute [local irreducible] spn

/-! ## One-leg expansion -/

abbrev J := Fin 4 → ℕ

def mode : J → GravOsc := Grav.circular

def weight : J → ℝ := Osc.weight

variable [SchAPI] [OscAPI]

omit [SchAPI] in
theorem sys : OscSystem weight 4 mode :=
  Osc.system_hn Grav.unitary_fockBasis

theorem expansion {T : GravOsc → ℂ} (hT : CRapObs T)
    {a : GravOsc} (ha : Rapid a) :
    HasSum (fun i : J ↦ T (ip2 (mode i) a • mode i)) (T a) :=
  Osc.hasSum_hn Grav.unitary_fockBasis ha hT.toRapObs

theorem ext_leg {S T : GravOsc → ℂ} (hS : CRapObs S) (hT : CRapObs T)
    (h : ∀ i, S (mode i) = T (mode i)) {a} (ha : Rapid a) :
    S a = T a := by
  have g : ∀ i (z : ℂ), S (z • mode i) = T (z • mode i) := by
    intro i (z : ℂ)
    rw [hS.csmul z (sys.rapid i), hT.csmul z (sys.rapid i), h i]
  have he := expansion hS ha
  simp_rw [g] at he
  exact he.unique (expansion hT ha)

theorem ext_pair {S T : PairFn → ℂ} (hS : CRapObs S) (hT : CRapObs T)
    (h : ∀ i j, S (tensor (mode i) (mode j)) = T (tensor (mode i) (mode j)))
    {f} (hf : Rapid f) : S f = T f := by
  refine hS.toRapObs.ext_tensor hT.toRapObs (fun a b ha hb ↦ ?_) hf
  have l := (tame_tensor_left (G := V 4) ha).toCRapOp
  refine ext_leg (hS.comp l) (hT.comp l) (fun j ↦ ?_) hb
  have r := (tame_tensor_right (E := V 4) (sys.rapid j)).toCRapOp
  exact ext_leg (hS.comp r) (hT.comp r) (fun i ↦ h i j) ha

def projectOne (j : J) (f : PairFn) : GravOsc :=
  fun x ↦ ip2 (mode j) (fun y ↦ f (x,y))

theorem op_projectOne (j) : CRapOp (projectOne j) :=
  (cRapObs_ip2 (sys.rapid j)).inner

omit [SchAPI] [OscAPI] in
theorem projectOne_tensor (j a b) :
    projectOne j (tensor a b) = ip2 (mode j) b • a :=
  funext fun x ↦ (ip2_smul_right (mode j) b (a x)).trans (mul_comm ..)

theorem spn_projectOne (n k : ℕ) :
    ∃ m C, 0 < C ∧ ∀ ⦃f⦄, Rapid f → ∀ j,
      spn n (projectOne j f) ≤ C / weight j ^ k * spn m f := by
  obtain ⟨C,hC,h⟩ := sys.coeff_est k
  refine ⟨n + (2*k+4+1), C, hC, fun f hf j ↦ ?_⟩
  have hw := pow_pos (sys.pos j) k
  refine (sys.rapid j).rapObs_ip2.spn_innerObs (div_nonneg hC.le hw.le)
    (fun a ha ↦ ?_) hf n
  rw [div_mul_eq_mul_div, le_div_iff₀ hw, mul_comm]
  exact h ha j

theorem tensor_term_bound (n : ℕ) :
    ∃ m C, 0 < C ∧ ∀ ⦃f⦄, Rapid f → ∀ j,
      spn n (projectOne j f) * spn n (mode j) ≤
        C * spn m f * (weight j ^ (2*4))⁻¹ := by
  obtain ⟨m,C,hC,h⟩ := spn_projectOne n (2*4+(n+4+2))
  obtain ⟨D,hD,d⟩ := sys.spn_est n
  refine ⟨m, C*D, mul_pos hC hD, fun f hf j ↦ ?_⟩
  have hw := sys.pos j
  refine (mul_le_mul (h hf j) (d j) (spn_nonneg ..)
    ((spn_nonneg ..).trans (h hf j))).trans_eq ?_
  rw [pow_add]
  field_simp

/-! ## Extending two inputs -/

def term (B : Quartic) (c d : GravOsc) (j : J) (f : PairFn) : ℂ :=
  B (projectOne j f) (mode j) c d

def partialForm (B : Quartic) (c d : GravOsc) (f : PairFn) : ℂ :=
  ∑' j, term B c d j f

variable {B : Quartic} {a b c d : GravOsc} {f g : PairFn}

section Extension

variable (h : IsQuartic B)
include h

omit [SchAPI] [OscAPI] in
theorem obs₁ (hb : Rapid b) (hc : Rapid c) (hd : Rapid d) :
    CRapObs (fun a ↦ B a b c d) := by
  refine .of_bound (fun _ _ ha ha' ↦ h.add ha ha' hb hc hd)
    (fun z _ ha ↦ h.smul z ha hb hc hd) ?_
  obtain ⟨n,A,_,H⟩ := h.bound
  refine ⟨n, A * spn n b * spn n c * spn n d, fun a ha ↦ ?_⟩
  exact (H ha hb hc hd).trans_eq (by rarith)

theorem obs_term (hc : Rapid c) (hd : Rapid d) (j) :
    CRapObs (term B c d j) :=
  (obs₁ h (sys.rapid j) hc hd).comp (op_projectOne j)

theorem bound_partial :
    ∃ m n C, 0 < C ∧ ∀ ⦃c d f⦄, Rapid c → Rapid d → Rapid f →
      Summable (fun j ↦ term B c d j f) ∧
      ‖partialForm B c d f‖ ≤ C * spn n c * spn n d * spn m f := by
  obtain ⟨n,A,hA,H⟩ := h.bound
  obtain ⟨m,D,hD,e⟩ := tensor_term_bound n
  let w j := (weight j ^ (2*4))⁻¹
  refine ⟨m,n,max 1 ((A*D)*(∑' j, w j)), by positivity,
    fun c d f hc hd hf ↦ ?_⟩
  let cost := A * D * spn n c * spn n d * spn m f
  have hc0 := spn_nonneg n c
  have hd0 := spn_nonneg n d
  have hf0 := spn_nonneg m f
  have p (j) : ‖term B c d j f‖ ≤ cost * w j := by
    refine (H ((op_projectOne j).rapid hf) (sys.rapid j) hc hd).trans ?_
    rw [mul_assoc A]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (e hf j) hA.le) hc0) hd0).trans_eq (by
        unfold cost w; rarith)
  have s : Summable (fun j ↦ cost * w j) := sys.summable.mul_left _
  have sn := s.of_nonneg_of_le (fun _ ↦ norm_nonneg _) p
  refine ⟨sn.of_norm, (norm_tsum_le_tsum_norm sn).trans ((sn.tsum_le_tsum p s).trans ?_)⟩
  rw [tsum_mul_left]
  unfold cost
  rw [mul_right_comm, mul_right_comm _ (spn n d), mul_right_comm _ (spn n c)]
  gcongr
  exact le_max_right ..

theorem obs_partial (hc : Rapid c) (hd : Rapid d) :
    CRapObs (partialForm B c d) := by
  obtain ⟨m,n,C,_,H⟩ := bound_partial h
  refine .of_bound ?_ ?_ ⟨m, _, fun _ hf ↦ (H hc hd hf).2⟩
  · intro f g hf hg
    simp only [partialForm, (obs_term h hc hd _).add hf hg]
    exact (H hc hd hf).1.tsum_add (H hc hd hg).1
  · intro z f hf
    simp only [partialForm, (obs_term h hc hd _).csmul z hf, smul_eq_mul, tsum_mul_left]

theorem partial_tensor (ha : Rapid a) (hb : Rapid b) (hc : Rapid c) (hd : Rapid d) :
    partialForm B c d (tensor a b) = B a b c d := by
  rw [h.swap ha hb hc hd, ← (expansion (obs₁ h ha hc hd) hb).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  rw [term, projectOne_tensor, h.smul _ ha (sys.rapid j) hc hd,
    h.smul _ (sys.rapid j) ha hc hd, h.swap ha (sys.rapid j) hc hd]

theorem partial_sft (hc : Rapid c) (hd : Rapid d) (hf : Rapid f) :
    partialForm B (SFT c) (SFT d) (SFT f) = partialForm B c d f := by
  refine ((obs_partial h hc.sft hd.sft).comp tame_SFT.toCRapOp).toRapObs.ext_tensor
    (obs_partial h hc hd).toRapObs (fun a b ha hb ↦ ?_) hf
  change partialForm B _ _ (SFT (tensor a b)) = partialForm B _ _ (tensor a b)
  rw [SFT_tensor ha hb, partial_tensor h ha.sft hb.sft hc.sft hd.sft,
    partial_tensor h ha hb hc hd, h.sft ha hb hc hd]

end Extension

/-! ## Total oscillator energy -/

def radius (a : GravOsc) : GravOsc := fun x ↦ (pairing x x : ℂ) * a x

def momentDir : V 3 := arr3 (-2) 0 0

def rad2 : PairOp := PhaseMul.mul total momentDir

def kin (f : PairFn) : PairFn := iSFT (rad2 (SFT f))

def ham (f : PairFn) : PairFn := rad2 f + kin f

omit [OscAPI] in section

omit [SchAPI] in
theorem dotMoment (x) : tang x ⬝ᵥ momentDir = pairing x x := by
  change _ = x ⬝ᵥ x
  rw [dotProduct, Fin.sum_univ_three, tang_energy]
  simp only [momentDir, arr3_0, arr3_1, arr3_2]
  rarith

omit [SchAPI] in
theorem rad2_tensor (a b) :
    rad2 (tensor a b) = tensor (radius a) b + tensor a (radius b) := by
  funext C
  change ((total C ⬝ᵥ momentDir : ℝ) : ℂ) * (a C.1 * b C.2) = _
  rw [total, add_dotProduct, dotMoment, dotMoment, Complex.ofReal_add,
    add_mul, ← mul_assoc _ _ (b _), mul_left_comm _ (a _)]
  rfl

theorem op_rad2 : CRapOp rad2 :=
  PhaseMul.cRapOp_mul qua_total.temp _

theorem op_kin : CRapOp kin :=
  tame_iSFT.toCRapOp.comp (op_rad2.comp tame_SFT.toCRapOp)

theorem op_ham : CRapOp ham :=
  op_rad2.op_add op_kin

theorem rapid_radius (ha : Rapid a) : Rapid (radius a) := by
  have r : radius a = PhaseMul.mul tang momentDir a :=
    funext fun x ↦ by
      rw [radius, ← dotMoment]
      rfl
  rw [r]
  exact (PhaseMul.cRapOp_mul qua_tang.temp momentDir).rapid ha

theorem isft_tensor (ha : Rapid a) (hb : Rapid b) :
    iSFT (tensor a b) = tensor (iSFT a) (iSFT b) := by
  funext C
  rw [iSFT, SFT_tensor ha hb]
  rfl

theorem kin_tensor (ha : Rapid a) (hb : Rapid b) :
    kin (tensor a b) =
      tensor (iSFT (radius (SFT a))) b + tensor a (iSFT (radius (SFT b))) := by
  rw [kin, SFT_tensor ha hb, rad2_tensor,
    rapOp_iSFT.add (rapid_tensor (rapid_radius ha.sft) hb.sft)
      (rapid_tensor ha.sft (rapid_radius hb.sft)),
    isft_tensor (rapid_radius ha.sft) hb.sft, isft_tensor ha.sft (rapid_radius hb.sft),
    ha.iSFT_SFT, hb.iSFT_SFT]

theorem rad2_deriv {L : PairFn → ℂ} (hL : CRapObs L) (hf : Rapid f) :
    HasDerivAt (fun t : ℝ ↦ L (pairChirp (t • momentDir) f))
      (Complex.I * L (rad2 f)) 0 := by
  have hd := (PhaseMul.smooth_shift_obs qua_total.temp hf hL.toRapObs).differentiable (by simp)
  have ha := (hd _).hasFDerivAt.comp_hasDerivAt (0:ℝ) ((hasDerivAt_id' 0).smul_const momentDir)
  rw [PhaseMul.fderiv_shift_obs qua_total.temp hf hL.toRapObs, zero_smul, one_smul,
    PhaseMul.shift_zero, ← rad2, hL.csmul Complex.I (op_rad2.rapid hf)] at ha
  exact ha

end

theorem ham_tensor (ha : Rapid a) (hb : Rapid b) :
    ham (tensor a b) =
      tensor ((4:ℂ) • Grav.energy a) b + tensor a ((4:ℂ) • Grav.energy b) := by
  have e {a} (ha : Rapid a) :
      (4:ℂ) • Grav.energy a = radius a + iSFT (radius (SFT a)) := by
    rw [Grav.energy_eq ha, smul_smul, mul_inv_cancel₀ (by norm_num : (4:ℂ) ≠ 0),
      one_smul]
    rfl
  rw [ham, rad2_tensor, kin_tensor ha hb, e ha, e hb, tensor_add_left, tensor_add_right]
  abel

section Transfer

variable (h : IsQuartic B) (ha : Rapid a) (hb : Rapid b) (hc : Rapid c) (hd : Rapid d)

include h ha hb hc hd

theorem transfer_chirp (x) :
    partialForm B c d (pairChirp x (tensor a b)) =
      conj (partialForm B a b (pairChirp (-x) (tensor c d))) := by
  rw [pairChirp_tensor, pairChirp_tensor,
    partial_tensor h (rapid_chirp x ha) (rapid_chirp x hb) hc hd,
    partial_tensor h (rapid_chirp _ hc) (rapid_chirp _ hd) ha hb,
    ← h.chirp (-x) (rapid_chirp x ha) (rapid_chirp x hb) hc hd,
    chirp_neg_chirp, chirp_neg_chirp,
    h.herm ha hb (rapid_chirp _ hc) (rapid_chirp _ hd)]

theorem transfer_rad2 :
    partialForm B c d (rad2 (tensor a b)) =
      conj (partialForm B a b (rad2 (tensor c d))) := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  refine (rad2_deriv (obs_partial h hc hd) (rapid_tensor ha hb)).unique ?_
  simp only [transfer_chirp h ha hb hc hd, ← neg_smul]
  let G (t : ℝ) := partialForm B a b (pairChirp (t • momentDir) (tensor c d))
  let z := partialForm B a b (rad2 (tensor c d))
  change HasDerivAt (fun t ↦ conj (G (-t))) (Complex.I * conj z) 0
  have h1 : HasDerivAt G (Complex.I * z) (-0) := by
    rw [neg_zero]; exact rad2_deriv (obs_partial h ha hb) (rapid_tensor hc hd)
  have h2 : HasDerivAt (fun t ↦ G (-t)) (-(Complex.I * z)) 0 := by
    have r := h1.scomp 0 (hasDerivAt_id' _).neg
    rw [neg_one_smul] at r
    exact r
  have h3 : HasDerivAt (fun t ↦ conj (G (-t))) (conj (-(Complex.I * z))) 0 :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt _ h2
  simpa using h3

theorem transfer_kin :
    partialForm B c d (kin (tensor a b)) =
      conj (partialForm B a b (kin (tensor c d))) := by
  have r1 := op_rad2.rapid (rapid_tensor ha hb).sft
  have r2 := op_rad2.rapid (rapid_tensor hc hd).sft
  rw [← partial_sft h hc hd (op_kin.rapid (rapid_tensor ha hb)),
    ← partial_sft h ha hb (op_kin.rapid (rapid_tensor hc hd)),
    kin, kin, r1.SFT_iSFT, r2.SFT_iSFT, SFT_tensor ha hb, SFT_tensor hc hd]
  exact transfer_rad2 h ha.sft hb.sft hc.sft hd.sft

theorem transfer :
    partialForm B c d (ham (tensor a b)) =
      conj (partialForm B a b (ham (tensor c d))) := by
  have f := rapid_tensor ha hb
  have g := rapid_tensor hc hd
  rw [ham, ham, (obs_partial h hc hd).add (op_rad2.rapid f) (op_kin.rapid f),
    (obs_partial h ha hb).add (op_rad2.rapid g) (op_kin.rapid g), map_add,
    transfer_rad2 h ha hb hc hd, transfer_kin h ha hb hc hd]

end Transfer

/-! ## Pair modes -/

abbrev Index := J × J

def basis (i : Index) : PairFn := tensor (mode i.1) (mode i.2)

def freq (i : Index) : ℝ := 2 * (weight i.1 + 1) + 2 * (weight i.2 + 1)

theorem rapid_basis (i) : Rapid (basis i) :=
  rapid_tensor (sys.rapid _) (sys.rapid _)

theorem eigen (i) : ham (basis i) = (freq i : ℂ) • basis i := by
  have e (j) : (4:ℂ) • Grav.energy (mode j) = (2*((weight j : ℂ)+1)) • mode j := by
    rw [mode, Grav.energy_circular, smul_smul]
    unfold weight Osc.weight
    push_cast
    congr 1; ring
  rw [basis, ham_tensor (sys.rapid _) (sys.rapid _), e, e,
    tensor_smul_left, tensor_smul_right, ← add_smul, freq]
  push_cast
  rfl

omit [SchAPI] in
theorem ip_basis (i j) : ip2 (basis i) (basis j) = if i = j then 1 else 0 := by
  rw [basis, basis, ip2_tensor_tensor, sys.ip, sys.ip]
  rcases i with ⟨a,b⟩; rcases j with ⟨c,d⟩
  by_cases e : a = c <;> simp [e]

omit [SchAPI] in section

theorem weight_le (i) :
    weight i.1 ≤ freq i ∧ weight i.2 ≤ freq i := by
  constructor <;> unfold freq <;> rarith [sys.pos i.1, sys.pos i.2]

theorem pos (i) : 0 < freq i := (sys.pos _).trans_le (weight_le i).1

theorem weight_sq (i) : weight i.1 * weight i.2 ≤ freq i ^ 2 := by
  rw [sq]; exact mul_le_mul (weight_le i).1 (weight_le i).2 (sys.pos _).le (pos i).le

theorem summable : Summable (fun i ↦ (freq i ^ 16)⁻¹) := by
  let w j := (weight j ^ (2*4))⁻¹
  have hw : 0 ≤ w := fun j ↦ inv_nonneg.mpr (pow_nonneg (sys.pos j).le _)
  refine (sys.summable.mul_of_nonneg sys.summable hw hw).of_nonneg_of_le
    (fun i ↦ inv_nonneg.mpr (pow_nonneg (pos i).le _)) (fun i ↦ ?_)
  have h : 0 < weight i.1 * weight i.2 := mul_pos (sys.pos _) (sys.pos _)
  rw [← mul_inv, ← mul_pow, show (16:ℕ)=2*(2*4) from rfl, pow_mul]
  exact inv_anti₀ (pow_pos h _) (pow_le_pow_left₀ h.le (weight_sq i) _)

theorem spn_prod (n : ℕ) : ∃ k C, 0 < C ∧ ∀ i : Index,
    spn n (mode i.1) * spn n (mode i.2) ≤ C * freq i ^ k := by
  obtain ⟨A,hA,h⟩ := sys.spn_est n
  refine ⟨2*(n+4+2), A*A, mul_pos hA hA, fun i ↦ ?_⟩
  refine (mul_le_mul (h i.1) (h i.2) (spn_nonneg ..)
    ((spn_nonneg ..).trans (h i.1))).trans ?_
  rw [mul_mul_mul_comm, ← mul_pow, pow_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (sys.pos _).le (sys.pos _).le) (weight_sq i) _)
    (mul_nonneg hA.le hA.le)

end

theorem spn_basis (n : ℕ) : ∃ k C, 0 < C ∧ ∀ i, spn n (basis i) ≤ C * freq i ^ k := by
  obtain ⟨k,C,hC,h⟩ := spn_prod n
  refine ⟨k, 2^n * C, by positivity, fun i ↦ (spn_tensor (sys.rapid _) (sys.rapid _) n).trans ?_⟩
  rw [mul_assoc, mul_assoc _ C]
  exact mul_le_mul_of_nonneg_left (h i) (by positivity)

/-! ## Spectral decay -/

def coeff (B : Quartic) (i : Index) : PairFn → ℂ :=
  partialForm B (mode i.1) (mode i.2)

variable (h : IsQuartic B)
include h

theorem obs_coeff (i : Index) : CRapObs (coeff B i) :=
  obs_partial h (sys.rapid _) (sys.rapid _)

theorem coeff_tensor (i) (ha : Rapid a) (hb : Rapid b) :
    coeff B i (tensor a b) = conj (partialForm B a b (basis i)) := by
  rw [coeff, basis, partial_tensor h ha hb (sys.rapid _) (sys.rapid _),
    partial_tensor h (sys.rapid _) (sys.rapid _) ha hb]
  exact h.herm ha hb (sys.rapid _) (sys.rapid _)

theorem coeff_ham (i) (hf : Rapid f) :
    coeff B i (ham f) = (freq i : ℂ) * coeff B i f := by
  have o := obs_coeff h i
  refine (o.comp op_ham).toRapObs.ext_tensor
    (o.op_smul (freq i)).toRapObs (fun a b ha hb ↦ ?_) hf
  change partialForm B _ _ (ham (tensor a b)) =
    (freq i : ℂ) * coeff B i (tensor a b)
  rw [coeff_tensor h i ha hb, transfer h ha hb (sys.rapid _) (sys.rapid _),
    ← basis, eigen, (obs_partial h ha hb).csmul _ (rapid_basis i),
    smul_eq_mul, map_mul, Complex.conj_ofReal]

theorem coeff_bound :
    ∃ k m C, 0 < C ∧ ∀ ⦃f⦄, Rapid f → ∀ i,
      ‖coeff B i f‖ ≤ C * freq i ^ k * spn m f := by
  obtain ⟨m,n,D,hD,H⟩ := bound_partial h
  obtain ⟨k,A,hA,e⟩ := spn_prod n
  refine ⟨k,m,D*A,mul_pos hD hA, fun f hf i ↦
    (H (sys.rapid i.1) (sys.rapid i.2) hf).2.trans ?_⟩
  rw [mul_assoc D, mul_assoc D A]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (e i) hD.le) (spn_nonneg ..)

omit h [OscAPI] in
theorem op_iter (p : ℕ) : CRapOp (ham^[p]) := by
  induction p with
  | zero => exact ⟨rapOp_id, fun _ _ _ ↦ rfl⟩
  | succ p ih => exact ih.comp op_ham

theorem norm_coeff_iter (i) (p : ℕ) (hf : Rapid f) :
    ‖coeff B i (ham^[p] f)‖ = freq i ^ p * ‖coeff B i f‖ := by
  induction p with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ p ih =>
    rw [iterate_succ_apply', coeff_ham h i ((op_iter _).rapid hf),
      norm_mul, Complex.norm_of_nonneg (pos i).le, ih, pow_succ', mul_assoc]

theorem coeff_decay (n : ℕ) :
    ∃ l C, 0 < C ∧ ∀ ⦃f⦄, Rapid f → ∀ i,
      ‖coeff B i f‖ * freq i ^ n ≤ C * spn l f := by
  obtain ⟨k,m,D,hD,H⟩ := coeff_bound h
  obtain ⟨l,A,hA,e⟩ := (op_iter (k+n)).bound m
  refine ⟨l,D*A,mul_pos hD hA,fun f hf i ↦ ?_⟩
  have r := H ((op_iter (k+n)).rapid hf) i
  rw [norm_coeff_iter h i _ hf, pow_add, mul_assoc, mul_comm D, mul_assoc] at r
  rw [mul_comm, mul_assoc]
  exact (le_of_mul_le_mul_left r (pow_pos (pos i) _)).trans
    (mul_le_mul_of_nonneg_left (e hf) hD.le)

/-! ## Synthesis and conclusion -/

def summand (B : Quartic) (f : PairFn) (i : Index) : PairFn :=
  coeff B i f • basis i

def operator (B : Quartic) (f : PairFn) : PairFn :=
  fun C ↦ ∑' i, summand B f i C

theorem estimate (n : ℕ) :
    ∃ l C, ∀ ⦃f⦄, Rapid f → ∀ i,
      spn n (summand B f i) ≤ C * spn l f * (freq i ^ 16)⁻¹ := by
  obtain ⟨k,A,hA,u⟩ := spn_basis n
  obtain ⟨l,D,_,v⟩ := coeff_decay h (k+16)
  refine ⟨l,A*D, fun f hf i ↦ ?_⟩
  rw [summand, (rapid_basis i).spn_smul]
  refine (mul_le_mul_of_nonneg_left (u i) (norm_nonneg _)).trans ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (pos i) _), mul_left_comm _ A,
    mul_assoc, mul_assoc, ← pow_add, mul_assoc A D]
  exact mul_le_mul_of_nonneg_left (v hf i) hA.le

theorem rapSum (hf : Rapid f) : RapSum (summand B f) where
  rapid i := (rapid_basis i).smul _
  spn_sum n := by
    obtain ⟨_,_,e⟩ := estimate h n
    exact (summable.mul_left _).of_nonneg_of_le (fun _ ↦ spn_nonneg ..) (e hf)

theorem cr_operator : CRapOp (operator B) := by
  have s ⦃f⦄ (hf : Rapid f) (x) : Summable (fun i ↦ summand B f i x) :=
    ((rapObs_eval x).hasSum (rapSum h hf)).summable
  refine .of_bound (fun _ hf ↦ (rapSum h hf).rapid_tsum) ?_ ?_ (fun n ↦ ?_)
  · intro f g hf hg
    funext x
    rw [Pi.add_apply, operator, operator, operator, ← (s hf x).tsum_add (s hg x)]
    simp only [summand, (obs_coeff h _).add hf hg, add_smul, Pi.add_apply]
  · intro z f hf
    funext x
    rw [Pi.smul_apply, smul_eq_mul, operator, operator, ← tsum_mul_left]
    simp only [summand, (obs_coeff h _).csmul z hf, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · obtain ⟨l,C,e⟩ := estimate h n
    refine ⟨l, C * ∑' i, (freq i ^ 16)⁻¹, fun f hf ↦ ((rapSum h hf).spn_tsum n).trans ?_⟩
    rw [mul_right_comm C, ← tsum_mul_left]
    exact ((rapSum h hf).spn_sum n).tsum_le_tsum (e hf) (summable.mul_left _)

theorem ip_operator (hf : Rapid f) (i) :
    ip2 (basis i) (operator B f) = coeff B i f := by
  have s := (rapid_basis i).rapObs_ip2.hasSum (rapSum h hf)
  refine s.tsum_eq.symm.trans ?_
  simp [summand, ip2_smul_right, ip_basis]

theorem form_operator (ha : Rapid a) (hb : Rapid b) (hg : Rapid g) :
    ip2 (operator B (tensor a b)) g = partialForm B a b g := by
  have r := rapid_tensor ha hb
  refine ext_pair (cRapObs_ip2 ((cr_operator h).rapid r)) (obs_partial h ha hb)
    (fun i j ↦ ?_) hg
  change ip2 _ (basis (i,j)) = _
  rw [← ip2_conj, ip_operator h r, coeff_tensor h _ ha hb,
    starRingEnd_self_apply]
  rfl

theorem represents_operator : Represents (operator B) B := by
  intro a b c d ha hb hc hd
  rw [quartic, form, ← ip2_conj, form_operator h ha hb (rapid_tensor hc hd),
    partial_tensor h hc hd ha hb]
  exact h.herm ha hb hc hd

omit h in
theorem theory : KernelAPI where
  represents h := by
    have c := cr_operator h
    have r := represents_operator h
    exact ⟨_, r, c.isPairOp r h, c.hermitian_of_quartic r h⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tree.Reconstruct.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Reconstruct
