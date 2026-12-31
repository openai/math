module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APICoreOperators

/-!
# Projecting one and two legs

Work over one- and two-particle Schwartz spaces. See `Modes`, `Form`, `Operators`.
We collect properties of the chirality (phase charge) projections; the proofs
use `[SchAPI]`. Each projection is orthogonal, commutes with Fourier and chirps,
and is bounded without derivative loss.

* `Grav.proj` on one particle, projecting to `chiral`, and `Grav.State` lemmas.
* `Tree.projectAs` on two particles, `projectCh` for the main charge,
  and `project` additionally symmetrizing.
* `tensor` lemmas, projector as pair operator, symmetries and chirps.
* `wallPol`: plane-wave integral of the positive-frequency wall polarization,
  and some properties. This sees only the chiral projection of its oscillator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Matrix Function Filter MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate Real
open scoped FastInstances FastInstances.Elementwise CartVolume

sb_fix_matrix

open scoped Tree.FastComplex

attribute [local irreducible] spn

/-! ## Fourier coefficients of constants -/

namespace Tree

theorem integral_cis_int_mul (n : ℤ) :
    ∫ t, cis (n * t) ∂angle = if n = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have hp : Periodic (fun t ↦ cis (n * t)) (2 * π) := by
      simp_rw [cis_int_mul]; exact fun t ↦ by dsimp only; rw [periodic_cis t]
    have he := integral_angle_add hp (π / n)
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
    simp_rw [mul_add, mul_div_cancel₀ _ hn, cis_add, cis_pi, mul_neg_one,
      integral_neg] at he
    exact neg_eq_self.mp he

theorem integral_cis_zpow (n : ℤ) :
    ∫ t, cis t ^ n ∂angle = if n = 0 then 1 else 0 := by
  simp_rw [← cis_int_mul]; exact integral_cis_int_mul n

theorem integral_character (k : Charges) :
    ∫ t, character k t ∂angles = if k = 0 then 1 else 0 := by
  simp_rw [character_eq, angles]
  rw [integral_prod_mul (fun t ↦ cis t ^ k.1) (fun t ↦ cis t ^ k.2),
    integral_cis_zpow, integral_cis_zpow]
  by_cases h : k = 0
  · simp [h]
  rw [ite_eq_right h]
  split_ifs with ha hb
  · exact (h (Prod.ext ha hb)).elim
  all_goals simp

open Spin

theorem ortho_phase (t : ℝ) : Ortho (phase t) :=
  ⟨lin_phase t, fun _ _ ↦ dot_phase ..⟩

theorem ortho_phases (t : ℝ × ℝ) : Ortho (phases t) :=
  ⟨lin_phases t, pairing_phases t⟩

theorem ortho_mirror (s : Bool) : Ortho (mirror s) :=
  ⟨lin_mirror s, fun _ _ ↦ dot_mirror ..⟩

theorem ortho_flips (s : Signs) : Ortho (flips s) :=
  (ortho_mirror _).prod (ortho_mirror _)

theorem ortho_quadFlips (s : Branch) : Ortho (quadFlips s) :=
  (ortho_flips _).prod (ortho_flips _)

end Tree

/-! ## One leg -/

namespace Grav

open ADS.Tree hiding twist
open Spin

def twist (t : ℝ) (a : GravOsc) : GravOsc :=
  fun z ↦ cis t ^ 4 * a (phase t z)

section

variable (t u : ℝ) (a : GravOsc)

theorem twist_zero : twist 0 a = a := by
  funext z; simp [twist, phase_zero]

theorem twist_add : twist (t + u) a = twist t (twist u a) := by
  funext z
  simp only [twist, cis_add, mul_pow, mul_assoc]
  rw [add_comm, phase_add]

theorem cis_pow_four :
    cis t ^ 4 = Complex.exp (4 * Complex.I * t) := by
  rw [cis, ← Complex.exp_nat_mul]
  norm_num
  rw [mul_assoc]

theorem cis_neg_pow_four :
    (cis t ^ 4)⁻¹ = Complex.exp (-4 * Complex.I * t) := by
  rw [cis_pow_four, neg_mul, neg_mul, Complex.exp_neg]

theorem chiral_iff_twist :
    chiral a ↔ ∀ t, twist t a = a := by
  simp only [chiral, funext_iff, twist, ← cis_neg_pow_four]
  exact forall₂_congr fun t _ ↦ eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 4 (cis_ne_zero t))

theorem periodic_twist : Periodic (fun t ↦ twist t a) (2 * π) := by
  intro s; funext z
  simp only [twist]
  rw [periodic_cis s, show phase _ z = _ from periodic_phase z s]

theorem periodic_twist_apply (z : V 4) : Periodic (fun t ↦ twist t a z) (2 * π) :=
  fun t ↦ congrFun (periodic_twist a t) z

theorem proj_apply_angle (z : V 4) :
    proj a z = ∫ t, twist t a z ∂angle := by
  rw [integral_angle_zero (periodic_twist_apply a z),
    intervalIntegral.integral_of_le (by positivity)]
  simp only [twist, cis_pow_four, proj, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem proj_twist : proj (twist t a) = proj a := by
  funext z
  simp only [proj_apply_angle, ← twist_add]
  exact integral_angle_add (periodic_twist_apply a z) t

theorem twist_proj : twist t (proj a) = proj a := by
  funext z
  change cis t ^ 4 * proj a _ = _
  rw [proj_apply_angle, proj_apply_angle, ← integral_const_mul]
  change ∫ s, twist t (twist s a) z ∂angle = _
  simp_rw [← twist_add, add_comm t]
  exact integral_angle_add (periodic_twist_apply a z) t

theorem chiral_proj : chiral (proj a) :=
  (chiral_iff_twist _).mpr fun t ↦ twist_proj t a

end

variable {a b : GravOsc}

theorem continuous_twist (ha : Continuous a) (z : V 4) :
    Continuous (fun t ↦ twist t a z) :=
  (continuous_cis.pow 4).mul (ha.comp (continuous_phase.comp
    (continuous_id.prodMk continuous_const)))

theorem twirl_proj : Twirl angle twist proj where
  repr t := ⟨_, _, by simp, ortho_phase t, rfl⟩
  add := twist_add
  cont _ hf := continuous_twist hf
  avg := proj_apply_angle
  shift _ _ t z := integral_angle_add (periodic_twist_apply _ z) t

namespace chiral

theorem twist_eq (ha : chiral a) (t) : twist t a = a :=
  (chiral_iff_twist _).mp ha t

theorem proj_eq (ha : chiral a) : proj a = a :=
  twirl_proj.eq_of_fixed ha.twist_eq

theorem even (ha : chiral a) (z) : a (-z) = a z := by
  have h := congrFun (ha.twist_eq π) z
  simpa [twist, phase_pi, show (-1:ℂ) ^ 4 = 1 by norm_num] using h

protected theorem zero : chiral 0 := fun _ _ ↦ by simp

protected theorem add (ha : chiral a) (hb : chiral b) : chiral (a+b) := by
  intro t z; simp only [Pi.add_apply, ha t, hb t, mul_add]

protected theorem neg (ha : chiral a) : chiral (-a) := by
  intro t z; simp only [Pi.neg_apply, ha t, mul_neg]

protected theorem sub (ha : chiral a) (hb : chiral b) : chiral (a-b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

protected theorem csmul (ha : chiral a) (c : ℂ) : chiral (c • a) := by
  intro t z; rw [Pi.smul_apply, ha t, smul_eq_mul, mul_left_comm]; rfl

protected theorem smul (ha : chiral a) (r : ℝ) : chiral (r • a) := by
  simpa only [Complex.coe_smul] using ha.csmul r

end chiral

theorem chiral_iff_proj : chiral a ↔ proj a = a :=
  ⟨fun h ↦ h.proj_eq, fun h ↦ by rw [← h]; exact chiral_proj _⟩

theorem proj_proj (a) : proj (proj a) = proj a :=
  (chiral_proj _).proj_eq

theorem chiral_sum {ι : Type*} {f : ι → GravOsc} {s : Finset ι}
    (h : ∀ i ∈ s, chiral (f i)) :
    chiral (∑ i ∈ s, f i) := by
  intro t z
  rw [Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ h i hi t z

namespace State

theorem proj_eq (ha : State a) : proj a = a := ha.chiral.proj_eq

protected theorem zero : State 0 := ⟨rapid_zero, .zero⟩

protected theorem add (ha : State a) (hb : State b) : State (a+b) :=
  ⟨ha.rapid.add hb.rapid, ha.chiral.add hb.chiral⟩

protected theorem neg (ha : State a) : State (-a) :=
  ⟨ha.rapid.neg, ha.chiral.neg⟩

protected theorem sub (ha : State a) (hb : State b) : State (a-b) :=
  ⟨ha.rapid.sub hb.rapid, ha.chiral.sub hb.chiral⟩

protected theorem smul (ha : State a) (r : ℝ) : State (r • a) :=
  ⟨ha.rapid.smul r, ha.chiral.smul r⟩

protected theorem csmul (ha : State a) (c : ℂ) : State (c • a) :=
  ⟨ha.rapid.smul c, ha.chiral.csmul c⟩

end State

theorem state_sum {ι : Type*} {f : ι → GravOsc} {s : Finset ι}
    (h : ∀ i ∈ s, State (f i)) :
    State (∑ i ∈ s, f i) :=
  ⟨rapid_sum (fun i hi ↦ (h i hi).rapid), chiral_sum (fun i hi ↦ (h i hi).chiral)⟩

theorem chiral_lim {ι : Type*} {f : ι → GravOsc} {l : Filter ι} [l.NeBot]
    (h : ∀ z, Tendsto (fun i ↦ f i z) l (𝓝 (a z)))
    (hf : ∀ᶠ i in l, chiral (f i)) :
    chiral a := by
  intro t z
  exact tendsto_nhds_unique_of_eventuallyEq (h _) ((h z).const_mul _) <|
    hf.mono fun _ hi ↦ hi t z

theorem state_lim {ι : Type*} {f : ι → GravOsc} {l : Filter ι} [l.NeBot]
    (h : RapLim f l a) (hf : ∀ᶠ i in l, chiral (f i)) : State a :=
  ⟨h.rapid, chiral_lim h.tendsto_apply hf⟩

theorem ip2_twist (t a b) :
    ip2 (twist t a) (twist t b) = ip2 a b :=
  twirl_proj.unitary ..

theorem proj_csmul (c : ℂ) (a) : proj (c • a) = c • proj a := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul, proj_apply_angle, proj_apply_angle, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_left_comm _ c _)

/-- Project a phase eigenstate. -/
theorem proj_phase (k : ℤ)
    (h : ∀ t z, a (phase t z) = Complex.exp (-(k:ℂ) * Complex.I * t) * a z) :
    proj a = if k = 4 then a else 0 := by
  funext z
  have he (t) : twist t a z = cis (((4 - k : ℤ) : ℝ) * t) * a z := by
    rw [twist, h, cis_pow_four, ← mul_assoc, ← Complex.exp_add, cis]
    congr 2
    push_cast; ring
  rw [proj_apply_angle]
  simp_rw [he, integral_mul_const, integral_cis_int_mul]
  simp only [show 4 - k = 0 ↔ k = 4 by omega]
  split_ifs <;> simp

variable [SchAPI]

theorem uTame_twist : UTame 0 twist := twirl_proj.uTame

theorem rapid_twist (t) (ha : Rapid a) : Rapid (twist t a) :=
  uTame_twist.rapid t ha

theorem rapInt_twist (ha : Rapid a) :
    RapInt (fun t ↦ twist t a) angle := twirl_proj.rapInt ha

theorem tame_proj : TameOp 0 proj := twirl_proj.tame

theorem rapid_proj (ha : Rapid a) : Rapid (proj a) :=
  tame_proj.rapid ha

theorem state_proj (ha : Rapid a) : State (proj a) :=
  ⟨rapid_proj ha, chiral_proj _⟩

theorem spn_proj (ha : Rapid a) (n : ℕ) :
    spn n (proj a) ≤ orthoCost (V 4) n * spn n a :=
  twirl_proj.spn_le ha n

theorem ip2_proj (ha : Rapid a) (hb : Rapid b) :
    ip2 (proj a) b = ip2 a (proj b) :=
  twirl_proj.ip_eq ha hb

theorem ip2_proj_proj (ha : Rapid a) (hb : Rapid b) :
    ip2 (proj a) (proj b) = ip2 (proj a) b :=
  twirl_proj.ip_proj ha hb

theorem norm2_proj (ha : Rapid a) : norm2 (proj a) ≤ norm2 a :=
  norm2_le_of_ip (rapid_proj ha) ha (ip2_proj_proj ha ha)

theorem proj_SFT (ha : Rapid a) : proj (SFT a) = SFT (proj a) :=
  twirl_proj.sft ha

theorem SFT_twist (t a) : SFT (twist t a) = twist t (SFT a) :=
  twirl_proj.sft_each t a

theorem chiral.sft (ha : chiral a) : chiral (SFT a) :=
  (chiral_iff_twist _).mpr fun t ↦ by rw [← SFT_twist, ha.twist_eq]

theorem State.sft (ha : State a) : State (SFT a) :=
  ⟨rapOp_SFT.rapid ha.rapid, ha.chiral.sft⟩

theorem chiral.iSFT_eq (ha : chiral a) : iSFT a = SFT a :=
  funext ha.sft.even

theorem State.SFT_SFT (ha : State a) : SFT (SFT a) = a := by
  rw [ha.rapid.SFT_SFT]
  exact funext ha.chiral.even

theorem rapAt_twist (ha : Rapid a) (t) :
    RapAt (fun u ↦ twist u a) t :=
  rapAt_mul
    (rapAt_pre (RapAt.const ha t) lin_phase (fun _ ↦
      contDiff_phase.comp (contDiff_id.prodMk contDiff_const)) (ortho_phase t).injective)
    (contDiff_cis.pow 4)

end Grav

/-! ## Pair projections -/

namespace Tree

section

variable (k l : Charges) (t u : ℝ × ℝ) (f : PairFn)

theorem twist_zero : twist k 0 f = f := by
  funext C; simp [twist]

theorem twist_add : twist k (t + u) f = twist k t (twist k u f) := by
  funext C
  simp only [twist, character_add, mul_assoc]
  rw [add_comm, phases_add]

theorem biPeriodic_twist (C) : BiPeriodic (fun t ↦ twist k t f C) :=
  (biPeriodic_character k).post₂ (biPeriodic_phases C) (fun z D ↦ z * f D)

theorem twist_exchange :
    twist k t (exchange f) = exchange (twist k.swap t.swap f) := by
  funext C
  simp only [twist, exchange, phases_swap, character_swap, Prod.swap_swap]

theorem projectAs_exchange :
    projectAs k (exchange f) = exchange (projectAs k.swap f) := by
  funext C
  simp only [projectAs, twist_exchange]
  exact integral_angles_swap (fun t ↦ twist k.swap t f C.swap)

theorem twist_flips (s : Signs) :
    twist k t (fun C ↦ f (flips s C)) =
      fun C ↦ twist (signsAct s k) (signsAct s t) f (flips s C) := by
  funext C
  simp only [twist, character_signsAct, signsAct_signsAct, flips_phases]

theorem twist_csmul (c : ℂ) :
    twist k t (c • f) = c • twist k t f :=
  funext fun _ ↦ mul_left_comm _ c _

theorem projectAs_csmul (c : ℂ) :
    projectAs k (c • f) = c • projectAs k f := by
  funext C; simp only [projectAs, twist_csmul, Pi.smul_apply, smul_eq_mul, integral_const_mul]

theorem twist_change :
    twist k t f = character (k - l) t • twist l t f := by
  funext C
  simp only [twist, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← add_character, sub_add_cancel]

theorem charged_iff :
    Charged k f ↔ ∀ t C, f (phases t C) = conj (character k t) * f C := by
  simp only [Charged, funext_iff, twist, conj_character, ← inv_character]
  exact forall₂_congr fun t _ ↦
    (eq_inv_mul_iff_mul_eq₀ (character_ne_zero k t)).symm

end

section

variable (k : Charges) {f g : PairFn}

theorem continuous_twist (hf : Continuous f) (C) :
    Continuous (fun t ↦ twist k t f C) :=
  (continuous_character k).mul
    (hf.comp (continuous_phases.comp (continuous_id.prodMk continuous_const)))

theorem twirl_projectAs : Twirl angles (twist k) (projectAs k) where
  repr t := ⟨_, _, norm_character k t, ortho_phases t, rfl⟩
  add := twist_add k
  cont _ hf := continuous_twist k hf
  avg _ _ := rfl
  shift _ hf u C := integral_angles_add (continuous_twist k hf C)
    (biPeriodic_twist ..) u

theorem projectAs_twist (hf : Continuous f) (t) :
    projectAs k (twist k t f) = projectAs k f :=
  (twirl_projectAs k).invariant hf t

theorem charged_projectAs (hf : Continuous f) :
    Charged k (projectAs k f) :=
  (twirl_projectAs k).fixed hf

theorem ip2_twist (t f g) :
    ip2 (twist k t f) (twist k t g) = ip2 f g :=
  (twirl_projectAs k).unitary t f g

theorem projectAs_flips (hf : Continuous f) (s : Signs) :
    projectAs k (fun C ↦ f (flips s C)) =
      fun C ↦ projectAs (signsAct s k) f (flips s C) := by
  funext C
  simp only [projectAs, twist_flips]
  exact integral_angles_signsAct s (continuous_twist _ hf _)

namespace Charged

variable {k}

theorem phases_eq (h : Charged k f) (t C) :
    f (phases t C) = conj (character k t) * f C :=
  (charged_iff ..).mp h t C

theorem projectAs_eq (h : Charged k f) : projectAs k f = f :=
  (twirl_projectAs k).eq_of_fixed h

theorem projectAs_eq_zero {l : Charges} (h : Charged k f) (hne : l ≠ k) :
    projectAs l f = 0 := by
  funext C
  simp only [projectAs]
  have he (t) : twist l t f C = character (l - k) t * f C := by
    rw [twist_change l k, h t]
    rfl
  simp_rw [he, integral_mul_const, integral_character, ite_eq_right (sub_ne_zero.mpr hne),
    zero_mul, Pi.zero_apply]

protected theorem add (hf : Charged k f) (hg : Charged k g) :
    Charged k (f+g) := by
  intro t
  funext C
  simp only [twist, Pi.add_apply, mul_add]
  exact congrArg₂ _ (congrFun (hf t) C) (congrFun (hg t) C)

protected theorem csmul (hf : Charged k f) (c : ℂ) : Charged k (c • f) :=
  fun t ↦ by rw [twist_csmul, hf t]

protected theorem exchange (hf : Charged k f) : Charged k.swap (exchange f) :=
  fun t ↦ by rw [twist_exchange, Prod.swap_swap, hf _]

protected theorem flips (hf : Charged k f) (s : Signs) :
    Charged (signsAct s k) (fun C ↦ f (flips s C)) :=
  fun t ↦ by rw [twist_flips, signsAct_signsAct, hf _]

end Charged

theorem projectAs_projectAs (hf : Continuous f) :
    projectAs k (projectAs k f) = projectAs k f :=
  (charged_projectAs k hf).projectAs_eq

variable [SchAPI]

theorem uTame_twist : UTame 0 (twist k) := (twirl_projectAs k).uTame

theorem rapid_twist (hf : Rapid f) (t) : Rapid (twist k t f) :=
  (uTame_twist k).rapid t hf

theorem rapInt_twist (hf : Rapid f) :
    RapInt (fun t ↦ twist k t f) angles :=
  (twirl_projectAs k).rapInt hf

theorem rapAt_twist (hf : Rapid f) (t) :
    RapAt (fun u ↦ twist k u f) t :=
  rapAt_mul
    (rapAt_pre (RapAt.const hf t) lin_phases (fun _ ↦
      contDiff_phases.comp (contDiff_id.prodMk contDiff_const)) (ortho_phases t).injective)
    (contDiff_character k)

theorem tame_projectAs : TameOp 0 (projectAs k) :=
  (twirl_projectAs k).tame

theorem rapid_projectAs (hf : Rapid f) : Rapid (projectAs k f) :=
  (tame_projectAs k).rapid hf

theorem spn_projectAs (hf : Rapid f) (n) :
    spn n (projectAs k f) ≤ orthoCost Pr n * spn n f :=
  (twirl_projectAs k).spn_le hf n

theorem uTame_projectAs : UTame 0 projectAs :=
  ⟨fun k ↦ (tame_projectAs k).toCRapOp,
    fun n ↦ ⟨_, orthoCost_pos Pr n, fun k _ hf ↦ spn_projectAs k hf n⟩⟩

theorem projectAs_SFT (hf : Rapid f) :
    projectAs k (SFT f) = SFT (projectAs k f) :=
  (twirl_projectAs k).sft hf

theorem ip2_projectAs (hf : Rapid f) (hg : Rapid g) :
    ip2 (projectAs k f) g = ip2 f (projectAs k g) :=
  (twirl_projectAs k).ip_eq hf hg

theorem norm2_projectAs (hf : Rapid f) : norm2 (projectAs k f) ≤ norm2 f :=
  norm2_le_of_ip (rapid_projectAs k hf) hf ((twirl_projectAs k).ip_proj hf hf)

theorem SFT_twist (t f) : SFT (twist k t f) = twist k t (SFT f) :=
  (twirl_projectAs k).sft_each t f

theorem Charged.sft {k} (hf : Charged k f) : Charged k (SFT f) :=
  fun t ↦ by rw [← SFT_twist, hf t]

end

/-! ## Exchange -/

section

variable (f g : PairFn)

@[simp] theorem exchange_exchange : exchange (exchange f) = f := rfl

theorem SFT_exchange : SFT (exchange f) = exchange (SFT f) :=
  Ortho.swap.SFT_comp f

theorem ip2_exchange : ip2 (exchange f) g = ip2 f (exchange g) :=
  Ortho.swap.ip2_comp f (exchange g)

theorem exchange_symmetrize : exchange (symmetrize f) = symmetrize f := by
  funext C
  change (2⁻¹ : ℂ) * (f C.swap + f C) = (2⁻¹ : ℂ) * (f C + f C.swap)
  rw [add_comm]

theorem symmetrize_exchange : symmetrize (exchange f) = symmetrize f :=
  exchange_symmetrize f

theorem symmetrize_eq (h : exchange f = f) : symmetrize f = f := by
  rw [symmetrize, h, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem symmetrize_symmetrize : symmetrize (symmetrize f) = symmetrize f :=
  symmetrize_eq _ (exchange_symmetrize f)

variable [SchAPI] {f g}

theorem tame_exchange : TameOp 0 exchange := tame_swap

theorem rapid_exchange (hf : Rapid f) : Rapid (exchange f) :=
  tame_exchange.rapid hf

theorem tame_symmetrize : TameOp 0 symmetrize :=
  (tame_id.op_add tame_exchange).op_smul 2⁻¹

theorem rapid_symmetrize (hf : Rapid f) : Rapid (symmetrize f) :=
  tame_symmetrize.rapid hf

theorem spn_symmetrize (hf : Rapid f) (n) : spn n (symmetrize f) ≤ spn n f := by
  rw [symmetrize, (hf.add (rapid_exchange hf)).spn_smul, norm_inv, Complex.norm_ofNat,
    inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 2), two_mul]
  exact (hf.spn_add (rapid_exchange hf) n).trans
    (add_le_add le_rfl (hf.spn_swap n).le)

theorem ip2_symmetrize (hf : Rapid f) (hg : Rapid g) :
    ip2 (symmetrize f) g = ip2 f (symmetrize g) := by
  rw [symmetrize, symmetrize, ip2_smul_left, ip2_smul_right, map_inv₀, map_ofNat,
    hf.ip2_add_left (rapid_exchange hf) hg, hf.ip2_add_right hg (rapid_exchange hg),
    ip2_exchange]

theorem symmetrize_comm {T : PairOp} (hT : CRapOp T) (hf : Rapid f)
    (hc : T (exchange f) = exchange (T f)) :
    symmetrize (T f) = T (symmetrize f) := by
  rw [symmetrize, symmetrize, hT.csmul _ (hf.add (rapid_exchange hf)),
    hT.add hf (rapid_exchange hf), hc]

theorem symmetrize_SFT (hf : Rapid f) :
    symmetrize (SFT f) = SFT (symmetrize f) :=
  symmetrize_comm tame_SFT.toCRapOp hf (SFT_exchange f)

end

/-! ## Chiral and symmetric pairs -/

section

variable {f g : PairFn}

theorem projectCh_exchange (f) :
    projectCh (exchange f) = exchange (projectCh f) :=
  projectAs_exchange weights f

theorem charged_projectCh (hf : Continuous f) : Charged weights (projectCh f) :=
  charged_projectAs weights hf

theorem Charged.projectCh_eq (h : Charged weights f) : projectCh f = f :=
  h.projectAs_eq

theorem projectCh_projectCh (hf : Continuous f) :
    projectCh (projectCh f) = projectCh f :=
  projectAs_projectAs weights hf

theorem projectCh_twist (hf : Continuous f) (t) :
    projectCh (twist weights t f) = projectCh f :=
  projectAs_twist weights hf t

theorem Charged.even (h : Charged weights f) (C) : f (-C) = f C := by
  rw [← phases_pi, h.phases_eq, character_weights, cis_pi]
  norm_num

protected theorem Charged.symmetrize (h : Charged weights f) : Charged weights (symmetrize f) :=
  (h.add h.exchange).csmul _

theorem Charged.project_eq (h : Charged weights f) : project f = Tree.symmetrize f := by
  rw [project, h.projectCh_eq]

theorem charged_project (hf : Continuous f) : Charged weights (project f) :=
  (charged_projectCh hf).symmetrize

theorem project_eq (hc : Charged weights f) (hs : exchange f = f) :
    project f = f := by rw [hc.project_eq, symmetrize_eq f hs]

theorem project_twist (hf : Continuous f) (t) :
    project (twist weights t f) = project f := by
  rw [project, projectCh_twist hf, project]

theorem exchange_project (f) : exchange (project f) = project f :=
  exchange_symmetrize _

theorem project_exchange (f) : project (exchange f) = project f := by
  rw [project, projectCh_exchange, symmetrize_exchange, project]

theorem project_eq_iff (hf : Continuous f) :
    project f = f ↔ Charged weights f ∧ exchange f = f :=
  ⟨fun h ↦ by rw [← h]; exact ⟨charged_project hf, exchange_project f⟩,
    fun h ↦ project_eq h.1 h.2⟩

theorem project_projectCh (hf : Continuous f) :
    project (projectCh f) = project f :=
  (charged_projectCh hf).project_eq

theorem projectCh_project (hf : Continuous f) :
    projectCh (project f) = project f :=
  (charged_project hf).projectCh_eq

theorem project_project (hf : Continuous f) :
    project (project f) = project f :=
  project_eq (charged_project hf) (exchange_project f)

variable [SchAPI]

theorem Charged.iSFT_eq (h : Charged weights f) : iSFT f = SFT f :=
  funext h.sft.even

theorem tame_projectCh : TameOp 0 projectCh := tame_projectAs weights

theorem rapid_projectCh (hf : Rapid f) : Rapid (projectCh f) :=
  tame_projectCh.rapid hf

theorem spn_projectCh (hf : Rapid f) (n) :
    spn n (projectCh f) ≤ orthoCost Pr n * spn n f :=
  spn_projectAs weights hf n

theorem projectCh_SFT (hf : Rapid f) :
    projectCh (SFT f) = SFT (projectCh f) :=
  projectAs_SFT weights hf

theorem ip2_projectCh (hf : Rapid f) (hg : Rapid g) :
    ip2 (projectCh f) g = ip2 f (projectCh g) :=
  ip2_projectAs weights hf hg

theorem norm2_projectCh (hf : Rapid f) : norm2 (projectCh f) ≤ norm2 f :=
  norm2_projectAs weights hf

theorem project_alt (hf : Rapid f) : project f = projectCh (symmetrize f) :=
  symmetrize_comm tame_projectCh.toCRapOp hf (projectCh_exchange f)

theorem project_symmetrize (hf : Rapid f) :
    project (symmetrize f) = project f := by
  rw [project_alt (rapid_symmetrize hf), symmetrize_symmetrize, ← project_alt hf]

theorem tame_project : TameOp 0 project :=
  tame_symmetrize.comp tame_projectCh

theorem rapid_project (hf : Rapid f) : Rapid (project f) :=
  tame_project.rapid hf

theorem spn_project (hf : Rapid f) (n) :
    spn n (project f) ≤ orthoCost Pr n * spn n f :=
  (spn_symmetrize (rapid_projectCh hf) n).trans (spn_projectCh hf n)

theorem project_SFT (hf : Rapid f) :
    project (SFT f) = SFT (project f) := by
  rw [project, projectCh_SFT hf, symmetrize_SFT (rapid_projectCh hf), project]

theorem ip2_project (hf : Rapid f) (hg : Rapid g) :
    ip2 (project f) g = ip2 f (project g) := by
  rw [project_alt hg, project, ip2_symmetrize (rapid_projectCh hf) hg,
    ip2_projectCh hf (rapid_symmetrize hg)]

theorem ip2_project_project (hf : Rapid f) (hg : Rapid g) :
    ip2 (project f) (project g) = ip2 (project f) g := by
  rw [← ip2_project (rapid_project hf) hg, project_project hf.continuous]

theorem norm2_project (hf : Rapid f) : norm2 (project f) ≤ norm2 f :=
  norm2_le_of_ip (rapid_project hf) hf (ip2_project_project hf hf)

theorem hermitian_project : Hermitian project := by
  intro f g hf hg
  rw [form, form, ip2_conj, ip2_project hg hf]

end

/-! ## Tensors -/

section

variable (a b c d : GravOsc)

theorem tensor_apply (C) : tensor a b C = a C.1 * b C.2 := rfl

theorem tensor_add_left : tensor (a+b) c = tensor a c + tensor b c :=
  funext fun _ ↦ add_mul ..

theorem tensor_add_right : tensor a (b+c) = tensor a b + tensor a c :=
  funext fun _ ↦ mul_add ..

theorem tensor_smul_left (z : ℂ) : tensor (z • a) b = z • tensor a b :=
  funext fun _ ↦ mul_assoc _ _ _

theorem tensor_smul_right (z : ℂ) : tensor a (z • b) = z • tensor a b :=
  funext fun _ ↦ mul_left_comm _ z _

theorem ip2_tensor_tensor :
    ip2 (tensor a b) (tensor c d) = ip2 a c * ip2 b d :=
  ip2_tensor ..

theorem norm_tensor : norm2 (tensor a b) = norm2 a * norm2 b :=
  norm2_tensor ..

theorem exchange_tensor : exchange (tensor a b) = tensor b a :=
  funext fun _ ↦ mul_comm _ _

theorem symmetrize_tensor :
    symmetrize (tensor a b) = (2⁻¹ : ℂ) • (tensor a b + tensor b a) := by
  rw [symmetrize, exchange_tensor]

theorem twist_tensor (t) :
    twist weights t (tensor a b) = tensor (Grav.twist t.1 a) (Grav.twist t.2 b) := by
  funext C
  rw [twist, character_weights]
  exact mul_mul_mul_comm ..

theorem projectCh_tensor :
    projectCh (tensor a b) = tensor (Grav.proj a) (Grav.proj b) := by
  funext C
  simp only [tensor_apply, projectCh, projectAs, twist_tensor, Grav.proj_apply_angle]
  exact integral_prod_mul (fun t ↦ Grav.twist t a C.1) (fun t ↦ Grav.twist t b C.2)

theorem project_tensor :
    project (tensor a b) = symmetrize (tensor (Grav.proj a) (Grav.proj b)) := by
  rw [project, projectCh_tensor]

theorem project_tensor_swap : project (tensor b a) = project (tensor a b) := by
  rw [← exchange_tensor, project_exchange]

theorem project_tensor_proj_left :
    project (tensor (Grav.proj a) b) = project (tensor a b) := by
  simp only [project_tensor, Grav.proj_proj]

theorem project_tensor_proj_right :
    project (tensor a (Grav.proj b)) = project (tensor a b) := by
  simp only [project_tensor, Grav.proj_proj]

variable {a b}

theorem charged_tensor (ha : Grav.chiral a) (hb : Grav.chiral b) :
    Charged weights (tensor a b) :=
  fun t ↦ by rw [twist_tensor, ha.twist_eq, hb.twist_eq]

variable [SchAPI]

theorem rapid_tensor (ha : Rapid a) (hb : Rapid b) :
    Rapid (tensor a b) :=
  ha.tensor_mul hb

theorem spn_tensor (ha : Rapid a) (hb : Rapid b) (n) :
    spn n (tensor a b) ≤ 2 ^ n * spn n a * spn n b :=
  ha.spn_tensor_mul hb n

theorem SFT_tensor (ha : Rapid a) (hb : Rapid b) :
    SFT (tensor a b) = tensor (SFT a) (SFT b) :=
  ha.SFT_tensor hb

theorem ext_op_tensor {S T : PairOp} (hS : RapOp S) (hT : RapOp T)
    (h : ∀ ⦃a b⦄, Rapid a → Rapid b → S (tensor a b) = T (tensor a b))
    {f} (hf : Rapid f) :
    S f = T f :=
  funext fun C ↦ ((rapObs_eval C).comp hS).ext_tensor ((rapObs_eval C).comp hT)
    (fun _ _ ha hb ↦ congrFun (h ha hb) C) hf

end

/-! ## Multiplication by phases -/

namespace PhaseMul

variable {E P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Cartesian P]
  (q : E → P)

/-- The operation specializes to `chirp` and `pairChirp`. -/
def shift (x : P) (f : E → ℂ) (a : E) : ℂ :=
  cis (pairing (q a) x) * f a

/-- Multiply by the real phase itself (without i). -/
def mul (x : P) (f : E → ℂ) (a : E) : ℂ :=
  pairing (q a) x * f a

section

variable (x y : P) (f g : E → ℂ)

theorem shift_zero : shift q 0 f = f := by
  funext a; simp [shift]

theorem shift_add : shift q (x+y) f = shift q x (shift q y f) := by
  funext a
  simp only [shift, pairing_add, cis_add, mul_assoc]

theorem shift_neg_shift : shift q (-x) (shift q x f) = f := by
  rw [← shift_add, neg_add_cancel, shift_zero]

theorem shift_shift_neg : shift q x (shift q (-x) f) = f := by
  rw [← shift_add, add_neg_cancel, shift_zero]

theorem fderiv_shift (a : E) :
    fderiv ℝ (fun t ↦ shift q t f a) x y =
      (Complex.I • shift q x (mul q y f)) a := by
  have hd := ((hasDerivAt_cis _).hasFDerivAt.comp x
    (pairingL (q a)).hasFDerivAt).mul_const (f a)
  refine (congrArg (fun F : P →L[ℝ] ℂ ↦ F y) hd.fderiv).trans ?_
  simp [shift, mul, Complex.real_smul]
  ring

variable [MeasureSpace E]

theorem ip2_shift :
    ip2 (shift q x f) (shift q x g) = ip2 f g := by
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  dsimp only [shift]
  rw [map_mul, mul_mul_mul_comm, Complex.conj_mul', norm_cis, Complex.ofReal_one,
    one_pow, one_mul]

theorem norm2_shift : norm2 (shift q x f) = norm2 f := by
  simp only [norm2, shift, norm_mul, norm_cis, one_mul]

theorem ip2_mul : ip2 (mul q x f) g = ip2 f (mul q x g) := by
  simp only [ip2, mul, map_mul, Complex.conj_ofReal]
  exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [mul_comm _ (conj _), mul_assoc])

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {q} (h : q.HasTemperateGrowth)
include h

theorem temp_pairing (x : P) :
    (fun a ↦ pairing (q a) x).HasTemperateGrowth :=
  (pairingL.flip x).hasTemperateGrowth.comp h

variable [SchAPI]

theorem cRapOp_mul (x : P) : CRapOp (mul q x) :=
  cRapOp_temp (Complex.ofRealCLM.hasTemperateGrowth.comp (temp_pairing h x))

theorem cRapOp_shift (x : P) : CRapOp (shift q x) :=
  cRapOp_temp (temp_exp_i (temp_pairing h x))

attribute [local instance] Cartesian.fd

variable {f : E → ℂ}

theorem rapAt_shift (hf : Rapid f) (x : P) :
    RapAt (fun t ↦ shift q t f) x :=
  (RapAt.const hf x).param_temp_mul <|
    temp_exp_i <| pairingL.bilinear_hasTemperateGrowth
      (h.comp (ContinuousLinearMap.snd ℝ P E).hasTemperateGrowth)
      (ContinuousLinearMap.fst ℝ P E).hasTemperateGrowth

variable [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {L : (E → ℂ) → F}

theorem smooth_shift_obs (hf : Rapid f) (hL : RapObs L) :
    ContDiff ℝ ∞ (fun t ↦ L (shift q t f)) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ hL.smooth_param (rapAt_shift h hf x)

theorem fderiv_shift_obs (hf : Rapid f) (hL : RapObs L) (x y : P) :
    fderiv ℝ (fun t ↦ L (shift q t f)) x y =
      L (Complex.I • shift q x (mul q y f)) := by
  rw [hL.fderiv_param (rapAt_shift h hf x)]
  exact congrArg L (funext (fderiv_shift q x y f))

theorem comm_mul {K : (E → ℂ) → E → ℂ} (hK : CRapOp K)
    (hf : Rapid f) (hc : ∀ x, K (shift q x f) = shift q x (K f)) (y : P) :
    K (mul q y f) = mul q y (K f) := by
  have he : K (Complex.I • mul q y f) = Complex.I • mul q y (K f) := by
    funext a
    have d := fderiv_shift_obs h hf ((rapObs_eval a).comp hK.toRapOp) 0 y
    simp_rw [hc, shift_zero] at d
    rw [fderiv_shift, shift_zero] at d
    exact d.symm
  rw [hK.csmul _ ((cRapOp_mul h y).rapid hf)] at he
  exact smul_right_injective _ Complex.I_ne_zero he

end PhaseMul

/-! ## Chirps -/

section

variable (x y : V 3) (f g : GravOsc)

theorem chirp_zero : chirp 0 f = f := PhaseMul.shift_zero tang f

theorem chirp_add : chirp (x+y) f = chirp x (chirp y f) :=
  PhaseMul.shift_add tang x y f

@[simp] theorem chirp_neg_chirp : chirp (-x) (chirp x f) = f :=
  PhaseMul.shift_neg_shift tang x f

@[simp] theorem chirp_chirp_neg : chirp x (chirp (-x) f) = f :=
  PhaseMul.shift_shift_neg tang x f

theorem ip2_chirp : ip2 (chirp x f) (chirp x g) = ip2 f g :=
  PhaseMul.ip2_shift tang x f g

theorem norm2_chirp : norm2 (chirp x f) = norm2 f :=
  PhaseMul.norm2_shift tang x f

variable [SchAPI]

theorem cRapOp_chirp : CRapOp (chirp x) :=
  PhaseMul.cRapOp_shift qua_tang.temp x

variable {f}

theorem rapid_chirp (hf : Rapid f) : Rapid (chirp x f) :=
  (cRapOp_chirp x).rapid hf

theorem rapAt_chirp (hf : Rapid f) :
    RapAt (fun y ↦ chirp y f) x :=
  PhaseMul.rapAt_shift qua_tang.temp hf x

end

section

variable (x y : V 3) (f g : PairFn)

theorem pairChirp_zero : pairChirp 0 f = f := PhaseMul.shift_zero total f

theorem pairChirp_add : pairChirp (x+y) f = pairChirp x (pairChirp y f) :=
  PhaseMul.shift_add total x y f

@[simp] theorem pairChirp_neg_pairChirp : pairChirp (-x) (pairChirp x f) = f :=
  PhaseMul.shift_neg_shift total x f

@[simp] theorem pairChirp_pairChirp_neg : pairChirp x (pairChirp (-x) f) = f :=
  PhaseMul.shift_shift_neg total x f

theorem ip2_pairChirp : ip2 (pairChirp x f) (pairChirp x g) = ip2 f g :=
  PhaseMul.ip2_shift total x f g

theorem norm2_pairChirp : norm2 (pairChirp x f) = norm2 f :=
  PhaseMul.norm2_shift total x f

variable [SchAPI]

theorem cRapOp_pairChirp : CRapOp (pairChirp x) :=
  PhaseMul.cRapOp_shift qua_total.temp x

variable {f}

theorem rapid_pairChirp (hf : Rapid f) : Rapid (pairChirp x f) :=
  (cRapOp_pairChirp x).rapid hf

theorem rapAt_pairChirp (hf : Rapid f) :
    RapAt (fun y ↦ pairChirp y f) x :=
  PhaseMul.rapAt_shift qua_total.temp hf x

end

section

variable (x : V 3) (a b : GravOsc)

theorem pairChirp_tensor :
    pairChirp x (tensor a b) = tensor (chirp x a) (chirp x b) := by
  funext C
  rw [pairChirp, total, add_dotProduct, cis_add]
  exact mul_mul_mul_comm ..

theorem twist_chirp (t) :
    Grav.twist t (chirp x a) = chirp x (Grav.twist t a) := by
  funext z
  simp only [Grav.twist, chirp, tang_phase]
  exact mul_left_comm ..

theorem proj_chirp : Grav.proj (chirp x a) = chirp x (Grav.proj a) := by
  funext z
  rw [Grav.proj_apply_angle]
  simp_rw [twist_chirp, chirp, integral_const_mul, Grav.proj_apply_angle]

theorem chiral_chirp {a} (ha : Grav.chiral a) : Grav.chiral (chirp x a) :=
  Grav.chiral_iff_proj.mpr (by rw [proj_chirp, ha.proj_eq])

theorem state_chirp [SchAPI] {a} (ha : Grav.State a) : Grav.State (chirp x a) :=
  ⟨rapid_chirp x ha.rapid, chiral_chirp x ha.chiral⟩

variable (f : PairFn)

theorem twist_pairChirp (k t) :
    twist k t (pairChirp x f) = pairChirp x (twist k t f) := by
  funext C
  simp only [twist, pairChirp, total_phases]
  exact mul_left_comm ..

theorem charged_pairChirp {f k} (hf : Charged k f) : Charged k (pairChirp x f) :=
  fun t ↦ by rw [twist_pairChirp, hf t]

theorem projectAs_pairChirp (k) :
    projectAs k (pairChirp x f) = pairChirp x (projectAs k f) := by
  funext C
  unfold projectAs
  simp_rw [twist_pairChirp, pairChirp, integral_const_mul]

theorem projectCh_pairChirp :
    projectCh (pairChirp x f) = pairChirp x (projectCh f) :=
  projectAs_pairChirp x f weights

theorem exchange_pairChirp :
    exchange (pairChirp x f) = pairChirp x (exchange f) := by
  funext C
  simp only [exchange, pairChirp, total, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm]

theorem symmetrize_pairChirp :
    symmetrize (pairChirp x f) = pairChirp x (symmetrize f) := by
  simp only [symmetrize, exchange_pairChirp]
  funext C
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, pairChirp, ← mul_add]
  exact mul_left_comm ..

theorem project_pairChirp :
    project (pairChirp x f) = pairChirp x (project f) := by
  rw [project, projectCh_pairChirp, symmetrize_pairChirp, project]

end

theorem isPairOp_project [SchAPI] : IsPairOp project where
  toCRapOp := tame_project.toCRapOp
  project_in _ hf := project_project hf.continuous
  project_out _ hf := project_project hf.continuous
  chirp _ _ _ := project_pairChirp ..
  sft _ hf := project_SFT hf

/-! ## Complex polarization -/

section

variable {n : ℕ}

/-- Complexify a real vector. -/
def complexify (x : V n) : CV n := fun i ↦ x i

@[simp] theorem complexify_apply (x : V n) (i) :
    complexify x i = (x i : ℂ) := rfl

theorem complexify_add (x y : V n) :
    complexify (x+y) = complexify x + complexify y :=
  funext fun _ ↦ Complex.ofReal_add ..

theorem complexify_smul (t : ℝ) (x : V n) :
    complexify (t • x) = t • complexify x :=
  funext fun _ ↦ Complex.ofReal_mul ..

theorem lin_complexify : Lin (complexify (n := n)) :=
  ⟨complexify_add, complexify_smul⟩

@[simp] theorem star_complexify (x : V n) :
    star (complexify x) = complexify x :=
  funext fun _ ↦ Complex.conj_ofReal _

theorem cmink_complexify (p q : V 3) :
    cmink (complexify p) (complexify q) = (mink p q : ℂ) := by
  simp [cmink_def, mink_def]

theorem complexify_polar (x y : V 2) :
    complexify (polar x y) = polar (complexify x) (complexify y) := by
  apply ext3 <;> simp [polar]

end

theorem star_polar (x y : CV 2) :
    star (polar x y) = polar (star x) (star y) := by
  apply ext3 <;> simp [polar]

section
open scoped RealArith

open Spin

variable (x y : V 4)

theorem complexify_tang :
    complexify (tang x) = polar (asSpin x) (star (asSpin x)) := by
  apply ext3 <;> apply Complex.ext <;>
    simp only [complexify_apply, Complex.ofReal_re, Complex.ofReal_im,
      tang, Pi.add_apply, polar, arr3_0, arr3_1, arr3_2,
      Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
      Pi.star_apply, Complex.star_def, Complex.conj_re, Complex.conj_im,
      asSpin_re, asSpin_im] <;> rarith

theorem wedge_asSpin_star :
    wedge (asSpin x) (star (asSpin x)) = -2 * Complex.I * rad x := by
  apply Complex.ext <;>
    simp [wedge, rad, Complex.mul_re, Complex.mul_im, asSpin_re, asSpin_im] <;> rarith

theorem zz_phase (t : ℝ) :
    zz (phase t x) = cis t ^ 2 • zz x := by
  rw [zz, asSpin_phase_cis, smul_polar, polar_smul, smul_smul, ← sq, ← zz]

theorem zz_flip : zz (Spin.flip x) = star (zz x) := by
  rw [zz, zz, star_polar, asSpin_flip]

theorem cmink_zz :
    cmink (zz x) (zz y) = -(bracket x y ^ 2) / 2 := by
  rw [zz, zz, cmink_polar, bracket]; ring

@[simp] theorem cmink_zz_self : cmink (zz x) (zz x) = 0 := by
  rw [cmink_zz]; simp [bracket]

theorem cmink_zz_star :
    cmink (zz x) (star (zz x)) = 2 * (rad x : ℂ) ^ 2 := by
  rw [← zz_flip, cmink_zz, bracket, asSpin_flip, wedge_asSpin_star,
    mul_pow, mul_pow, Complex.I_sq]
  ring

@[simp] theorem cmink_zz_tang :
    cmink (zz x) (complexify (tang x)) = 0 := by
  rw [zz, complexify_tang, cmink_polar, wedge_self]; simp

theorem zsq_phase (t : ℝ) :
    zsq (phase t x) = cis t ^ 4 • zsq x := by
  rw [zsq, zz_phase, smul_vecMulVec, vecMulVec_smul, smul_smul, ← pow_add]
  rfl

theorem zsq_flip : zsq (Spin.flip x) = (zsq x)ᴴ := by
  ext i j
  simp only [zsq, zz_flip, vecMulVec_apply, Pi.star_apply, conjTranspose_apply,
    star_mul]

@[simp] theorem zsq_transpose : (zsq x)ᵀ = zsq x :=
  transpose_vecMulVec ..

theorem trace_zsq : (ceta3 * zsq x).trace = 0 := by
  rw [zsq, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  exact cmink_zz_self x

theorem zsq_transverse :
    zsq x *ᵥ (ceta3 *ᵥ complexify (tang x)) = 0 := by
  rw [zsq, vecMulVec_mulVec, ← cmink, cmink_zz_tang, MulOpposite.op_zero, zero_smul]

end

theorem qua_zz : Qua zz :=
  (show Qua (fun x : CV 2 ↦ polar x x) from ⟨polar, bil_polar, fun _ ↦ rfl⟩).pre lin_asSpin

theorem temp_zsq : HasTemperateGrowth zsq :=
  bil_outer.temp_comp qua_zz.temp qua_zz.temp

/-! ## Wall polarization -/

/-- Flat wall tensor from oscillator data. -/
def wallPol (a : GravOsc) (y : V 3) : CM 3 :=
  ∫ x, (a x * cis (tang x ⬝ᵥ y)) • zsq x

section

variable (a : GravOsc) (y : V 3)

theorem wallPol_eq :
    wallPol a y = ∫ x, chirp y a x • zsq x := by
  unfold wallPol chirp
  simp only [mul_comm _ (cis _)]

theorem wallPol_chirp (v : V 3) :
    wallPol (chirp v a) y = wallPol a (y+v) := by
  rw [wallPol_eq, wallPol_eq, chirp_add]

theorem wallPol_twist (t) :
    wallPol (Grav.twist t a) = wallPol a := by
  funext y
  rw [wallPol_eq, wallPol_eq, ← twist_chirp]
  conv_rhs => rw [← (ortho_phase t).integral]
  simp only [Grav.twist, zsq_phase, smul_smul, mul_comm (cis t ^ 4)]

theorem wallPol_smul (c : ℂ) : wallPol (c • a) = c • wallPol a := by
  funext y
  simp only [Pi.smul_apply, wallPol, smul_eq_mul, mul_assoc, mul_smul, integral_smul]

end

variable [SchAPI]

theorem cRapOp_zsq : CRapOp (fun (a : GravOsc) x ↦ a x • zsq x) :=
  cRapOp_bilin (ContinuousLinearMap.lsmul ℝ ℂ).flip (fun c x y ↦ mul_smul c y x) temp_zsq

theorem cRapObs_zsq : CRapObs (fun a : GravOsc ↦ ∫ x, a x • zsq x) :=
  cRapObs_integral.comp cRapOp_zsq

theorem cRapOp_wallPol_integrand (y : V 3) :
    CRapOp (fun (a : GravOsc) x ↦ (a x * cis (tang x ⬝ᵥ y)) • zsq x) :=
  (cRapOp_zsq.comp (cRapOp_chirp y)).congr fun _ _ ↦ by
    funext x
    rw [chirp, mul_comm]

theorem cRapObs_wallPol (y : V 3) : CRapObs (fun a ↦ wallPol a y) :=
  cRapObs_integral.comp (cRapOp_wallPol_integrand y)

variable {a b : GravOsc}

theorem integrable_wallPol (ha : Rapid a) (y) :
    Integrable (fun x ↦ (a x * cis (tang x ⬝ᵥ y)) • zsq x) :=
  ((cRapOp_wallPol_integrand y).rapid ha).integrable

theorem wallPol_add (ha : Rapid a) (hb : Rapid b) :
    wallPol (a+b) = wallPol a + wallPol b :=
  funext fun y ↦ (cRapObs_wallPol y).add ha hb

theorem wallPol_proj (ha : Rapid a) : wallPol (Grav.proj a) = wallPol a :=
  funext fun y ↦ Grav.twirl_proj.obs (cRapObs_wallPol y).toRapObs ha
    (fun t ↦ congrFun (wallPol_twist a t) y)

theorem smooth_wallPol (ha : Rapid a) : ContDiff ℝ ∞ (wallPol a) := by
  rw [funext (wallPol_eq a)]
  exact PhaseMul.smooth_shift_obs qua_tang.temp ha cRapObs_zsq.toRapObs

theorem fderiv_wallPol (ha : Rapid a) (y v : V 3) :
    fderiv ℝ (wallPol a) y v =
      wallPol (fun x ↦ (Complex.I * (tang x ⬝ᵥ v)) * a x) y := by
  rw [funext (wallPol_eq a), wallPol_eq]
  refine (PhaseMul.fderiv_shift_obs qua_tang.temp ha cRapObs_zsq.toRapObs y v).trans ?_
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [chirp, PhaseMul.shift, PhaseMul.mul, pairing_pi, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, mul_assoc]

theorem map_wallPol {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : CM 3 → E} (h : Lin L) (ha : Rapid a) (y) :
    L (wallPol a y) = ∫ x, L ((a x * cis (tang x ⬝ᵥ y)) • zsq x) :=
  (h.clm.integral_comp_comm (integrable_wallPol ha y)).symm

theorem wallPol_apply (ha : Rapid a) (y i j) :
    wallPol a y i j = ∫ x, (a x * cis (tang x ⬝ᵥ y)) * zsq x i j :=
  map_wallPol (L := fun M ↦ M i j) ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ ha y

theorem wallPol_transpose (ha : Rapid a) (y) :
    (wallPol a y)ᵀ = wallPol a y := by
  rw [map_wallPol lin_transpose ha]
  simp only [transpose_smul, zsq_transpose]
  rfl

theorem trace_wallPol (ha : Rapid a) (y) :
    (ceta3 * wallPol a y).trace = 0 := by
  have h : Lin (fun M ↦ (ceta3 * M).trace) :=
    (Lin.of_linear (traceLinearMap ..)).comp (bil_matmul.right _)
  simp only [map_wallPol h ha, Matrix.mul_smul, trace_smul, trace_zsq, smul_zero,
    integral_zero]

end Tree

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
