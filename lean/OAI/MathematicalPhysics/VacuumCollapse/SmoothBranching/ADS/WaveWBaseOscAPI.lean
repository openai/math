module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSchSTFT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWBaseModes

/-!
# Oscillator theory

API cut for real-variable oscillator analysis:

* `Osc.hn`: Hermite system in any unitary basis; ladder identities.
* `Grav`: two-spinor coherent states, compact rotations, projection and ladders.
* `GMode.fock`: basis and energy identities.
* Charge-4 cyclicity under multiplication by real-symmetric quadratics.

Generic series lemmas (`RapidSeq`, `OscSystem`) are also included,
to use convergence and estimates via few hypotheses.

`OscAPI` is the assembly contract (providers may use `SchAPI` and the
spin and projection theories). Ordinary fields here concern *real* variables;
the nonarchimedean lift is separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open MeasureTheory Matrix
open scoped FastInstances FastInstances.Normed ComplexConjugate Real

/-! ## Series with rapid coefficients -/

variable {J : Type}

/-- Rapid decay w.r.t. a weight. -/
structure RapidSeq (w : J → ℝ) {F : Type} [NormedAddCommGroup F] (a : J → F) : Prop where
  one_le (j : J) : 1 ≤ w j
  bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ j, w j ^ k * ‖a j‖ ≤ C

variable {w : J → ℝ}

namespace RapidSeq
variable {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G]
  {a b : J → F} {d : J → G}

theorem pos (ha : RapidSeq w a) (j : J) : 0 < w j :=
  zero_lt_one.trans_le (ha.one_le _)

theorem of_bound (hw : ∀ j, 1 ≤ w j)
    (h : ∀ k : ℕ, ∃ C : ℝ, ∀ j, w j ^ k * ‖a j‖ ≤ C) : RapidSeq w a where
  one_le := hw
  bound k := by
    obtain ⟨C,hC⟩ := h k
    exact ⟨max 1 C, by positivity, fun j ↦ (hC j).trans (le_max_right ..)⟩

theorem of_le (ha : RapidSeq w a) (h : ∀ j, ‖d j‖ ≤ ‖a j‖) : RapidSeq w d := by
  refine of_bound ha.one_le fun k ↦ ?_
  obtain ⟨C,_,hc⟩ := ha.bound k
  exact ⟨C, fun j ↦ le_trans
    (mul_le_mul_of_nonneg_left (h j) (pow_nonneg (ha.pos j).le k)) (hc j)⟩

theorem of_poly (ha : RapidSeq w a) {C : ℝ} (hC : 0 ≤ C) (m : ℕ)
    (h : ∀ j, ‖d j‖ ≤ C * w j ^ m * ‖a j‖) : RapidSeq w d := by
  refine of_bound ha.one_le fun k ↦ ?_
  obtain ⟨R,_,hr⟩ := ha.bound (k+m)
  refine ⟨C * R, fun j ↦ le_trans
    (mul_le_mul_of_nonneg_left (h j) (pow_nonneg (ha.pos j).le k)) ?_⟩
  rw [mul_assoc C, mul_left_comm _ C, ← mul_assoc (w j ^ k), ← pow_add]
  exact mul_le_mul_of_nonneg_left (hr j) hC

theorem of_finite (hw : ∀ j, 1 ≤ w j)
    (h : (Function.support a).Finite) : RapidSeq w a := by
  refine of_bound hw fun k ↦ ?_
  obtain ⟨C,hC⟩ := (h.image (fun j ↦ w j ^ k * ‖a j‖)).bddAbove
  refine ⟨max 0 C, fun j ↦ ?_⟩
  by_cases hj : a j = 0
  · rw [hj, norm_zero, mul_zero]
    exact le_max_left ..
  · exact le_trans (hC ⟨j,hj,rfl⟩) (le_max_right ..)

theorem add (ha : RapidSeq w a) (hb : RapidSeq w b) : RapidSeq w (a+b) := by
  refine of_bound ha.one_le fun k ↦ ?_
  obtain ⟨C,_,hc⟩ := ha.bound k
  obtain ⟨D,_,hd⟩ := hb.bound k
  refine ⟨C+D, fun j ↦ le_trans ?_ (add_le_add (hc j) (hd j))⟩
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg (ha.pos j).le _)

theorem neg (ha : RapidSeq w a) : RapidSeq w (-a) := ha.of_le (by simp)

theorem sub (ha : RapidSeq w a) (hb : RapidSeq w b) : RapidSeq w (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem indicator (ha : RapidSeq w a) (S : Set J) : RapidSeq w (S.indicator a) :=
  ha.of_le fun _ ↦ norm_indicator_le_norm_self ..

theorem smul {𝕜 : Type} [NormedField 𝕜] [NormedSpace 𝕜 F]
    (ha : RapidSeq w a) (c : 𝕜) : RapidSeq w (c • a) :=
  ha.of_poly (norm_nonneg c) 0 (by simp [norm_smul])

theorem summable [CompleteSpace F] (ha : RapidSeq w a) {m : ℕ}
    (h : Summable fun j ↦ (w j ^ m)⁻¹) : Summable a := by
  obtain ⟨C,_,hc⟩ := ha.bound m
  refine (h.mul_left C).of_norm_bounded fun j ↦ ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (ha.pos j) _), mul_comm]
  exact hc j

end RapidSeq

variable {E : Type}

def oscSynth (B : J → E → ℂ) (a : J → ℂ) : E → ℂ := fun x ↦ ∑' j, a j * B j x

variable [MeasureSpace E]

def oscCoeff (B : J → E → ℂ) (f : E → ℂ) (j : J) : ℂ := ip2 (B j) f

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An orthonormal system with oscillator-type bounds.
Completeness or identification of the corresponding projection will be
specified separately. The fixed dimension parameter `d` sets cost budgets. -/
structure OscSystem (w : J → ℝ) (d : ℕ) (B : J → E → ℂ) : Prop where
  one_le (j : J) : 1 ≤ w j
  summable : Summable fun j ↦ (w j ^ (2*d))⁻¹
  rapid (j : J) : Rapid (B j)
  norm2 (j : J) : norm2 (B j) = 1
  ortho {i j : J} : i ≠ j → ip2 (B i) (B j) = 0
  spn_est (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ j, spn k (B j) ≤ C * w j ^ (k+d+2)
  coeff_est (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ ⦃f⦄, Rapid f → ∀ j,
    w j ^ k * ‖oscCoeff B f j‖ ≤ C * spn (2*k+d+1) f

namespace OscSystem
variable {d : ℕ} {B : J → E → ℂ} (h : OscSystem w d B)
  {f : E → ℂ} {a b : J → ℂ}

include h

theorem pos (j : J) : 0 < w j := zero_lt_one.trans_le (h.one_le _)

theorem coeff_rapid (hf : Rapid f) : RapidSeq w (oscCoeff B f) := by
  refine .of_bound h.one_le fun k ↦ ?_
  obtain ⟨C,_,hc⟩ := h.coeff_est k
  exact ⟨_, hc hf⟩

theorem ip_self (j : J) : ip2 (B j) (B j) = 1 := by
  rw [ip2_self, h.norm2, one_pow, Complex.ofReal_one]

theorem ip [DecidableEq J] (i j : J) : ip2 (B i) (B j) = if i = j then 1 else 0 :=
  if he : i = j then by rw [ite_eq_left he, he, h.ip_self] else by rw [ite_eq_right he, h.ortho he]

private theorem term_est (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ j (c : ℂ) ⦃R : ℝ⦄, w j ^ (k+3*d+2) * ‖c‖ ≤ R →
      spn k (c • B j) ≤ C * R * (w j ^ (2*d))⁻¹ := by
  obtain ⟨C,hC,hc⟩ := h.spn_est k
  refine ⟨C,hC,fun j c R hr ↦ ?_⟩
  rw [(h.rapid j).spn_smul]
  refine le_trans (mul_le_mul_of_nonneg_left (hc j) (norm_nonneg _)) ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (h.pos j) _),
    mul_comm ‖c‖, mul_right_comm _ ‖c‖, mul_assoc C, ← pow_add,
    show k+d+2 + 2*d = k+3*d+2 by omega, mul_assoc]
  exact mul_le_mul_of_nonneg_left hr hC.le

theorem rapSum (ha : RapidSeq w a) : RapSum (fun j ↦ a j • B j) where
  rapid j := (h.rapid j).smul _
  spn_sum k := by
    obtain ⟨C,_,hc⟩ := h.term_est k
    obtain ⟨R,_,hr⟩ := ha.bound (k+3*d+2)
    exact (h.summable.mul_left _).of_nonneg_of_le (fun _ ↦ spn_nonneg ..)
      (fun j ↦ hc _ _ (hr j))

theorem finite (R : ℝ) : {j | w j ≤ R}.Finite := by
  have ht := h.summable.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (show 0 < ((max 1 R)^(2*d))⁻¹ from by positivity))
  refine (Filter.eventually_cofinite.mp ht).subset ?_
  intro j hj
  change ¬ (w j ^ _)⁻¹ < _
  exact not_lt.mpr (inv_anti₀ (pow_pos (h.pos j) _)
    (pow_le_pow_left₀ (h.pos j).le (le_trans hj (le_max_right ..)) _))

-- Use only SchAPI in this section, so the lemmas are available to
-- implementers of the subsequent contract.

variable [SchAPI] [FiniteDimensional ℝ E]

theorem rapid_synth (ha : RapidSeq w a) : Rapid (oscSynth B a) :=
  (h.rapSum ha).rapid_tsum

theorem lim (ha : RapidSeq w a) :
    RapLim (fun s : Finset J ↦ ∑ j ∈ s, a j • B j) Filter.atTop (oscSynth B a) :=
  (h.rapSum ha).lim

theorem hasSum {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (ha : RapidSeq w a) {T : (E → ℂ) → G} (hT : RapObs T) :
    HasSum (fun j ↦ T (a j • B j)) (T (oscSynth B a)) :=
  hT.hasSum (h.rapSum ha)

theorem hasSum_apply (ha : RapidSeq w a) (x : E) :
    HasSum (fun j ↦ a j * B j x) (oscSynth B a x) :=
  h.hasSum ha (rapObs_eval x)

theorem synth_add (ha : RapidSeq w a) (hb : RapidSeq w b) :
    oscSynth B (a+b) = oscSynth B a + oscSynth B b := by
  funext x
  simp only [oscSynth, Pi.add_apply, add_mul]
  exact ((h.hasSum_apply ha x).add (h.hasSum_apply hb x)).tsum_eq

theorem synth_sub (ha : RapidSeq w a) (hb : RapidSeq w b) :
    oscSynth B (a-b) = oscSynth B a - oscSynth B b := by
  funext x
  simp only [oscSynth, Pi.sub_apply, sub_mul]
  exact ((h.hasSum_apply ha x).sub (h.hasSum_apply hb x)).tsum_eq

theorem spn_synth_est (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃a : J → ℂ⦄, RapidSeq w a → ∀ ⦃R : ℝ⦄, 0 ≤ R →
      (∀ j, w j ^ (k+3*d+2) * ‖a j‖ ≤ R) →
        spn k (oscSynth B a) ≤ C * R := by
  obtain ⟨C,_,hc⟩ := h.term_est k
  refine ⟨max 1 (C * ∑' j, (w j ^ (2*d))⁻¹), by positivity, fun a ha R hR hr ↦ ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hR)
  rw [mul_right_comm, ← tsum_mul_left]
  exact (h.rapSum ha).spn_tsum k |>.trans <|
    ((h.rapSum ha).spn_sum k).tsum_le_tsum (fun j ↦ hc _ _ (hr j)) (h.summable.mul_left _)

/-- Spectral tails, arbitrary subset version. -/
theorem spn_tail_est (k N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f⦄, Rapid f → ∀ ⦃R : ℝ⦄, 0 < R →
      ∀ S : Set J, (∀ j ∈ S, R ≤ w j) →
      R ^ N * spn k (oscSynth B (S.indicator (oscCoeff B f))) ≤
        C * spn (2*(k+3*d+2+N)+d+1) f := by
  obtain ⟨C,hC,hc⟩ := h.spn_synth_est k
  obtain ⟨D,hD,hd⟩ := h.coeff_est (k+3*d+2+N)
  refine ⟨C*D, by positivity, fun f hf R hR S hS ↦ ?_⟩
  rw [mul_comm (R^N), ← le_div_iff₀ (pow_pos hR _), mul_assoc, mul_div_assoc]
  refine hc ((h.coeff_rapid hf).indicator S) (by positivity) fun j ↦ ?_
  by_cases hj : j ∈ S
  · rw [Set.indicator_of_mem hj, le_div_iff₀ (pow_pos hR _), mul_right_comm]
    refine le_trans ?_ (hd hf j)
    rw [pow_add _ _ N]
    have := h.pos j
    gcongr
    exact hS j hj
  · rw [Set.indicator_of_notMem hj, norm_zero, mul_zero]
    positivity

/-- Spectral cutoff error to the projection. -/
theorem spn_cut_est (k N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃f⦄, Rapid f → ∀ ⦃R : ℝ⦄, 0 < R →
      ∀ s : Finset J, (∀ j, w j < R → j ∈ s) →
      R ^ N * spn k (oscSynth B (oscCoeff B f) - ∑ j ∈ s, oscCoeff B f j • B j) ≤
        C * spn (2*(k+3*d+2+N)+d+1) f := by
  obtain ⟨C,hC,hc⟩ := h.spn_tail_est k N
  refine ⟨C,hC, fun f hf R hR s hs ↦ ?_⟩
  have he : (∑ j ∈ s, oscCoeff B f j • B j) =
      oscSynth B ((s : Set J).indicator (oscCoeff B f)) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, oscSynth]
    rw [tsum_eq_sum (s := s)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Set.indicator_of_mem (Finset.mem_coe.mpr hj)]
    · intro j hj
      rw [Set.indicator_of_notMem (show j ∉ (s : Set J) from hj), zero_mul]
  have ha := h.coeff_rapid hf
  rw [he, ← h.synth_sub ha (ha.indicator _), ← Set.indicator_compl]
  exact hc hf hR _ (fun j hj ↦ not_lt.mp (fun hj' ↦ hj (hs j hj')))

variable [BorelSpace E] [Measure.IsAddHaarMeasure (volume (α:=E))]

theorem ip_synth (ha : RapidSeq w a) (hf : Rapid f) :
    HasSum (fun j ↦ conj (oscCoeff B f j) * a j) (ip2 f (oscSynth B a)) := by
  have he : (fun j ↦ conj (oscCoeff B f j) * a j) = fun j ↦ ip2 f (a j • B j) := by
    funext j; rw [oscCoeff, ip2_conj, ip2_smul_right, mul_comm]
  rw [he]
  exact h.hasSum ha hf.rapObs_ip2

theorem coeff_synth (ha : RapidSeq w a) :
    oscCoeff B (oscSynth B a) = a := by
  funext j
  rw [oscCoeff, ← (h.ip_synth ha (h.rapid j)).tsum_eq, tsum_eq_single j]
  · rw [oscCoeff, h.ip_self, map_one, one_mul]
  · intro i hij
    rw [oscCoeff, h.ortho hij, map_zero, zero_mul]

theorem norm2_synth (ha : RapidSeq w a) :
    HasSum (fun j ↦ ‖a j‖ ^ 2) (SmoothBranching.ADS.norm2 (oscSynth B a) ^ 2) := by
  have hs := h.ip_synth ha (h.rapid_synth ha)
  rw [h.coeff_synth ha, ip2_self] at hs
  rw [← Complex.hasSum_ofReal]
  simpa only [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self] using hs

end OscSystem

omit [MeasureSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem oscSynth_smul (B : J → E → ℂ) (c : ℂ) (a : J → ℂ) :
    oscSynth B (c • a) = c • oscSynth B a := by
  funext x
  simp only [oscSynth, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem oscCoeff_smul (B : J → E → ℂ) (c : ℂ) (f : E → ℂ) :
    oscCoeff B (c • f) = c • oscCoeff B f :=
  funext fun _ ↦ ip2_smul_right ..

/-! ## Hermite systems -/

namespace Osc

variable {ι : Type} [Fintype ι]

abbrev X (ι : Type) := ι → ℝ

def deg (n : ι → ℕ) : ℕ := ∑ i, n i

def weight (n : ι → ℕ) : ℝ := 1 + deg n

def mono (n : ι → ℕ) (v : ι → ℂ) : ℂ :=
  ∏ i, v i ^ n i / (Real.sqrt (n i).factorial : ℂ)

def label (Z : X ι × X ι) : ι → ℂ := fun j ↦
  ((Z.1 j : ℂ) + Complex.I * (Z.2 j : ℂ)) / (Real.sqrt 2 : ℂ)

/-- Normalized Hermites. Characterized by their Gaussian STFT. -/
def hn (U : Matrix ι ι ℂ) (n : ι → ℕ) : X ι → ℂ :=
  Classical.epsilon fun a ↦
    Rapid a ∧ ∀ Z, ip2 a (disp Z oscVac) =
      Complex.exp (-(pairing Z Z : ℂ)/4) * mono n (Uᴴ *ᵥ label Z)

/-- Inverse label map. -/
def ofLabel (v : ι → ℂ) : X ι × X ι :=
  (fun j ↦ Real.sqrt 2 * (v j).re, fun j ↦ Real.sqrt 2 * (v j).im)

variable [DecidableEq ι]

def up (i : ι) (n : ι → ℕ) : ι → ℕ := n + Pi.single i 1

def down (i : ι) (n : ι → ℕ) : ι → ℕ := n - Pi.single i 1

def partialD (i : ι) (a : X ι → ℂ) : X ι → ℂ :=
  fun x ↦ fderiv ℝ a x (Pi.single i 1)

def create (U : Matrix ι ι ℂ) (i : ι) (a : X ι → ℂ) : X ι → ℂ := fun x ↦
  ∑ j, U j i * ((x j : ℂ) * a x - partialD j a x) / (Real.sqrt 2 : ℂ)

def annih (U : Matrix ι ι ℂ) (i : ι) (a : X ι → ℂ) : X ι → ℂ := fun x ↦
  ∑ j, conj (U j i) * ((x j : ℂ) * a x + partialD j a x) / (Real.sqrt 2 : ℂ)

def number (a : X ι → ℂ) : X ι → ℂ := fun x ↦
  ((pairing x x - Fintype.card ι : ℂ) * a x -
    ∑ i, partialD i (partialD i a) x) / 2

end Osc

-- Abbreviations for a finite index type and (optionally) a unitary matrix.

local macro "∀ι" i:ident ", " t:term : term =>
  `(∀ {$i : Type} [Fintype $i] [DecidableEq $i], $t)

local macro "∀u" i:ident u:ident ", " t:term : term =>
  `(∀ι $i, ∀ {$u : Matrix $i $i ℂ}, ($u)ᴴ * $u = 1 → $t)

namespace Osc

class LadderTheory : Prop where
  rapOp_create : ∀ι ι, ∀ (U : Matrix ι ι ℂ) i, RapOp (create U i)
  create_smul : ∀ι ι, ∀ (U : Matrix ι ι ℂ) i {a}, Rapid a → ∀ c : ℂ,
    create U i (c • a) = c • create U i a
  rapOp_annih : ∀ι ι, ∀ (U : Matrix ι ι ℂ) i, RapOp (annih U i)
  annih_smul : ∀ι ι, ∀ (U : Matrix ι ι ℂ) i {a}, Rapid a → ∀ c : ℂ,
    annih U i (c • a) = c • annih U i a
  ip_create : ∀ι ι, ∀ (U : Matrix ι ι ℂ) i {a b}, Rapid a → Rapid b →
    ip2 (create U i a) b = ip2 a (annih U i b)
  annih_coherent : ∀ι ι, ∀ (U : Matrix ι ι ℂ) i Z,
    annih U i (disp Z oscVac) = ((Uᴴ *ᵥ label Z) i) • disp Z oscVac
  annih_create : ∀u ι U, ∀ i j {a}, Rapid a →
    annih U i (create U j a) = create U j (annih U i a) + if i = j then a else 0

  number_eq : ∀u ι U, ∀ {a}, Rapid a →
    number a = ∑ i, create U i (annih U i a)
  rapOp_number : ∀ι ι, RapOp (number (ι:=ι))
  number_smul : ∀ι ι, ∀ {a : X ι → ℂ}, Rapid a → ∀ c : ℂ,
    number (c • a) = c • number a
  ip_number : ∀ι ι, ∀ {a b : X ι → ℂ}, Rapid a → Rapid b →
    ip2 (number a) b = ip2 a (number b)
  spn_number_est : ∀ι ι, ∀ k, ∃ C, 0 < C ∧ ∀ ⦃a : X ι → ℂ⦄, Rapid a →
    spn k (number a) ≤ C * spn (k+2) a

class HermiteTheory : Prop where
  rapid_hn : ∀u ι U, ∀ n, Rapid (hn U n)
  ip_hn_coherent : ∀u ι U, ∀ n Z, ip2 (hn U n) (disp Z oscVac) =
    Complex.exp (-(pairing Z Z : ℂ)/4) * mono n (Uᴴ *ᵥ label Z)
  hn_zero : ∀u ι U, hn U 0 = oscVac
  create_hn : ∀u ι U, ∀ i n,
    create U i (hn U n) = (Real.sqrt ((n i:ℝ)+1) : ℂ) • hn U (up i n)
  annih_hn : ∀u ι U, ∀ i n,
    annih U i (hn U n) = (Real.sqrt (n i) : ℂ) • hn U (down i n)
  number_hn : ∀u ι U, ∀ n, number (hn U n) = (deg n : ℂ) • hn U n

  conj_hn_one : ∀ι ι, ∀ (n : ι → ℕ) x, conj (hn 1 n x) = hn 1 n x
  SFT_hn : ∀u ι U, ∀ n, SFT (hn U n) = ((-Complex.I) ^ deg n) • hn U n
  mp_hn : ∀u ι U, ∀ {V : Matrix ι ι ℂ}, Vᴴ * V = 1 →
    ∀ {M}, PhaseRotation M → ∀ {p : ι → ℂ}, (∀ i, ‖p i‖ = 1) →
    (∀ Z i, (Vᴴ *ᵥ label (M Z)) i = p i * (Uᴴ *ᵥ label Z) i) →
    ∀ n, mpCompact M (hn U n) = (∏ i, p i ^ n i) • hn V n
  norm2_hn : ∀u ι U, ∀ n, norm2 (hn U n) = 1
  ip_hn : ∀u ι U, ∀ n m, ip2 (hn U n) (hn U m) = if n = m then 1 else 0

class BoundsTheory : Prop where
  summable_weight : ∀ι ι, Summable fun n : ι → ℕ ↦ (weight n ^ (2*Fintype.card ι))⁻¹
  spn_hn_est : ∀ι ι, ∀ k, ∃ C, 0 < C ∧ ∀ ⦃U : Matrix ι ι ℂ⦄, Uᴴ * U = 1 →
    ∀ n, spn k (hn U n) ≤ C * weight n ^ (k + Fintype.card ι + 2)
  coeff_hn_est : ∀ι ι, ∀ k, ∃ C, 0 < C ∧ ∀ ⦃U : Matrix ι ι ℂ⦄, Uᴴ * U = 1 →
    ∀ ⦃a⦄, Rapid a → ∀ n,
      weight n ^ k * ‖ip2 (hn U n) a‖ ≤ C * spn (2*k + Fintype.card ι + 1) a

class CompletenessTheory : Prop where
  synth_coeff_hn : ∀u ι U, ∀ {a}, Rapid a → oscSynth (hn U) (oscCoeff (hn U) a) = a

export LadderTheory (rapOp_create create_smul rapOp_annih annih_smul ip_create annih_coherent
  annih_create number_eq rapOp_number number_smul ip_number spn_number_est)
export HermiteTheory (rapid_hn ip_hn_coherent hn_zero create_hn annih_hn number_hn conj_hn_one
  SFT_hn mp_hn norm2_hn ip_hn)
export BoundsTheory (summable_weight spn_hn_est coeff_hn_est)
export CompletenessTheory (synth_coeff_hn)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
  [HermiteTheory] [BoundsTheory]

theorem system_hn (hU : Uᴴ * U = 1) :
    OscSystem weight (Fintype.card ι) (hn U) where
  one_le _ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  summable := summable_weight
  rapid := rapid_hn hU
  norm2 := norm2_hn hU
  ortho h := by rw [ip_hn hU, ite_eq_right h]
  spn_est k := by
    obtain ⟨C,hC,h⟩ := spn_hn_est (ι:=ι) k
    exact ⟨C,hC,h hU⟩
  coeff_est k := by
    obtain ⟨C,hC,h⟩ := coeff_hn_est (ι:=ι) k
    exact ⟨C,hC,h hU⟩

theorem rapSum_hn (hU : Uᴴ * U = 1) {a} (ha : Rapid a) :
    RapSum (fun n ↦ ip2 (hn U n) a • hn U n) :=
  (system_hn hU).rapSum ((system_hn hU).coeff_rapid ha)

variable [SchAPI] [CompletenessTheory]

theorem hasSum_hn (hU : Uᴴ * U = 1) {a} (ha : Rapid a)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : (X ι → ℂ) → F} (hT : RapObs T) :
    HasSum (fun n ↦ T (ip2 (hn U n) a • hn U n)) (T a) := by
  have h := system_hn hU
  have hs := h.hasSum (h.coeff_rapid ha) hT
  rw [synth_coeff_hn hU ha] at hs
  exact hs

theorem lim_hn (hU : Uᴴ * U = 1) {a} (ha : Rapid a) :
    RapLim (fun s : Finset (ι → ℕ) ↦ ∑ n ∈ s, ip2 (hn U n) a • hn U n) Filter.atTop a := by
  have h := system_hn hU
  have hl := h.lim (h.coeff_rapid ha)
  rw [synth_coeff_hn hU ha] at hl
  exact hl

theorem parseval_hn (hU : Uᴴ * U = 1) {a b} (ha : Rapid a) (hb : Rapid b) :
    HasSum (fun n ↦ conj (ip2 (hn U n) a) * ip2 (hn U n) b) (ip2 a b) := by
  have h := system_hn hU
  have hs := h.ip_synth (h.coeff_rapid hb) ha
  rw [synth_coeff_hn hU hb] at hs
  exact hs

end Osc

/-! ## Two-spinor labels and rotations -/

namespace Grav

def labelV (Z : V 4 × V 4) : CV 2 :=
  (2:ℂ)⁻¹ • (Spin.asSpin Z.1 + Complex.I • Spin.asSpin Z.2)

def labelW (Z : V 4 × V 4) : CV 2 :=
  (2:ℂ)⁻¹ • (Spin.asSpin Z.1 - Complex.I • Spin.asSpin Z.2)

def center (v w : CV 2) : V 4 × V 4 :=
  (Spin.asReal (v+w), Spin.asReal (-Complex.I • (v-w)))

def rotPhase (A B : CM 2) (Z : V 4 × V 4) : V 4 × V 4 :=
  center (A *ᵥ labelV Z) (B *ᵥ labelW Z)

def rotate (A B : CM 2) : GravOsc → GravOsc :=
  mpCompact (rotPhase A B)

class BeamTheory : Prop where
  labelV_center (v w) : labelV (center v w) = v
  labelW_center (v w) : labelW (center v w) = w
  center_label (Z) : center (labelV Z) (labelW Z) = Z
  ip_label (Z W) :
    star (labelV Z) ⬝ᵥ labelV W + star (labelW W) ⬝ᵥ labelW Z =
      (pairing Z W + Complex.I * dispPair Z W) / 2
  coherent_eq (x ξ) : coherent x ξ = disp (x,ξ) oscVac
  beam_label (Z) :
    beam (labelV Z) (labelW Z) =
      (π * Complex.exp ((pairing Z Z : ℂ) / 4)) • coherent Z.1 Z.2
  ip2_beam (v w v' w') : ip2 (beam v w) (beam v' w') =
    π^2 * Complex.exp (star v ⬝ᵥ v' + star w' ⬝ᵥ w)
  beam_phase (θ v w x) :
    beam v w (Spin.phase θ x) =
      beam (Complex.exp (-Complex.I * θ) • v) (Complex.exp (-Complex.I * θ) • w) x
  rotation_rotPhase {A B : CM 2} :
    Aᴴ * A = 1 → Bᴴ * B = 1 → PhaseRotation (rotPhase A B)

export BeamTheory (labelV_center labelW_center center_label ip_label coherent_eq beam_label
  ip2_beam beam_phase rotation_rotPhase)

variable [BeamTheory]

theorem coherent_label (x ξ) :
    coherent x ξ = ((π : ℂ)⁻¹ * Complex.exp (-(pairing (x,ξ) (x,ξ) : ℂ) / 4)) •
      beam (labelV (x,ξ)) (labelW (x,ξ)) := by
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [beam_label, smul_smul, mul_mul_mul_comm, inv_mul_cancel₀ hp,
    neg_div, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    one_mul, one_smul]

theorem beam_eq (v w) :
    beam v w =
      (π * Complex.exp ((star v ⬝ᵥ v + star w ⬝ᵥ w) / 2)) •
        coherent (center v w).1 (center v w).2 := by
  have hi := ip_label (center v w) (center v w)
  rw [labelV_center, labelW_center, dispPair_self, Complex.ofReal_zero, mul_zero, add_zero] at hi
  rw [hi, div_div, show (2:ℂ)*2 = 4 from by norm_num,
    ← beam_label, labelV_center, labelW_center]

theorem norm2_coherent (x ξ) : norm2 (coherent x ξ) = 1 := by
  rw [coherent_eq, norm2_disp, norm2_oscVac]

variable [SchAPI]

theorem rapid_coherent (x ξ) : Rapid (coherent x ξ) := by
  rw [coherent_eq]
  exact rapid_oscVac.disp _

theorem rapid_beam (v w) : Rapid (beam v w) := by
  rw [beam_eq]
  exact (rapid_coherent ..).smul _

variable {A B : CM 2} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1)
  {a b : GravOsc}
include hA hB

theorem rapOp_rotate : RapOp (rotate A B) :=
  (rotation_rotPhase hA hB).rapOp_mp

omit hA hB [SchAPI] [BeamTheory] in
theorem rotate_smul (A B) (c : ℂ) (a) :
    rotate A B (c • a) = c • rotate A B a :=
  mpCompact_smul ..

theorem ip2_rotate (ha : Rapid a) (hb : Rapid b) :
    ip2 (rotate A B a) (rotate A B b) = ip2 a b :=
  (rotation_rotPhase hA hB).ip2_mp ha hb

theorem wigner_rotate (ha : Rapid a) (hb : Rapid b) (Z) :
    wigner (rotate A B a) (rotate A B b) (rotPhase A B Z) = wigner a b Z :=
  (rotation_rotPhase hA hB).wigner_mp ha hb Z

theorem rotate_coherent (x ξ) :
    rotate A B (coherent x ξ) =
      coherent (rotPhase A B (x,ξ)).1 (rotPhase A B (x,ξ)).2 := by
  rw [coherent_eq, coherent_eq]
  exact (rotation_rotPhase hA hB).mp_coherent (x,ξ)

theorem rotate_beam (v w) :
    rotate A B (beam v w) = beam (A *ᵥ v) (B *ᵥ w) := by
  let Z := center v w
  have hv : labelV Z = v := labelV_center ..
  have hw : labelW Z = w := labelW_center ..
  rw [← hv, ← hw, beam_label, rotate_smul, rotate_coherent hA hB,
    ← (rotation_rotPhase hA hB).pair Z, ← beam_label]
  simp only [rotPhase, labelV_center, labelW_center]

end Grav

section BeamExt
open Grav
variable [SchAPI] [Grav.BeamTheory] {a : GravOsc}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem RapObs.ext_smul_beam {S T : GravOsc → F}
    (hS : RapObs S) (hT : RapObs T)
    (h : ∀ v w (c : ℂ), S (c • beam v w) = T (c • beam v w))
    (ha : Rapid a) : S a = T a := by
  refine hS.ext_disp hT rapid_oscVac norm2_oscVac (fun Z c ↦ ?_) ha
  obtain ⟨x,ξ⟩ := Z
  rw [← coherent_eq, coherent_label, smul_smul, h]

theorem RapObs.ext_beam [SMul ℂ F] {S T : GravOsc → F}
    (hS : RapObs S) (hT : RapObs T)
    (hs : ∀ (c : ℂ) ⦃f⦄, Rapid f → S (c • f) = c • S f)
    (ht : ∀ (c : ℂ) ⦃f⦄, Rapid f → T (c • f) = c • T f)
    (h : ∀ v w, S (beam v w) = T (beam v w))
    (ha : Rapid a) : S a = T a :=
  hS.ext_smul_beam hT (fun v w c ↦ by rw [hs c (rapid_beam ..), ht c (rapid_beam ..), h]) ha

theorem Grav.observe_eq (values : CV 2 → CV 2 → ℂ) {T : GravOsc → ℂ}
    (hT : RapObs T)
    (ht : ∀ (c : ℂ) ⦃f⦄, Rapid f → T (c • f) = c * T f)
    (h : ∀ v w, T (beam v w) = values v w)
    (ha : Rapid a) : Grav.observe values a = T a := by
  let P := fun L : GravOsc → ℂ ↦ RapObs L ∧
    (∀ (c : ℂ) f, Rapid f → L (c • f) = c * L f) ∧
    ∀ v w, L (beam v w) = values v w
  have he : P (Grav.observe values) :=
    Classical.epsilon_spec (show ∃ L, P L from ⟨T,hT,ht,h⟩)
  exact he.1.ext_beam hT he.2.1 ht (fun v w ↦ (he.2.2 v w).trans (h v w).symm) ha

end BeamExt

/-! ## Circular basis

With blocks of size two, in the real-column ordering, we use
`U = [I I; −iI iI]/√2`. The creation operators in the first block
contribute charge +1.
-/

namespace Grav

def fockBasis : CM 4 :=
  let r := (Real.sqrt 2 : ℂ)⁻¹
  let s := Complex.I * r
  Matrix.of (arr4
    (arr4 r 0 r 0)
    (arr4 0 r 0 r)
    (arr4 (-s) 0 s 0)
    (arr4 0 (-s) 0 s))

def charge (n : Fin 4 → ℕ) : ℤ := (n 0 : ℤ) + n 1 - n 2 - n 3

def idxL (i : Fin 2) : Fin 4 := Fin.castAdd 2 i
def idxR (i : Fin 2) : Fin 4 := Fin.natAdd 2 i

def circular (n : Fin 4 → ℕ) : GravOsc := Osc.hn fockBasis n

/-- Real-symmetric quadratic multiplier `Re(conj λ_i λ_j)`. -/
def quadMul (i j : Fin 2) (a : GravOsc) : GravOsc := fun x ↦
  (conj (Spin.asSpin x i) * Spin.asSpin x j).re * a x

class CircularTheory : Prop where
  unitary_fockBasis : fockBasisᴴ * fockBasis = 1
  label_L (Z) (i) : (fockBasisᴴ *ᵥ Osc.label Z) (idxL i) = labelV Z i
  label_R (Z) (i) : (fockBasisᴴ *ᵥ Osc.label Z) (idxR i) = conj (labelW Z i)
  circular_phase (n θ x) : circular n (Spin.phase θ x) =
    Complex.exp (-(charge n : ℂ) * Complex.I * θ) * circular n x
  proj_circular (n) :
    proj (circular n) = if charge n = 4 then circular n else 0
  asSpin_mul_circular (i n x) :
    Spin.asSpin x i * circular n x =
      Real.sqrt ((n (idxR i) : ℝ) + 1) * circular (Osc.up (idxR i) n) x +
      Real.sqrt (n (idxL i)) * circular (Osc.down (idxL i) n) x
  conj_asSpin_mul_circular (i n x) :
    conj (Spin.asSpin x i) * circular n x =
      Real.sqrt ((n (idxL i) : ℝ) + 1) * circular (Osc.up (idxL i) n) x +
      Real.sqrt (n (idxR i)) * circular (Osc.down (idxR i) n) x
  rapOp_quadMul (i j) : RapOp (quadMul i j)
  state_quadMul (i j) {a} : State a → State (quadMul i j a)

export CircularTheory (unitary_fockBasis label_L label_R circular_phase proj_circular
  asSpin_mul_circular conj_asSpin_mul_circular rapOp_quadMul state_quadMul)

class EnergyTheory : Prop where
  rapOp_energy : RapOp energy
  energy_smul {a} : Rapid a → ∀ c : ℂ, energy (c • a) = c • energy a
  ip2_energy {a b} : Rapid a → Rapid b → ip2 (energy a) b = ip2 a (energy b)
  spn_energy_est (k : ℕ) : ∃ C, 0 < C ∧ ∀ ⦃a⦄, Rapid a →
    spn k (energy a) ≤ C * spn (k+2) a
  energy_eq {a} : Rapid a →
    energy a = (4:ℂ)⁻¹ • ((fun x ↦ (pairing x x : ℂ) * a x) +
      iSFT (fun x ↦ (pairing x x : ℂ) * SFT a x))
  energy_circular (n) :
    energy (circular n) = ((Osc.deg n : ℂ)/2 + 1) • circular n
  energy_proj {a} : Rapid a → energy (proj a) = proj (energy a)
  state_energy {a} : State a → State (energy a)
  state_rotate {A B : CM 2} : Aᴴ * A = 1 → Bᴴ * B = 1 →
    ∀ {a}, State a → State (rotate A B a)

export EnergyTheory (rapOp_energy energy_smul ip2_energy spn_energy_est energy_eq
  energy_circular energy_proj state_energy state_rotate)

end Grav

/-! ## Charge four -/

namespace GMode
open Grav

def occupation (k : GMode) : Fin 4 → ℕ :=
  arr4 (k.1 + 4 - k.2.1.val) k.2.1.val (k.1 - k.2.2.val) k.2.2.val

theorem deg_occupation (k : GMode) : Osc.deg k.occupation = 2*k.1+4 := by
  simp only [Osc.deg, occupation, Fin.sum_univ_four, arr4_0, arr4_1, arr4_2, arr4_3]
  omega

theorem charge_occupation (k : GMode) : charge k.occupation = 4 := by
  simp only [charge, occupation, arr4_0, arr4_1, arr4_2, arr4_3]
  omega

theorem injective_occupation : Function.Injective occupation := by
  rintro ⟨n,i,j⟩ ⟨m,r,s⟩ h
  have hd := congrArg Osc.deg h
  simp only [deg_occupation] at hd
  obtain rfl : n = m := by omega
  obtain rfl : i = r := Fin.ext (congrFun h 1)
  obtain rfl : j = s := Fin.ext (congrFun h 3)
  rfl

theorem exists_occupation {n : Fin 4 → ℕ} (h : charge n = 4) :
    ∃ k, occupation k = n := by
  unfold charge at h
  refine ⟨⟨n 2 + n 3, ⟨n 1, by omega⟩, ⟨n 3, by omega⟩⟩, ?_⟩
  funext i
  fin_cases i <;> simp [occupation]
  omega

/-- Identification of the charge-four modes. -/
class FockTheory : Prop where
  fock_eq (k : GMode) : k.fock = circular k.occupation
  fock_ip2_beam (k : GMode) (v w) : ip2 k.fock (beam v w) = π * k.monomial v w

export FockTheory (fock_eq fock_ip2_beam)

def weight (k : GMode) : ℝ := k.freq

theorem one_le_weight (k : GMode) : 1 ≤ k.weight := by
  unfold weight freq
  exact_mod_cast (by omega : 1 ≤ k.1 + 3)

theorem occupation_weight (k : GMode) :
    k.weight ≤ Osc.weight k.occupation ∧ Osc.weight k.occupation ≤ 2*k.weight := by
  unfold weight freq Osc.weight
  rw [deg_occupation]
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) k.1]

theorem summable_weight [Osc.BoundsTheory] :
    Summable fun k : GMode ↦ (k.weight ^ 8)⁻¹ := by
  have h : Summable fun n : Fin 4 → ℕ ↦ (Osc.weight n ^ 8)⁻¹ := by
    simpa only [Fintype.card_fin] using Osc.summable_weight (ι:=Fin 4)
  refine ((h.comp_injective injective_occupation).mul_left (2^8)).of_nonneg_of_le
    (fun k ↦ by positivity) (fun k ↦ ?_)
  have hk : 0 < k.weight := zero_lt_one.trans_le (one_le_weight k)
  have ho := k.occupation_weight
  dsimp only [Function.comp_apply]
  have hp := hk.trans_le ho.1
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← mul_pow]
  exact pow_le_pow_left₀ hp.le ho.2 _

variable [FockTheory]

theorem energy_fock [EnergyTheory] (k : GMode) :
    energy k.fock = (k.freq : ℂ) • k.fock := by
  rw [fock_eq, energy_circular, deg_occupation, freq]
  push_cast
  congr 1
  ring

variable [CircularTheory] [Osc.HermiteTheory]

theorem rapid_fock (k : GMode) : Rapid k.fock := by
  rw [fock_eq]
  exact Osc.rapid_hn unitary_fockBasis _

theorem state_fock (k : GMode) : State k.fock where
  rapid := k.rapid_fock
  chiral θ x := by
    rw [fock_eq, circular_phase, charge_occupation, Int.cast_ofNat]

theorem norm2_fock (k : GMode) : norm2 k.fock = 1 := by
  rw [fock_eq]
  exact Osc.norm2_hn unitary_fockBasis _

theorem ip2_fock (k l : GMode) :
    ip2 k.fock l.fock = if k = l then 1 else 0 := by
  rw [fock_eq, fock_eq, circular, circular, Osc.ip_hn unitary_fockBasis]
  simp only [injective_occupation.eq_iff]

theorem SFT_fock (k : GMode) : SFT k.fock = ((-1:ℂ) ^ k.1) • k.fock := by
  rw [fock_eq, circular, Osc.SFT_hn unitary_fockBasis, deg_occupation, pow_add, pow_mul,
    show (-Complex.I)^4 = ((-Complex.I)^2)^2 from pow_mul _ 2 2, neg_sq, Complex.I_sq]
  norm_num

variable [Osc.BoundsTheory]

omit [Osc.HermiteTheory] in
theorem spn_fock_est (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : GMode, spn n k.fock ≤ C * (k.freq : ℝ) ^ (n+6) := by
  obtain ⟨C,hC,h⟩ := Osc.spn_hn_est (ι:=Fin 4) n
  rw [Fintype.card_fin, show n+4+2 = n+6 by omega] at h
  refine ⟨C * 2^(n+6), by positivity, fun k ↦ ?_⟩
  rw [fock_eq, mul_assoc, ← mul_pow]
  refine (h unitary_fockBasis k.occupation).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have ho := k.occupation_weight
  exact pow_le_pow_left₀ (zero_le_one.trans ((one_le_weight k).trans ho.1)) ho.2 _

omit [Osc.HermiteTheory] in
theorem coeff_fock_est (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃a⦄, Rapid a → ∀ k : GMode,
      (k.freq : ℝ) ^ n * ‖ip2 k.fock a‖ ≤ C * spn (2*n+5) a := by
  obtain ⟨C,hC,h⟩ := Osc.coeff_hn_est (ι:=Fin 4) n
  rw [Fintype.card_fin] at h
  refine ⟨C, hC, fun a ha k ↦ ?_⟩
  rw [fock_eq]
  refine le_trans ?_ (h unitary_fockBasis ha k.occupation)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans k.one_le_weight) k.occupation_weight.1 n)
    (norm_nonneg _)

theorem system_fock : OscSystem weight 4 fock where
  one_le := one_le_weight
  summable := summable_weight
  rapid := rapid_fock
  norm2 := norm2_fock
  ortho h := by rw [ip2_fock, ite_eq_right h]
  spn_est := spn_fock_est
  coeff_est := coeff_fock_est

def synth : (GMode → ℂ) → GravOsc := oscSynth fock

def coeff : GravOsc → GMode → ℂ := oscCoeff fock

omit [FockTheory] [CircularTheory] [Osc.HermiteTheory] [Osc.BoundsTheory] in
theorem coeff_apply (a : GravOsc) (k : GMode) : coeff a k = ip2 k.fock a := rfl

theorem rapid_coeff {a} (ha : Rapid a) : RapidSeq weight (coeff a) :=
  system_fock.coeff_rapid ha

theorem rapSum_fock {a} (ha : Rapid a) :
    RapSum (fun k : GMode ↦ coeff a k • k.fock) :=
  system_fock.rapSum (rapid_coeff ha)

variable [SchAPI] {u : GMode → ℂ}

theorem state_synth (hu : RapidSeq weight u) : State (synth u) where
  rapid := system_fock.rapid_synth hu
  chiral θ x := by
    unfold synth oscSynth
    simp_rw [fun k : GMode ↦ k.state_fock.chiral θ x]
    simp_rw [← tsum_mul_left]
    simp only [mul_left_comm (Complex.exp _)]

theorem coeff_synth (hu : RapidSeq weight u) : coeff (synth u) = u :=
  system_fock.coeff_synth hu

theorem spn_synth_est (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃v : GMode → ℂ⦄, RapidSeq weight v → ∀ ⦃R : ℝ⦄,
      (∀ k : GMode, (k.freq : ℝ) ^ (n+14) * ‖v k‖ ≤ R) →
      spn n (synth v) ≤ C * R := by
  obtain ⟨C,hC,h⟩ := system_fock.spn_synth_est n
  exact ⟨C, hC, fun v hv R hr ↦ h hv (le_trans (by positivity) (hr ⟨0,0,0⟩)) hr⟩

end GMode

namespace GMode
open Grav

class ExpansionTheory : Prop where
  /-- Charge-4 projection expansion with the *original* coefficients. -/
  synth_coeff_proj {a} : Rapid a → synth (coeff a) = proj a
  synth_coeff {a} : State a → synth (coeff a) = a

export ExpansionTheory (synth_coeff_proj synth_coeff)

variable [SchAPI] [Osc.HermiteTheory] [Osc.BoundsTheory] [CircularTheory]
  [FockTheory] [ExpansionTheory] {a b : GravOsc}

theorem lim_fock (ha : State a) :
    RapLim (fun s : Finset GMode ↦ ∑ k ∈ s, coeff a k • k.fock) Filter.atTop a := by
  have h : RapLim _ _ (synth (coeff a)) := system_fock.lim (rapid_coeff ha.rapid)
  rw [synth_coeff ha] at h
  exact h

theorem hasSum_fock {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ha : State a) {T : GravOsc → F} (hT : RapObs T) :
    HasSum (fun k : GMode ↦ T (coeff a k • k.fock)) (T a) := by
  have h : HasSum _ (T (synth (coeff a))) := system_fock.hasSum (rapid_coeff ha.rapid) hT
  rw [synth_coeff ha] at h
  exact h

theorem parseval_fock (ha : Rapid a) (hb : State b) :
    HasSum (fun k ↦ conj (coeff a k) * coeff b k) (ip2 a b) := by
  have h : HasSum _ (ip2 a (synth (coeff b))) := system_fock.ip_synth (rapid_coeff hb.rapid) ha
  rw [synth_coeff hb] at h
  exact h

theorem norm2_parseval (ha : State a) :
    HasSum (fun k ↦ ‖coeff a k‖ ^ 2) (norm2 a ^ 2) := by
  have h : HasSum _ (norm2 (synth (coeff a)) ^ 2) :=
    system_fock.norm2_synth (rapid_coeff ha.rapid)
  rw [synth_coeff ha] at h
  exact h

theorem spn_from_coeff_est (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃a⦄, State a → ∀ ⦃R : ℝ⦄,
      (∀ k : GMode, (k.freq : ℝ) ^ (n+14) * ‖coeff a k‖ ≤ R) → spn n a ≤ C * R := by
  obtain ⟨C,hC,h⟩ := spn_synth_est n
  refine ⟨C,hC,fun a ha R hr ↦ ?_⟩
  rw [← synth_coeff ha]
  exact h (rapid_coeff ha.rapid) hr

omit [SchAPI] [Osc.HermiteTheory] [Osc.BoundsTheory] [CircularTheory] [FockTheory] in
theorem coeff_ext (ha : State a) (hb : State b) (h : ∀ k, coeff a k = coeff b k) : a = b := by
  rw [← synth_coeff ha, funext h, synth_coeff hb]

theorem coeff_proj (ha : Rapid a) : coeff (proj a) = coeff a := by
  rw [← synth_coeff_proj ha, coeff_synth (rapid_coeff ha)]

omit [SchAPI] [Osc.BoundsTheory] [ExpansionTheory] in
theorem coeff_energy [EnergyTheory] (ha : Rapid a) (k : GMode) :
    coeff (energy a) k = k.freq * coeff a k := by
  rw [coeff_apply, ← ip2_energy k.rapid_fock ha, energy_fock, ip2_smul_left,
    map_natCast, coeff_apply]

omit [Osc.BoundsTheory] [ExpansionTheory] in
theorem coeff_SFT (ha : Rapid a) (k : GMode) :
    coeff (SFT a) k = (-1:ℂ) ^ k.1 * coeff a k := by
  rw [coeff_apply, coeff_apply, ← k.rapid_fock.ip2_SFT ha, SFT_fock,
    ip2_smul_left, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
  simp

end GMode

/-! ## Cyclicity -/

namespace Grav

class CyclicTheory : Prop where
  /-- The charge-four finite-level system is generated from its ground
  modes under the real-symmetric quadratic multiplications. -/
  cyclic (P : GravOsc → Prop)
    (ground : ∀ k : GMode, k.1 = 0 → P k.fock)
    (add : ∀ {a b}, State a → State b → P a → P b → P (a+b))
    (smul : ∀ (c : ℂ) {a}, State a → P a → P (c • a))
    (quad : ∀ i j {a}, State a → P a → P (quadMul i j a)) :
    ∀ k : GMode, P k.fock
  /-- Irreducibility form of cyclicity with orthogonality between energies.
  Only separate continuity is needed; real-linearity on the full Rapid
  space for convenience. -/
  sesqui_unique (B : GravOsc → GravOsc → ℂ)
    (left : ∀ {b}, State b → RapObs (fun a ↦ B a b))
    (right : ∀ {a}, State a → RapObs (B a))
    (smul_left : ∀ (c : ℂ) {a b}, State a → State b → B (c • a) b = conj c * B a b)
    (smul_right : ∀ (c : ℂ) {a b}, State a → State b → B a (c • b) = c * B a b)
    (orth : ∀ k l : GMode, k.freq ≠ l.freq → B k.fock l.fock = 0)
    (quad : ∀ i j {a b}, State a → State b → B (quadMul i j a) b = B a (quadMul i j b)) :
    ∃ c : ℂ, ∀ ⦃a b⦄, State a → State b → B a b = c * ip2 a b

export CyclicTheory (cyclic sesqui_unique)

end Grav

/-- Combined assembly contract. -/
class OscAPI : Prop extends
  Osc.LadderTheory,
  Osc.HermiteTheory,
  Osc.BoundsTheory,
  Osc.CompletenessTheory,
  Grav.BeamTheory,
  Grav.CircularTheory,
  Grav.EnergyTheory,
  GMode.FockTheory,
  GMode.ExpansionTheory,
  Grav.CyclicTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
