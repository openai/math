module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Wave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignPolarity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierSupport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroLinearUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

/-!
# More on renewal (He)

* Tools on masks (see He2.3; also He4.1). We use the canonical ray coordinates on all
  branches. An observable `a` in these coordinates is quantized
  with symbol `a(x, ξ)` or `a(x, −ξ)` on a branch according to its
  polarization. `Glyph`: masks with scalar such symbols, supported
  in a given set at high frequencies. `band`: smooth annular masks.
* `ExtraAPI` (see He2.2, He2.3): variants with microlocal mask; and for evolution of
  a single sign.
* `NearWave`: robustness hypothesis. `NearAPI`: powers in this
  setting. `CostAPI`: energy test for evolutions with source,
  to show robustness.
* `LateAPI`: annular dispersion (He5.2–He6).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
namespace He
open scoped Extensions.Matrix FilterAll

open Set Filter Micro Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "Z" => PS 3
local notation "Op3 " I:arg => FOp 3 I I
local notation "Fields " I:arg => ℝ → WC 3 I
local notation "Mat " I:arg => Matrix I I ℂ

variable {B I : Type}

/-- Compatibility with Linear.Ultra. -/
lemma credit_iff [Fintype I] {b : Budget} {P : ℝ} {v : Hy (Fields I)}
    {d : Damp} {k : Hy ℝ} {c : Hy (WaveChoice 3)} {j : ℝ} :
    Credit b P v d k c j ↔ UWPOn b (fixedQ (waveWt j)) (Icc 0 P) (wave c d k v) := by
  constructor
  · rintro ⟨_, hc, h⟩
    exact .mk fun _ _ hst hs => ⟨_, hc, filter_all _ => (¡h) _ _ ¡hst ¡hs⟩
  · rintro ⟨_, hc, h⟩
    exact ⟨_, hc, h.mono fun g _ _ => g.wp⟩

/-! ## Canonical observable symbols -/

abbrev turn (σ : Bool) : Z → Z := dilPhase (pol σ)

@[simp] lemma turn_turn (σ : Bool) (z : Z) : turn σ (turn σ z) = z :=
  dilPhase_pol_pol ..

lemma turn_nz {z : Z} (hz : z.2 ≠ 0) (σ : Bool) : (turn σ z).2 ≠ 0 :=
  dilPhase_nonzero (pol_ne σ) hz

lemma turn_rad (σ : Bool) (z : Z) : rad (turn σ z).2 = rad z.2 := by
  cases σ <;> simp only [turn, dilPhase, rad_smul, pol_false, pol_true, abs_neg, abs_one, one_mul]

lemma turn_brk (σ : Bool) (z : Z) : brk (turn σ z).2 = brk z.2 := by
  cases σ <;> simp [turn, dilPhase, pol, brk]

lemma nz_high {b : Budget} {z : Hy Z} (hz : 1 ≺[b] brk z.2) :
    Ev (z.2 ≠ 0) := by
  filter_upwards [hz.strict.lt] with i hi
  intro h
  simp [h, brk] at hi

lemma high_turn {b : Budget} {z : Hy Z} (hz : 1 ≺[b] brk z.2) (σ : Bool) :
    1 ≺[b] brk (turn σ z).2 := by simpa only [turn_brk]

/-- Convert a branch matrix observable in canonical coordinates to
an actual symbol, block diagonal. -/
def oriented (τ : B → Bool) (a : B → Z → Mat I) :=
  sdiag fun i z => a i (turn (τ i) z)

/-- Order and derivative bounds by homogeneity, via the unit sphere. -/
def Grade {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : Budget) (k : ℕ) (m : ℝ) (a : Hy (Z → X)) : Prop :=
  Ev (HClass k m a) ∧ ∀ z : Hy Z, Ev (rad z.2 = 1) → JetAt b k 1 a z

section
variable [Fintype B] [Fintype I] [DecidableEq I]

/-- Quantization of a canonical scalar observable. -/
def Ink (b : Budget) (τ : B → Bool) (m g : ℝ) (a : Hy (B → Z → ℂ))
    (A : Hy (Op3 (B × I))) : Prop :=
  Quant b m g (oriented τ (fun i z => a i z • 1)) A

/-- Amplitude-limited mask at high frequency; its symbol must vanish off U
there. No homogeneity needed. -/
def Glyph (b : Budget) (τ : B → Bool) (U : Set Sky) (A : Hy (Op3 (B × I))) : Prop :=
  ∃ a : Hy (B → Z → ℂ), Ink b τ 0 (94/100) a A ∧
    ∀ i, ∀ z : Hy Z, 1 ≺[b] brk z.2 →
      Ev (‖a i z‖ ≤ 1 ∧ (a i z ≠ 0 → sky z ∈ U))

variable {b : Budget} {τ : B → Bool} {m g : ℝ}
variable {a c : Hy (B → Z → ℂ)} {A C : Hy (Op3 (B × I))}

namespace Ink
open scoped RealArith

lemma quant (h : Ink b τ m g a A) : Quant b m g
    (sdiag fun i z => a i (turn (τ i) z) • 1) A := h

lemma glyph {U : Set Sky} (h : Ink b τ 0 (94/100) a A)
    (ha : ∀ i, ∀ z : Hy Z, 1 ≺[b] brk z.2 →
      Ev (‖a i z‖ ≤ 1 ∧ (a i z ≠ 0 → sky z ∈ U))) :
    Glyph b τ U A := ⟨_, h, ha⟩

variable [QuantBaseAPI]

lemma ord (h : Ink b τ m g a A) : OrdOp b m A :=
  h.quant.ord

lemma mono (h : Ink b τ m g a A) {b' : Budget} (hb : b ≤ b') :
    Ink b' τ m g a A :=
  h.quant.mono hb

lemma weaken (h : Ink b τ m g a A) {m' g' : ℝ}
    (hm : m ≤ m' := by rarith) (he : m - g ≤ m' - g' := by rarith)
    (hg : 0 ≤ g' := by rarith) :
    Ink b τ m' g' a A :=
  h.quant.weaken hm he hg

lemma gain (h : Ink b τ m g a A) (g' : ℝ)
    (hle : g' ≤ g := by rarith) (hg : 0 ≤ g' := by rarith) :
    Ink b τ m g' a A :=
  h.weaken le_rfl (sub_le_sub_left hle _) hg

lemma congrOp (h : Ink b τ m g a A) (he : Ev (A = C)) : Ink b τ m g a C :=
  h.quant.congrOp he

lemma congrHigh (h : Ink b τ m g a A)
    (he : ∀ i, ∀ z : Hy Z, 1 ≺[b] brk z.2 → Ev (a i z = c i z)) :
    Ink b τ m g c A := by
  refine h.quant.congrHigh fun z hz => ?_
  have e : Ev (∀ i, a i (turn (τ i) z) = c i (turn (τ i) z)) :=
    eventually_all.mpr fun i => he i _ (high_turn hz _)
  exact e.mono fun e => congrArg mdiag (funext fun i => congrArg (· • _) (e i))

lemma error (h : Ink b τ m g a A)
    (he : ∀ i, ∀ z : Hy Z, 1 ≺[b] brk z.2 → Ev (a i z = 0)) :
    OrdOp b (m-g) A := by
  have h := (h.congrHigh (c := fun _ _ => 0) he).quant
  simp only [zero_smul] at h
  erw [sdiag_zero] at h
  exact h.ordZero

lemma zero (hg : 0 ≤ g := by rarith) :
    Ink (I := I) b τ m g (fun _ _ => 0) 0 := by
  simp only [Ink, oriented, zero_smul]
  erw [sdiag_zero]
  exact Quant.zero hg

lemma add (h : Ink b τ m g a A) (k : Ink b τ m g c C) :
    Ink b τ m g (fun i z => a i z + c i z) (A+C) := by
  simp only [Ink, oriented, add_smul]
  exact h.quant.add_diag k.quant

lemma sub (h : Ink b τ m g a A) (k : Ink b τ m g c C) :
    Ink b τ m g (fun i z => a i z - c i z) (A-C) := by
  simp only [Ink, oriented, sub_smul]
  exact h.quant.sub_diag k.quant

lemma smul (h : Ink b τ m g a A) {s : Hy ℂ} (hs : ‖s‖ ≲[b] 1) :
    Ink b τ m g (fun i z => s * a i z) (s • A) := by
  simp only [Ink, oriented, mul_smul]
  exact h.quant.smul_diag hs

lemma smul_const (h : Ink b τ m g a A) (s : ℂ) :
    Ink b τ m g (fun i z => s * a i z) (s • A) :=
  h.smul (b.of_bound (.const _))

lemma id [QuantInputAPI] [QuantMoreAPI] (hg : 0 ≤ g := by rarith) :
    Ink (I := I) b τ 0 g (fun _ _ => 1) LinearMap.id := by
  simp only [Ink, oriented, one_smul]
  exact (Quant.id_diag hg).lite

lemma weight [QuantInputAPI] [QuantMoreAPI] (m : ℝ) (hg : 0 ≤ g := by rarith) :
    Ink (I := I) b τ m g (fun _ z => (brk z.2 ^ m : ℝ)) (weightOp (vsob m)) := by
  simp only [Ink, oriented, turn_brk, Complex.coe_smul]
  exact (Quant.weight_diag _ hg).lite

variable [QuantCompAPI]

omit [QuantBaseAPI] in
lemma adj (h : Ink b τ m g a A) :
    Ink b τ m g (fun i z => star (a i z)) (Micro.adj A) := by
  simpa only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one] using! h.quant.adj_diag

omit [QuantBaseAPI] in
lemma comp (h : Ink b τ m g a A) {l : ℝ} (k : Ink b τ l g c C)
    (hg : g ≤ 99/100 := by rarith) :
    Ink b τ (m+l) g (fun i z => a i z * c i z) (A ∘ₗ C) := by
  simpa only [smul_mul_assoc, one_mul, smul_smul] using! h.quant.comp_diag k.quant hg

lemma comm (h : Ink b τ m g a A) {l : ℝ} (k : Ink b τ l g c C)
    (hg : g ≤ 99/100 := by rarith) :
    OrdOp b (m+l-g) ((A ∘ₗ C) - (C ∘ₗ A)) := by
  have h' := k.comp h hg
  rw [add_comm l m] at h'
  exact ((h.comp k hg).sub h').error fun _ _ _ => .of_forall (sub_eq_zero.mpr (mul_comm ..))

lemma liftSob [QuantInputAPI] [QuantMoreAPI]
    (h : Ink b τ m g a A) (s : ℝ)
    (hg : g ≤ 99/100 := by rarith) (hg' : 0 ≤ g := by rarith) :
    Ink b τ m g a (Micro.liftSob s A) := by
  have h' := (weight s hg').comp (h.comp (weight (-s) hg') hg) hg
  rw [show s + (m + -s) = m by abel] at h'
  exact h'.congrHigh fun i z _ => .of_forall (by
    intro
    rw [mul_left_comm, ← Complex.ofReal_mul, ← Real.rpow_add (brk_pos _), add_neg_cancel,
      Real.rpow_zero, Complex.ofReal_one, mul_one])

end Ink

namespace Glyph

variable {U V : Set Sky}

lemma subset (h : Glyph b τ U A) (hu : U ⊆ V) : Glyph b τ V A :=
  let ⟨_, q, e⟩ := h
  ⟨_, q, fun i z hz => (e i z hz).mono fun p => ⟨p.1, fun hn => hu (p.2 hn)⟩⟩

lemma univ (h : Glyph b τ U A) : Glyph b τ Set.univ A := h.subset (subset_univ _)

variable [QuantBaseAPI]

lemma mono (h : Glyph b τ U A) {b' : Budget} (hb : b ≤ b') : Glyph b' τ U A :=
  let ⟨_, q, e⟩ := h
  ⟨_, q.mono hb, fun i z hz => e i z (fun ho => hz (ho.mono hb))⟩

lemma congr (h : Glyph b τ U A) (he : Ev (A = C)) : Glyph b τ U C :=
  let ⟨_, q, e⟩ := h
  ⟨_, q.congrOp he, e⟩

lemma ord (h : Glyph b τ U A) : OrdOp b 0 A :=
  let ⟨_, q, _⟩ := h
  q.ord

lemma zero : Glyph (I := I) b τ U 0 :=
  ⟨_, Ink.zero, fun _ _ _ => .of_forall (by intro; simp)⟩

lemma id [QuantInputAPI] [QuantMoreAPI] :
    Glyph (I := I) b τ Set.univ LinearMap.id :=
  ⟨_, Ink.id, fun _ _ _ => .of_forall (by intro; simp)⟩

variable [QuantCompAPI]

omit [QuantBaseAPI] in
lemma adj (h : Glyph b τ U A) : Glyph b τ U (Micro.adj A) :=
  let ⟨_, q, e⟩ := h
  ⟨_, q.adj, fun i z hz => by simpa using e i z hz⟩

omit [QuantBaseAPI] in
lemma comp (h : Glyph b τ U A) (k : Glyph b τ V C) :
    Glyph b τ (U ∩ V) (A ∘ₗ C) := by
  obtain ⟨_, q, e⟩ := h
  obtain ⟨_, q', e'⟩ := k
  have t := q.comp q'
  rw [zero_add] at t
  refine ⟨_, t, fun i z hz => ?_⟩
  filter_upwards [e i z hz, e' i z hz] with n hi hk
  rw [norm_mul]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hi.1).trans hk.1,
    fun hn => ⟨hi.2 (left_ne_zero_of_mul hn), hk.2 (right_ne_zero_of_mul hn)⟩⟩

lemma liftSob [QuantInputAPI] [QuantMoreAPI] (h : Glyph b τ U A) (s : ℝ) :
    Glyph b τ U (Micro.liftSob s A) :=
  let ⟨_, q, e⟩ := h
  ⟨_, q.liftSob s, e⟩

end Glyph

/-- Quantize an observable. -/
def pen (τ : B → Bool) (a : B → Z → Mat I) : Op3 (B × I) :=
  requant (oriented τ a)

/-- Quantize a scalar. -/
def stamp (τ : B → Bool) (a : B → Z → ℝ) : Op3 (B × I) :=
  pen τ (fun i z => (a i z : ℂ) • 1)

omit [DecidableEq I] in
lemma pen_Hermitian [RequantAPI] {a : B → Z → Mat I}
    (ha : ∀ i z, z.2 ≠ 0 → (a i z)ᴴ = a i z) (i j) :
    mat (pen τ a) i j = star (mat (pen τ a) j i) := by
  have he : EqOn (fun z => (oriented τ a z)ᴴ) (oriented τ a) (freqExterior 3) := by
    intro z hz
    have hn : z.2 ≠ 0 := rad_pos_iff.mp (zero_lt_one.trans hz)
    simp only [oriented, sdiag_star]
    exact congrArg mdiag (funext fun _ => ha _ _ (turn_nz hn _))
  unfold pen
  simpa only [requant_congr he] using! mat_requant_star (oriented τ a) j i

lemma stamp_Hermitian [RequantAPI] (a : B → Z → ℝ) (i j) :
    mat (stamp (I := I) τ a) i j = star (mat (stamp τ a) j i) :=
  pen_Hermitian (by intros; simp) _ _

attribute [irreducible] pen stamp

end

/-! ## Smooth frequency bands -/

def belt (l h : ℝ) : Set (Λ 3 × I) :=
  {i | brk (freq i.1) ∈ Icc l h}

def bandSym (l h : ℝ) (ξ : V 3) :=
  Damp.hp l ξ * (1 - Damp.hp (h/2) ξ)

/-- Smooth enlargement of `[2l,h/2]`, for positive `l,h`. -/
def band (l h : ℝ) : Op3 I :=
  diagOp (fun i => bandSym l h (freq i.1))

section
variable {l h : ℝ}

lemma belt_finite [Finite I] (l h : ℝ) : (belt (I := I) l h).Finite :=
  ((freqBall 3 h).finite_toSet.prod (finite_univ : (univ : Set I).Finite)).subset
    fun _ hi => ⟨mem_freqBall.mpr ((norm_le_brk _).trans hi.2), trivial⟩

lemma belt_mono {l' h' : ℝ} (hl : l' ≤ l) (hh : h ≤ h') :
    belt (I := I) l h ⊆ belt l' h' := fun _ hi => ⟨hl.trans hi.1, hi.2.trans hh⟩

variable {x : FSeq 3 I} {s t r : ℝ}

lemma belt_shift {C : ℝ} (hc : 0 ≤ C)
    (hp : ∀ α ∈ Icc l h, 0 < α → α ^ (t-s) ≤ C)
    (hx : Supported (belt l h) x) (hx' : Ball (vsob s) x r) :
    Ball (vsob t) x (C*r) := by
  apply hx'.dom_mul hc
  intro i
  by_cases hi : i ∈ belt l h
  · have he : vsob t i = brk (freq i.1) ^ (t-s) * vsob s i := by
      simpa only [sub_add_cancel] using! Real.rpow_add (brk_pos (freq i.1)) (t-s) s
    rw [he, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp _ hi (brk_pos _))
      (mul_nonneg ((vsob s).nonneg _) (norm_nonneg _))
  · simp [hx i hi]

lemma belt_up (hh : 0 < h) (hst : s ≤ t)
    (hx : Supported (belt l h) x) (hx' : Ball (vsob s) x r) :
    Ball (vsob t) x (h ^ (t-s) * r) :=
  belt_shift (by positivity)
    (fun _ hi hp => Real.rpow_le_rpow hp.le hi.2 (sub_nonneg.mpr hst)) hx hx'

lemma belt_down (hl : 0 < l) (hst : t ≤ s)
    (hx : Supported (belt l h) x) (hx' : Ball (vsob s) x r) :
    Ball (vsob t) x (l ^ (t-s) * r) :=
  belt_shift (by positivity)
    (fun _ hi _ => Real.rpow_le_rpow_of_nonpos hl hi.1 (sub_nonpos.mpr hst)) hx hx'

lemma hp_low (ξ : V 3) (hl : brk ξ ≤ l) : Damp.hp l ξ = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one ((brk_pos ξ).trans_le hl)).mpr hl))

lemma hp_high (ξ : V 3) (hl : 0 < l) (hi : 2*l ≤ brk ξ) : Damp.hp l ξ = 1 :=
  Real.smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr
    (by rw [one_add_one_eq_two]; exact (le_div_iff₀ hl).mpr hi))

lemma hp_bounds (l : ℝ) (ξ : V 3) : Damp.hp l ξ ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma bandSym_bounds (l h : ℝ) (ξ : V 3) : bandSym l h ξ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a,b⟩ := hp_bounds l ξ
  obtain ⟨c,d⟩ := hp_bounds (h/2) ξ
  exact ⟨mul_nonneg a (sub_nonneg.mpr d), (mul_le_of_le_one_left (sub_nonneg.mpr d) b).trans (sub_le_self _ c)⟩

lemma bandSym_turn (l h : ℝ) (σ : Bool) (z : Z) :
    bandSym l h (turn σ z).2 = bandSym l h z.2 := by
  simp only [bandSym, Damp.hp, turn_brk]

lemma bandSym_mem {ξ : V 3} (hh : 0 < h) (hn : bandSym l h ξ ≠ 0) :
    brk ξ ∈ Ioo l h := by
  refine ⟨lt_of_not_ge fun he => hn ?_, lt_of_not_ge fun he => hn ?_⟩
  · rw [bandSym, hp_low _ he, zero_mul]
  · rw [bandSym, hp_high _ (half_pos hh) (by rwa [two_mul, add_halves]),
      sub_self, mul_zero]

lemma bandSym_plateau (hl : 0 < l) {ξ : V 3} (hi : brk ξ ∈ Icc (2*l) (h/2)) :
    bandSym l h ξ = 1 := by
  rw [bandSym, hp_high _ hl hi.1, hp_low _ hi.2, sub_zero, mul_one]

lemma band_apply (l h : ℝ) (x : FSeq 3 I) (i) :
    band l h x i = bandSym l h (freq i.1) * x i := rfl

lemma band_box (l : ℝ) (hh : 0 < h) :
    Micro.Box (belt (I := I) l h) (belt l h) (band l h) := by
  refine box_diagOp fun _ hi => Complex.ofReal_eq_zero.mpr (by_contra fun hn => ?_)
  exact hi (Ioo_subset_Icc_self (bandSym_mem hh hn))

lemma band_out (l : ℝ) (hh : 0 < h) (x : FSeq 3 I) :
    Supported (belt l h) (band l h x) :=
  (band_box l hh).out.write x

lemma band_plateau (hl : 0 < l) (hx : Supported (belt (2*l) (h/2)) x) :
    band l h x = x := by
  funext i
  rw [band_apply]
  by_cases hi : i ∈ belt (2*l) (h/2)
  · rw [bandSym_plateau hl hi, Complex.ofReal_one, one_mul]
  · rw [hx i hi, mul_zero]

lemma bd_band (w : Wt (Λ 3 × I)) (l h : ℝ) :
    Bd w w (band l h) 1 := by
  refine bd_diagOp zero_le_one (fun i => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (bandSym_bounds ..).1, one_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (bandSym_bounds ..).2

lemma bd_sub_band (w : Wt (Λ 3 × I)) (l h : ℝ) :
    Bd w w (LinearMap.id - band l h) 1 := by
  have he : LinearMap.id - band (I := I) l h =
      diagOp (fun i => ((1 - bandSym l h (freq i.1) : ℝ) : ℂ)) :=
    LinearMap.ext fun _ => funext fun i => by
      rw [diagOp_apply, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]; rfl
  rw [he]
  refine bd_diagOp zero_le_one (fun i => ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (bandSym_bounds ..).2), one_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (sub_le_self _ (bandSym_bounds ..).1)

lemma adj_band (l h : ℝ) : adj (band (I := I) l h) = band l h := by
  rw [band, adj_diagOp]
  exact congrArg diagOp (funext fun _ => Complex.conj_ofReal _)

lemma pair_band (l h : ℝ) (x y : FSeq 3 I) :
    pair (band l h x) y = pair x (band l h y) := by
  rw [band, pair_diagOp, ← adj_diagOp, ← band, adj_band]

end

attribute [irreducible] band

class GlyphAPI : Prop where
  grade {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {k : ℕ} {m : ℝ} {f : Hy (Z → X)} {f₀ : Z → X}
      (hf : HTends uf k m @f f₀) :
    Grade .base k m f

  ink_stamp {B I : Type} [Fintype B] [Fintype I] [DecidableEq I]
      {b : Budget} {m : ℝ} {k : ℕ} {a : Hy (B → Z → ℝ)}
      (τ : B → Bool) (ha : ∀ i, Grade b k m (a i)) (hk : 1000 ≤ k := by decide) :
    Ink (I := I) b τ m 2 (fun i z => a i z) (stamp τ a)

  ink_band {B I : Type} [Fintype B] [Fintype I] [DecidableEq I]
      (b : Budget) (τ : B → Bool) (l h : Hy ℝ) :
    Ink (I := I) b τ 0 2 (fun _ z => bandSym l h z.2) (band l h)

lemma glyph_band [Fintype B] [Fintype I] [DecidableEq I] [GlyphAPI] [QuantBaseAPI]
    (b : Budget) (τ : B → Bool) (l h : Hy ℝ) :
    Glyph (I := I) b τ univ (band l h) :=
  ⟨_, (GlyphAPI.ink_band b τ l h).gain _, fun _ z _ => .of_forall (by
    intro
    rw [Complex.norm_real, Real.norm_of_nonneg (bandSym_bounds ..).1]
    exact ⟨(bandSym_bounds ..).2, fun _ => trivial⟩)⟩

/-! ## Variants -/

local notation "WaveOp " I:arg => FOp 3 (Bool × I) (Bool × I)
local notation "WaveSeq " I:arg => FSeq 3 (Bool × I)

section
variable [Fintype I] [DecidableEq I]

/-- A microlocal mask on wave variables. -/
def MicMask (b : Budget) (j : ℝ) (w : Hy (WC 3 I))
    (V : Set Sky) (M : Hy (WaveOp I)) : Prop :=
  ∃ F : Hy (SignFrame 3 I), GoodFrame b j w F ∧ Glyph b id V (F.D ∘ₗ M ∘ₗ F.E)

/-- Single-sign equation. Transport rate `l` is given for level `j`. -/
structure OneSign (P : ℝ) (p : ℝ → Z → ℝ) (l : ℝ → Z → Mat I) (σ : Bool)
    (j : ℝ) (G : Hy (ℝ → Op3 I)) : Prop where
  symbol {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 P)) :
    SingleGen .base (fun z => pol σ * p t (turn σ z)) (fun z => l t (turn σ z))
      (liftSob j (G t))
  cont : Ev (EntryContinuousOn (Icc 0 P) G)
  wp (s : ℝ) : UWPOn .base (fixedQ (vsob s)) (Icc 0 P) (instant G)

end

def signPeriod (P j : ℝ) (G : ℝ → Op3 I) : Op3 I :=
  wpFlow (fixedQ (vsob j)) 0 P (instant G)

section
variable [Fintype I] [DecidableEq I] [QuantAPI] {b : Budget} {j : ℝ}
variable {F F' : Hy (SignFrame 3 I)} {w u u' : Hy (WC 3 I)}

lemma ink_seam (h : GoodFrame b j u F) (h' : GoodFrame b j u' F') (he : Ev (u.a = u'.a)) :
    Ink b id 0 (94/100) (fun _ _ => 1) (F'.D ∘ₗ F.E) :=
  (Ink.id (τ := id) (g := 94/100)).quant.perturb (h.seam h' he).ord

lemma glyph_seam (h : GoodFrame b j u F) (h' : GoodFrame b j u' F') (he : Ev (u.a = u'.a)) :
    Glyph b id univ (F'.D ∘ₗ F.E) :=
  ⟨_, ink_seam h h' he, fun _ _ _ => .of_forall (by intro; simp)⟩

lemma MicMask.transfer {V : Set Sky} {M : Hy (WaveOp I)}
    (hm : MicMask b j w V M)
    (h : GoodFrame b j u F) (he : Ev (u.a = w.a))
    (h' : GoodFrame b j u' F') (he' : Ev (w.a = u'.a)) :
    Glyph b id V (F'.D ∘ₗ M ∘ₗ F.E) := by
  obtain ⟨_, g, m⟩ := hm
  have k := (glyph_seam g h' he').comp (m.comp (glyph_seam h g he))
  simp only [inter_univ, univ_inter] at k
  exact k.congr (.of_forall (LinearMap.ext fun _ => by
    simp only [LinearMap.comp_apply, SignFrame.E_D]))

end

/-- Further power bounds. Compare `RenewalAPI`. -/
class ExtraAPI : Prop where
  cold {I : Type} [Fintype I] [DecidableEq I]
      {P j r ε : ℝ} {w : Fields I} {E : Set Sky}
      (hP : 1 ≤ P) (hw : Regular P w)
      (hc : Cold P w j E (r - ε)) :
    ∃ V : Set Sky, IsOpen V ∧ E ⊆ V ∧
      ∀ {b : Budget} {d : Damp} {k : Hy ℝ} {v : Hy (Fields I)}
        {c : Hy (WaveChoice 3)} {M H : Hy (WaveOp I)},
      (b = .base ∨ 2 ≤ j) → Law P w d k →
      Prepared b P w v d k c → Ev (Match P v v) →
      MicMask b j (v 0) V M → Pass b (Real.exp (ε * P)) H →
      Growth b P r (waveWt j) (waveWt j)
        (M ∘ₗ period P j (wave c d k v) ∘ₗ H)

  renew {I : Type} [Fintype I] [DecidableEq I]
      {P j r ε : ℝ} {w : Fields I} {E : Set Sky}
      {d : Damp} {k : Hy ℝ} {v : Hy (Fields I)}
      (hP : 1 ≤ P) (hw : Regular P w) (hr : -2 ≤ r)
      (hε : ε ∈ Icc 0 0.1) (hd : Law P w d k)
      (hc : Renew P w j E (r - ε) d k v) :
    ∃ V : Set Sky, IsOpen V ∧ E ⊆ V ∧
      ∀ {b : Budget} {c : Hy (WaveChoice 3)} {M H : Hy (WaveOp I)},
      (b = .base ∨ 4 ≤ j) → Prepared b P w v d k c → Ev (Match P v v) →
      MicMask b j (v 0) V M → Pass b (Real.exp (ε * P)) H →
      Growth b P r (waveWt j) (waveWt (j - 0.009))
        (M ∘ₗ period P j (wave c d k v) ∘ₗ H)

  cold_sign {I : Type} [Fintype I] [DecidableEq I]
      {P r ε : ℝ} {T : Set ℝ} {p : ℝ → Z → ℝ} {l : ℝ → Z → Mat I} {E : Set Sky}
      (hP : 1 ≤ P) (hT : Icc 0 P ⊆ T)
      (hp : Hamilton T 100000 p) (hl : HPath T 100000 0 l)
      (hc : Decays P p l E (r - ε)) :
    ∃ V : Set Sky, IsOpen V ∧ E ⊆ V ∧
      ∀ {σ : Bool} {j : ℝ} {G : Hy (ℝ → Op3 I)} {χ : SmoothBranching.V 3 → ℝ} {H : Hy (Op3 I)},
      OneSign P p l σ j G → Fence V χ → Pass .base (Real.exp (ε * P)) H →
      Growth .base P r (vsob j) (vsob j) (wall χ ∘ₗ signPeriod P j G ∘ₗ H)

  renew_sign {I : Type} [Fintype I] [DecidableEq I]
      {P r ε : ℝ} {T : Set ℝ} {p : ℝ → Z → ℝ} {l : ℝ → Z → Mat I} {E : Set Sky}
      (hP : 1 ≤ P) (hT : Icc 0 P ⊆ T)
      (hp : Hamilton T 100000 p) (hl : HPath T 100000 0 l)
      (hr : -2 ≤ r) (hε : ε ∈ Icc 0 0.1)
      {R : Set Sky} {B : Set Z} {c : Vanes} {L : ℝ} {a : Hy Vanes}
      (hc : Channel P p l E R B c (r - ε))
      (ha : Aligned P p B c L 0 p a) :
    ∃ V : Set Sky, IsOpen V ∧ E ⊆ V ∧
      ∀ {σ : Bool} {j : ℝ} {G : Hy (ℝ → Op3 I)} {χ : SmoothBranching.V 3 → ℝ} {H : Hy (Op3 I)},
      OneSign P p l σ j G → Fence V χ → Pass .base (Real.exp (ε * P)) H →
      Growth .base P r (vsob j) (vsob (j - 0.01)) (wall χ ∘ₗ signPeriod P j G ∘ₗ H)

  renew009 {I : Type} [Fintype I] [DecidableEq I]
      {P j r ε : ℝ} {w : Fields I} {E : Set Sky}
      {d : Damp} {k : Hy ℝ} {v : Hy (Fields I)}
      (hP : 1 ≤ P) (hw : Regular P w) (hr : -2 ≤ r)
      (hε : ε ∈ Icc 0 0.1) (hd : Law P w d k)
      (hc : Renew P w j E (r - ε) d k v) :
    ∃ V : Set Sky, IsOpen V ∧ E ⊆ V ∧
      ∀ {b : Budget} {c : Hy (WaveChoice 3)}
        {χ : SmoothBranching.V 3 → ℝ} {H : Hy (WaveOp I)},
      (b = .base ∨ 4 ≤ j) → Prepared b P w v d k c → Ev (Match P v v) →
      Fence V χ → Pass b (Real.exp (ε * P)) H →
      Growth b P r (waveWt j) (waveWt (j - 0.009))
        (wall χ ∘ₗ period P j (wave c d k v) ∘ₗ H)

/-! ## Robust transport test

At level one, we can *postulate* propagation of reference energy
for any standard observable with zero flux. We only need canonical
observables (matching on both branches). This allows use of much
rougher actual media, for the plain wave equation. -/

section
variable [Fintype I]

/-- Operator testing the sign array, both branches at once. -/
def meter (H : Z → Mat I) : WaveOp I :=
  pen id (fun _ => H)

def reading (H : Z → Mat I) (y : WaveSeq I) : ℝ :=
  (pair y (meter H y)).re

def work (H : Z → Mat I) (f y : WaveSeq I) : ℝ :=
  (pair f (meter H y)).re

structure Test (P : ℝ) (k : ℕ) (H : ℝ → Z → Mat I) : Prop where
  path : ∃ T, Icc 0 P ⊆ T ∧ IsOpen T ∧ HPath T k 0 H
  herm {t} (ht : t ∈ Icc 0 P) {z : Z} (hz : z.2 ≠ 0) : (H t z)ᴴ = H t z

variable [DecidableEq I]

def flux (w : Fields I) (H : ℝ → Z → Mat I) (t : ℝ) (z : Z) : Mat I :=
  hTime H t z + hamFlux (ham w t) (rate w 1 t) (H t) z

structure Transported (P : ℝ) (w : Fields I) (H : ℝ → Z → Mat I) : Prop
    extends Test P 40000 H where
  zero {t} (ht : t ∈ Icc 0 P) {z : Z} (hz : z.2 ≠ 0) : flux w H t z = 0

end

/-- Weakly null wave arrays at level one. -/
structure Bare (x : Hy (WaveSeq I)) : Prop where
  bound : OBall .base (waveWt 1) x 1
  tiny : RBall Budget.base.Little (waveWt 0) x 1

/-- Criterion on output sign arrays. -/
def Sends [Fintype I] [DecidableEq I] (P : ℝ) (w : Fields I)
    (y₀ y₁ : Hy (WaveSeq I)) : Prop :=
  ∀ H, Transported P w H → max 0 (reading (H P) y₁ - reading (H 0) y₀) ≺ 1

/-- Robust transport. Endpoint frames act on wave arrays at level one.
It suffices to test finite Fourier inputs. -/
structure NearWave [Fintype I] [DecidableEq I] (P : ℝ) (w : Fields I)
    (U : Hy (WaveOp I)) : Prop where
  bd : OBd .base (waveWt 1) (waveWt 1) U 1
  test :
    ∃ F₀ F₁ : Hy (SignFrame 3 I),
      GoodFrame .base 1 (w 0) F₀ ∧ GoodFrame .base 1 (w P) F₁ ∧
      ∀ x : Hy (WaveSeq I), Ev (FinSupp x) → Bare x →
        Bare (U x) ∧ Sends P w (F₀.D x) (F₁.D (U x))

/-- Hypothesis on a sign evolution with forcing.
The generator corresponds to the reference wave. Arbitrary mismatch
can be put into the force. The sign solution y must stay bounded and
weak-null. Also y and the force are more regular, with no cost constraint
at that higher level. -/
structure TrialSign [Fintype I] [DecidableEq I] (P : ℝ) (w : Fields I)
    (G : Hy (ℝ → WaveOp I)) (f y : Hy (ℝ → WaveSeq I)) : Prop where
  gen {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 P)) :
    MultiGen .base (w t).p ((w t).rate (Ground.dt w t) 1) (G t)
  fits : Ev (FitsOn (Icc 0 P) (vsob 2) y)
  force : Ev (FitsOn (Icc 0 P) (vsob 2) f)
  cont : Ev (ContinuousOn f (Icc 0 P))
  deriv : Ev (PathDerivOn (Icc 0 P) y (fun t => G t (y t) + f t))
  weak {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 P)) : WeakSeq .base 0 (y t)

class CostAPI : Prop where
  quant {I : Type} [Fintype I] {P : ℝ} {H : ℝ → Z → Mat I}
      (h : Test P 20000 H)
      {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 P)) :
    Quant .base 0 2 (oriented id (fun _ => H t)) (meter (H t)) true

  work_cont {I : Type} [Fintype I] {P : ℝ} {H : ℝ → Z → Mat I}
      (h : Test P 20000 H)
      {f y : ℝ → WaveSeq I}
      (hf : FitsOn (Icc 0 P) (vsob 2) f)
      (hy : FitsOn (Icc 0 P) (vsob 2) y)
      (cf : ContinuousOn f (Icc 0 P))
      (cy : ContinuousOn y (Icc 0 P)) :
    ContinuousOn (fun t => work (H t) (f t) (y t)) (Icc 0 P)

  /-- Approximate each transported observable by a test with
  tiny work. It suffices that the approximation is good in value
  and has small flux. -/
  sends {I : Type} [Fintype I] [DecidableEq I]
      {P : ℝ} {w : Fields I} {G : Hy (ℝ → WaveOp I)} {f y : Hy (ℝ → WaveSeq I)}
      (hP : 1 ≤ P) (hw : Regular P w) (h : TrialSign P w G f y)
      (approx : ∀ H, Transported P w H → ∀ δ : ℝ, 0 < δ →
        ∃ J, Test P 20000 J ∧
          (∀ t ∈ Icc 0 P, ∀ z : Z, z.2 ≠ 0 →
            ‖flux w J t z‖ ≤ δ ∧ ‖H t z - J t z‖ ≤ δ) ∧
          (∫ t in 0..P, work (J t) (f t) (y t)) ≺ 1) :
    Sends P w (y 0) (y P)

class NearAPI : Prop where
  cold_chain {I : Type} [Fintype I] [DecidableEq I]
      {P r ε : ℝ} {w : Fields I} {E : Set Sky}
      (hP : 1 ≤ P) (hw : Regular P w) (hs : Match P w w)
      (hc : Cold P w 1 E (r - ε)) :
    ∃ V : Set Sky, IsOpen V ∧ E ⊆ V ∧
      ∀ {m : Hy ℕ} {U : Hy (ℕ → WaveOp I)}
        {χ : SmoothBranching.V 3 → ℝ} {H : Hy (WaveOp I)},
      (∀ i : Hy ℕ, Ev (i < m) → NearWave P w (U i)) →
      Fence V χ → Pass .base (Real.exp (ε * P)) H →
      OBd .base (waveWt 1) (waveWt 1)
        (chain (fun i => wall χ ∘ₗ U i ∘ₗ H) 0 m) (Real.exp (r * (m * P)))

lemma NearAPI.cold [NearAPI]
    [Fintype I] [DecidableEq I] {P r ε : ℝ} {w : Fields I} {E : Set Sky}
    (hP : 1 ≤ P) (hw : Regular P w) (hs : Match P w w)
    (hc : Cold P w 1 E (r - ε)) :
    ∃ V : Set Sky, IsOpen V ∧ E ⊆ V ∧
      ∀ {U : Hy (WaveOp I)} {χ : SmoothBranching.V 3 → ℝ} {H : Hy (WaveOp I)},
      NearWave P w U → Fence V χ → Pass .base (Real.exp (ε * P)) H →
      Growth .base P r (waveWt 1) (waveWt 1) (wall χ ∘ₗ U ∘ₗ H) := by
  obtain ⟨V, ho, he, hg⟩ := NearAPI.cold_chain hP hw hs hc
  refine ⟨V, ho, he, fun {U _ _} hu hχ hH => Growth.of_pow fun m => ?_⟩
  simpa only [chain_const, Nat.sub_zero] using hg (m := m) (U := fun _ => U) (fun _ _ => hu) hχ hH

/-! ## The late part of renewal

The dispersion argument in a single annulus. Its contract allows
separate development of

* fixed-length reference energy estimates,
* intertwining over one actual period near bridges,
* word combinatorics and the uncertainty argument here,
* reduction from long powers.

We call this part late because it treats the bridge network
at high frequencies after simpler alternatives such as red trapping
or damping have been exhausted.
-/

/-- Strengthened local law around bridges. The input lies near a
bridge if the output lies sufficiently near one. -/
def NearBridge (P : ℝ) (q : Hy (ℝ → Z → ℝ)) (S : Set Z) (a : Hy Vanes)
    (L : ℝ) (D : Hy ℝ) : Prop :=
  ∀ U : Set Sky, IsOpen U → sky '' S ⊆ U →
    ∃ V : Set Sky, IsOpen V ∧ sky '' S ⊆ V ∧
      Ev (∀ z : Z, z.2 ≠ 0 → sky z ∈ V →
        let y := hopBack P q z
        y.2 ≠ 0 ∧ hop P q y = z ∧ sky y ∈ U ∧ VaneStep P q a L D y)

def window (k : ℝ) : Op3 I :=
  band (k ^ (97/100 : ℝ)) (k ^ (103/100 : ℝ))

/-- String with an annular window and auxiliary output mask at each step. -/
def masked (k : ℝ) (W : Op3 I) (C : ℕ → Op3 I) (m : ℕ) : Op3 I :=
  chain (fun i => C i ∘ₗ W ∘ₗ window k) 0 m

/-- Carry a scalar observable to the end of a period. -/
def carry (P : ℝ) (q : ℝ → Z → ℝ) (f : Z → ℝ) (z : Z) :=
  f (hopBack P q z)

/-- Annular frequency, word length, and costs of splitting and transverse propagation. -/
structure Timing (b : Budget) (P L : ℝ) (D k : Hy ℝ) (n : Hy ℕ) : Prop where
  pos : Ev (0 < k)
  high : 1 ≺[b] k
  long : 1 ≺ ↑n
  short : ↑n ≲[b] 1
  wall : Ev (n * D ≤ 1/100)
  words : Ev (3 ^ n ≤ k ^ (1/100000 : ℝ))
  squeeze : Ev (∀ m : ℕ, n ≤ 10 * m →
    (2 * Real.exp (-0.8 * L * P)) ^ m ≤ k ^ (-4 : ℝ))

/-- Early-stage string estimates.
`weakGrowth` holds with any masks, for subwords of any length ≤ n.
`forbidden` is strong decay for fixed standard length with masks supported in
closed sets `U i` such that no reference ray can visit them all with seams in V. -/
structure Early [Fintype B] [Fintype I] [DecidableEq I]
    (b : Budget) (P : ℝ) (p : ℝ → Z → ℝ) (V : Set Sky)
    (k : Hy ℝ) (n : Hy ℕ) (τ : B → Bool) (W : Hy (Op3 (B × I))) : Prop where
  bd (s : ℝ) (hs : s ∈ Icc (-2) 2) : OBd b (vsob s) (vsob s) W 1
  weakGrowth {m : Hy ℕ} (hm : Ev (m ≤ n)) {C : Hy (ℕ → Op3 (B × I))}
      (hc : ∀ i : Hy ℕ, Ev (i < m) → Glyph b τ univ (C i)) :
    Ev (Bd 1 1 (masked k W C m) (k ^ (1/100000 : ℝ)))
  forbidden (m : ℕ) {C : Hy (ℕ → Op3 (B × I))} (U : ℕ → Set Sky)
      (hu : ∀ i < m, IsClosed (U i))
      (hc : ∀ i < m, Glyph b τ (U i) (C i))
      (hn : ¬∃ z : Z, z.2 ≠ 0 ∧ ∀ i < m, sky ((hop P p)^[i] z) ∈ U i ∩ V) :
    Ev (Bd 1 1 (masked k W C m) (k ^ (-1/10 : ℝ)))

/-- One-step intertwining near bridges. -/
def Push [Fintype B] [Fintype I] [DecidableEq I]
    (b : Budget) (P : ℝ) (q : Hy (ℝ → Z → ℝ)) (U : Set Sky)
    (τ : B → Bool) (W : Hy (Op3 (B × I))) : Prop :=
  ∀ f : Hy (Z → ℝ), Grade b 20000 0 f →
    Ev (∀ z : Z, z.2 ≠ 0 → f z ≠ 0 → sky z ∈ U) →
    Grade b 20000 0 (carry P q f) ∧
    OBd b (vsob (-(94/100))) 1
      (W ∘ₗ stamp τ (fun _ => f) - stamp τ (fun _ => carry P q f) ∘ₗ W) 1

/-- The annular dispersion theorem, isolating He5.2–He6. -/
class LateAPI : Prop where
  deplete {I : Type} [Fintype I] [DecidableEq I] {P : ℝ}
      {T : Set ℝ} {p : ℝ → Z → ℝ} {l : ℝ → Z → Mat I} {E R : Set Sky}
      {S : Set Z} {c : Vanes} {r L : ℝ} {D : Hy ℝ} {q : Hy (ℝ → Z → ℝ)} {a : Hy Vanes}
      (hP : 1 ≤ P) (hT : Icc 0 P ⊆ T)
      (hp : Hamilton T 100000 p)
      (hc : Channel P p l E R S c r) (ha : Aligned P p S c L D q a)
      (hb : NearBridge P q S a L D)
      (U : Set Sky) (hu : IsOpen U) (hs : sky '' S ⊆ U) :
    ∃ V : Set Sky, IsClosed V ∧ E \ interior R ⊆ interior V ∧
      ∀ {B : Type} [Fintype B] {τ : B → Bool} {b : Budget}
        {k : Hy ℝ} {n : Hy ℕ} {W : Hy (Op3 (B × I))},
      Timing b P L D k n →
      Early b P p V k n τ W →
      Push b P q U τ W →
      Ev (Bd 1 1 ((window k ∘ₗ W ∘ₗ window k)^n) (k ^ (-1/200 : ℝ)))

/-! ## Helpers on unit-frequency bounds -/

namespace Grade

variable {X Y R : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedRing R] [NormedAlgebra ℝ R]

variable {b : Budget} {k : ℕ} {m n : ℝ} {f g : Hy (Z → X)}

lemma mono (h : Grade b k m f) {b' : Budget} (hb : b ≤ b') : Grade b' k m f :=
  ⟨h.1, fun z hz => (h.2 z hz).mono_budget hb⟩

lemma of_le (h : Grade b k m f) {k' : ℕ} (hk : k' ≤ k) : Grade b k' m f :=
  ⟨h.1.mono fun hf => hf.of_le hk, fun z hz => (h.2 z hz).of_le (.of_forall hk)⟩

lemma order (h : Grade b k m f) (hm : m = n) : Grade b k n f := hm ▸ h

lemma const {x : Hy X} (hx : ‖x‖ ≲[b] 1) : Grade b k 0 (fun _ => x) :=
  ⟨.of_forall (.const x), fun _ _ => .const hx⟩

lemma constant (x : X) : Grade b k 0 (fun _ => x) :=
  .const (b.of_bound (.const _))

lemma zero : Grade b k m (fun _ => (0 : X)) :=
  ⟨.of_forall .zero, fun _ _ => .zero⟩

lemma add (hf : Grade b k m f) (hg : Grade b k m g) :
    Grade b k m (fun z => f z + g z) :=
  ⟨(hf.1.and hg.1).mono fun h => h.1.add h.2, fun z hz => (hf.2 z hz).add (hg.2 z hz)⟩

lemma sub (hf : Grade b k m f) (hg : Grade b k m g) :
    Grade b k m (fun z => f z - g z) :=
  ⟨(hf.1.and hg.1).mono fun h => h.1.sub h.2, fun z hz => (hf.2 z hz).sub (hg.2 z hz)⟩

lemma map (hf : Grade b k m f) (L : X →L[ℝ] Y) : Grade b k m (fun z => L (f z)) :=
  ⟨hf.1.mono fun h => h.map L, fun z hz => (hf.2 z hz).map L⟩

lemma bilinear {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {h : Hy (Z → Y)}
    (hf : Grade b k m f) (hh : Grade b k n h) (L : X →L[ℝ] Y →L[ℝ] H) :
    Grade b k (m+n) (fun z => L (f z) (h z)) :=
  ⟨(hf.1.and hh.1).mono fun g => g.1.bilinear g.2 L, fun z hz =>
    by simpa only [one_mul] using JetAt.bilinear L (hf.2 z hz) (hh.2 z hz) (.const _)⟩

section
variable [Module R X] [IsBoundedSMul R X] [IsScalarTower ℝ R X]

lemma smul {r : Hy (Z → R)} (hr : Grade b k m r) (hf : Grade b k n f) :
    Grade b k (m+n) (fun z => r z • f z) :=
  hr.bilinear hf (ContinuousLinearMap.lsmul ..)

lemma const_smul (hf : Grade b k m f) (r : R) : Grade b k m (fun z => r • f z) :=
  hf.map (ContinuousLinearMap.lsmul ℝ R r)

end

lemma mul {r s : Hy (Z → R)} (hr : Grade b k m r) (hs : Grade b k n s) :
    Grade b k (m+n) (fun z => r z * s z) :=
  hr.smul hs

lemma post (hf : Grade b k 0 f) {h : X → Y} (hc : ContDiff ℝ k h)
    (hj : ∀ z : Hy Z, Ev (rad z.2 = 1) → JetAt b k 1 h (f z)) :
    Grade b k 0 (fun z => h (f z)) :=
  ⟨hf.1.mono fun g => g.op g (fun x _ => h x) (hc.comp contDiff_fst) (by simp),
    fun z hz => (hf.2 z hz).comp_left (hj z hz) (.const _)⟩

lemma jet_smoothTransition (x : Hy ℝ) :
    JetAt b k 1 Real.smoothTransition x := by
  have : (Ev (x ∈ Icc 0 1)) ∨ (Ev (x < 0)) ∨ Ev (1 < x) := by
    rw [← ev_or, ← ev_or]
    exact .of_forall (by
      intro
      simp only [mem_Icc]
      rcases lt_or_ge x 0 with h|h
      · exact .inr (.inl h)
      rcases le_or_gt x 1 with g|g
      · exact .inl ⟨h, g⟩
      · exact .inr (.inr g))
  rcases this with h|h|h
  · exact .of_compact isCompact_Icc
      (fun _ _ => Real.smoothTransition.contDiff.contDiffAt) h
  · exact JetAt.zero.congr (h.mono fun g => (gt_mem_nhds g).mono fun _ t =>
      Real.smoothTransition.zero_of_nonpos t.le)
  · exact (JetAt.const (b.of_bound (.const _))).congr (h.mono fun g =>
      (lt_mem_nhds g).mono fun _ t => Real.smoothTransition.one_of_one_le t.le)

lemma transition {r : Hy (Z → ℝ)} (hr : Grade b k 0 r) :
    Grade b k 0 (fun z => Real.smoothTransition (r z)) :=
  hr.post Real.smoothTransition.contDiff fun _ _ => jet_smoothTransition _

lemma of_htends [GlyphAPI] {f₀ : Z → X} (hf : HTends uf k m @f f₀) :
    Grade b k m f :=
  (GlyphAPI.grade hf).mono (Budget.base_le _)

lemma fixed [GlyphAPI] {f : Z → X} (hf : HClass k m f) : Grade b k m f :=
  .of_htends hf.fixed

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.HTends.near_sky {f₀ : Z → X}
    (hf : HTends uf k 0 @f f₀) {z : Z} (hz : z.2 ≠ 0)
    {y : Hy Z} (hy : Near (𝓝 (sky z)) (sky y)) :
    Near (𝓝 (f₀ z)) (f y) := by
  have t : Ev (y.2 ≠ 0) := sky_nz hz hy
  obtain ⟨w, hw, he⟩ := near_sky_lift hz hy (t.mono live)
  apply ((hf.tends hz).near hw).congr
  filter_upwards [hf.eventually, he, t] with _ h e n
  exact (descends_hclass h).eq n e

lemma turn_comp (hf : Grade b k m f) (σ : Bool) :
    Grade b k m (fun z => f (turn σ z)) := by
  constructor
  · exact hf.1.mono fun h => h.comp_dil (pol_ne σ)
  · intro z hz
    have j : JetAt b k 1 (fun y => -z + y) z :=
      (JetAt.id (by simp; exact b.of_bound (.const _))).comp_add_left (-z)
    let L : Z →L[ℝ] Z := dilPhaseL (pol σ)
    have hj : JetAt b k 1 (fun y => L y - L z) z := by
      simpa only [neg_add_eq_sub, map_sub] using j.map L
    exact JetAt.comp_centered (hf.2 (turn σ z) (by simpa only [turn_rad])) hj (.const _)

end Grade

end He

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
