module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignUnitGrade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Freq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# Symbol lemmas for the corrected observable (V.D11)

Two preliminaries:

* Exterior symbols homogeneous with estimates on the cosphere (all
  standard orders) extend to smooth symbols.
* In composing two symbols, estimate the terms after the first bracket
  using an improved bound on *one spatial derivative*. Thus the first pair
  of derivatives gains nearly `ρ` instead of `ρ−δ`.

This lets us expand modulo strictly-small errors at subprincipal order even
for the oscillatory coefficients. We work directly with symbols and
quantizations, using smooth symbol classes throughout (smooth through
all standard orders).

Then develop the relevant product calculus. Principal changes have
power-small value but spatial derivatives encoding hard coefficients.
Track also subprincipal changes (voices): errors linear in the hard
coefficients modulo strictly-small. Voice contributions compose well
when one factor has *nominal* symbol estimates; also two-changed
products simplify to just the principal product. This is used
subsequently to isolate, and correct, errors in observable energy rates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr.Scorebook

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open Micro Ultra Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC
sb_fix_matrix

section

variable {n : ℕ} {b : Budget} {m l : ℝ}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-! ## Trim at low frequency -/

def trim (ξ : V n) : ℝ := 1 - lpLowSym 1 ξ

lemma eucl_rad (ξ : V n) : eucl ξ = rad ξ := by
  simp [eucl, rad, sq, dotProduct]

lemma trim_one {ξ : V n} (h : 2 ≤ rad ξ) : trim ξ = 1 := by
  rw [trim, lpLowSym_one_large, sub_zero]
  rwa [eucl_rad]

lemma trim_zero {ξ : V n} (h : rad ξ ≤ 1) : trim ξ = 0 := by
  rw [trim, lpLowSym_one_small, sub_self]
  rwa [eucl_rad]

lemma symb_trim : Symb b 1 0 0 (fun z : PS n => trim z.2) :=
  .sub (.const 1) (symb_lpLow .rfl)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma extend {a : Hy (PS n → E)} (ha : ∀ k, UnitGrade b k m a) :
    Symb b 1 0 m (fun z => trim z.2 • a z) := by
  refine ⟨fun _ => ?_, fun z _ j _ => ?_⟩
  · filter_upwards [(ha 0).1] with _ h ξ x k
    dsimp only
    by_cases hn : ξ = 0
    · rw [trim_zero (by simp [hn]), zero_smul, zero_smul]
    · exact congrArg _ (h.deck (z := (x, ξ)) hn k)
  · by_cases hz : Ev (1 ≤ rad z.2)
    · have hb : 1 ≲[b] rad z.2 := .of_le (.of_forall zero_le_one) hz
      exact ((symb_trim.allJet z j).smul ((ha j).phase.jetAt z hb j le_rfl) (.const j)).mono
        (.of_ev_eq (.of_forall (by intro; rw [Real.rpow_zero, one_mul])))
    · refine JetAt.zero.congr ?_
      filter_upwards [ev_not.mpr hz] with _ hz
      have hc : Continuous (fun u => rad (symZoom 1 0 z u).2) :=
        continuous_rad.comp ((symZoom_cd (k:=1)).continuous.snd)
      filter_upwards [(hc.tendsto 0).eventually
        (gt_mem_nhds (by simpa [symZoom_zero] using not_le.mp hz))]
        with u hu
      rw [trim_zero hu.le, zero_smul]

lemma weyl_error [QuantAPI] {a : Hy (MSym n I J)} {A : Hy (FOp n I J)} {full : Bool}
    (ha : Symb b 1 0 m a) (hA : Quant b m 1 a A full) :
    OrdOp b (m - 1) (A - weyl a) := by
  have hp : ProxySym b m a := ⟨0, le_rfl, by norm_num, by rwa [sub_zero]⟩
  have h := hA.sub ((Quant.ofWeyl hp).asFull full)
  simp only [sub_self] at h
  exact h.ordZero

lemma requant_error [QuantAPI] {a : Hy (MSym n I J)} (ha : ∀ k, UnitGrade b k m a) :
    OrdOp b (m - 1) (requant a - weyl (fun z => trim z.2 • a z)) := by
  refine weyl_error (extend ha) ((((ha _).clean le_rfl).quant.gain 1).congrHigh fun _ hz => ?_)
  exact (rad_gt_high hz 2).mono fun h => by rw [trim_one h.le, one_smul]

/-! ## Compose using a better first pair -/

lemma px_pξ {a : PS n → E} (ha : ContDiff ℝ 2 a) (i j : Fin n) :
    px i (pξ j a) = pξ j (px i a) := by
  funext z
  have hd := ((ha.fderiv_right (m:=1) (by norm_num)).differentiable (by simp)) z
  have h (u v) :
      fderiv ℝ (fun y => fderiv ℝ a y u) z v =
        fderiv ℝ (fderiv ℝ a) z v u := by
    rw [fderiv_clm_apply hd (differentiableAt_const u)]
    simp
  unfold px pξ
  rw [h, h]
  exact ha.contDiffAt.isSymmSndFDerivAt (by simp) _ _

variable {ρ δ c : ℝ} {a : Hy (MSym n J K)} {f : Hy (MSym n I J)}

private lemma px_pξ_order {a : Hy (PS n → E)} (ha : Symb b ρ δ m a)
    (ha' : ∀ i, Symb b ρ δ (m+c) (px i a)) (i j : Fin n) :
    Symb b ρ δ (m+c-ρ) (px i (pξ j a)) :=
  ((ha' i).pξ j).congr ((ha.cd (j:=2) le_top).mono fun h => (px_pξ h i j).symm)

private lemma iter_order (ha : Symb b ρ δ m a) (hf : Symb b ρ δ l f) (σ) (j : ℕ) :
    Symb b ρ δ (m+l-j*(ρ-δ))
      (fun z => mixIter σ j (fun a f => a z * f z) a f) := by
  refine ((ha.mixTerm hf σ j).const_smul (j.factorial : ℂ)).congr ?_
  have hn : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  exact .of_forall (funext fun z => smul_inv_smul₀ hn _)

lemma better_mix (ha : Symb b ρ δ m a) (hf : Symb b ρ δ l f)
    (ha' : ∀ i, Symb b ρ δ (m+c) (px i a)) (hf' : ∀ i, Symb b ρ δ (l+c) (px i f))
    (σ) (j : ℕ) :
    Symb b ρ δ (m+l-(ρ-c)-j*(ρ-δ)) (mixTerm σ (j+1) a f) := by
  unfold mixTerm
  simp only [mixIter_succ', mixD]
  let m' := m+l-(ρ-c)-j*(ρ-δ)
  let S := Symb (n:=n) (E:=Matrix K I ℂ) b ρ δ m'
  have sm (z : ℂ) {F : Hy (MSym n I K)} (h : S F) : S (fun w => z • F w) :=
    SymOn.const_smul h z
  have ad {F G : Hy (MSym n I K)} (h : S F) (k : S G) : S (fun w => F w + G w) :=
    SymOn.add h k
  refine sm _ (.sum_apply fun i _ => ?_)
  refine ad (ad (ad (sm _ ?_) (sm _ ?_)) (sm _ ?_)) (sm _ ?_)
  · exact (iter_order (px_pξ_order ha ha' i i) hf σ j).cong_order (by ring)
  · exact (iter_order (ha.pξ i) (hf' i) σ j).cong_order (by ring)
  · exact (iter_order (ha' i) (hf.pξ i) σ j).cong_order (by ring)
  · exact (iter_order ha (px_pξ_order hf hf' i i) σ j).cong_order (by ring)

lemma better_pair [QTAPI] (ha : Symb b ρ δ m a) (hf : Symb b ρ δ l f)
    (ha' : ∀ i, Symb b ρ δ (m+c) (px i a)) (hf' : ∀ i, Symb b ρ δ (l+c) (px i f))
    (good : QTGood ρ δ) (r t h : ℝ) :
    OrdOp b (m+l-(ρ-c)-(ρ-δ))
      (qt r a ∘ₗ qt t f - qt h (mixTerm (.comp r t h) 0 a f + mixTerm (.comp r t h) 1 a f)) := by
  obtain ⟨K', hK, hle⟩ := good.exists_deep (m+l) (m+l-(ρ-c)-(ρ-δ)) 2
  have tail : Symb b ρ δ (m+l-(ρ-c)-(ρ-δ))
      (∑ j ∈ Finset.Ico 2 K', mixTerm (.comp r t h) j a f) := by
    refine .sum fun j hj => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (show j ≠ 0 by have := (Finset.mem_Ico.mp hj).1; omega)
    refine (better_mix ha hf ha' hf' (.comp r t h) j).mono_order ?_
    apply sub_le_sub_left
    exact le_mul_of_one_le_left (sub_nonneg.mpr good.lt.le)
      (by exact_mod_cast Nat.succ_le_succ_iff.mp (Finset.mem_Ico.mp hj).1)
  refine (((QTAPI.qt_comp ha hf good r t h K').mono_order hle).add
    (tail.qt_order good h)).congr (.of_forall ?_)
  intro
  rw [← Finset.sum_range_add_sum_Ico _ hK, map_add,
    Finset.sum_range_succ, Finset.sum_range_one]
  abel

/-! ## The ideal of strictly small errors -/

def LittleOrd (b : Budget) (m : ℝ) (T : Hy (FOp n I J)) : Prop :=
  ∀ s : ℝ, RBd b.Little (vsob (s+m)) (vsob s) T 1

namespace LittleOrd

omit [Fintype I] [Fintype J] [Fintype K]

variable {S T : Hy (FOp n I J)}

lemma ord (h : LittleOrd b m T) : OrdOp b m T :=
  OrdOp.of_bd fun s => (h s).bound

protected lemma zero : LittleOrd b m (0 : Hy (FOp n I J)) := fun _ => RBd.zero

lemma congr (h : LittleOrd b m S) (e : Ev (S = T)) : LittleOrd b m T :=
  fun s => (h s).congr e

lemma of_eq (e : Ev (S = T)) : LittleOrd b m (S - T) :=
  LittleOrd.zero.congr (e.mono fun he => (sub_eq_zero.mpr he).symm)

lemma mono_order (h : LittleOrd b m S) (hml : m ≤ l) : LittleOrd b l S :=
  fun s => (h s).wmono_ev (.of_forall (vsob_mono (by gcongr))) (.of_forall le_rfl)

lemma order (h : LittleOrd b m S) (e : m = l := by ring) : LittleOrd b l S := e ▸ h

protected lemma add (hs : LittleOrd b m S) (ht : LittleOrd b m T) :
    LittleOrd b m (S + T) := fun s => (hs s).add (ht s)

protected lemma sub (hs : LittleOrd b m S) (ht : LittleOrd b m T) :
    LittleOrd b m (S - T) := fun s => (hs s).sub (ht s)

protected lemma neg (h : LittleOrd b m T) : LittleOrd b m (-T) := fun s => (h s).neg

lemma trans {U : Hy (FOp n I J)} (h : LittleOrd b m (S - T)) (k : LittleOrd b m (T - U)) :
    LittleOrd b m (S - U) :=
  (h.add k).congr (.of_forall (sub_add_sub_cancel _ _ _))

lemma symm (h : LittleOrd b m (S - T)) : LittleOrd b m (T - S) :=
  h.neg.congr (.of_forall (neg_sub ..))

protected lemma smul (h : LittleOrd b m T) {c : Hy ℂ} (hc : ‖c‖ ≲[b] 1) :
    LittleOrd b m (c • T) := fun s => by simpa only [mul_one] using (h s).smul hc

protected lemma const_smul (h : LittleOrd b m T) (c : ℂ) :
    LittleOrd b m (c • T) := h.smul (by ugrow [])

lemma of_scale {c : Hy ℝ} (hc : 1 ≺[b] c) (h : OrdOp b m (c • T)) : LittleOrd b m T := by
  intro s
  have hn : Ev (c ≠ 0) := by ugrow [hc]
  exact ((((h.bd s).rsmul (.refl c⁻¹)).trans_rel (Or.inr (by ugrow [hc]))).congr
    (hn.mono fun hn => inv_smul_smul₀ hn _))

protected lemma adj (h : LittleOrd b m T) : LittleOrd b m (adj T) := by
  intro s
  simpa only [← vsob_neg, neg_neg, show -(-(s+m)+m) = s by ring]
    using (h (-(s+m))).adj

variable {U : Hy (FOp n J K)}

lemma comp (hu : LittleOrd b m U) (ht : OrdOp b l T) : LittleOrd b (m+l) (U ∘ₗ T) :=
  fun s => by simpa only [one_mul, add_assoc] using (hu s).comp (ht.bd (s+m))

lemma post (ht : LittleOrd b l T) (hu : OrdOp b m U) : LittleOrd b (m+l) (U ∘ₗ T) :=
  fun s => by simpa only [one_mul, add_assoc] using (hu.bd s).comp_right (ht (s+m))

lemma of_zero_fits
    (h : ∀ s : ℝ, Ev (∀ x, Fits (vsob s) x → T x = 0)) :
    LittleOrd b m T :=
  fun s => RBd.zero.congr_ap fun _ hx =>
    ((h (s+m)).and hx.fits).mono fun p => (p.1 _ p.2).symm

lemma of_eq_fits
    (h : ∀ s : ℝ, Ev (∀ x, Fits (vsob s) x → S x = T x)) :
    LittleOrd b m (S - T) :=
  of_zero_fits fun s => (h s).mono fun h _ hx => sub_eq_zero.mpr (h _ hx)

end LittleOrd

lemma littleAdj {a : Hy (MSym n I J)} {m} (ha : OrdOp b m (weyl a)) :
    LittleOrd b l (adj (weyl a) - weyl (fun z => (a z)ᴴ)) := by
  refine LittleOrd.of_eq_fits fun s => ?_
  simpa only [show (1:ℝ)-1/2 = 1/2 by norm_num] using ha.adj_qt s

/-! ## Scaling the estimate -/

lemma qt_scale (t c : ℝ) (a : MSym n J K) : qt t (c • a) = c • qt t a :=
  (qt t).map_smul_of_tower c a

lemma px_scale (i) (c : ℝ) (a : PS n → E) : px i (c • a) = c • px i a := by
  funext
  unfold px
  rw [fderiv_const_smul_field]
  rfl

lemma pξ_scale (i) (c : ℝ) (a : PS n → E) : pξ i (c • a) = c • pξ i a := by
  funext
  unfold pξ
  rw [fderiv_const_smul_field]
  rfl

lemma prod_scale (c d : ℝ) (a : MSym n J K) (f : MSym n I J) :
    (fun z => (c • a) z * (d • f) z) = (c*d) • fun z => a z * f z := by
  funext
  rw [Pi.smul_apply, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rfl

lemma mix_scale (c d : ℝ) (σ) (a : MSym n J K) (f : MSym n I J) :
    mixTerm σ 1 (c • a) (d • f) = (c*d) • mixTerm σ 1 a f := by
  funext
  simp only [Pi.smul_apply, mixTerm_one, mixD, px_scale, pξ_scale]
  simp only [Matrix.smul_mul]
  simp only [Matrix.mul_smul, smul_smul, Finset.smul_sum, smul_add,
    ← smul_comm (c*d)]

variable [QTAPI] {α β : Hy ℝ}

lemma scaled_zero
    (ha : Symb b ρ δ m (α • a)) (hf : Symb b ρ δ l (β • f))
    (h : 1 ≺[b] α * β) (good : QTGood ρ δ) (r t u : ℝ) :
    LittleOrd b (m+l-(ρ-δ))
      (qt r a ∘ₗ qt t f - qt u (fun z => a z * f z)) := by
  refine .of_scale h ((ha.qt_comp1 hf good r t u).congr (.of_forall ?_))
  intro
  rw [qt_scale, qt_scale, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    prod_scale, qt_scale, smul_sub]

lemma scaled_pair
    (ha : Symb b ρ δ m (α • a)) (hf : Symb b ρ δ l (β • f))
    (ha' : ∀ i, Symb b ρ δ (m+c) (px i (α • a)))
    (hf' : ∀ i, Symb b ρ δ (l+c) (px i (β • f)))
    (h : 1 ≺[b] α * β) (good : QTGood ρ δ) (r t u : ℝ) :
    LittleOrd b (m+l-(ρ-c)-(ρ-δ))
      (qt r a ∘ₗ qt t f -
        qt u ((fun z => a z * f z) + mixTerm (.comp r t u) 1 a f)) := by
  refine .of_scale h ((better_pair ha hf ha' hf' good r t u).congr (.of_forall ?_))
  intro
  rw [qt_scale, qt_scale, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    mixTerm_zero, prod_scale, mix_scale, ← smul_add, qt_scale, smul_sub]

end

/-! ## The scales -/

/-- β is the gap before the first high dyad (of size N^(1+β)). -/
class Tone where
  β : ℝ
  pos : 0 < β
  le : β ≤ 1/10

variable [Tone]

def γ : ℝ := Tone.β / 1000
def ρ := 1 - 4*γ
def δ := 1 - 40*γ
def ρ' := 1 - 5*γ
def δ' := 1 - 39*γ

local macro "tones" : tactic => `(tactic|
  (simp only [ρ, δ, ρ', δ', γ]
   linarith only [Tone.pos, Tone.le]))

lemma γpos : 0 < γ := by tones
lemma zone : QTGood ρ δ := by constructor <;> tones
lemma zone' : QTGood ρ' δ' := by constructor <;> tones

variable [Freq]
local notation "N" => Freq.N

def Active (z : Hy (PS 4)) : Prop :=
  Ev (N ^ (1 + 100*γ) ≤ brk z.2)

variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {m l : ℝ}

abbrev Normal (m : ℝ) (a : Hy (PS 4 → E)) : Prop :=
  Symb subpow 1 0 m a

/-- The nonstandard increments: symbols of *some* order, supported
at high frequency. -/
structure Burst (a : Hy (PS 4 → E)) : Prop where
  tempers : ∃ m, Symb subpow ρ δ m a
  off (z : Hy (PS 4)) (h : ¬Active z) : Ev (a =ᶠ[𝓝 z] 0)

structure Fleck (m : ℝ) (a : Hy (PS 4 → E)) : Prop extends Burst a where
  val (z : Hy (PS 4)) : ‖a z‖ ≺ₛ brk z.2 ^ m

/-- Temperate with size bound; need not be supported in Active. -/
structure Sized (m : ℝ) (a : Hy (PS 4 → E)) : Prop where
  tempers : ∃ l, Symb subpow ρ δ l a
  val (z : Hy (PS 4)) : ‖a z‖ ≲ₛ brk z.2 ^ m

/-- Ready for a pair expansion. -/
structure Twice (m : ℝ) (a : Hy (PS 4 → E)) : Prop extends Sized m a where
  cost (i) (z : Hy (PS 4)) : ‖px i a z‖ ≲ₛ brk z.2 ^ (m+5*γ)

variable {a c : Hy (PS 4 → E)} {f : Hy (PS 4 → F)}

lemma Fleck.sized (h : Fleck m a) : Sized m a :=
  ⟨h.tempers, fun z => (h.val z).bound⟩

lemma Normal.sized (h : Normal m a) : Sized m a :=
  ⟨⟨_, h.weaken zone.le zone.nonneg⟩, h.val⟩

lemma Normal.twice (h : Normal m a) : Twice m a where
  toSized := h.sized
  cost i z := ((h.px i).mono_order (by linarith [γpos])).val z

namespace Burst

lemma congr (h : Burst a) (e : Ev (a = c)) : Burst c where
  tempers := h.tempers.imp fun _ k => k.congr e
  off z hz := (e.and (h.off z hz)).mono fun p => p.1 ▸ p.2

protected lemma zero : Burst (fun _ => (0:E)) where
  tempers := ⟨0, .zero⟩
  off _ _ := .of_forall .rfl

protected lemma add (h : Burst a) (k : Burst c) : Burst (fun z => a z + c z) where
  tempers := by
    obtain ⟨m, h⟩ := h.tempers
    obtain ⟨l, k⟩ := k.tempers
    exact ⟨max m l, (h.mono_order (le_max_left ..)).add (k.mono_order (le_max_right ..))⟩
  off z hz := by
    filter_upwards [h.off z hz, k.off z hz] with _ g j
    simpa only [add_zero] using! g.add j

lemma map (h : Burst a) (L : E →L[ℝ] F) : Burst (fun z => L (a z)) where
  tempers := h.tempers.imp fun _ k => k.map L
  off z hz := (h.off z hz).mono fun e => e.mono fun _ hw =>
    (congrArg L hw).trans (map_zero _)

lemma bilinear (h : Burst a) (k : ∃ l, Symb subpow ρ δ l f) (L : E →L[ℝ] F →L[ℝ] G) :
    Burst (fun z => L (a z) (f z)) where
  tempers := by
    obtain ⟨m, h⟩ := h.tempers
    obtain ⟨l, k⟩ := k
    exact ⟨_, h.bilinear L k⟩
  off z hz := (h.off z hz).mono fun e => e.mono fun _ hw => by
    dsimp only
    rw [hw, Pi.zero_apply, map_zero]
    rfl

protected lemma neg (h : Burst a) : Burst (fun z => -a z) := h.map (-.id ℝ E)

protected lemma sub (h : Burst a) (k : Burst c) : Burst (fun z => a z - c z) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

protected lemma px (h : Burst a) (i) : Burst (px i a) where
  tempers := by obtain ⟨_, k⟩ := h.tempers; exact ⟨_, k.px i⟩
  off z hz := (h.off z hz).mono fun e => e.fderiv (𝕜:=ℝ) |>.mono fun _ hw => by
    unfold Micro.px
    rw [hw, fderiv_zero]
    rfl

protected lemma pξ (h : Burst a) (i) : Burst (pξ i a) where
  tempers := by obtain ⟨_, k⟩ := h.tempers; exact ⟨_, k.pξ i⟩
  off z hz := (h.off z hz).mono fun e => e.fderiv (𝕜:=ℝ) |>.mono fun _ hw => by
    unfold Micro.pξ
    rw [hw, fderiv_zero]
    rfl

lemma low (h : Burst a) {z : Hy (PS 4)} (hz : ¬Active z) : Ev (a z = 0) :=
  (h.off z hz).mono fun e => e.self_of_nhds

end Burst

namespace Active

variable {z : Hy (PS 4)}

lemma beyond (hz : Active z) : N ≺ₛ brk z.2 := by
  have hs : N ≺ₛ N ^ (1+100*γ) := by
    simpa only [Real.rpow_one] using!
      (Freq.huge.rpow_lt_rpow (.const 1) (.const (1+100*γ))).mpr
        (.of_forall (by intro; linarith [γpos]))
  unfold Active at hz
  ugrow [hs, hz, Freq.huge.rpow_pos (1+100*γ)]

lemma high (hz : Active z) : 1 ≺ₛ brk z.2 :=
  fun h => hz.beyond (h.trans Freq.huge.one_strict.bound)

lemma power (hz : Active z) {s : ℝ} (hs : 0 ≤ s) : N ^ s ≲ₛ brk z.2 ^ s :=
  rpow_bound hz.beyond.bound ((brk_ev _).mono fun h => h.le) hs

end Active

lemma Sized.fleck (ha : Sized m a) (h : Burst a) (hm : m < l) : Fleck l a where
  toBurst := h
  val z := by
    by_cases hz : Active z
    · exact fun k => brk_pow_strict hz.high hm (k.trans (ha.val z))
    · have he : Ev (‖a z‖ = 0) := (h.low hz).mono norm_eq_zero.mpr
      ugrow [he, brk_pow_pos z.2 l]

lemma Burst.power (h : Burst a) {s : ℝ} (hs : 0 ≤ s) :
    ∃ t, Symb subpow ρ δ t ((N ^ s) • a) := by
  obtain ⟨m, k⟩ := h.tempers
  refine ⟨s+m, fun _ => ?_, fun z _ j _ => ?_⟩
  · exact k.per.mono fun g _ _ _ => congrArg (N ^ s • ·) (g ..)
  · by_cases hz : Active z
    · simpa only [Real.rpow_add (brk_pos _)] using!
        (k.allJet z j).const_smul (hz.power hs)
    · refine JetAt.zero.congr ((h.off z hz).mono fun e => ?_)
      have hc : Tendsto (symZoom ρ δ z) (𝓝 0) (𝓝 z) := by
        simpa only [symZoom_zero] using (symZoom_cd (k:=0) (z:=z) (ρ:=ρ) (δ:=δ)).continuous.tendsto 0
      filter_upwards [e.comp_tendsto hc] with y hy
      simp only [Function.comp_apply, Pi.zero_apply] at hy
      simp only [Pi.smul_apply, hy, smul_zero]

lemma Burst.scaled (h : Burst a) {s : ℝ} (hs : 0 ≤ s)
    (val : ∀ z : Hy (PS 4), ‖a z‖ ≲ₛ brk z.2 ^ m) :
    Sized (m+s) ((N ^ s) • a) where
  tempers := h.power hs
  val z := by
    simp only [Pi.smul_apply, norm_smul, Real.rpow_add (brk_pos _)]
    by_cases hz : Active z
    · ugrow [hz.power hs, val z]
    · have he : Ev (‖a z‖ = 0) := (h.low hz).mono norm_eq_zero.mpr
      ugrow [he]

lemma Fleck.scale (h : Fleck m a) : ∃ s : ℝ, 0 < s ∧ Sized m ((N ^ s) • a) := by
  obtain ⟨c, hc, hpos, hb⟩ := subpow.uniform_little (fun _ => True)
    (fun z => ‖a z‖) (fun z => brk z.2 ^ m) (fun z _ => (h.val z).little)
  obtain ⟨ε, hε, hεp, hεb⟩ := Freq.huge.strict_subpow_iff.mp hc
  obtain ⟨s, hs⟩ := std_zero_iff.mp hε
  have hs' : 0 < s := ev_const.mp ((hs.and hεp).mono fun p => p.1 ▸ p.2)
  refine ⟨s, hs', h.toBurst.power hs'.le, fun z => .of_le (.of_forall (norm_nonneg _)) ?_⟩
  filter_upwards [hs, hpos, hb, hεb, Freq.huge.rpow_pos s] with _ hs hp hb he hn
  rw [hs, abs_of_pos hp, abs_one] at he
  have hl := Real.rpow_pos_of_pos (brk_pos z.2) m
  specialize hb z trivial
  rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hl] at hb
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hn]
  grw [hb, ← mul_assoc, he.le, one_mul]

lemma Sized.mono_order (ha : Sized m a) (hm : m ≤ l) : Sized l a :=
  ⟨ha.tempers, fun z => (ha.val z).trans (brk_pow_mono _ hm)⟩

lemma Twice.mono_order (ha : Twice m a) (hm : m ≤ l) : Twice l a :=
  ⟨ha.toSized.mono_order hm, fun i z => (ha.cost i z).trans
    (brk_pow_mono _ (by gcongr))⟩

lemma Twice.scaled (ha : Twice m a) (h : Burst a) :
    Twice (m + γ) ((N ^ γ) • a) where
  toSized := h.scaled γpos.le ha.val
  cost i z := by
    simp only [px_scale]
    rw [add_right_comm]
    exact ((h.px i).scaled γpos.le (ha.cost i)).val z

/-- In a product we can pay a power on either active factor. -/
def toll (a : Hy (PS 4 → E)) : Hy ℝ :=
  open Classical in if Burst a then N ^ γ else 1

lemma toll_large (h : Burst a ∨ Burst f) : 1 ≺ₛ toll a * toll f := by
  classical
  have he : 1 ≺ₛ N ^ γ := Freq.huge.one_strict_rpow (.const _) (.of_forall γpos)
  by_cases ha : Burst a
  · by_cases hf : Burst f
    · simp only [toll, ite_eq_left ha, ite_eq_left hf]
      ugrow [he]
    · simpa only [toll, ite_eq_left ha, ite_eq_right hf, mul_one] using! he
  · simpa only [toll, ite_eq_right ha, ite_eq_left (h.resolve_left ha), one_mul] using! he

lemma Sized.pay (ha : Sized m a) : Sized (m + γ) (toll a • a) := by
  classical
  by_cases h : Burst a
  · simp only [toll, ite_eq_left h]
    exact h.scaled γpos.le ha.val
  · simpa only [toll, ite_eq_right h, one_smul] using! ha.mono_order (by linarith [γpos])

lemma Twice.pay (ha : Twice m a) : Twice (m + γ) (toll a • a) := by
  classical
  by_cases h : Burst a
  · simp only [toll, ite_eq_left h]
    exact ha.scaled h
  · simpa only [toll, ite_eq_right h, one_smul] using! ha.mono_order (by linarith [γpos])

section

variable [QTAPI]

lemma Sized.sharp (ha : Sized m a) : Symb subpow ρ' δ' m a := by
  obtain ⟨_, k⟩ := ha.tempers
  exact QTAPI.improve k zone (fun z _ => ha.val z) (by tones) (by tones)

lemma Twice.sharp_px (ha : Twice m a) (i) : Symb subpow ρ' δ' (m+5*γ) (px i a) := by
  obtain ⟨_, k⟩ := ha.tempers
  exact QTAPI.improve (k.px i) zone (fun z _ => ha.cost i z) (by tones) (by tones)

/-! ## The expansions we use -/

variable {I : Type} [Fintype I]
variable {a f : Hy (MSym 4 I I)}

lemma Sized.order (ha : Sized m a) (t) : OrdOp subpow m (qt t a) := ha.sharp.qt_order zone' t

lemma Fleck.little (ha : Fleck m a) (t) : LittleOrd subpow m (qt t a) := by
  obtain ⟨s, hs, k⟩ := ha.scale
  have h : 1 ≺ₛ N ^ s := Freq.huge.one_strict_rpow (.const _) (.of_forall hs)
  exact .of_scale h ((k.order t).congr (.of_forall (qt_scale ..)))

lemma Sized.compose (ha : Sized m a) (hf : Sized l f) (h : Burst a ∨ Burst f) :
    LittleOrd subpow (m+l)
      (weyl a ∘ₗ weyl f - weyl (a*f)) :=
  (scaled_zero ha.pay.sharp hf.pay.sharp (toll_large h) zone' _ _ _).mono_order (by tones)

lemma Sized.change (ha : Sized m a) (h : Burst a) :
    LittleOrd subpow m (qt 0 a - weyl a) := by
  classical
  have one : Normal 0 (1 : Hy (MSym 4 I I)) := .matrix_one
  refine ((scaled_zero ha.pay.sharp one.sized.pay.sharp
    (toll_large (.inl h)) zone' 0 0 (1/2)).mono_order (l:=m) (by tones)).congr (.of_forall ?_)
  intro
  rw [qt_one, LinearMap.comp_id]
  simp only [Pi.one_apply, mul_one]

lemma Twice.expand (ha : Twice m a) (hf : Twice l f) (h : Burst a ∨ Burst f) (r t u) :
    LittleOrd subpow (m + l - 1)
      (qt r a ∘ₗ qt t f - qt u (a*f + mixTerm (.comp r t u) 1 a f)) :=
  (scaled_pair ha.pay.sharp hf.pay.sharp ha.pay.sharp_px hf.pay.sharp_px
    (toll_large h) zone' _ _ _).mono_order (by tones)

/-- Weyl composition coefficient. -/
def ih : ℂ := (2 * Complex.I)⁻¹

lemma Twice.compose (ha : Twice m a) (hf : Twice l f) (h : Burst a ∨ Burst f) :
    LittleOrd subpow (m + l - 1)
      (weyl a ∘ₗ weyl f - weyl (a*f + ih • pbracket a f)) :=
  (ha.expand hf h (1/2) (1/2) (1/2)).congr (.of_forall (by
    intro
    rw [mixTerm_one_weyl]
    rfl))

lemma Twice.change (ha : Twice m a) (h : Burst a) :
    LittleOrd subpow (m - 1) (qt 0 a - weyl (a + (-ih) • crossD a)) := by
  classical
  have one : Normal 0 (1 : Hy (MSym 4 I I)) := .matrix_one
  have e : ((Mix.comp 0 0 (1/2)).s : ℂ) / Complex.I = -ih := by
    unfold Mix.comp ih
    push_cast
    ring
  have k := ha.expand one.twice (.inl h) 0 0 (1/2)
  rw [add_zero] at k
  exact k.congr (.of_forall (by
    intro
    rw [qt_one, LinearMap.comp_id, mul_one, mixTerm_one_const, e]))

end

/-! ## Silence and taper

We represent the hard errors by a linear combination of the
straight-segment-silent coefficients with **normal** weights.
For the faded variant, these weights taper at small spatial velocity.
-/

/-- Supply of hard coefficients, and the spatial velocity. -/
structure Score (X : Type) [NormedAddCommGroup X] where
  input : Hy (V 4 → X)
  level (y : Hy (V 4)) : ‖input y‖ ≲ₛ 1
  e : Hy (PS 4 → V 4)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def Taper (e : Hy (PS 4 → V 4)) (m : ℝ) (a : Hy (PS 4 → E)) : Prop :=
  ∀ z : Hy (PS 4), Active z → (‖e z‖ ≺ₛ 1) → ‖a z‖ ≺ₛ brk z.2 ^ m

/-- With fade=True, require taper on the weights too. -/
structure Hush (S : Score X) (fade : Prop) (m : ℝ) (a : Hy (PS 4 → E)) : Prop
    extends Burst a where
  rep : ∃ M : Hy (PS 4 → X →L[ℝ] E), Burst M ∧ Normal m M ∧
    (fade → Taper S.e m M) ∧
    ∀ z : Hy (PS 4), ‖a z - M z (S.input z.1)‖ ≺ₛ brk z.2 ^ m

variable {S : Score X} {fade : Prop}

namespace Hush

lemma order (h : Hush S fade m a) (e : m = l := by ring) : Hush S fade l a := e ▸ h

lemma sized (h : Hush S fade m a) : Sized m a where
  tempers := h.tempers
  val z := by
    obtain ⟨M, _, hn, _, hk⟩ := h.rep
    vgrow! [hk z, hn.val z, S.level z.1]

lemma fleck (h : Fleck m a) : Hush S fade m a where
  toBurst := h.toBurst
  rep := by
    refine ⟨0, .zero, .zero, fun _ z _ _ => ?_, fun z => ?_⟩
    · simp only [Pi.zero_apply, norm_zero]
      ugrow [brk_pow_pos z.2 m]
    · simpa using! h.val z

protected lemma zero : Hush S fade m (fun _ => (0:E)) :=
  fleck ⟨.zero, fun z => by simp only [norm_zero]; ugrow [brk_pow_pos z.2 m]⟩

protected lemma add (h : Hush S fade m a) (k : Hush S fade m c) :
    Hush S fade m (fun z => a z + c z) where
  toBurst := h.toBurst.add k.toBurst
  rep := by
    obtain ⟨M, mb, mn, mt, me⟩ := h.rep
    obtain ⟨L, lb, ln, lt, le⟩ := k.rep
    refine ⟨_, mb.add lb, mn.add ln, fun p z hz he => ?_, fun z => ?_⟩
    · vgrow [mt p z hz he, lt p z hz he]
    · simp only [add_apply, add_sub_add_comm]
      vgrow [me z, le z]

lemma map (h : Hush S fade m a) (L : E →L[ℝ] F) :
    Hush S fade m (fun z => L (a z)) where
  toBurst := h.toBurst.map L
  rep := by
    obtain ⟨M, mb, mn, mt, me⟩ := h.rep
    let P : (X →L[ℝ] E) →L[ℝ] X →L[ℝ] F := .compL ℝ X E F L
    refine ⟨_, mb.map P, mn.map P, fun p z hz he => ?_, fun z => ?_⟩
    · vgrow [mt p z hz he]
    · change ‖L (a z) - L (M z (S.input z.1))‖ ≺ₛ _
      simp only [← map_sub]
      vgrow [me z]

lemma bilinear (h : Hush S fade m a) (k : Normal l f)
    (L : E →L[ℝ] F →L[ℝ] G)
    {fade' : Prop} (ht : fade' → ¬fade → Taper S.e l f) :
    Hush S fade' (m+l) (fun z => L (a z) (f z)) where
  toBurst := h.toBurst.bilinear k.sized.tempers L
  rep := by
    obtain ⟨M, mb, mn, mt, me⟩ := h.rep
    let P : (X →L[ℝ] E) →L[ℝ] F →L[ℝ] X →L[ℝ] G :=
      ((ContinuousLinearMap.compL ℝ X E G).comp L.flip).flip
    refine ⟨_, mb.bilinear k.sized.tempers P, mn.bilinear P k,
      fun d z hz he => ?_, fun z => ?_⟩
    · simp only [Real.rpow_add (brk_pos _)]
      by_cases p : fade
      · vgrow [mt p z hz he, k.val z, brk_pow_pos z.2 l]
      · vgrow [ht d p z hz he, mn.val z, brk_pow_pos z.2 m]
    · change ‖L.flip (f z) (a z) - L.flip (f z) (M z (S.input z.1))‖ ≺ₛ _
      simp only [← map_sub, Real.rpow_add (brk_pos _)]
      vgrow [me z, k.val z, brk_pow_pos z.2 l]

protected lemma neg (h : Hush S fade m a) : Hush S fade m (fun z => -a z) :=
  h.map (-.id ℝ E)

protected lemma sub (h : Hush S fade m a) (k : Hush S fade m c) :
    Hush S fade m (fun z => a z - c z) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma congr (h : Hush S fade m a) (e : Ev (a = c)) : Hush S fade m c where
  toBurst := h.toBurst.congr e
  rep := by
    obtain ⟨M, mb, mn, mt, me⟩ := h.rep
    refine ⟨M, mb, mn, mt, fun z k => me z (k.trans (.of_ev_eq ?_))⟩
    exact e.mono fun he => by rw [he]

protected lemma sum {ι : Type} {t : Finset ι} {a : Hy (ι → PS 4 → E)}
    (h : ∀ i ∈ t, Hush S fade m (a i)) :
    Hush S fade m (fun z => ∑ i ∈ t, a i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Hush

namespace Fleck

lemma order (h : Fleck m a) (e : m = l := by ring) : Fleck l a := e ▸ h

lemma bilinear (h : Fleck m a) (k : Sized l f) (L : E →L[ℝ] F →L[ℝ] G) :
    Fleck (m+l) (fun z => L (a z) (f z)) where
  toBurst := h.toBurst.bilinear k.tempers L
  val z := by
    simp only [Real.rpow_add (brk_pos _)]
    vgrow [h.val z, k.val z, brk_pow_pos z.2 l]

lemma map (h : Fleck m a) (L : E →L[ℝ] F) : Fleck m (fun z => L (a z)) where
  toBurst := h.toBurst.map L
  val z := by vgrow [h.val z]

protected lemma zero : Fleck m (fun _ => (0:E)) where
  toBurst := .zero
  val z := by simp only [norm_zero]; ugrow [brk_pow_pos z.2 m]

protected lemma add (h : Fleck m a) (k : Fleck m c) : Fleck m (fun z => a z + c z) where
  toBurst := h.toBurst.add k.toBurst
  val z := by vgrow [h.val z, k.val z]

protected lemma neg (h : Fleck m a) : Fleck m (fun z => -a z) :=
  h.map (-.id ℝ E)

protected lemma sub (h : Fleck m a) (k : Fleck m c) : Fleck m (fun z => a z - c z) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma congr (h : Fleck m a) (e : Ev (a = c)) : Fleck m c where
  toBurst := h.toBurst.congr e
  val z k := h.val z (k.trans (.of_ev_eq (e.mono fun he => by rw [he])))

protected lemma sum {ι : Type} {t : Finset ι} {a : Hy (ι → PS 4 → E)}
    (h : ∀ i ∈ t, Fleck m (a i)) :
    Fleck m (fun z => ∑ i ∈ t, a i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Fleck

/-- An increment, principal order. The pξ bound is also recorded
quantitatively for the final commutator. -/
structure Rustle (S : Score X) (fade : Prop) (m : ℝ) (a : Hy (PS 4 → E)) : Prop
    extends Fleck m a where
  cost (i) (z : Hy (PS 4)) : ‖pξ i a z‖ ≲ₛ N⁻¹ * brk z.2 ^ (m - 1)
  strike (i) : Hush S fade m (px i a)

namespace Rustle

lemma twice (h : Rustle S fade m a) : Twice m a where
  toSized := h.toFleck.sized
  cost i := ((h.strike i).sized.mono_order (by linarith [γpos])).val

protected lemma pξ (h : Rustle S fade m a) (i) : Fleck (m-1) (pξ i a) where
  toBurst := h.toBurst.pξ i
  val z := by
    have hl : 1 ≺ₛ N := Freq.huge.one_strict
    ugrow [h.cost i z, hl, brk_pow_pos z.2 (m-1)]

end Rustle

lemma Sized.diff (h : Sized m a) : Ev (Differentiable ℝ a) := by
  obtain ⟨_, k⟩ := h.tempers
  exact (k.cd (j:=1) le_top).mono fun g => g.differentiable (by simp)

omit [Tone] [Freq] in
lemma px_clm (L : E →L[ℝ] F) {a : PS 4 → E} (h : Differentiable ℝ a) i z :
    px i (fun z => L (a z)) z = L (px i a z) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp z (h z).hasFDerivAt).fderiv _

omit [Tone] [Freq] in
lemma pξ_clm (L : E →L[ℝ] F) {a : PS 4 → E} (h : Differentiable ℝ a) i z :
    pξ i (fun z => L (a z)) z = L (pξ i a z) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp z (h z).hasFDerivAt).fderiv _

lemma Rustle.map (h : Rustle S fade m a) (L : E →L[ℝ] F) :
    Rustle S fade m (fun z => L (a z)) where
  toFleck := h.toFleck.map L
  cost i z := by
    have e := h.toFleck.sized.diff.mono fun hd => pξ_clm L hd i z
    vgrow [e, h.cost i z]
  strike i := ((h.strike i).map L).congr (h.toFleck.sized.diff.mono fun hd =>
    funext fun z => (px_clm L hd i z).symm)

omit [Tone] in
lemma Normal.pξ (h : Normal m a) (i) : Normal (m-1) (pξ i a) := SymOn.pξ h i

omit [Tone] in
lemma Normal.px (h : Normal m a) (i) : Normal m (px i a) :=
  (SymOn.px h i).cong_order (add_zero _)

/-! ## Multiplying symbols -/

variable {I : Type} [Fintype I]
variable {a c : Hy (MSym 4 I I)}

lemma Hush.smul (h : Hush S fade m a) (r : ℂ) : Hush S fade m (r • a) :=
  h.map (ContinuousLinearMap.lsmul ℝ ℂ r)

lemma Hush.star (h : Hush S fade m a) : Hush S fade m (fun z => (a z)ᴴ) :=
  h.map cmatStarL

lemma Hush.mul (h : Hush S fade m a) (k : Normal l c)
    (ht : ¬fade → Taper S.e l c) :
    Hush S True (m+l) (a*c) :=
  h.bilinear k cmatMulL (fun _ => ht)

lemma Normal.mul (h : Normal m a) (k : Hush S True l c) :
    Hush S True (m+l) (a*c) :=
  (k.bilinear h (cmatMulL (𝕜:=ℂ) (ι:=I) (κ:=I) (ν:=I)).flip (fun _ p => (p trivial).elim)).order (add_comm ..)

lemma Fleck.mul (h : Fleck m a) (k : Sized l c) : Fleck (m+l) (a*c) :=
  h.bilinear k cmatMulL

lemma Sized.mul (h : Sized m a) (k : Fleck l c) : Fleck (m+l) (a*c) :=
  (k.bilinear h (cmatMulL (𝕜:=ℂ) (ι:=I) (κ:=I) (ν:=I)).flip).order (add_comm ..)

lemma Rustle.bracket (h : Rustle S fade m a) (k : Normal l c)
    (ht : ¬fade → ∀ i, Taper S.e (l-1) (pξ i c)) :
    Hush S True (m+l-1) (pbracket a c) :=
  .sum (fun i _ => .sub
    (.fleck (((h.pξ i).mul (k.px i).sized).order (by ring)))
    (((h.strike i).mul (k.pξ i) (fun p => ht p i)).order (by ring)))

lemma Normal.bracket (h : Normal m a) (k : Rustle S True l c) :
    Hush S True (m+l-1) (pbracket a c) :=
  .sum (fun i _ => .sub
    (((h.pξ i).mul (k.strike i)).order (by ring))
    (.fleck (((h.px i).sized.mul (k.pξ i)).order (by ring))))

lemma Rustle.bracket₂ (h : Rustle S fade m a) (k : Rustle S True l c) :
    Hush S True (m+l-1) (pbracket a c) :=
  .sum (fun i _ => .sub
    (.fleck (((h.pξ i).mul (k.strike i).sized).order (by ring)))
    (.fleck (((h.strike i).sized.mul (k.pξ i)).order (by ring))))

/-! ## Multiplying operators

`Lead` a standard-class principal symbol, `Voice` subprincipal error,
`Shift` principal increment + voices.
-/

structure Lead (m : ℝ) (T : Hy (FOp 4 I I)) (a : Hy (MSym 4 I I)) : Prop where
  normal : Normal m a
  error : OrdOp subpow (m-1) (T - weyl a)

def Voice (S : Score X) (fade : Prop) (m : ℝ) (T : Hy (FOp 4 I I)) : Prop :=
  ∃ a : Hy (MSym 4 I I), Hush S fade m a ∧ LittleOrd subpow m (T - weyl a)

structure Shift (S : Score X) (fade : Prop) (m : ℝ)
    (T : Hy (FOp 4 I I)) (a : Hy (MSym 4 I I)) : Prop where
  main : Rustle S fade m a
  error : Voice S fade (m-1) (T - weyl a)

variable {T U : Hy (FOp 4 I I)}

namespace Voice

lemma order (h : Voice S fade m T) (e : m = l := by ring) : Voice S fade l T := e ▸ h

lemma hush (h : Hush S fade m a) : Voice S fade m (weyl a) :=
  ⟨_, h, .of_eq (.of_forall rfl)⟩

lemma of_little (h : LittleOrd subpow m T) : Voice S fade m T := by
  refine ⟨0, .zero, h.congr (.of_forall ?_)⟩
  intro
  rw [map_zero, sub_zero]

protected lemma zero : Voice S fade m (0 : Hy (FOp 4 I I)) := .of_little .zero

lemma congr (h : Voice S fade m T) (e : Ev (T = U)) : Voice S fade m U := by
  obtain ⟨_, h, k⟩ := h
  exact ⟨_, h, k.congr (e.mono fun he => by dsimp only; rw [he])⟩

protected lemma add (h : Voice S fade m T) (k : Voice S fade m U) :
    Voice S fade m (T + U) := by
  obtain ⟨a, h, he⟩ := h
  obtain ⟨c, k, ke⟩ := k
  exact ⟨a+c, h.add k, (he.add ke).congr (.of_forall (by
    intro; rw [map_add]; exact (add_sub_add_comm ..).symm))⟩

protected lemma sub (h : Voice S fade m T) (k : Voice S fade m U) :
    Voice S fade m (T - U) := by
  obtain ⟨a, h, he⟩ := h
  obtain ⟨c, k, ke⟩ := k
  exact ⟨a-c, h.sub k, (he.sub ke).congr (.of_forall (by
    intro; rw [map_sub]; exact sub_sub_sub_comm ..))⟩

lemma trans {V : Hy (FOp 4 I I)} (h : Voice S fade m (T - U)) (k : Voice S fade m (U - V)) :
    Voice S fade m (T - V) :=
  (h.add k).congr (.of_forall (sub_add_sub_cancel ..))

protected lemma smul (h : Voice S fade m T) (r : ℂ) : Voice S fade m (r • T) := by
  obtain ⟨a, h, k⟩ := h
  exact ⟨_, h.smul r, (k.const_smul r).congr (.of_forall (by intro; rw [map_smul, smul_sub]))⟩

lemma of_pair {a c : Hy (MSym 4 I I)}
    (h : LittleOrd subpow m (T - weyl (a+c))) (k : Hush S fade m c) :
    Voice S fade m (T - weyl a) :=
  ⟨_, k, h.congr (.of_forall (by intro; rw [map_add, ← sub_sub]))⟩

variable [QTAPI]

lemma ord (h : Voice S fade m T) : OrdOp subpow m T := by
  obtain ⟨a, h, k⟩ := h
  exact (k.ord.add (h.sized.order _)).congr (.of_forall (sub_add_cancel ..))

lemma little (h : Voice S fade m T) (hm : m < l) : LittleOrd subpow l T := by
  obtain ⟨a, h, k⟩ := h
  exact ((k.mono_order hm.le).add ((h.sized.fleck h.toBurst hm).little _)).congr
    (.of_forall (sub_add_cancel ..))

protected lemma adj (h : Voice S fade m T) : Voice S fade m (adj T) := by
  obtain ⟨a, h, k⟩ := h
  exact ⟨_, h.star, by
    refine LittleOrd.trans ?_ (littleAdj (h.sized.order _))
    exact k.adj.congr (.of_forall (adj_sub ..))⟩

lemma comp_right (h : Voice S fade m T) (k : Normal l c)
    (ht : ¬fade → Taper S.e l c) :
    Voice S True (m+l) (T ∘ₗ weyl c) := by
  obtain ⟨a, h, e⟩ := h
  exact ⟨_, h.mul k ht,
    by
      refine LittleOrd.trans ?_ (h.sized.compose k.sized (.inl h.toBurst))
      exact (e.comp (k.sized.order _)).congr (.of_forall (LinearMap.sub_comp ..))⟩

lemma comp_left (k : Voice S True l U) (h : Normal m a) :
    Voice S True (m+l) (weyl a ∘ₗ U) := by
  obtain ⟨c, k, e⟩ := k
  refine ⟨_, h.mul k, ?_⟩
  refine LittleOrd.trans ?_ (h.sized.compose k.sized (.inr k.toBurst))
  exact (e.post (h.sized.order _)).congr (.of_forall (LinearMap.comp_sub ..))

end Voice

namespace Lead

omit [Tone]
lemma order (h : Lead m T a) (e : m = l := by ring) : Lead l T a := e ▸ h

lemma congr (h : Lead m T a) (e : Ev (a = c)) : Lead m T c where
  normal := h.normal.congr e
  error := h.error.congr (e.mono fun he => by rw [he])

lemma quant (h : Normal m a) : Lead m (weyl a) a :=
  ⟨h, OrdOp.zero.congr (.of_forall (sub_self _).symm)⟩

variable [QTAPI]

lemma symbol (h : Lead m T a) : OrdOp subpow m (weyl a) :=
  h.normal.qt_order .standard _

lemma ord (h : Lead m T a) : OrdOp subpow m T :=
  ((h.error.mono_order (sub_le_self m zero_le_one)).add h.symbol).congr
    (.of_forall (sub_add_cancel ..))

protected lemma adj (h : Lead m T a) : Lead m (adj T) (fun z => (a z)ᴴ) where
  normal := h.normal.conjTranspose
  error := (h.error.adj.congr (.of_forall (adj_sub ..))).sub_trans (littleAdj h.symbol).ord

lemma comp (h : Lead m T a) (k : Lead l U c) : Lead (m+l) (T ∘ₗ U) (a*c) where
  normal := h.normal.mat_mul k.normal
  error := (h.ord.comp_sub_comp k.symbol h.error k.error (by linarith) (by linarith)).sub_trans
    ((h.normal.qt_comp1 k.normal .standard _ _ _).cong_order (by ring))

end Lead

namespace Shift

lemma order (h : Shift S fade m T a) (e : m = l := by ring) : Shift S fade l T a := e ▸ h

variable [QTAPI]

lemma symbol (h : Shift S fade m T a) : LittleOrd subpow m (weyl a) :=
  h.main.toFleck.little _

lemma little (h : Shift S fade m T a) : LittleOrd subpow m T :=
  ((h.error.little (by linarith)).add h.symbol).congr (.of_forall (sub_add_cancel ..))

omit [QTAPI] in
lemma quant (h : Rustle S fade m a) : Shift S fade m (weyl a) a :=
  ⟨h, .of_little (.of_eq (.of_forall rfl))⟩

lemma left_quant (h : Rustle S fade m a) (hx : Hush S fade (m-1) (crossD a))
    (hc : Hush S fade (m-1) c) :
    Shift S fade m (qt 0 (a+c)) a where
  main := h
  error := by
    have e := Voice.of_pair (h.twice.change h.toBurst) (hx.smul _)
    have b : Voice S fade (m-1) (qt 0 c) :=
      ⟨_, hc, hc.sized.change hc.toBurst⟩
    exact (e.add b).congr (.of_forall (by intro; rw [map_add]; exact sub_add_eq_add_sub ..))

lemma adj_real (h : Shift S fade m T a)
    (ha : Ev (∀ z, (a z)ᴴ = a z)) :
    Shift S fade m (adj T) a where
  main := h.main
  error := (h.error.adj.congr (.of_forall (adj_sub ..))).trans
    (.of_little ((littleAdj h.symbol.ord).congr (ha.mono fun k => by rw [funext k])))

/-- Shift times lead. To fade the answer, either the shift is itself
faded or the lead tapers. -/
lemma comp_right (h : Shift S fade m T a) (k : Lead l U c)
    (ht : ¬fade → Taper S.e l c)
    (hd : ¬fade → ∀ i, Taper S.e (l-1) (pξ i c)) :
    Voice S True (m+l-1) (T ∘ₗ U - weyl (a*c)) := by
  have e := h.main.twice.compose k.normal.twice (.inl h.main.toBurst)
  refine Voice.trans ?_ (.of_pair e ((h.main.bracket k.normal hd).smul _))
  refine Voice.trans (U := T ∘ₗ weyl c) (.of_little ?_) ?_
  · exact ((h.little.comp k.error).order (by ring)).congr (.of_forall (LinearMap.comp_sub ..))
  · exact ((h.error.comp_right k.normal ht).order (by ring)).congr
      (.of_forall (LinearMap.sub_comp ..))

lemma comp_left (k : Shift S True l U c) (h : Lead m T a) :
    Voice S True (m+l-1) (T ∘ₗ U - weyl (a*c)) := by
  have e := h.normal.twice.compose k.main.twice (.inr k.main.toBurst)
  refine Voice.trans ?_ (.of_pair e ((h.normal.bracket k.main).smul _))
  refine Voice.trans (U := weyl a ∘ₗ U) (.of_little ?_) ?_
  · exact ((k.little.post h.error).order (by ring)).congr (.of_forall (LinearMap.sub_comp ..))
  · exact ((k.error.comp_left h.normal).order (by ring)).congr
      (.of_forall (LinearMap.comp_sub ..))

lemma comp_both (h : Shift S fade m T a) (k : Shift S True l U c) :
    Voice S True (m+l-1) (T ∘ₗ U - weyl (a*c)) := by
  have e := h.main.twice.compose k.main.twice (.inl h.main.toBurst)
  refine Voice.trans ?_ (.of_pair e ((h.main.bracket₂ k.main).smul _))
  refine Voice.trans (U := T ∘ₗ weyl c) (.of_little ?_) (.of_little ?_)
  · exact ((h.little.comp k.error.ord).order (by ring)).congr
      (.of_forall (LinearMap.comp_sub ..))
  · exact ((k.symbol.post h.error.ord).order (by ring)).congr
      (.of_forall (LinearMap.sub_comp ..))

end Shift

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Corr.Scorebook
