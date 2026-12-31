module
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistPared
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistDetune
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotPolarCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthTwistScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBump

/-!
# Bare rows and relays: twist, cap, locality

The new part here, completing the conclusions about the pared operations, is screen
locality to all orders. This is deduced from shift compatibility, through a single
designated-input test (`Probe.screen`):

* If the designated input is supported in a patch at the width cap χ/4, the frequency
  test detects whether an output label is close to the patch by screen correspondence.
* If not localized, recover a patch by additivity and telescoping.

Finally we apply localized pared motion to the detuned detectors,
splitting the low variation by apertures.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false -- uniform Kit etc. arguments in gate files

open scoped Price VDom

open scoped Accelerate
open Fifth Scale Cell

variable [Epoch] [Kit]

local macro "fair" : tactic => `(tactic| (have : Ladder := inferInstance; price))

variable {g : ℋ Gate} {k i : ℋ Addr}

local notation "o" => (tip g k)
local notation "π" => (pin g)

section

variable {i' : ℋ Addr} {τ : ℋ (X 4)}

/-! ## Screen correspondence -/

/-- Transfer of width labels through a common screen: ideal projection
at the unique event over the source label. -/
abbrev across (g : Gate) (τ : X 4) (i i' : Addr) (z : X 3) :=
  pin g i' (((g.label i).screen τ).mv z)

local notation "Y" => (across g τ)

variable {x y : ℝ} {z z' w : ℋ (X 3)}

namespace Stage

variable (S : Stage g k)
include S

theorem pin_lens (hi : Slot g i) : Lens (π i) := (S.gate 0).pins hi

variable (hs : ScreenOK g τ) (hi : Slot g i) (hi' : Slot g i')
include hs hi hi'

theorem across_bd (hz : K.Bd x z) : K.Bd x (Y i i' z) := by
  have h := (S.board.valid.clear.label hi).screen_bd hs.bd (hs.lo hi)
  exact (S.pin_lens hi').bd ((h.mv hz).mono (by rw [zero_add]))

theorem across_sub (he : K.Bd x (z - z')) :
    K.Bd x (Y i i' z - Y i i' z') :=
  (S.across_bd hs hi hi' he).congr (by
    evt []; unfold across pin; rw [Mat.mv_sub, Mat.mv_sub])

theorem backtracking (he : K.Bd x (z' - Y i i' z)) :
    K.Bd x (Y i' i z' - z) := by
  refine (S.across_sub hs hi' hi he).congr ?_
  have hc := S.board.valid.clear
  evt [(hc.label hi).ok, (hc.label hi').ok, hs.pos hi, hs.pos hi'] with h h' hp hp'
  unfold across pin
  rw [h'.screen_proj_zero hp'.ne' (Label.dot_screen hp.ne' z), h.proj_screen]

end Stage

/-! ## Single-input test -/

/-- Single-input interface at leaf `i`: an additive operation with transfer of
twist tests (signed input; frequencies zero on other input slots).
Examples: pared row with other inputs fixed; signal transfer in a relay. -/
structure Probe (g : ℋ Gate) (k i : ℋ Addr) (P : ℋ (Profile → Profile)) : Prop where
  stage : Stage g k
  leaf : Leaf g k i
  soft {v : ℋ Profile} : Soft (χ / 4) v → Soft high (P v)
  add {v u : ℋ Profile} :
    Soft (χ / 4) v → Soft (χ / 4) u → K.Similar (P (v + u)) (P v + P u)
  twist {d : ℋ (X 4)} {ω : ℋ Freq} (hd : K.Fine (χ / 4) d) (hs : ShiftRow g k d ω)
    (hz : ∀ j : ℋ Addr, In g j → Ev (j ≠ i) → Ev (ω j = 0))
    {v : ℋ Profile} (hv : Soft (χ / 4) v)
    (ht : K.Twists (pin g i d) (leafFreq true g k i (ω i)) (fun _ => v)) :
    K.Twists (pin g (tip g k) d) (ω (tip g k)) (fun _ => P v)

variable {P : ℋ (Profile → Profile)} {v u : ℋ Profile}

theorem stationary {ν : ℋ (X 3)} {Ω : ℋ (X 3 → ℝ)}
    (hv : Soft x v) (ht : K.Twists ν Ω (fun _ => v)) (hz : Ev (ν = 0))
    (hw : ¬ K.Negl (v w)) : K.Fine 0 (Ω w) := by
  have h : K.Mode (fun t => t * Ω w) (fun _ => v w) :=
    (ht w).congr (fun _ _ => by evt [hz]; rw [hz, smul_zero, add_zero])
  exact h.rigid_plain (.const (hv.modt w)) hw

namespace Probe

variable (h : Probe g k i P)
include h

theorem slot : Slot g i := (h.stage.leaf_in h.leaf).slot

variable (hs : SingleScreen (χ / 4) g k τ)
include hs

/-- Push input support across to output label space. If an affine frequency is
small on this pushed-over support, it's small at the actual output support.
Use the ability to shift along the output ray (output labels fixed) with
that frequency, with the signed test frequency on the leaf given by this
same frequency after correspondence. Then get smallness by `stationary`. -/
theorem affine {b : ℋ (X 3)} {c : ℋ ℝ} (hb : K.Bd (χ / 8) b) (hc : K.Modt c)
    (hv : Soft (χ / 4) v) (hw : ¬ K.Negl (P v w))
    (small : ∀ z : ℋ (X 3), ¬ K.Negl (v z) → K.Fine 0 (b ⬝ᵥ Y i o z + c)) :
    K.Fine 0 (b ⬝ᵥ w + c) := by
  have ho := h.stage.tip_out.slot
  obtain ⟨d, ω, hshift, hd, hd0, hout, hin, hz⟩ :=
    hs.shift h.stage.board.valid h.stage.key h.leaf (hb.mono (by fair)) hc
  have he : Ev (∀ z, leafFreq true g k i (ω i) z = b ⬝ᵥ Y i o z + c) := by
    evt [hin, hout, Ev.or_iff.mpr (h.stage.signs h.leaf)] with hin hout he
    intro z
    change (sign g k i : ℝ) * ω i z = _
    have he' : ω i z = (sign g k i : ℝ) * (b ⬝ᵥ Y i o z + c) := by
      rw [hin, hout]
    rw [he']; rcases he with e | e <;> simp [e]
  have hf : K.Fine (χ / 4) d := hd.fine (by fair)
  have hf' := (h.stage.pin_lens h.slot).fine hf
  have ht : K.Twists (π i d) (leafFreq true g k i (ω i)) (fun _ => v) := by
    apply (hv.twist (by fair) hf').shift
    intro z t ht hz
    have hz' : K.Bd (-(χ / 4)) (z + t • π i d - z) := by vdom [hf', ht]
    have hy := h.stage.across_sub hs.toScreenOK h.slot ho hz'
    have hb' := (hb.dot hy).fine (d := 0) (by fair)
    exact (hb'.sub (small _ hz)).congr (by
      evt [he]; rw [he, dotProduct_sub, Pi.zero_apply]; abel)
  have hz' (j : ℋ Addr) (hj : In g j) (hne : Ev (j ≠ i)) : Ev (ω j = 0) := by
    evt [hz, hne, hj, h.stage.tip_out, h.stage.board.valid.clear.wf] with hz hne hj ho hg
    exact hz j hne (hg.in_ne_out hj ho)
  have hp := stationary (h.soft hv) (h.twist hf hshift hz' hv ht) hd0 hw
  exact hp.congr (hout.mono fun e ↦ e _)

theorem nonempty (hv : Soft (χ / 4) v) (hw : ¬ K.Negl (P v w)) :
    ∃ z : ℋ (X 3), ¬ K.Negl (v z) := by
  by_contra hn
  have ha := h.affine hs .zero (c := 1) (by vdom) hv hw
    (fun z hz => (hn ⟨z, hz⟩).elim)
  have hf : K.Fine 0 (fun [Cur] => (1 : ℝ)) := ha.congr (by evt []; simp)
  exact hf (by vdom)

omit h hs in
theorem dual {w : ℋ (X 3)}
    (hf : ∀ b : ℋ (X 3), K.Bd x b → K.Fine 0 (b ⬝ᵥ w)) :
    K.Bd (-x) w := by
  apply Bd.pi
  intro j
  have hb : K.Bd 0 ((K.val ^ x) * w j) := by
    let b : ℋ (X 3) := Pi.single j (K.val ^ x)
    have hb : K.Bd x b := by
      apply Bd.of_le; evt []
      rw [show b = Pi.single j (K.val ^ x) from rfl, Pi.norm_single,
        Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]
    exact ((hf b hb).bd.mono (by rw [neg_zero])).congr (.all (single_dotProduct ..))
  vdom [hb]

/-- Apply `affine` to all the frequencies vanishing at a given point
(the image of the patch center). -/
theorem patch (hv : Soft (χ / 4) v) (hw : ¬ K.Negl (P v w)) (hz : K.Bd 0 z)
    (hne : ∀ z' : ℋ (X 3), ¬ K.Negl (v z') → K.Bd (-(χ / 4)) (z' - z)) :
    K.Bd (-(χ / 8)) (z - Y o i w) := by
  have hi := h.slot
  have ho := h.stage.tip_out.slot
  have hb : K.Bd (-(χ / 8)) (w - Y i o z) := by
    refine dual fun b hb => ?_
    have hc := (hb.dot (h.stage.across_bd hs.toScreenOK hi ho hz)).neg.modt
    have hf := h.affine hs hb hc hv hw fun z' hz' => by
      have hn := h.stage.across_sub hs.toScreenOK hi ho (hne z' hz')
      exact ((hb.dot hn).fine (by fair)).congr (by evt []; rw [dotProduct_sub, sub_eq_add_neg])
    exact hf.congr (by evt []; rw [dotProduct_sub, sub_eq_add_neg])
  vdom [h.stage.backtracking hs.toScreenOK hi ho hb]

theorem negligible (hv : Soft (χ / 4) v)
    (hz : ∀ z : ℋ (X 3), K.Bd 0 z → Ev (v z = 0)) :
    K.Negl (P v w) := by
  by_contra hn
  obtain ⟨z, h⟩ := h.nonempty hs hv hn
  exact h (Negl.zero.congr ((hz z (hv.bd h)).mono fun e ↦ e.symm))

omit hs in
theorem diff (hv : Soft (χ / 4) v) (hu : Soft (χ / 4) u) (hz : K.Negl (P (v - u) w)) :
    K.Negl (P v w - P u w) := by
  have ha := h.add (hv.sub hu) hu w
  exact (ha.add hz).congr (by
    evt []; rw [sub_add_cancel, Pi.sub_apply, Pi.add_apply]; abel)

/-- Telescoping through any internal chain of cuts from zero to the input. -/
theorem bridge (hv : Soft (χ / 4) v) (hw : ¬ K.Negl (P v w))
    {n : ℋ ℕ} (hn : K.Modt (n : ℋ ℝ)) {f : ℋ (ℕ → Profile)}
    (hf : ∀ l : ℋ ℕ, Soft (χ / 4) (f l))
    (he : ∀ z : ℋ (X 3), K.Bd 0 z → Ev (f 0 z = 0 ∧ f n z = v z)) :
    ∃ l : ℋ ℕ, ¬ K.Negl (P (f (l + 1) - f l) w) := by
  by_contra! hz
  have h₀ : K.Negl (P (f 0) w) :=
    h.negligible hs (hf 0) fun z hb => (he z hb).mono fun e ↦ e.1
  have h₁ : K.Negl (P (f n) w - P v w) := by
    refine h.diff (hf n) hv (h.negligible hs ((hf n).sub hv) (fun z hb => ?_))
    evt [he z hb] with e
    rw [Pi.sub_apply, e.2, sub_self]
  let d : ℋ (ℕ → ER.Ten ℂ) := fun l => P (f l) w
  have h₂ : K.Negl (d n - d 0) := by
    have hb : K.Negl (∑ l ∈ Finset.range n, (d (l + 1) - d l)) :=
      Negl.hsum (hn.congr (by evt []; rw [Finset.card_range]))
        (fun l _ => h.diff (hf _) (hf _) (hz l))
    exact hb.congr (.all (Finset.sum_range_sub ..))
  unfold d at h₂
  exact hw (by vdom [h₀, h₁, h₂])

end Probe

/-! ## Sliding cuts

Cut to a patch, preserving significant output. We do this one coordinate
at a time (`Probe.thin`, `Probe.window`), using `Probe.bridge`.
-/

omit [Epoch] [Kit] in
theorem masking {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : View K (X n)} {F : ℋ (X n → E)} {c : ℋ (X n → ℝ)}
    (h : V.Band 0 x y F) (hc : ∀ z : ℋ (X n), K.Sym x 0 c z) :
    V.Band 0 x y (fun z => c z • F z) := by
  have hb : V.bare.Band 0 x 0 c := by
    refine View.Band.of_sym fun z _ => (hc z).mono ?_
    change K.g.Dom _ (1 * K.val ^ (0 : ℝ))
    vdom
  simpa only [zero_add] using h.smul_left hb

namespace Sliding

open Real (smoothTransition)

omit [Epoch] [Kit]

/-- A smooth step in one coordinate. -/
def coeff [Cur] (x : ℝ) (j : Fin 3) (t : ℝ) (z : X 3) :=
  smoothTransition (K.val ^ x * z j + t)

def cut [Cur] (x : ℝ) (v : Profile) (j : Fin 3) (t : ℝ) : Profile :=
  fun z => coeff x j t z • v z

variable (j : Fin 3)

theorem sym (t : ℋ ℝ) (z : ℋ (X 3)) : K.Sym x 0 (coeff x j t) z := by
  have hv : K.Wander x (-x) (fun y => y j) z := (Gauge.Drift.kid z).coord j
  have hb := (K.pow_mag x).bd
  have h : K.Wander x 0 (fun y => K.val ^ x * y j + t) z :=
    ((hv.ksmul hb).kmono (by price)).add (.const t)
  simp only [Scale.Wander, Real.rpow_zero] at h
  simp only [Scale.Sym, Real.rpow_zero]
  exact h.smoothTransition

theorem soft (hv : Soft x v) (t : ℋ ℝ) : Soft x (cut x v j t) := by
  obtain ⟨b, hv⟩ := hv
  exact ⟨b, Rapid.of_decay fun n => masking (hv.decay n) (sym j t)⟩

def span [Cur] (x : ℝ) : ℕ := ⌈1 + 2 * K.val ^ (x + 1)⌉₊
def offset [Cur] (x : ℝ) (l : ℕ) : ℝ := l - K.val ^ (x + 1)

theorem moderate (x : ℝ) : K.Modt (Nat.cast (R := ℝ) (span x)) := by
  have h : Ev (‖(span x : ℝ)‖ ≤ 1 + 2 * K.val ^ (x + 1) + 1) := by
    evt []
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.ceil_lt_add_one (by have := K.pos; positivity)).le
  vdom [h]

theorem ends (v : ℋ Profile) (hz : K.Bd 0 z) :
    Ev (cut x v j (offset x 0) z = 0 ∧ cut x v j (offset x (span x)) z = v z) := by
  have h : K.Bd x (K.val ^ x * z j) := by vdom [hz.coord j]
  evt [h (x + 1) (by price)] with h
  unfold cut coeff offset
  rw [Real.norm_eq_abs, abs_le] at h
  have e : 1 + 2 * K.val ^ (x + 1) ≤ span x := Nat.le_ceil _
  constructor
  · rw [Nat.cast_zero, Real.smoothTransition.zero_of_nonpos, zero_smul]
    linarith only [h.2]
  · rw [Real.smoothTransition.one_of_one_le, one_smul]
    linarith only [e, h.1]

open Real.smoothTransition in
theorem step {x : ℝ} (h : smoothTransition (x + 1) ≠ smoothTransition x) :
    -1 ≤ x ∧ x ≤ 1 :=
  ⟨le_of_not_gt fun hl => h ((zero_of_nonpos (by price [hl])).trans
    (zero_of_nonpos (by price [hl])).symm),
    le_of_not_gt fun hr => h ((one_of_one_le (by price [hr])).trans
      (one_of_one_le hr.le).symm)⟩

theorem stripe {t t' : ℋ ℝ} (he : Ev (t' = t + 1))
    (h : ¬ K.Negl ((cut x v j t' - cut x v j t) z)) :
    ¬ K.Negl (v z) ∧ K.Bd 0 (K.val ^ x * z j + t) := by
  constructor
  · have hc (a : ℋ ℝ) : K.Bd 0 (coeff x j a z) := (sym j a z).kval
    refine sig_smul ((hc t').sub (hc t)).modt (sig_of_eq ?_ h)
    evt []; rw [sub_smul]; rfl
  · have hn : Ev (coeff x j t' z ≠ coeff x j t z) := by
      refine Ev.not_iff.mpr (fun e => h (Negl.zero.congr ?_))
      evt [e]; rw [Pi.sub_apply, cut, cut, e, sub_self]
    apply Bd.of_le
    evt [he, hn]
    unfold coeff at hn
    rw [he, ← add_assoc] at hn
    rw [Real.rpow_zero, Real.norm_eq_abs, abs_le]
    exact step hn

end Sliding

namespace Probe

variable (h : Probe g k i P) (hs : SingleScreen (χ / 4) g k τ)
include h hs

open Sliding in
theorem thin (hv : Soft (χ / 4) v) (hw : ¬ K.Negl (P v w)) (j : Fin 3) :
    ∃ u : ℋ Profile, Soft (χ / 4) u ∧ ¬ K.Negl (P u w) ∧
      (∀ z : ℋ (X 3), ¬ K.Negl (u z) → ¬ K.Negl (v z)) ∧
      ∀ z z' : ℋ (X 3), ¬ K.Negl (u z) → ¬ K.Negl (u z') →
        K.Bd (-(χ / 4)) ((z' - z) j) := by
  let t : ℋ (ℕ → ℝ) := offset (χ / 4)
  let f : ℋ (ℕ → Profile) := fun l => cut (χ / 4) v j (t l)
  have hf (l : ℋ ℕ) : Soft (χ / 4) (f l) := Sliding.soft j hv _
  obtain ⟨l, hl⟩ := h.bridge hs hv hw (moderate (χ / 4)) hf fun _ => ends j v
  have he : Ev (t (l + 1) = t l + 1) := by
    evt []; unfold t offset; rw [Nat.cast_add, Nat.cast_one, add_sub_right_comm]
  refine ⟨_, (hf _).sub (hf _), hl, fun _ hz => (stripe j he hz).1, ?_⟩
  intro z z' hz hz'
  have ha := ((stripe j he hz').2).sub (stripe j he hz).2
  have hb : K.Bd 0 (K.val ^ (χ / 4) * ((z' - z) j)) :=
    ha.congr (by evt []; rw [add_sub_add_right_eq_sub, Pi.sub_apply, mul_sub])
  vdom [hb]

theorem window (hv : Soft (χ / 4) v) (hw : ¬ K.Negl (P v w)) (s : Finset (Fin 3)) :
    ∃ u : ℋ Profile, Soft (χ / 4) u ∧ ¬ K.Negl (P u w) ∧
      (∀ z : ℋ (X 3), ¬ K.Negl (u z) → ¬ K.Negl (v z)) ∧
      ∀ z z' : ℋ (X 3), ¬ K.Negl (u z) → ¬ K.Negl (u z') →
        ∀ j ∈ s, K.Bd (-(χ / 4)) ((z' - z) j) := by
  induction s using Finset.induction with
  | empty => exact ⟨_, hv, hw, fun _ => id, by simp⟩
  | insert j s _ ih =>
    obtain ⟨u, hu, hw, hsup, hdiam⟩ := ih
    obtain ⟨u', hu', hw', hsup', hdiam'⟩ := h.thin hs hu hw j
    refine ⟨_, hu', hw', fun _ hz => hsup _ (hsup' _ hz), ?_⟩
    intro z z' hz hz' l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact hdiam' z z' hz hz'
    · exact hdiam z z' (hsup' z hz) (hsup' z' hz') l hl

/-- Conclusion: some input support is near the label given by screen
correspondence. -/
theorem screen (hv : Soft (χ / 4) v) (hw : ¬ K.Negl (P v w)) :
    ∃ z : ℋ (X 3), K.Bd (-(χ / 8)) (z - Y o i w) ∧ ¬ K.Negl (v z) := by
  obtain ⟨u, hu, hw, hsup, hdiam⟩ := h.window hs hv hw Finset.univ
  obtain ⟨z, hz⟩ := h.nonempty hs hu hw
  exact ⟨z, h.patch hs hu hw (hu.bd hz) (fun z' hz' =>
    .pi fun j => hdiam z z' hz hz' j (Finset.mem_univ _)), hsup z hz⟩

end Probe

/-! ## Shared by row and relay -/

variable [GatePatches] [GateInterfaces]
variable {c y₀ : ℝ} {d : ℋ (X 4)} {ω : ℋ Freq} {T B : ℋ (X 3 → X 3)}
variable {j : ℋ ℤ} {f : ℋ LF}

namespace Stage

variable (S : Stage g k)
include S

/-- Recover a cap from twists, lifting arbitrary velocities to tangential ones. -/
theorem recover (hx : 0 ≤ x) (ht : Turn T B) (hg : GlideRow x g k τ)
    (h : ∀ d : ℋ (X 4), K.Fine x d → ShiftRow g k d 0 →
      K.Twists (T (π o d)) 0 (fun _ => v)) (hv : K.Rapid y c v) :
    K.Rapid x c v := by
  refine hv.of_twists hx (fun w hw => ?_)
  obtain ⟨d, hd, he⟩ := ht.tangent hg.toScreenOK S.board S.tip_out.slot hw
  exact (h d hd.fine (hg.shift hd.fine hd.dot)).vel he

/-- Stationary input at frequency zero meets the twist condition
for either sign convention. -/
theorem test_leaf (b : Bool) (hx : 0 ≤ x) (hd : K.Fine x d)
    (hi : Leaf g k i) (hv : Soft x v) {Ω : ℋ (X 3 → ℝ)} (hz : Ev (Ω = 0)) :
    K.Twists (π i d) (leafFreq b g k i Ω) (fun _ => v) := by
  apply (hv.twist hx ((S.pin_lens (S.leaf_in hi).slot).fine hd)).freq
  evt [hz]
  cases b <;> funext <;> simp [hz, leafFreq]

end Stage

/-- Support of an input profile near the corresponding label. -/
def Hit (g : ℋ Gate) (k : ℋ Addr) (τ : ℋ (X 4)) (i : ℋ Addr) (v : ℋ Profile)
    (w : ℋ (X 3)) : Prop :=
  ∃ z : ℋ (X 3), K.Bd (-(χ / 8)) (z - across g τ (tip g k) i w) ∧ ¬ K.Negl (v z)

/-- Carry through wire; preserves the correspondence simply by locality. -/
abbrev carry [Cur] (g : Gate) (k : Addr) (j : ℤ) (f : LF) :=
  (air g k j).pass f (tip g k) 1

theorem Stage.hit_leg (S : Stage g k) (hr : Receipt g o y₀ T B) (hs : ScreenOK g τ)
    (hi : Leaf g k i) (hf : BaseLF f) (hu : Soft high u)
    (hh : ∀ z : ℋ (X 3), ¬ K.Negl (u z) → Hit g k τ i v z)
    (hw : ¬ K.Negl (carry g k j f u w)) :
    Hit g k τ i v (B w) := by
  obtain ⟨z, hz, hsig⟩ := (S.air_leg j).pass_local hr hf hu hw (χ / 8)
  have hb := S.across_sub hs S.tip_out.slot (S.leaf_in hi).slot hz
  obtain ⟨z', hb', hs'⟩ := hh z hsig
  exact ⟨z', by vdom [hb, hb'], hs'⟩

theorem screen_cap : a ≤ a + χ / 4 ∧ a + χ / 4 ≤ 0.051 :=
  ⟨by fair, by fair⟩

theorem screen_top : χ / 4 ≤ high := by unfold high; fair

/-! ## Row: probing one leaf -/

variable {u : ℋ Batch}

abbrev replaceLeaf (u : Batch) (i : Addr) (v : Profile) : Batch :=
  Function.update u i v

theorem replace_ok (hu : LeafOK g k x u) (i : ℋ Addr) (hv : Soft x v) :
    LeafOK g k x (replaceLeaf u i v) := by
  intro j hj
  by_cases he : Ev (j = i)
  · exact hv.congr (by evt [he]; simp [replaceLeaf, he])
  · exact (hu.soft hj).congr (by evt [Ev.not_iff.mpr he] with h; simp [replaceLeaf, h])

namespace Stage

variable (S : Stage g k) (j : ℋ ℤ)
include S

theorem tests_replace (hx : 0 ≤ x) (hd : K.Fine x d) (hu : LeafOK g k x u)
    (hz : ∀ j : ℋ Addr, In g j → Ev (j ≠ i) → Ev (ω j = 0))
    (ht : K.Twists (π i d) (leafFreq true g k i (ω i)) (fun _ => v)) :
    LeafTests true g k d ω (fun _ => replaceLeaf u i v) := by
  intro j hj
  by_cases he : Ev (j = i)
  · have ht' : K.Twists (π j d) (leafFreq true g k j (ω j)) (fun _ => v) :=
      (ht.vel (by evt [he]; rw [he])).freq (by evt [he]; rw [he])
    exact ht'.congr fun _ _ => by evt [he]; simp [replaceLeaf, he]
  · replace he := Ev.not_iff.mpr he
    have ht' := S.test_leaf true hx hd hj (hu.soft hj) (hz _ (S.leaf_in hj) he)
    exact ht'.congr fun _ _ => by evt [he]; simp [replaceLeaf, he]

theorem probe (hi : Leaf g k i) (hf : LFGood (a + χ / 4) 1.001 f) (hu : LeafOK g k (χ / 4) u) :
    Probe g k i (fun v => strike g k j f (replaceLeaf u i v)) := by
  have hf' := base screen_cap.2 hf
  refine ⟨S, hi, ?_, ?_, ?_⟩
  · intro v hv
    exact S.strike_soft j hf' ((replace_ok hu i hv).le screen_top)
  · intro v w hv hw
    obtain ⟨_, hv'⟩ := ((replace_ok hu i hv).le screen_top).ripe
    obtain ⟨_, hw'⟩ := hw.mono screen_top
    have h := (S.law j).add (base_lf hf') hi hv' hw'
    refine h.congr ?_ ?_ <;> evt [] <;> simp [replaceLeaf, strike]
  · intro d ω hd hs hz v hv ht
    have hd' : K.Fine (a + χ / 4 - a) d := by simpa using hd
    exact S.strike_twists j (Calm.const screen_cap hf) hd' hs
      (fun _ _ => (replace_ok hu i hv).le screen_top) (S.tests_replace (by fair) hd hu hz ht)

theorem strike_screen (hs : SingleScreen (χ / 4) g k τ)
    (hf : LFGood (a + χ / 4) 1.001 f) (hu : LeafOK g k (χ / 4) u)
    (hi : Leaf g k i) (hw : ¬ K.Negl (strike g k j f u w)) :
    Hit g k τ i (u i) w := by
  have h : ¬ K.Negl (strike g k j f (replaceLeaf u i (u i)) w) :=
    sig_of_eq (by evt []; simp [replaceLeaf]) hw
  exact (S.probe j hi hf hu).screen hs (hu.soft hi) h

end Stage

/-! ## Bare twist laws -/

/-- The three parts of `BareLaws` to check. We establish them for the pared row,
then for that row carried through the wire. The
wrapper makes it easy to also change normalization and signed-input convention;
in all cases the cap conclusion is automatic (`Bare.laws`). -/
structure Bare (b : Bool) (g : ℋ Gate) (k : ℋ Addr) (y₀ : ℝ) (T B : ℋ (X 3 → X 3))
    (op : ℋ (LF → Batch → Profile)) : Prop where
  twist {y : ℝ} (hy : y₀ ≤ y) {f : ℋ (ℝ → LF)} (hf : Calm y f)
    {d : ℋ (X 4)} {ω : ℋ Freq} (hd : K.Fine (y - a) d) (hs : ShiftRow g k d ω)
    {u : ℋ (ℝ → Batch)} (hu : ∀ t : ℋ ℝ, dom t → LeafOK g k high (u t))
    (ht : LeafTests b g k d ω u) :
    K.Twists (T (pin g (tip g k) d)) (fun w => ω (tip g k) (B w)) (fun t => op (f t) (u t))
  contact {f : ℋ LF} (hf : BaseLF f) {u : ℋ Batch} (hu : LeafOK g k high u)
    {w : ℋ (X 3)} (hw : ¬ K.Negl (op f u w)) :
    Contact g k u (B w)
  screen {τ : ℋ (X 4)} (hs : SingleScreen (χ / 4) g k τ)
    {f : ℋ LF} (hf : LFGood (a + χ / 4) 1.001 f) {u : ℋ Batch} (hu : LeafOK g k (χ / 4) u)
    {w : ℋ (X 3)} (hw : ¬ K.Negl (op f u w)) {i : ℋ Addr} (hi : Leaf g k i) :
    Hit g k τ i (u i) (B w)

namespace Bare

variable {op : ℋ (LF → Batch → Profile)} {b : Bool}

theorem laws (h : Bare b g k y₀ T B op) (S : Stage g k) (hl : a ≤ y₀) (ht : Turn T B) :
    BareLaws b g k y₀ T B op where
  twist {_} hy {_} hf hp {_ _} hd hs {_} hu ht :=
    h.twist hy.1 ⟨hl.trans hy.1, hy.2, hf, hp⟩ hd hs hu ht
  cap {y} hy {_} hg {_} hf {_} hu {_ _} := by
    have hx := sub_nonneg.mpr (hl.trans hy.1)
    refine S.recover hx ht hg (fun d hd hs => ?_)
    have hc := Calm.const ⟨hl.trans hy.1, hy.2⟩ hf
    exact h.twist hy.1 hc hd hs (fun _ _ => hu.le (sub_le_sub_right hy.2 _))
      (fun _ hi => S.test_leaf b hx hd hi (hu.soft hi) (.all rfl))
  contact {_} hf {_} hu {_} hw := h.contact hf hu hw
  screen {_} hs {_} hf {_} hu {_} hw {_} hi := h.screen hs hf hu hw hi

theorem smul (h : Bare b g k y₀ T B op) {s : ℋ ℝ} (hs : K.Modt s) :
    Bare b g k y₀ T B (fun f u => s • op f u) where
  twist {_} hy {_} hf {_ _} hd hsh {_} hu ht := (h.twist hy hf hd hsh hu ht).smul hs
  contact {_} hf {_} hu {_} hw := h.contact hf hu (sig_smul hs hw)
  screen {_} hsc {_} hf {_} hu {_} hw := h.screen hsc hf hu (sig_smul hs hw)

theorem sign (h : Bare true g k y₀ T B op) (S : Stage g k) :
    Bare false g k y₀ T B (fun f u => op f (signed g k u)) where
  twist {_} hy {_} hf {_ _} hd hs {_} hu ht :=
    h.twist hy hf hd hs (fun t he => S.signed_ok (hu t he)) (S.signed_tests ht)
  contact {_} hf {_} hu {_} hw := by
    obtain ⟨p, hp, hz, h⟩ := h.contact hf (S.signed_ok hu) hw
    refine ⟨p, hp, hz, fun i hi => ?_⟩
    obtain ⟨z, hz, hs⟩ := h i hi
    exact ⟨z, hz, Stage.signed_sig hs⟩
  screen {_} hs {_} hf {_} hu {_} hw {_} hi := by
    obtain ⟨z, hz, hs⟩ := h.screen hs hf (S.signed_ok hu) hw hi
    exact ⟨z, hz, Stage.signed_sig hs⟩

end Bare

namespace Stage

variable (S : Stage g k) (j : ℋ ℤ)
include S

theorem bare_strike : Bare true g k a id id (strike g k j) where
  twist {_} _ {_} hf {_ _} hd hs {_} hu ht := S.strike_twists j hf hd hs hu ht
  contact {_} hf {_} hu {_} hw := S.strike_contact j hf hu hw
  screen {_} hs {_} hf {_} hu {_} hw {_} hi := S.strike_screen j hs hf hu hi hw

theorem bare_step (hr : Receipt g o y₀ T B) :
    Bare true g k y₀ T B (fun f u => carry g k j f (strike g k j f u)) where
  twist {_} hy {_} hf {_ _} hd hs {_} hu ht :=
    (S.air_leg j).pass_twists hr hy hf hd (hs.stable S.tip_out.slot)
      (fun t h => S.strike_soft j (hf.base t h) (hu t h)) (S.strike_twists j hf hd hs hu ht)
  contact {_} hf {_} hu {_} hw := by
    obtain ⟨z, hz, hs⟩ := (S.air_leg j).pass_local hr hf (S.strike_soft j hf hu) hw 0.5
    exact (S.strike_contact j hf hu hs).near (by vdom [hz])
  screen {_} hs {_} hf {_} hu {_} hw {_} hi := by
    have hf' := base screen_cap.2 hf
    exact S.hit_leg hr hs.toScreenOK hi hf' (S.strike_soft j hf' (hu.le screen_top))
      (fun _ => S.strike_screen j hs hf hu hi) hw

theorem bare_raw (hr : Receipt g o y₀ T B) :
    Bare true g k y₀ T B (fun f => g.rawBare f j k 1) := by
  exact (S.bare_step j hr).smul S.rate

end Stage

theorem bare : BareTwist where
  launch {g} hg {k} hk j := by
    let S : Stage g k := ⟨hg, hk⟩
    exact (S.bare_strike j).laws S le_rfl .refl
  step {g} hg {k} hk j {_ _ _} hr := by
    let S : Stage g k := ⟨hg, hk⟩
    exact (S.bare_step j hr).laws S hr.lo (hr.turn hg)
  rawBare {g} hg {k} hk j {_ _ _} hr := by
    let S : Stage g k := ⟨hg, hk⟩
    exact (S.bare_raw j hr).laws S hr.lo (hr.turn hg)
  bare {g} hg {k} hk j {_ _ _} hr := by
    let S : Stage g k := ⟨hg, hk⟩
    exact ((S.bare_raw j hr).sign S).laws S hr.lo (hr.turn hg)

/-! ## Relay -/

namespace Relay

variable (L : Relay g k i) (j : ℋ ℤ) {u : ℋ Feed}
include L

theorem receipt : Receipt g o a (g.tx o).A.mv (g.tx o).back := .link L.wire

theorem priced_twists {f : ℋ (ℝ → LF)} {u : ℋ (ℝ → Feed)} {v : ℋ (ℝ → Profile)}
    (hf : Calm y f) (hd : K.Fine (y - a) d) (hs : ShiftRow g k d ω)
    (h : ∀ t : ℋ ℝ, dom t → Charged g (f t) (u t)) (hu : Pumps g i d ω u)
    (hv : ∀ t : ℋ ℝ, dom t → Soft high (v t))
    (ht : K.Twists (π i d) (leafFreq true g k i (ω i)) v) :
    K.Twists ((g.tx o).A.mv (π o d)) (fun w => ω o ((g.tx o).back w))
      (fun t => g.pricedRelay (f t) j k i 1 (u t) (v t)) := by
  have ht' := L.send_twists j hf hd hs h hu hv ht
  have ht'' := (L.stage.air_leg j).pass_twists L.receipt hf.lower hf hd
    (hs.stable L.stage.tip_out.slot) (fun t e => L.send_soft j (h t e) (hv t e)) ht'
  exact ht''.smul L.rate

theorem pumps_static (h : StepData y c g f u) (hy : a ≤ y)
    (hd : K.Fine (y - a) d) (hz : ∀ j : ℋ Addr, In g j → Ev (j ≠ i) → Ev (ω j = 0)) :
    Pumps g i d ω (fun _ => u) :=
  fun p hp hne =>
    ((h.input hp).trTwists (sub_nonneg.mpr hy) ((L.stage.pin_lens hp.slot).fine hd)).freq
      ((hz p hp hne).mono fun e ↦ e.symm)

theorem probe (h : StepData (a + χ / 4) c g f u) : Probe g k i (send g k i j f u) := by
  have hc := Charged.of_data h
  refine ⟨L.stage, L.signal, fun hv => L.send_soft j hc (hv.mono screen_top), ?_, ?_⟩
  · intro v w hv hw
    obtain ⟨_, hv⟩ := hv.mono screen_top
    obtain ⟨_, hw⟩ := hw.mono screen_top
    exact (L.send_linear j hc).add hv hw
  · intro d ω hd hs hz v hv ht
    have hd' : K.Fine (a + χ / 4 - a) d := by simpa using hd
    have hp := L.pumps_static h screen_cap.1 hd' hz
    exact L.send_twists j (Calm.const screen_cap (lf h)) hd' hs (fun _ _ => hc) hp
      (fun _ _ => hv.mono screen_top) ht

theorem laws : RelayLaws g k i j where
  twist := by
    intro y hy f u v h hf hp d ω hd hs hu hv ht
    have h' (t : ℋ ℝ) (e : dom t) : Charged g (f t) (u t) :=
      (h t e).elim fun _ => Charged.of_data
    exact L.priced_twists j ⟨hy.1, hy.2, hf, hp⟩ hd hs h' hu hv ht
  cap := by
    intro y hy τ hg f u p h v q hv b c
    have hx := sub_nonneg.mpr hy
    refine L.stage.recover hx (L.receipt.turn L.board) hg fun d hd hs => ?_
    have hv : Soft (y - a) v := ⟨_, hv⟩
    exact L.priced_twists j (ω := 0) (Calm.const ⟨hy, h.cap⟩ (lf h)) hd hs
      (fun _ _ => Charged.of_data h)
      (L.pumps_static h hy hd (fun _ _ _ => .all rfl))
      (fun _ _ => hv.mono (sub_le_sub_right h.cap _))
      (L.stage.test_leaf true hx hd L.signal hv (.all rfl))
  screen := by
    intro τ hs f u p h v q hv w hw
    have hw' : ¬ K.Negl (carry g k j f (send g k i j f u v) w) :=
      sig_smul L.rate hw
    have hv : Soft (χ / 4) v := ⟨_, hv⟩
    have hp := L.probe j h
    exact L.stage.hit_leg L.receipt hs.toScreenOK L.signal (Charged.of_data h).base
      (hp.soft hv) (fun _ => hp.screen hs hv) hw'

end Relay

theorem relay : RelayTwist where
  relay {_} hg {_ _} h j := Relay.laws ⟨hg, h⟩ j

end

/-! ## Detector silence

We vary the LF data on the interaction and the wire separately
and take a pcoeff. First get regularity and a splitting lemma
for this response. Then see it's muted for any variation cut down to
one slot. Finally, partition variations satisfying `Detune`'s vanishing
hypothesis into such pieces.
-/

variable {j : ℋ ℤ} {u : ℋ Batch}
variable {t : ℋ ℝ} {f l : ℋ LF}

local notation "G" => (Cell.gate g j)

theorem BaseLF.zero : BaseLF 0 := View.Band.zero

theorem BaseLF.smul (hf : BaseLF f) (ht : dom t) : BaseLF (t • f) := by
  have h := hf.const_smul ht
  rw [zero_add] at h
  exact h

abbrev LowPath := Calm 0.051

namespace LowPath

variable {F L : ℋ (ℝ → LF)}

theorem const (hf : BaseLF f) : LowPath (fun _ => f) :=
  Calm.const ⟨by fair, le_rfl⟩ hf

theorem line (hf : BaseLF f) : LowPath (fun t => t • f) :=
  ⟨(const hf).lower, le_rfl, fun _ => hf.smul,
    fun x hx => (K.plot_id .arc).smul ((const hf).plot x hx)⟩

theorem add (h : LowPath F) (h' : LowPath L) : LowPath (fun t => F t + L t) :=
  ⟨h.lower, le_rfl, fun t ht => (h.base t ht).add (h'.base t ht),
    fun x hx => (h.plot x hx).add (h'.plot x hx)⟩

theorem beam (h : LowPath F) (t : ℋ ℝ) (ht : dom t) : BeamLF 0.051 (F t) :=
  base_lf (h.base t ht)

theorem cell (h : LowPath F) (c : ℋ Cell) : (view c).Plot .arc F :=
  fun x hx => h.plot x (Here.low hx)

end LowPath

theorem twists_pcoeff {v : ℋ (X 3)} {Ω : ℋ (X 3 → ℝ)} {p : ℋ (ℝ → Profile)}
    (h : ∀ s : ℋ ℝ, dom s → K.Twists v Ω (fun _ => p s)) :
    K.Twists v Ω (fun _ => K.pcoeff .arc p 1) := by
  intro z
  let phase : ℋ (ℝ → ℂ) := fun t => Complex.exp (Complex.I * ↑(-(t * Ω z)))
  have hp : K.Plot .arc (fun t => K.pcoeff .arc (fun s => phase t • p s (z + t • v)) 1) := by
    apply Plot.pcoeff_right
    exact fun s hs => h s hs z
  exact hp.congr (fun _ _ => by evt []; rw [pcoeff_apply, pcoeff_smul])

structure Tester (g : ℋ Gate) (k : ℋ Addr) (u : ℋ Batch) : Prop where
  stage : Stage g k
  link : Wire g (tip g k)
  tune : Detuned g k u

namespace Tester

abbrev launch [Cur] (g : Gate) (k : Addr) (u : Batch) (j : ℤ) (f : LF) :=
  strike g k j f (signed g k u)

/-- The gain times bare row, allowing separate LF on interaction and wire. -/
def detect [Cur] (g : Gate) (k : Addr) (u : Batch) (j : ℤ) (f l : LF) : Profile :=
  g.gain k • bareRate g k • carry g k j l (launch g k u j f)

def response [Cur] (g : Gate) (k : Addr) (u : Batch) (j : ℤ) (f l : LF) : Profile :=
  K.pcoeff .arc (fun t => detect g k u j (t • f) (t • l)) 1

local notation "D" => (detect g k u j)
local notation "P" => (response g k u j)

variable (A : Tester g k u)
include A

theorem leaves : LeafOK g k high (signed g k u) :=
  A.stage.signed_ok A.tune.ok

theorem receipt : Receipt g o a (g.tx o).A.mv (g.tx o).back := .link A.link

theorem gain : K.Modt (g.gain k) := A.stage.gain A.link

variable (j)

theorem launch_soft (hf : BaseLF f) : Soft high (launch g k u j f) :=
  A.stage.strike_soft j hf A.leaves

theorem detect_soft (hf : BaseLF f) (hl : BaseLF l) : Soft high (D f l) :=
  (((A.stage.air_leg j).pass_soft hl (A.launch_soft j hf)).smul A.stage.rate).smul A.gain

theorem soft (hf : BaseLF f) (hl : BaseLF l) : Soft high (P f l) := by
  obtain ⟨b, h⟩ := Soft.arc (v := fun t => D (t • f) (t • l))
    fun _ ht => A.detect_soft j (hf.smul ht) (hl.smul ht)
  refine ⟨b, Rapid.pcoeff ?_ _⟩
  exact h

variable {F L : ℋ (ℝ → LF)}

theorem launch_plot (hf : LowPath F) : K.Plots .arc (fun t => launch g k u j (F t)) := by
  obtain ⟨b, hu⟩ := A.leaves.ripe
  refine (A.stage.law j).plot (m := .arc) (b := b) hf.beam (fun _ _ => hu) (hf.cell G) ?_
  exact fun i hi z => Plot.const ((A.leaves.soft hi).modt z)

theorem plot (hf : LowPath F) (hl : LowPath L) : K.Plots .arc (fun t => D (F t) (L t)) := by
  obtain ⟨b, hv⟩ := Soft.arc (v := fun t => launch g k u j (F t))
    fun t ht => A.launch_soft j (hf.base t ht)
  refine Plots.smul (Plots.smul ?_ (.const A.stage.rate)) (.const A.gain)
  exact (A.stage.air_leg j).pass_law.plot (m := .arc) hl.beam hv (hl.cell _) (A.launch_plot j hf)

/-- Split off a piece on the interaction only. -/
theorem split {f₁ f₂ : ℋ LF}
    (hf : BaseLF f) (h₁ : BaseLF f₁) (h₂ : BaseLF f₂) (hl : BaseLF l)
    (he : Ev (f = f₁ + f₂)) (hm : Muted (P f₁ 0)) (hm' : Muted (P f₂ l)) :
    Muted (P f l) := by
  obtain ⟨_, hs⟩ := A.soft j hf hl
  refine (hm.add hm').similar hs (Similar.symm ?_)
  intro z
  let F : ℋ (ℝ → ℝ → _) := fun x y => D (x • f₁ + y • f₂) (y • l) z
  have a := LowPath.line h₁
  have b := LowPath.line h₂
  have c := LowPath.line hl
  have hn := pcoeff_diag (f := F)
    (fun _ h => A.plot j (a.add (.const (h₂.smul h))) (.const (hl.smul h)) z)
    (fun _ h => A.plot j ((LowPath.const (h₁.smul h)).add b) c z)
    (A.plot j (a.add b) c z)
  refine hn.congr ?_
  evt [he]
  simp [response, pcoeff_apply, F, he, smul_add]

/-! ## Shift on a single piece -/

local notation "R" => (0.89 * q)
local notation "U" => (wide g G)

omit A

abbrev HereSlot (g : ℋ Gate) (k i : ℋ Addr) := Ev (i ∈ crew g k)

/-- The interaction variation reduced to a set `s` of slots.
We will keep vanishing around center and also on the aperture of each
omitted crew slot. -/
structure Piece (g : ℋ Gate) (k : ℋ Addr) (j : ℋ ℤ) (f : ℋ LF) (s : ℋ (Finset Addr)) :
    Prop where
  base : BaseLF f
  center (x : ℋ (X 4)) (hx : Here (.gate g j) x)
    (hb : K.Bd (-0.884 * q) (wide g (.gate g j) x)) : Ev (f x = 0)
  off (i : ℋ Addr) (hi : HereSlot g k i) (hne : Ev (i ∉ s))
    (x : ℋ (X 4)) (hx : Here (.gate g j) x)
    (hb : K.Bd (-R) (pin g i (wide g (.gate g j) x))) : Ev (f x = 0)

variable {j} {s : ℋ (Finset Addr)}

theorem Piece.smul (hf : Piece g k j f s) (ht : dom t) : Piece g k j (t • f) s where
  base := hf.base.smul ht
  center x hx hb := by evt [hf.center x hx hb] with h; simp [h]
  off i hi hn x hx hb := by evt [hf.off i hi hn x hx hb] with h; simp [h]

variable {d : ℋ (X 4)} {ω : ℋ (Addr → ℝ)}
variable [GatePatches] [GateInterfaces]
include A

theorem launch_twist (hf : Piece g k j f {i})
    (hd : K.Fine R d) (hz : Ev (π i d = 0))
    (hs : ShiftRow g k d (fun i _ => ω i))
    (hu : LeafTests false g k d (fun i _ => ω i) (fun _ => u)) :
    K.Twists (π o d) (fun _ => ω o) (fun _ => launch g k u j f) := by
  let M : Mixer g := ⟨a + R, R, d, fun i _ => ω i, crew g k, True⟩
  have hm : M.Ok :=
    ⟨show a ≤ a + R by fair, show a + R ≤ 0.051 by fair, show 0 ≤ R by fair,
      show R ≤ a + R - a by fair, show K.Fine (a + R - a) d by simpa, fun _ => rfl⟩
  have hv := hm.row A.stage.board A.stage.key (.all rfl) hs
  refine A.stage.strike_shift j (M := M) hv (fun _ _ => hf.base) ?_ (fun _ _ => A.leaves)
    (A.stage.signed_tests hu) ?_
  · refine hm.localized (A.stage.gate j) trivial hz hf.base hf.center ?_
    intro x hx i' h hn
    exact hf.off i' h.on (by evt [hn]; simp [Ne.symm hn]) x hx h.bd
  · intro _ _ i hi w hw
    have hb : K.Bd (-0.89 * q) w := by
      by_contra h
      exact Stage.signed_sig hw (A.tune.aperture hi w h)
    rw [neg_mul] at hb
    exact ⟨hi.mono fun hi => Finset.mem_insert_of_mem hi, hb⟩

theorem carry_twist {v : ℋ Profile} (hv : Soft high v)
    (hl : BaseLF l) (hor : Ev (l = 0) ∨ Ev (π o d = 0))
    (hd : K.Fine 0 d) (hs : ShiftRow g k d (fun i _ => ω i)) (hm : K.Mag 0 (ω o))
    (ht : K.Twists (π o d) (fun _ => ω o) (fun _ => v)) :
    K.Twists ((g.tx o).A.mv (π o d)) (fun _ => ω o) (fun _ => carry g k j l v) := by
  rcases hor with hz | hz
  · have hf : Calm a (fun _ => 0) := Calm.const ⟨le_rfl, by fair⟩ View.Band.zero
    have hd : K.Fine (a - a) d := by simpa
    have ht := (A.stage.air_leg j).pass_twists A.receipt le_rfl hf hd
      (ω := fun i _ => ω i)
      (hs.stable A.stage.tip_out.slot) (fun _ _ => hv) ht
    refine ht.congr (fun _ _ => ?_)
    evt [hz]; rw [hz]
  · refine Twists.zero.near fun _ _ => Similar.symm fun w => ?_
    have hn : K.Negl (carry g k j l v w) := by
      by_contra hw
      obtain ⟨z, _, he⟩ := (A.stage.air_leg j).pass_local A.receipt hl hv hw 0
      have hf := stationary hv ht hz he
      exact hf (by rw [neg_zero]; exact hm.2)
    exact hn.congr (by evt []; simp)

/-- At a leaf we only use LF on the interaction; at the output slot,
the launch is forced negligible, so LF on the leg may also be varied. -/
theorem piece (hi : HereSlot g k i) (hf : Piece g k j f {i})
    (hl : BaseLF l) (hor : Ev (l = 0) ∨ Ev (i = o)) :
    Muted (P f l) := by
  obtain ⟨d, ω, hd, hz, hs, hm, ht⟩ :=
    A.tune.ray (hi.mono fun h => (Finset.mem_insert.mp h).symm)
  have hd' : K.Fine 0 d := hd.mono (by fair)
  have hv := (A.receipt.turn A.stage.board).fine
    ((A.stage.pin_lens A.stage.tip_out.slot).fine hd')
  obtain ⟨_, hr⟩ := A.soft j hf.base hl
  refine .signal hr hv hm (twists_pcoeff fun t ht' => ?_)
  have hf := hf.smul ht'
  have hz' : Ev (t • l = 0) ∨ Ev (π o d = 0) :=
    hor.imp (fun h => by evt [h]; rw [h, smul_zero]) (fun h => by evt [h, hz]; rwa [← h])
  have ht := A.launch_twist hf hd hz hs ht
  have hc := A.carry_twist (j := j) (A.launch_soft j hf.base) (hl.smul ht') hz' hd' hs hm ht
  exact (hc.smul A.stage.rate).smul A.gain

/-! ## Partition -/

local notation "S" => (post g G)

variable {x : ℋ (X 4)}

theorem center (hx : Here G x) (hb : K.Bd (-0.884 * q) (U x)) :
    K.Bd (-0.882 * q) (x - (S).x) := by
  have : Ladder := inferInstance
  change K.Bd _ (H.val • (S).coords x) at hb
  have hz : K.Fine (0.882 * q) (0 - (S).coords x) := by vdom [hb, magH]
  have h := A.stage.gate j
  have hb := h.atlas.fine hx (by price) hz
  have he : Ev ((S).inv 0 = (S).x) := by
    have hx' : Cv ((S).x - (S).x) 0 := by rw [cv_zero_iff]; vdom
    evt [h.patch.left hx', h.patch.normal] with h₁ h₂
    rwa [← h₂.center]
  vdom [hb, he]

theorem slot (hi : HereSlot g k i) : Slot g i := by
  evt [hi, A.stage.crew_slots] with hi h
  exact h hi

local notation "r" => (0.9 * a)
local notation "w" => (0.886 * q)

theorem halo (hx : Here G x) : K.Fine r (x - (S).x) := by
  have h := A.stage.gate j
  exact ((view_loc h.leg hx).fine (by fair)).congr (h.loc.mono fun e => congrArg _ e)

open Gauge

theorem wander (hi : HereSlot g k i) (hx : K.Bd (-r) (x - (S).x)) :
    K.Wander 0.051 (-w) (fun y => π i (U y)) x := by
  have : Ladder := inferInstance
  have h := A.stage.gate j
  have hc : K.Wander 0 0 (S).coords x := by
    have he : Cv (x - (S).x) 0 := by rw [cv_zero_iff]; vdom [hx]
    simp only [Scale.Wander, Real.rpow_zero]
    exact (h.patch.regular.drift he).of_ordinary
  have hu : K.Wander 0.051 (-w) (wide g G) x :=
    (hc.ksmul magH.1).kpay (by price) (by price)
  let B : ℋ (Mat 3 4) := (g.label i).proj
  have hb : K.Bd 0 B := (h.reg (A.slot hi)).proj
  refine .pi fun n => ?_
  exact Drift.sum (f := fun l y => B n l • U y l) Finset.univ fun l _ =>
    ((hu.coord l).ksmul ((hb.coord n).coord l)).kmono (zero_add _).le

def bump {n : ℕ} : ContDiffBump (0 : X n) := ⟨1, 2, one_pos, one_lt_two⟩

def cover {n : ℕ} [Cur] (b : ℝ) (c v : X n) := bump ((K.val ^ b) • (v - c))

/-- Partition by aperture using projected width factor; outer factor keeps
the partition globally smooth even with possibly local coordinates. -/
def mask [Cur] (g : Gate) (j : ℤ) (i : Addr) (x : X 4) :=
  cover r (sillAt g.addr j).x x *
  cover w 0 (pin g i (wide g (.gate g j) x))

theorem mask_sym (hi : HereSlot g k i) (x : ℋ (X 4)) : K.Sym 0.051 0 (mask g j i) x := by
  by_cases hx : K.Bd (-r) (x - (S).x)
  · exact ((Bump.sym K bump r _ x).kcost (by fair)).kmul₀
      ((A.wander hi hx).kthen (Bump.sym K bump w 0 _))
  · apply (Gauge.Sym.kfixed 0).congr
    evt [Bump.zero bump hx] with hz
    exact hz.mono fun _ h => mul_eq_zero_of_left h _

theorem mask_one (hx : Here G x) (hb : K.Bd (-R) (π i (U x))) : Ev (mask g j i x = 1) := by
  have hc : K.Fine w (π i (U x) - 0) := by simp only [sub_zero]; exact hb.fine (by fair)
  evt [Bump.one bump (A.halo hx), Bump.one bump hc] with e e'
  exact (congrArg₂ (· * ·) e e').trans (one_mul _)

variable {i' : ℋ Addr}

theorem mask_two (hi : HereSlot g k i) (hi' : HereSlot g k i') (hne : Ev (i ≠ i'))
    (hb : K.Bd (-R) (π i' (U x))) :
    K.Bd (-0.884 * q) (U x) ∨ Ev (mask g j i x = 0) := by
  by_cases h : K.Bd (-w) (π i (U x))
  · have hb := (A.stage.gate j).two (A.slot hi) (A.slot hi') hne h (hb.mono (by fair))
    exact .inl (hb.mono (by fair))
  · right
    have hc : ¬ K.Bd (-w) (π i (U x) - 0) := by simpa using h
    evt [Bump.zero bump hc] with hz
    exact mul_eq_zero_of_right _ hz.self_of_nhds

def cut [Cur] (g : Gate) (j : ℤ) (i : Addr) (f : LF) : LF :=
  fun x => mask g j i x • f x

theorem cut_off (hi : HereSlot g k i) (hf : Piece g k j f s) :
    Piece g k j (cut g j i f) {i} where
  base := masking hf.base (A.mask_sym hi)
  center x hx hb := by evt [hf.center x hx hb] with hz; simp [cut, hz]
  off i' hi' hn x hx hb := by
    have hne : Ev (i ≠ i') := by
      evt [hn]; exact fun h => hn (Finset.mem_singleton.mpr h.symm)
    rcases A.mask_two hi hi' hne hb with h | h
    · evt [hf.center x hx h] with hz; simp [cut, hz]
    · evt [h]; simp [cut, h]

theorem rest (hi : HereSlot g k i) (hf : Piece g k j f s) :
    Piece g k j (f - cut g j i f) (s.erase i) where
  base := hf.base.sub (A.cut_off hi hf).base
  center x hx hb := by evt [hf.center x hx hb] with hz; simp [cut, hz]
  off i' hi' hn x hx hb := by
    by_cases he : Ev (i' = i)
    · evt [A.mask_one hx hb, he] with h he
      simp [cut, ← he, h]
    · have hn' : Ev (i' ∉ s) := by
        evt [Ev.not_iff.mpr he, hn] with he hn
        simpa [he] using hn
      evt [hf.off i' hi' hn' x hx hb] with hz
      simp [cut, hz]

/-- Remove one leaf after another. The last piece (slot at the tip)
is processed together with the LF data on the leg. -/
theorem all_pieces (hl : BaseLF l)
    (n : ℕ) (hn : Ev (s.card ≤ n)) (hs : Ev (s ⊆ crew g k)) (hf : Piece g k j f s) :
    Muted (P f l) := by
  induction n using Nat.strong_induction_on generalizing s f with
  | h n ih =>
    by_cases he : Ev (∃ i ∈ s, i ≠ o)
    · obtain ⟨i, hi⟩ := Ev.exists_iff.mp he
      have ii : HereSlot g k i := by evt [hs, hi]; exact hs hi.1
      have cut := A.cut_off ii hf
      have rest := A.rest ii hf
      refine A.split _ hf.base cut.base rest.base hl (.all (add_sub_cancel ..).symm)
        (A.piece ii cut .zero (.inl (.all rfl))) (ih (n-1) ?_ ?_ ?_ rest)
      · refine Nat.sub_lt ?_ Nat.one_pos
        apply Ev.const_iff.mp
        evt [hi, hn]
        exact (Finset.card_pos.mpr ⟨_, hi.1⟩).trans_le hn
      · evt [hi, hn]
        rw [Finset.card_erase_of_mem hi.1]; omega
      · evt [hs]; exact (Finset.erase_subset ..).trans hs
    · have ho : HereSlot g k o := .all (Finset.mem_insert_self ..)
      refine A.piece ho ⟨hf.base, hf.center, ?_⟩ hl (.inr (.all rfl))
      intro i hi hn
      refine hf.off i hi ?_
      evt [Ev.not_iff.mpr he, hn] with he hn
      exact fun h => he ⟨_, h, mt Finset.mem_singleton.mpr hn⟩

theorem mute (hf : BaseLF f)
    (hz : ∀ x : ℋ (X 4), K.Bd (-0.882 * q) (x - (S).x) → Ev (f x = 0)) :
    Muted (P f f) := by
  have hn : Ev ((crew g k).card ≤ 5) := by
    evt [A.stage.card] with h
    exact (Finset.card_insert_le ..).trans (by omega)
  refine A.all_pieces hf 5 hn (.all (fun h => h)) ⟨hf, ?_, ?_⟩
  · exact fun x hx hb => hz x (A.center hx hb)
  · exact fun _ hi hn => ((Ev.not_iff.mp hn) hi).elim

end Tester

theorem detune [GatePatches] [GateInterfaces] : Detune where
  law {g} hg {k} hk hl {u} hu j {_} hf hz := by
    let A : Tester g k u := ⟨⟨hg, hk⟩, hl, hu⟩
    exact A.mute (j := j) hf hz

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist
