module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonMatchEnvelope
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonMatchEnvelope
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Admiralty.ThirdRibbonMatchGeography
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelModes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelLift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRenew
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelSampling
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

/-!
# Rolling between packets and cross-section envelopes

Shear the initial ribbon mode to a comoving packet, and convert back.
See `Envelope` for interfaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate

noncomputable section
section
namespace Stitch

open Packet Ribbon Shear Admiralty Filter Topology

variable [Epoch] [Ladder]

/-- Input estimates for a single span and seed. -/
structure Stock (h : ℋ ℝ) (σ : ℋ Seed) : Prop where
  price : Ev (h ∈ Set.Icc 0.80 0.98)
  bound : ordinary.Dom (label σ) 1
  off : ordinary.Dom (1 : ℋ ℝ) ‖X.tail (label σ)‖
  tilt (u : ℋ ℝ) (hu : Ev (|u| ≤ 16 * shutter)) :
    K.g.Sym ⊤ σ.P u (fun _ => RI) 1

namespace Stock
open StableAttractors.Extensions
open scoped Dominance Price

variable {h : ℋ ℝ} {σ : ℋ Seed} (S : Stock h σ)

local notation "s" => (ribbonSpan h)
local notation "P" => (parcel (ribbonSpan h) σ)
local notation "r" => (shutter)
local notation "ℓ" => (waist h)

open Gauge Packet.PO

local notation "W" => ((RI ^ 2)⁻¹)

omit [Ladder] in
lemma w_pos : Ev (0 < W) := by dominance only

/-! ## Truncated slant

`slant` is a symbol even when composed with arbitrary inputs of comparable drift,
by the axial cut on scale `r` to stay where the tilt is a symbol, and the transverse
cut on scale `W`. -/

/-- Auxiliary grid: axial rate RI, transverse RI². -/
def grid : ℋ (X 3) := X.cons RI (fun _ => RI ^ 2)

section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {u : ℋ (E → ℝ)} {x : ℋ E} {c : ℋ (ι → ℝ)}

omit [Epoch] [Ladder] in
lemma truncate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (E → F)} {a b : ℋ ℝ}
    (ha : Ev (0 < a)) (hu : K.g.Drift ⊤ u x c a)
    (hf : Ev (|u x| ≤ a) → K.g.Sym ⊤ f x c b) :
    K.g.Sym ⊤ (fun y => Parcel.bell (u y / a) • f y) x c b := by
  by_cases hx : Ev (|u x| ≤ a)
  · have hh := hu.sym (by dominance only [hx])
    have hdiv : K.g.Sym ⊤ (fun y => u y / a) x c 1 := by
      simp only [div_eq_inv_mul]
      apply (Sym.mul (.const .refl) hh).mono
      dominance only
    apply (((Pulse.bell.sym _).comp hdiv.drift.fits_one).smul (hf hx)).mono
    dominance only
  · apply Sym.zero.congr
    evt [ha, Ev.not_iff.mpr hx, hu.uc.continuous] with hp hx hc
    filter_upwards [hc.abs.eventually (lt_mem_nhds (lt_of_not_ge hx))] with y hy
    rw [bell_large hp hy.le, zero_smul]

include S

lemma slope_cost (hu : K.g.Fits ⊤ u x c (fun _ => RI)) :
    K.g.Sym ⊤ (fun y => Shear.slope s σ (u y)) x c 1 := by
  apply truncate (a := 12 * r) (by dominance only)
    ((hu.drift (by dominance only)).mono (by dominance only))
  intro hx
  have hf : Ev (|u x| ≤ 16 * r) := by
    evt [hx, shutter_pos] with h1 h2
    price only [h1, h2]
  exact (S.tilt _ hf).comp hu

lemma slant_cost {v : ℋ (E → X 2)}
    (hu : K.g.Fits ⊤ u x c (fun _ => RI)) (hv : K.g.Fits ⊤ v x c (X.tail grid)) :
    K.g.Sym ⊤ (fun y => slant s σ (u y) (v y)) x c W := by
  unfold slant dotProduct narrow
  apply Sym.sum
  intro i _
  simp only [grid, X.tail_cons] at hv
  have hd := (hv.drift (by dominance only)).apply i
  have ht := truncate w_pos hd (fun hx => hd.sym (by dominance only [hx]))
  exact (((S.slope_cost hu).apply i).mul ht).mono (by dominance only)

end

/-! ## Implicit correction

Invert the shear by finding a small additive correction to the axial coordinate.
For the scalar implicit equation, prove smoothness, uniqueness and an
inverse derivative bound while only assuming the slant and its axial
derivative are small (`slant_root`). Transport symbol estimates through
the implicit equation on an auxiliary grid using those facts.
-/

local notation "gc" => (Sum.elim grid (fun _ : Unit => RI))

include S

lemma slant_joint (z : ℋ (X 3 × ℝ)) :
    K.g.Sym ⊤ (fun x => slant s σ (x.1 0 - σ.z + x.2) (X.tail x.1 - σ.y)) z gc W := by
  have hf : K.g.Fits ⊤ id z gc gc := .id
  exact S.slant_cost (((hf.fst.coord 0).sub (.const _)).add hf.snd)
    (hf.fst.xtail.sub (.const _))

omit [Ladder] [Epoch] S in
lemma slant_root {f : X 3 × ℝ → ℝ} {k : ℕ∞} (hk : (k : WithTop ℕ∞) ≠ 0)
    (hf : ∀ z, CAt k f z ∧ |f z| < 1 ∧ pd (.inr ()) f z < 1 / 2) (x : X 3) :
    let g y a := a - f (y, a)
    let u y := firstZero (-1) (g y)
    CAt k u x ∧ (∀ a, g x a = 0 ↔ a = u x) ∧
      ∀ a v : ℝ, |v| ≤ 2 * |fderiv ℝ (g x) a v| := by
  intro g u
  have hc (a) : CAt k (Function.uncurry g) (x, a) :=
    contDiffAt_snd.sub (hf _).1
  have h₁ (a) : 1 / 2 < fderiv ℝ (Function.uncurry g) (x, a) (0, 1) := by
    change 1 / 2 < fderiv ℝ (fun z => z.2 - f z) (x, a) (0, 1)
    rw [fderiv_fun_sub differentiableAt_snd ((hf _).1.differentiableAt hk),
      sub_apply, fderiv_snd]
    change 1 / 2 < 1 - pd (.inr ()) f (x, a)
    price only [(hf (x, a)).2.2]
  have hd (a) : HasDerivAt (g x) (fderiv ℝ (Function.uncurry g) (x, a) (0, 1)) a :=
    ((hc a).differentiableAt hk).along_right
  have hp (a) := (show (0 : ℝ) < 1 / 2 by norm_num).trans (h₁ a)
  have hm : StrictMono (g x) := strictMono_of_deriv_pos fun a => by rw [(hd a).deriv]; exact hp a
  have hmin : g x (-1) < 0 := sub_neg.mpr (abs_lt.mp (hf _).2.1).1
  have hmax : 0 ≤ g x 1 := sub_nonneg.mpr (abs_lt.mp (hf _).2.1).2.le
  obtain ⟨b, _, hb⟩ := exists_firstZero_ivt (by norm_num)
    (fun a _ => (hd a).continuousAt.continuousWithinAt) hmin hmax
  have hz : g x (u x) = 0 := by unfold u; rw [hb.eq, hb.zero]
  refine ⟨(FirstZero.stable (a := fun _ => -1) hb continuousAt_const
    (fun a _ => (hc a).continuousAt) hk (hc b) (hp b).ne').1, ?_, ?_⟩
  · exact fun a => hz ▸ hm.injective.eq_iff
  · intro a v
    rw [(hd a).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      abs_mul, abs_of_pos (hp a)]
    price only [h₁ a]

lemma solve (n : ℕ) : Ev (∀ x, CAt n (correction s σ) x ∧
    (∀ a, gap s σ x a = 0 ↔ a = correction s σ x) ∧
    ∀ a v : ℝ, |v| ≤ 2 * |fderiv ℝ (gap s σ x) a v|) := by
  let f : ℋ (X 3 × ℝ → ℝ) := fun z =>
    slant s σ (z.1 0 - σ.z + z.2) (X.tail z.1 - σ.y)
  have hf : Ev (∀ z, CAt (n + 1 : ℕ) f z ∧ |f z| < 1 ∧ pd (.inr ()) f z < 1 / 2) := by
    apply Ev.forall_iff.mpr
    intro z
    have hj : K.g.Sym ⊤ f z gc W := S.slant_joint z
    apply Ev.and_iff.mpr
    refine ⟨hj.uc _ le_top, Ev.and_iff.mpr ⟨?_, ?_⟩⟩
    · dominance only [hj.val]
    · have hv : K.g.Dom (pd (.inr ()) f z) (W * RI) :=
        (hj.pd (l := ⊤) (.inr ()) le_top).val
      dominance only [hv]
  evt [hf] with hf
  intro x
  have hs := slant_root (by simp) hf x
  exact ⟨hs.1.of_le (by simp), hs.2⟩

lemma solves : Ev (∀ x a, gap s σ x a = 0 ↔ a = correction s σ x) := by
  evt [S.solve 0] with hs
  exact fun x => (hs x).2.1

lemma correction_cost (x : ℋ (X 3)) :
    K.g.Sym ⊤ (correction s σ) x grid W := by
  have hc : UCAt ⊤ (correction s σ) x := by
    intro n _
    evt [S.solve n] with hs
    exact (hs _).1
  have hj := S.slant_joint (x, correction s σ x)
  -- First price the implicit function on its natural axial scale ...
  have hd : K.g.Drift ⊤ (correction s σ) x grid RI⁻¹ := by
    refine Drift.implicit (g := Function.uncurry (gap s σ)) ?_ (by dominance only) hc ?_ ?_
    · exact (Fits.id.snd.drift (by dominance only)).sub (hj.drift.mono (by dominance only))
    · evt [S.solves] with hs
      exact .of_forall fun y => (hs y _).mpr rfl
    · intro v
      refine Dom.of_ordinary ⟨2, ?_⟩
      evt [S.solve 0] with hs
      rw [abs_norm]
      exact (hs _).2.2 _ _
  -- ... then transfer the full slant estimate.
  apply ((Fits.id.prodMk hd.fits_inv).postSym hj).congr
  evt [S.solves] with hs
  exact .of_forall fun y => sub_eq_zero.mp ((hs y _).mpr rfl)

/-! ## Chart and inverse -/

omit [Ladder] in
lemma size_aux : Ev (0 < ℓ) ∧ H.Bd (-0.8) ℓ ∧ H.Lo (-0.98) ℓ :=
  ⟨Tariff.waist_pos _, Tariff.waist_bd S.price, Tariff.waist_lo S.price⟩

/-- Shear from ribbon to comoving space. -/
def send (h : ℋ ℝ) (σ : ℋ Seed) : ℋ (X 3 → X 3) :=
  fun y => X.cons (σ.z + (y 0 - slant (ribbonSpan h) σ (y 0) (X.tail y))) (σ.y + X.tail y)

-- Packet caps: same axial cost as the auxiliary grid, larger transverse cost.

local notation "c" => (X.cons RI (fun _ : Fin 2 => ℓ⁻¹))

lemma grid_caps (i : Fin 3) : K.g.Dom (grid i) (c i) := by
  cases i using Fin.cases
  · exact .refl
  · simp only [grid, X.cons_succ]
    dominance only [S.size_aux]

lemma slant_caps (y : ℋ (X 3)) :
    K.g.Sym ⊤ (fun x => slant s σ (x 0) (X.tail x)) y c W :=
  S.slant_cost (Fits.id.coord 0) (Fits.id.cost_right S.grid_caps).xtail

lemma fits_send (y : ℋ (X 3)) : K.g.Fits ⊤ (send h σ) y c c := by
  refine .xcons (.add (.const _) ((Fits.id.coord 0).sub ?_)) (.add (.const _) Fits.id.xtail)
  exact (S.slant_caps y).drift.fits (fun _ => by simp only [X.cons_zero]; dominance only)

lemma fits_read (x : ℋ (X 3)) : K.g.Fits ⊤ (Shear.read s σ) x c c := by
  refine .xcons (((Fits.id.coord 0).sub (.const _)).add ?_) (Fits.id.xtail.sub (.const _))
  exact ((S.correction_cost x).drift.cost S.grid_caps).fits
    (fun _ => by simp only [X.cons_zero]; dominance only)

lemma right : Ev (∀ z, send h σ (Shear.read s σ z) = z) := by
  evt [S.solves] with hs
  intro z
  have he := sub_eq_zero.mp ((hs z _).mpr rfl)
  simp only [send, Shear.read, X.cons_zero, X.tail_cons, ← he, add_sub_cancel_right,
    add_sub_cancel, X.cons_tail]

lemma left : Ev (∀ y, Shear.read s σ (send h σ y) = y) := by
  evt [S.solves] with hs
  intro y
  have he : correction s σ (send h σ y) = slant s σ (y 0) (X.tail y) := by
    symm
    apply (hs _ _).mp
    unfold gap send
    simp
  rw [Shear.read, he]
  simp [send]

/-! ## Shape -/

lemma phase_uc (x : ℋ (X 3)) : UCAt ⊤ (P).phase x := by
  intro n hn
  evt [(S.fits_read x).uc n hn] with hc
  change CAt _ (fun y => -(Shear.read s σ y 0 / (s).lam)) x
  exact ((hc.clm (Axes.coord 0)).div_const _).neg

lemma phase_pd (i : Fin 3) :
    Ev (pd i (P).phase = fun x =>
      -((P).tone * ((Axes.vec i : X 3) 0 + pd i (correction s σ) x))) := by
  evt [S.solve 1] with hs
  funext x
  have hc := ((hs x).1.differentiableAt (by decide)).hasFDerivAt
  have hp : HasFDerivAt (P).phase
      (-((P).tone • (Axes.coord 0 + fderiv ℝ (correction s σ) x))) x := by
    change HasFDerivAt (fun y => -(Shear.read s σ y 0 / (s).lam)) _ x
    simp only [div_eq_inv_mul]
    exact ((((Axes.coord 0).hasFDerivAt.sub_const σ.z).add hc).const_mul _).neg
  rw [pd, hp.fderiv]
  rfl

lemma phase_grad (x : ℋ (X 3)) (i : Fin 3) :
    K.g.Sym ⊤ (pd i (P).phase) x c (P).tone := by
  have hq : K.g.Sym ⊤ (pd i (correction s σ)) x c 1 := by
    apply (((S.correction_cost x).pd i le_top).cost S.grid_caps).mono
    cases i using Fin.cases
    · simp only [grid, X.cons_zero]; dominance only
    · simp only [grid, X.cons_succ]; dominance only
  have ht : K.g.Sym ⊤ (fun _ => (P).tone) x c (P).tone := .const .refl
  apply (((ht.mul ((Sym.fixed ((Axes.vec i : X 3) 0)).add hq)).neg).mono
    (by dominance only)).congr
  evt [S.phase_pd i] with he
  rw [he]

lemma phase_gain (x : ℋ (X 3)) :
    K.g.Dom (pd 0 (P).phase x + (P).tone)
      ((P).tone * K.val ^ (-(a * σI))) := by
  have hp := ((S.correction_cost x).pd (l := ⊤) 0 le_top).val
  simp only [grid, X.cons_zero] at hp
  have he : Ev (pd 0 (P).phase x + (P).tone = -(P).tone * pd 0 (correction s σ) x) := by
    evt [S.phase_pd 0] with he
    have hv : (Axes.vec 0 : X 3) 0 = 1 := Axes.self (E := X 3) 0
    rw [he, hv]
    ring
  dominance only [he, hp]

omit [Epoch] [Ladder] S in
lemma wide :
    Ev (0 < Real.log K.val) ∧ ¬ ordinary.Dom (Real.log K.val) 1 := by
  refine ⟨Ev.all (Real.log_pos K.one_lt), fun hd => ?_⟩
  obtain ⟨_, hx⟩ := hd.exists_cv
  exact not_tendsto_atTop_of_tendsto_nhds hx K.log_tendsto

omit [Ladder] S in
lemma loc_eq [Cur] (h : ℝ) (σ : Seed) :
    (parcel (ribbonSpan h) σ).label = X.cons σ.z σ.y := label_eq σ

lemma heart_of (z : ℋ (X 3))
    (hl : Ev (|z 0 - σ.z| ≤ 0.8 * r))
    (ht : K.g.Dom (X.tail z - σ.y) (diffB * ℓ)) : Heart P z := by
  have hd : Fleck z (label σ) := by
    have h₁ : Fleck (z 0) σ.z :=
      .of_not_lo (by dominance only [hl, shutter_pos])
    have h₂ : Fleck (X.tail z) σ.y :=
      .of_not_lo (by dominance only [ht, S.size_aux])
    simpa only [X.cons_tail, label] using h₁.cons h₂
  have hb := hd.bounded S.bound
  constructor
  · intro n
    change Ev (_ ≤ Real.log K.val)
    dominance only [hb, wide]
  · intro n
    change Ev (_ ≤ _ * Real.log K.val)
    dominance only [hd.tail.not_lo, S.off, wide]
  · intro _ n
    evt [hl, shutter_pos] with hl hp
    rw [loc_eq, X.cons_zero]
    price only [hl, hp]
  · intro _
    simpa only [X.tail_sub, loc_eq, X.tail_cons] using! ht

omit [Ladder] S in
lemma rib : Ev ((P).ribbon = true) := Ev.all rfl

omit [Ladder] S in
lemma fast : ¬ Ev ((P).ribbon = false) :=
  Ev.not_iff.mp (Ev.all (by intro _; change true ≠ false; decide))

lemma shape : Shape P where
  pos := by
    change Ev (0 < (diffB * ℓ ^ 2)⁻¹)
    dominance only [S.size_aux]
  width := K.log_mag.1
  wide n := K.log_tendsto.eventually (eventually_ge_atTop _)
  slow hf := False.elim (fast hf)
  ribbon _ := by
    constructor
    · apply S.heart_of
      · evt [shutter_pos] with hp
        rw [loc_eq, X.cons_zero]
        price only [hp]
      · simp only [loc_eq, X.tail_cons, sub_self]
        dominance only
    · apply Ev.and_iff.mpr
      refine ⟨?_, Ev.and_iff.mpr ⟨?_, Ev.all rfl⟩⟩
      · change Ev (_ ≤ ℓ)
        dominance only [S.size_aux]
      · change Ev (ℓ ≤ _)
        dominance only [S.size_aux]
  phase := S.phase_uc
  grad := S.phase_grad
  room hf := False.elim (fast hf)

/-! ## Packet heart vs cross with rapid weights

Two key rules:
* Weight has full size when landing in the heart (`heart_weight`).
* Conversely, where our supplied envelope may be nonzero, full weight
  forces us to land in the heart (`heart_send`).
-/

def cross (y : ℋ (X 3)) := Ev (|y 0| ≤ 8 * r) ∧ Ev (‖X.tail y‖ ≤ breadth)

def radius (y : ℋ (X 3)) : ℋ ℝ := max (|y 0| - r) 0 + ‖X.tail y‖

def wt (h : ℋ ℝ) (y : ℋ (X 3)) : ℋ ℝ :=
  (1 + R0 ^ (0.25 : ℝ) * radius y)⁻¹ *
    (1 + ‖X.tail y‖ / (diffB * waist h))⁻¹

omit [Ladder] S in
lemma supple {f : ℋ CMsg} {a : ℋ ℝ} : Supple s f a ↔
    ∀ y, cross y → ∀ j : ℕ, K.g.Sym ⊤ f y c (a * wt h y ^ j) := by
  have e (y : X 3) (t : ℝ) : xx (Fin.snoc y t) = X.tail y := by
    funext i; fin_cases i <;> rfl
  have e₀ (y : X 3) (t : ℝ) : (Fin.snoc y t : X 4) 0 = y 0 := rfl
  have caps [Cur] : Fin.init ((s).core RI) = c := by funext i; fin_cases i <;> rfl
  simp only [Supple, Span.Cross, Span.rc, Span.rh, e, e₀, Ev.and_iff, caps]
  rfl

variable {y z : ℋ (X 3)}

lemma weight (hy : cross y) : K.Lo (-(5 * a)) (wt h y) := by
  have h₀ : Ev (0 ≤ radius y) := Ev.all (add_nonneg (le_max_right ..) (norm_nonneg _))
  have h₁ : H.Bd 0 (radius y) := by
    unfold radius
    dominance only [hy.1, hy.2, breadth_mag]
  unfold wt
  dominance only [h₀, h₁, hy.2, breadth_mag, S.size_aux]

lemma central (hy : Ev (|y 0| ≤ r)) :
    K.Lo 0 (wt h y) ↔ K.g.Dom (X.tail y) (diffB * ℓ) := by
  have he : Ev (radius y = ‖X.tail y‖) := by
    evt [hy] with hy
    rw [radius, max_eq_right (sub_nonpos.mpr hy), zero_add]
  unfold wt
  constructor <;> intro h₁ <;> dominance only [he, h₁, S.size_aux]

lemma slant_small (y : ℋ (X 3)) :
    Ev (|slant s σ (y 0) (X.tail y)| < r / 100) := by
  dominance +defeq only [(S.slant_caps y).val]

lemma heart_send (hy : Ev (|y 0| ≤ 0.6 * r)) (hw : K.Lo 0 (wt h y)) :
    Heart P (send h σ y) := by
  have hb : Ev (|y 0| ≤ r) := by
    evt [hy] with h₁
    price only [h₁]
  apply S.heart_of
  · evt [hy, S.slant_small y] with h₁ h₂
    rw [send, X.cons_zero]
    price +defeq only [h₁, h₂]
  · simpa only [send, X.tail_cons, add_sub_cancel_left] using (S.central hb).mp hw

lemma win : Ev ((P).win ≤ breadth ∧ (P).win < W / 10) := by
  change Ev (ℓ ^ (0.9 : ℝ) ≤ breadth ∧ ℓ ^ (0.9 : ℝ) < W / 10)
  apply Ev.and_iff.mpr
  constructor
  · dominance only [S.size_aux, breadth_mag, breadth_pos]
  · dominance only [S.size_aux]

omit [Ladder] S in
lemma narrow_cage [Cur] {h : ℝ} {σ : Seed} {z : X 3}
    (hz : z ∈ (parcel (ribbonSpan h) σ).cage) :
    ‖X.tail z - σ.y‖ ≤ (parcel (ribbonSpan h) σ).win := by
  simpa only [loc_eq, X.tail_sub, X.tail_cons] using (hz.2.2 rfl).2

lemma cage_send (hy : Ev (send h σ y ∈ (P).cage)) :
    cross y ∧ Ev (|y 0| ≤ r) := by
  have hu : Ev (|y 0| ≤ r) := by
    evt [hy, S.slant_small y] with hz h₂
    have hx := (hz.2.2 rfl).1
    rw [loc_eq, send, X.cons_zero, X.cons_zero] at hx
    price +defeq only [hx, h₂]
  refine ⟨⟨?_, ?_⟩, hu⟩
  · evt [hu] with he; price +defeq only [he]
  · evt [hy, S.win] with hz hw
    have he := narrow_cage hz
    rw [send, X.tail_cons, add_sub_cancel_left] at he
    exact he.trans hw.1

lemma cross_read (hz : Ev (z ∈ (P).cage)) : cross (Shear.read s σ z) :=
  (S.cage_send (by evt [S.right, hz] with he hz; rwa [he])).1

lemma heart_weight (hy : Heart P (send h σ y)) : K.Lo 0 (wt h y) := by
  apply (S.central (S.cage_send (hy.cage S.shape)).2).mpr
  simpa only [loc_eq, X.tail_sub, X.tail_cons, send, add_sub_cancel_left] using! hy.ribbon rib

/-! ## Axial derivatives, including an exterior estimate -/

lemma axial_power : K.g.Dom ((P).tone ^ cfg.moments) freight := by
  have hl : 2 * (cfg.moments : ℝ) ≤ Epoch.big 31_000_000 := by
    unfold Source.Config.moments cfg
    change 2 * ((10 * srcDepth : ℕ) : ℝ) ≤ _
    price only
  unfold freight
  dominance only [S.shape.tone_hi.pow cfg.moments, hl]

variable {M : ℋ CMsg} {A : ℋ ℝ}

lemma derivatives (hm : Packed P M A) (w : List (Fin 3)) :
    Packed P (pds w M) (A * (P).tone ^ w.length) := by
  induction w with
  | nil => simpa using hm
  | cons i w ih =>
    simp only [pds_cons, List.length_cons, pow_succ, ← mul_assoc]
    exact ih.spatial S.shape i

/-- Off the heart we have dust estimates even at derivative level for
the peeled function. -/
lemma exterior_peel (hm : Packed P M A) (hz : Ev (z ∈ (P).box))
    (hn : ¬ Heart P z) (b : ℝ) :
    K.g.Sym ⊤ ((P).peel M) z c (A * K.val ^ b) := by
  have raw (d : ℝ) :
      K.g.Sym ⊤ M z (fun _ => (P).tone) (A * K.val ^ d) := by
    refine Sym.of_iso_cost (hm.sym S.shape hz).uc ?_
    intro w _ _
    dominance only [(S.derivatives hm w).tail z hz hn d]
  have peeled (d : ℝ) :
      K.g.Sym ⊤ ((P).peel M) z (fun _ => (P).tone) (A * K.val ^ d) :=
    ((sym_cis (S.shape.phase_drift z).neg).smul (raw d)).mono (by dominance only)
  refine ⟨(peeled b).uc, fun w hw hw' => ?_⟩
  refine (dust_cost w («c» := fun _ => (P).tone) ?_ S.shape.caps_lo ?_).dom
  · intro i; dominance only [S.shape.tone_hi]
  · intro d
    dominance +defeq only [(peeled (b + d)).bound w hw hw']

def topDerivative (M : CMsg) : CMsg :=
  pds (List.replicate cfg.moments (0 : Fin 3)) M

omit S [Ladder] in
lemma rest (hm : Put P M A) :
    Ev (∀ z ∉ (P).cage, M =ᶠ[𝓝 z] 0) := by
  evt [hm.caged] with hc
  intro z hz
  filter_upwards [(P).closed_cage.isOpen_compl.mem_nhds hz] with w hw
  exact not_not.mp (fun h1 => hw (hc h1))

lemma in_box (hz : Ev (z ∈ (P).cage)) : Ev (z ∈ (P).box) := by
  evt [hz, S.shape.cage_box] with hz hb
  exact interior_subset (hb hz)

lemma regular (hm : Put P M A) (n : ℕ) : Ev (∀ z, CAt n M z) := by
  apply Ev.forall_iff.mpr
  intro z
  by_cases hz : Ev (z ∈ (P).cage)
  · exact (hm.packed.sym S.shape (S.in_box hz)).uc n le_top
  · evt [rest hm, Ev.not_iff.mpr hz] with he hz
    exact contDiffAt_const.congr_of_eventuallyEq (he z hz)

lemma raised (hm : Put P M A) :
    Put P (topDerivative M) (A * (P).tone ^ cfg.moments) := by
  constructor
  · simpa only [List.length_replicate, topDerivative] using
      S.derivatives hm.packed (List.replicate cfg.moments 0)
  · evt [rest hm] with he
    intro z hz
    by_contra hn
    apply hz
    exact (pds_congr _ (he z hn)).trans (pds_zero _)

/-! ## Unwrapping -/

lemma plane_good :
    Ev (∀ y : X 3, |y 0| ≤ 9 * r → ‖X.tail y‖ ≤ (P).win →
      plane (σ.label (y 0)) (X.tail y) = send h σ y) := by
  evt [w_pos, shutter_pos, S.win] with hp hr hw
  intro y hy ht
  have hs : Shear.slope s σ (y 0) = σ.P (y 0) := by
    unfold Shear.slope
    change Parcel.bell (y 0 / (12 * r)) • _ = _
    rw [bell_small, one_smul]
    · exact mul_pos (by norm_num) hr
    · price only [hy, hr]
  have hn : Shear.narrow (X.tail y) = X.tail y := by
    funext i
    rw [Shear.narrow, Shear.W, bell_small hp, one_mul]
    exact (norm_le_pi_norm (X.tail y) i).trans (ht.trans (by price only [hp, hw.2]))
  simp only [plane, Seed.label, send, slant, hs, hn, X.tail_neg, X.tail_cons, Pi.neg_apply,
    X.cons_zero, neg_dotProduct, neg_neg, div_neg, div_one, ← X.cons_add, sub_eq_add_neg, add_assoc]

/-- Through cross the demodulation is simply the pullback of the peeled
function. Use the cage to change plane to send, then our left inverse. -/
lemma unwrap_eq (hm : Put P M A) (hy : cross y) :
    Ev (unwrap s σ M =ᶠ[𝓝 y] ((P).peel (topDerivative M)) ∘ send h σ) := by
  evt [rest (S.raised hm), S.plane_good, S.left, hy.1, shutter_pos] with hm hp he hy hr
  have hi : |y 0| < 9 * r := by price +defeq only [hy, hr]
  have hu : ContinuousAt (fun v : X 3 => |v 0|) y := (continuous_apply _).continuousAt.abs
  filter_upwards [hu.eventually (gt_mem_nhds hi)] with v hv
  have hz : topDerivative M (plane (σ.label (v 0)) (X.tail v)) =
      topDerivative M (send h σ v) := by
    by_cases ht : ‖X.tail v‖ ≤ (P).win
    · rw [hp _ hv.le ht]
    · have off (x : X 3) (hx : X.tail x = σ.y + X.tail v) :
          topDerivative M x = 0 := by
        apply (hm x ?_).eq_of_nhds
        intro ha
        have hb := narrow_cage ha
        rw [hx, add_sub_cancel_left] at hb
        exact ht hb
      rw [off _ (by rw [plane, Seed.label, X.tail_add, X.tail_cons, X.tail_cons]),
        off _ (by rw [send, X.tail_cons])]
  unfold unwrap
  rw [← topDerivative, hz]
  change _ = cis (-phase s σ (send h σ v)) • _
  rw [phase, he, neg_neg]
  rfl

lemma unwrap_exterior (hm : Put P M A) (hy : cross y) (hn : ¬ Heart P (send h σ y))
    (b : ℝ) :
    K.g.Sym ⊤ (unwrap s σ M) y c (A * (P).tone ^ cfg.moments * K.val ^ b) := by
  apply Sym.congr _ (S.unwrap_eq hm hy)
  apply Sym.comp _ (S.fits_send y)
  by_cases hz : Ev (send h σ y ∈ (P).cage)
  · exact S.exterior_peel (S.raised hm).packed (S.in_box hz) hn b
  · apply Sym.zero.congr
    evt [Ev.not_iff.mpr hz, rest (S.raised hm)] with hz he
    filter_upwards [he _ hz] with x hx
    rw [Parcel.peel, hx, Pi.zero_apply, smul_zero]

lemma unwrap_price (hm : Put P M A) :
    Supple s (unwrap s σ M) (freight * A) := by
  apply supple.mpr
  intro y hy j
  by_cases hn : Heart P (send h σ y)
  · have he := (S.raised hm).packed.env _ (S.in_box (hn.cage S.shape))
    apply ((he.comp (S.fits_send y)).congr (S.unwrap_eq hm hy)).mono
    dominance only [S.axial_power, (S.heart_weight hn).pow j]
  · apply (S.unwrap_exterior hm hy hn ((-(5 * a)) * j)).mono
    dominance only [S.axial_power, (S.weight hy).pow j]

/-! ## Stamping, packing, recovery

Conversely, start from an envelope `f`. Stamp it (port to comoving coordinates
and localize); lift by the axial primitive `liftZ`. -/

variable {f : ℋ CMsg} (hf : Supple (ribbonSpan h) f 1)
  (hs : Ev (∀ v : X 3, r / 2 ≤ |v 0| → f v = 0))

omit [Ladder] S in
lemma peel_stamp [Cur] :
    (P).peel (stamp s σ f) =
      fun z => (P).cut z • f (Shear.read s σ z) := by
  funext z
  change cis (-phase s σ z) • cis (phase s σ z) • _ = _
  rw [smul_smul, ← cis_add, neg_add_cancel, cis_zero, one_smul]
  rfl

lemma stamp_bound {b : ℋ ℝ}
    (hlocal : Ev (z ∈ (P).cage) → K.g.Sym ⊤ f (Shear.read s σ z) c b) :
    K.g.Sym ⊤ ((P).peel (stamp s σ f)) z c b := by
  simp only [peel_stamp]
  by_cases hz : Ev (z ∈ (P).cage)
  · apply ((S.shape.cut z).smul ((hlocal hz).comp (S.fits_read z))).mono
    dominance only
  · apply Sym.zero.congr
    evt [Ev.not_iff.mpr hz, S.shape.cut_off] with hz h₁
    filter_upwards [h₁ z hz] with x hx
    rw [hx, Pi.zero_apply, zero_smul]

include hf hs

-- If outside the heart, the supplied envelope is negligible.

lemma exterior (hy : cross y) (hn : ¬ Heart P (send h σ y)) (b : ℝ) :
    K.g.Sym ⊤ f y c (K.val ^ b) := by
  by_cases hu : Ev (|y 0| ≤ 0.6 * r)
  · have hw : ¬ K.Lo 0 (wt h y) := fun t => hn (S.heart_send hu t)
    obtain ⟨d, hd, hw⟩ := Scale.not_lo_iff.mp hw
    obtain ⟨j, hj⟩ := exists_nat_gt (b / d)
    apply (supple.mp hf y hy j).mono
    dominance only [hw.pow j, (div_lt_iff_of_neg' hd).mp hj]
  · apply Sym.zero.congr
    evt [Ev.not_iff.mpr hu, hs, shutter_pos] with hu hs hp
    have hc : ContinuousAt (fun v : X 3 => |v 0|) y := (continuous_apply _).continuousAt.abs
    have hi : r / 2 < |y 0| := by price only [hu, hp]
    filter_upwards [hc.eventually (lt_mem_nhds hi)] with v hv
    exact hs v hv.le

lemma packed_stamp : Packed P (stamp s σ f) 1 := by
  apply packed_of_ribbon S.shape rib (δ := a * σI) (by price only)
    (fun x _ => S.phase_gain x)
  · intro z _
    apply S.stamp_bound
    intro hz
    simpa only [pow_zero, mul_one] using supple.mp hf _ (S.cross_read hz) 0
  · intro z _ hn b
    rw [← Parcel.dom_peel (p := P)]
    simp only [one_mul]
    refine (S.stamp_bound ?_).val
    intro hz
    refine S.exterior hf hs (S.cross_read hz) (fun hh => hn ?_) b
    apply hh.move_small S.shape
    have he : Ev (z - send h σ (Shear.read s σ z) = 0) := by
      evt [S.right] with hr; rw [hr, sub_self]
    dominance only [he]

lemma wrap_put : Put P (wrap s σ f) (1 / (P).tone ^ cfg.moments) := by
  refine ⟨(S.packed_stamp hf hs).liftZ S.shape _, ?_⟩
  evt [S.shape.cut_off] with hoff
  intro x hx
  by_contra hn
  have he : (P).cut x = 0 := (hoff x hn).eq_of_nhds
  exact hx (by rw [wrap, Parcel.liftZ, Parcel.sealAt, he, zero_smul])

lemma recover_stamp (b : ℝ) :
    Packed P (topDerivative (wrap s σ f) - stamp s σ f) (K.val ^ b) := by
  have hp := S.packed_stamp hf hs
  refine Packed.renew (A := 1) ?_ S.shape ⟨-b, by dominance only⟩ ?_
  · exact ((S.raised (S.wrap_put hf hs)).packed.mono (by dominance only)).sub hp
  · intro z hz
    simpa only [one_mul, Pi.sub_apply, topDerivative, wrap] using
      hp.deriv_liftZ S.shape cfg.moments hz b

lemma recovery (b : ℝ) :
    Supple s (unwrap s σ (wrap s σ f) - f) (K.val ^ b) := by
  apply supple.mpr
  intro y hy j
  let d := b + (-(5 * a)) * j
  suffices K.g.Sym ⊤ (unwrap s σ (wrap s σ f) - f) y c (K.val ^ d) from
    this.mono (by unfold d; dominance only [(S.weight hy).pow j])
  have hm := S.wrap_put hf hs
  by_cases hn : ¬ Heart P (send h σ y)
  · exact ((S.unwrap_exterior hm hy hn d).mono (by dominance only)).sub (S.exterior hf hs hy hn d)
  have hh := not_not.mp hn
  have he := (S.recover_stamp hf hs d).env _ (S.in_box (hh.cage S.shape))
  apply (he.comp (S.fits_send y)).congr
  evt [S.unwrap_eq hm hy, hh.cut S.shape, (S.fits_send y).uc.continuous, S.left]
    with hu hc ht hl
  filter_upwards [hu, ht.eventually hc] with v hu hc
  have hp : (P).peel (stamp s σ f) (send h σ v) = f v := by
    rw [peel_stamp]
    change (P).cut (send h σ v) = 1 at hc
    simp only [hl, hc, one_smul]
  rw [Pi.sub_apply, hu, ← hp]
  simp only [Function.comp_apply, Parcel.peel, Pi.sub_apply, smul_sub]

omit hf hs in
theorem result : Rollup s σ where
  shape := S.shape
  wrap_ok hf hs := by
    have hp := S.wrap_put hf hs
    refine ⟨⟨hp.packed.mono ?_, hp.caged⟩, S.recovery hf hs⟩
    unfold freight
    dominance only [S.shape.tone_lo.pow cfg.moments]
  reg := S.regular
  unwrap_ok := S.unwrap_price

end Stock

omit [Ladder] in
lemma lens_stock [Atlas] (l : ℋ Kit.Lens) (σ : ℋ Seed) (ok : Ev l.Ok)
    (hs : SeedOK (rail l) RI σ) : Stock (lensPrice l.track) σ where
  price := Tariff.lens _
  bound := label_bound ok hs
  off := label_off ok hs
  tilt u hu := by
    have h := (hs.high u hu).fst.fst.snd.neg
    apply (h.clm (X.tailL 2)).congr
    apply Ev.all
    intro _
    refine Eventually.of_forall fun v => ?_
    change σ.P v = X.tail (- -X.cons 1 (σ.P v))
    rw [neg_neg, X.tail_cons]

end Stitch
end

open scoped Tactic.Generic

open Ribbon Stitch Admiralty

/-- The packet conversion estimates, simultaneously for all lenses and seeds. -/
public theorem rollup : Usually (∀ (l : ℋ Kit.Lens) (σ : ℋ Seed),
    Ev l.Ok → SeedOK (rail l) RI σ → Rollup (album l).s σ) := by
  generic e =>
    let : Atlas := demand% atlas
    let : Ladder := demand% ladder
    intro l σ ok hs
    exact (lens_stock l σ ok hs).result

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
