module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Stage.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MarkerTail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorCut


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.FullSha

namespace BSD.P2.H.BitDeck

variable {A : Arith.{u}}

open scoped Score SimpleScore

open Obs

variable (D : BitDeck A) (Z : A.C)
variable {k : Knob} (s : Stage k)
variable {α β γ : Type} [BitSpace α] [BitSpace β]

def dye (f : α → γ) : SimpleScore (Cut (D.obj α)) :=
  D.ink s.vol s.tint s.tintMesh f

def dab (f : α → γ) : SimpleScore (Cut (D.mark Z α)) :=
  ((D.dye s f).shift (-3*s.tint)).cylR Z

@[simp] theorem trace_dye (f : α → γ) : (D.dye s f).trace = 0 := D.trace_ink ..

theorem dye_lower (f : α → γ) : SimpleScore.const (-2*s.tint) ≤ D.dye s f :=
  (D.ink_bounds _ _ _ s.tint_pos.le f).1

theorem dye_upper (f : α → γ) : D.dye s f ≤ SimpleScore.const (2*s.tint) :=
  (D.ink_bounds _ _ _ s.tint_pos.le f).2

theorem clear_dye (f : α → γ) : (D.dye s f).Clear := D.clear_ink _ _ _ f

theorem move_dye (e : α ≃ β) (f : α → γ) :
    D.move e ▶ₐ D.dye s f = D.dye s (fun x => f (e.symm x)) :=
  D.move_ink _ _ _ e f

theorem dye_fst (β : Type) [BitSpace β] {f : α → γ} (hf : Slice f) :
    D.dye s (fun x : α × β => f x.1) = D.pair α β ▶ₐ (D.dye s f).cylL (D.obj β) :=
  D.ink_fst _ _ _ β hf

theorem dye_snd (α : Type) [BitSpace α] {f : β → γ} (hf : Slice f) :
    D.dye s (fun x : α × β => f x.2) = D.pair α β ▶ₐ (D.dye s f).cylR (D.obj α) :=
  D.ink_snd _ _ _ α hf

theorem dab_lower (f : α → γ) :
    SimpleScore.const (-s.qWidth) ≤ D.dab Z s f := by
  have h := SimpleScore.cylR_mono (X := Z)
    (SimpleScore.shift_mono (D.dye_lower s f) (le_refl (-3*s.tint)))
  simpa [-neg_mul, show -2*s.tint + -3*s.tint = -s.qWidth by unfold Stage.qWidth; ring, dab] using h

theorem dab_upper (f : α → γ) :
    D.dab Z s f ≤ SimpleScore.const (-s.tint) := by
  have h := SimpleScore.cylR_mono (X := Z)
    (SimpleScore.shift_mono (D.dye_upper s f) (le_refl (-3*s.tint)))
  simpa [-neg_mul, show 2*s.tint + -3*s.tint = -s.tint by ring, dab] using h

theorem trace_dab (hm : mass Z = 1) (f : α → γ) :
    (D.dab Z s f).trace = -3*s.tint := by
  rw [dab, SimpleScore.trace_cylR, SimpleScore.trace_shift]
  simp [hm]

theorem clear_dab [Neutral Z] (f : α → γ) : (D.dab Z s f).Clear :=
  ((D.clear_dye s f).shift _).cylR Z

theorem op_fixes_dab (e : Equiv.Perm (α × β)) {f : α → γ} (hf : Slice f)
    (he : ∀ x, f (e x).1 = f x.1) :
    (D.op Z e).Fixes (D.dab Z s f) :=
  (D.op_fixes_ink Z s.vol s.tint s.tintMesh e hf he).shift (-3*s.tint)

theorem shift_fixes_dab {Y : Type} [AddCommGroup Y] [BitSpace Y]
    (δ : Type) [BitSpace δ] (g : α → Y) {f : α → γ} (hf : Slice f) :
    (D.shift Z δ g).Fixes (D.dab Z s f) :=
  D.op_fixes_dab Z s (shiftPerm δ g) hf (fun _ => rfl)

theorem dab_center (f : α → γ) :
    (D.dab Z s f).shift (3*s.tint) = (D.dye s f).cylR Z := by
  apply SimpleScore.ext; intro t
  simp [dab]

theorem gauss_digit {f : α → ZMod s.r} (hf : Slice f) :
    ((D.peek f).scale s.vol).Gauss 1 := by
  simpa [Nat.card_eq_fintype_card, ZMod.card, s.vol_sq_mul_log_r] using
    (D.gauss_peek hf).scale s.vol_pos.le

end BSD.P2.H.BitDeck

namespace BSD.FullSha.Stage

open Filter Score
variable {k : Knob}

/-- Mesh+clipping errors at tint width tiny on centered Gaussian
scores up to variance b. -/
def TintGood (s : Stage k) (b : ℝ) : Prop :=
  ∃ n : ℕ, clipC n * √b * (√b/s.tint)^n + s.tintMesh ≤ s.P ^ (-2900 : ℝ)

theorem eventually_tintGood (k : Knob) (b : ℝ) :
    ∀ᶠ s in k.life, TintGood s b := by
  let n : ℕ := 12000
  have ht : Tendsto (fun s : Stage k => s.P ^ (100 : ℝ)) k.life atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 100)).comp k.tendsto_P
  filter_upwards [ht.eventually (eventually_ge_atTop (clipC n * √b * √b ^ n + 1))] with s hs
  have et : s.tint ^ n = s.P ^ (3000 : ℝ) := by
    rw [tint, ← Real.rpow_mul_natCast s.P_pos.le]
    norm_num [n]
  refine ⟨n, ?_⟩
  rw [tintMesh, Real.rpow_neg s.P_pos.le, ← one_div, div_pow, et, ← mul_div_assoc,
    ← add_div, div_le_iff₀ (by positivity), ← Real.rpow_add s.P_pos,
    show (-2900 : ℝ) + 3000 = 100 by norm_num]
  exact hs

theorem TintGood.d₂ {L : Type*} [CompleteLattice L] [MetricSpace L]
    [LengthLattice L] [CompleteSpace L]
    {s : Stage k} {b v : ℝ} {f : Score L}
    (h : s.TintGood b) (hf : f.Gauss v) (hv : v ≤ b) :
    f.d₂ (f.centerRound s.tint s.tintMesh).toScore ≤ s.P ^ (-2900 : ℝ) := by
  rcases h with ⟨n, hn⟩
  refine (hf.d₂_centerRound s.tint_pos s.tintMesh_pos n).trans (le_trans ?_ hn)
  exact add_le_add_left
    (clip_bound_mono n s.tint_pos (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hv)) _

end BSD.FullSha.Stage

namespace BSD.P2.H.BitDeck
open Obs Score
variable {A : Arith.{u}} (D : BitDeck A) {k : Knob} {s : Stage k} {b : ℝ}
variable {α β : Type} [BitSpace α] [BitSpace β] {f : α → β}

theorem d₂_dye (hs : s.TintGood b) (hf : Slice f)
    (hb : s.vol ^ 2 * Real.log (Nat.card β) ≤ b) :
    ((D.peek f).scale s.vol).d₂ (D.dye s f).toScore ≤ s.P ^ (-2900 : ℝ) :=
  hs.d₂ ((D.gauss_peek hf).scale s.vol_pos.le) hb

theorem d₁_dye (hs : s.TintGood b) (hf : Slice f)
    (hb : s.vol ^ 2 * Real.log (Nat.card β) ≤ b) :
    ((D.peek f).scale s.vol).d₁ (D.dye s f).toScore ≤ s.P ^ (-2900 : ℝ) :=
  (unit_d₁_le_d₂ (by simp) ((D.peek_l2 _).scale _)
    (D.dye ..).bounded_toScore.l2).trans (D.d₂_dye hs hf hb)

end BSD.P2.H.BitDeck

end OAI.NumberTheory.BirchSwinnertonDyer
