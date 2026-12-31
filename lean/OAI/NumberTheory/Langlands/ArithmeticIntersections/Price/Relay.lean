module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.CrossDistant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Active
public import OAI.NumberTheory.Langlands.Resonant
public import OAI.NumberTheory.Langlands.PaletteGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Prism

import OAI.NumberTheory.Langlands.ResonanceBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationBasic
import OAI.NumberTheory.Langlands.Win.Room.WinRoomBasic

/-!
# The relay

Take exact tests on First slots on each sector. In a synchronized
pairing, the second slots satisfy the corresponding exact tests
per-sector, by resonance. Sufficient for pricing with either just
thin tests or all tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

section

variable {Z : Type*} {ι : Type*}

structure Blend (m : ℝ → Z → Z → ℝ) (n : ι → ℝ → Z → Z → ℝ) : Prop where
  upper {H : ℝ} (hH : 0 ≤ H) {f g : Z} {b : ℝ} : (∀ i, n i H f g ≤ b) → m H f g ≤ b
  lower {H : ℝ} (hH : 0 ≤ H) {f g : Z} {b : ℝ} : (∀ i, b ≤ n i H f g) → b ≤ m H f g

lemma Blend.eq {m n : ℝ → Z → Z → ℝ} (h : ∀ H, 0 ≤ H → ∀ f g, m H f g = n H f g) :
    Blend m (fun _ : Unit => n) :=
  ⟨fun hH _ _ _ hb => (h _ hH _ _).trans_le (hb ()),
    fun hH _ _ _ hb => (hb ()).trans_eq (h _ hH _ _).symm⟩

namespace Blend

variable {F : GField} {m : ℝ → Profile F.G → Profile F.G → ℝ}
  {n : ι → ℝ → Profile F.G → Profile F.G → ℝ}
  (h : Blend m n) {r l : ℝ} {c : ℤ → F.G → F.G → ℝ} {ok : Profile F.G → Prop}
include h

lemma apex (ha : ∀ i, PairApex r l c ok (n i)) : PairApex r l c ok m := by
  constructor
  · intros x ℓ g g' j a b hl hs hj hp hb f hf ho H hH
    exact h.upper hH (fun i => (ha i).aligned _ _ _ _ _ _ _ hl hs hj hp hb _ hf ho _ hH)
  · intros x ℓ y ℓ' g g' a b hl hs hl' hs' hd hp hb f hf ho H hH
    exact h.upper hH (fun i =>
      (ha i).separated _ _ _ _ _ _ _ _ hl hs hl' hs' hd hp hb _ hf ho _ hH)
  · intros x ℓ g g' j a b hl hs hj hp hb f hf hu hv H hH he
    exact h.lower hH (fun i => (ha i).depth _ _ _ _ _ _ _ hl hs hj hp hb _ hf hu hv _ hH he)

lemma blocks (ha : ∀ i, BlocksMatch r l c ok (n i)) : BlocksMatch r l c ok m := by
  intro S x ℓ A B j a b k hl hs hA hB hk hp hb he f hf hu hv H hH he'
  exact h.lower hH (fun i => ha i _ _ _ _ _ _ _ _ _ hl hs hA hB hk hp hb he _ hf hu hv _ hH he')

lemma distant {φ ℓ a b C} (ha : ∀ i, DistantTest r l φ ℓ a b C (n i)) :
    DistantTest r l φ ℓ a b C m := by
  intro x g H hH he
  exact ⟨h.lower hH (fun i => (ha i x g H hH he).1),
    h.lower hH (fun i => (ha i x g H hH he).2)⟩

end Blend

end

open First

variable {o : OrdFrame} {T : PlaceTower}
  {R : Arith} [R.Coherent] [R.Complete]
  {n : ℕ} {F : GField} {m : o.Axes} {W : o.Width} {Y : R.Bundle}
  {M : Machine o T} {E : Reed F Y.Cut} {P : ScorePair (M.Slab F m W) Y.Cut}
  {A : Palette R (T.K n)}

local notation "D" => M.reed F m W
local notation "r₂" => P.ratio * m.r F

variable (E P A) in
structure Relay : Prop where
  medium : M.Medium
  mp : 0 < m.ρ
  wp : 0 < W.w
  neutral : Y.Neutral
  resonant : P.Resonant (M.ar n) (tape F m W) A Y
  full : E.Full r₂ W.w
  sync : (D).Sync E P

namespace Relay

variable (h : Relay E P A)
include h

lemma valid : (D).Valid (m.r F) W.w := h.medium.toSlots.valid h.mp h.wp

lemma cut {f : Profile F.G} (hf : f.Step) :
    P.cut (M.slot F m W f) (E.slot f) := h.sync.slot h.valid h.full.toValid hf

lemma slots : IsSlots Y r₂ W.w E.slot where
  neutral := h.neutral
  rank := (Sb.rk_top _).symm.trans h.full.rank_top
  mult_nonneg := h.full.toValid.r_pos.le
  width_nonneg := h.wp.le
  slot_rank := h.full.slot_rank
  slot_sup := h.full.slot_sup

lemma height {f : Profile F.G} (hf : f.Step) :
    -Y.d (E.slot f) = P.ratio * M.h (M.slot F m W f) := by
  rw [(h.resonant.costs (h.cut hf)).2, Engine.h, mul_neg]
  rfl

lemma transmit (v : FinPlace (T.K n)) [(A.spec v).Good]
    (Q : (M.ar n).Room (M.shift n) v (tape F m W)) :
    Transmits Q.prism ((A.spec v).prism Y) D E P (m.r F) r₂ W.w :=
  ⟨h.valid, h.full.toValid, rfl, h.sync, h.resonant.prism_bills v Q⟩

lemma weakCheap : WeakCheap Y r₂ W.w E.slot := by
  intro ℓ hl hs
  refine ⟨M.C F / ℓ^2, fun x c g hc hw => ?_⟩
  let b : Bin F := ⟨x,x+ℓ,g,c,by simpa using hl, by simpa using hs,hc⟩
  have eb : b.ℓ = ℓ := add_sub_cancel_left ..
  have hfee : W.w + c * (M.C F / ℓ^2) = b.fee (M.C F) W.w := by
    rw [Bin.fee, eb]
    dsimp [b]
    ring
  have hb : b.profile.mass ≤ W.w := (mass_leg_le x g hl.le hc.le).trans hw.le
  change -Y.d (E.slot b.profile) ≤ ↑(r₂ * b.profile.moment * _ : ℝ)
  rw [h.height b.step, hfee, mul_assoc P.ratio, OrdFrame.Axes.r, mul_assoc m.ρ]
  rw [show (Module.finrank ℚ F : ℝ) * b.profile.moment = b.ω from b.moment,
    mul_assoc, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (h.medium.slot_cost b hb) (EReal.coe_nonneg.mpr P.pos.le)

end Relay

def sector1 (M : Machine o T) (F : GField) (m : o.Axes) (W : o.Width)
    (v : FinPlace (T.K n)) (H : ℝ) (f g : Profile F.G) : ℝ :=
  rk (M.sp n v (M.slot F m W f) 0 H ⊓ M.sp n v (M.slot F m W g) 0 H)

def sector2 {K : GField} (E : Reed F Y.Cut) (a : Palette R K)
    (v : FinPlace K) (H : ℝ) (f g : Profile F.G) : ℝ :=
  (a.place v).len (a.sp v 0 H Y (E.slot f) ⊓ a.sp v 0 H Y (E.slot g)).obj

variable {v : FinPlace (T.K n)}

lemma blend₁ (Q : (M.ar n).Room (M.shift n) v (tape F m W)) :
    Blend (prismCross Q.prism D) (fun _ : Unit => sector1 M F m W v) := by
  apply Blend.eq
  intro H _ f g
  rw [prismCross, Q.prism_strip, Q.prism_strip, ← Q.lift_inf, Q.rk_lift, Q.rk_zero,
    mul_zero, zero_add, sub_zero]
  rfl

omit [R.Complete] in
lemma blend₂ (A : Palette R (T.K n)) (v : FinPlace (T.K n)) [(A.spec v).Good]
    (E : Reed F Y.Cut) :
    Blend (sector2 E A v) (fun _ : Unit => prismCross ((A.spec v).prism Y) E) := by
  apply Blend.eq
  intro H hH f g
  rw [prismCross, (A.spec v).strip_prism Y hH, (A.spec v).strip_prism Y hH,
    Arith.Specialization.strip, Arith.Specialization.strip, ← Arith.Place.grow_inf,
    Arith.Place.rank_grow, min_eq_left hH, mul_zero, zero_add, Arith.Place.Lat.rank_zero, sub_zero]
  rfl

/-- First crossing tests at a level. For thin tests. -/
def ThinOK (M : Machine o T) (n : ℕ) (m : o.Axes) (W : o.Width) : Prop :=
  ∀ v : FinPlace (T.K n), v.ramIdx ℚ = 1 → ∀ d, 0 < d →
    ∃ B, 0 < B ∧ ∀ x, PairApex (m.r (T.K n)) (logPrime v.p) (coeff v)
      (FitsThin W.w x d B) (sector1 M (T.K n) m W v)

/-- Tests for the upgraded slots. -/
def ThickOK (M : Machine o T) (h : F ≤ T.K n) (m : o.Axes) (W : o.Width) : Prop :=
  ∀ v : FinPlace (T.K n),
    let v₀ := v.restrict (GField.incl h)
    PairApex (m.r F) (logPrime v₀.p) (coeff v₀) (Fits W.w) (sector1 M F m W v) ∧
    BlocksMatch (m.r F) (logPrime v₀.p) (coeff v₀) (Fits W.w) (sector1 M F m W v)

class FirstTests : Prop where
  thin {o : OrdFrame} {T : PlaceTower} {M : Machine o T} (n : ℕ) {m : o.Axes} {W : o.Width} :
    M.Medium → 0 < m.ρ → 0 < W.w → ThinOK M n m W
  thick {o : OrdFrame} {T : PlaceTower} {M : Machine o T} {n : ℕ} {F : GField} (h : F ≤ T.K n)
      {m : o.Axes} {W : o.Width} :
    M.Full → 0 < m.ρ → 0 < W.w → ThickOK M h m W

namespace Relay

variable [Win.RoomAPI] [FirstTests]

lemma sector (h : Relay E P A) (hg : A.Good) (hf : M.Full) (hi : F ≤ T.K n)
    (v : FinPlace (T.K n)) :
    let v₀ := v.restrict (GField.incl hi)
    PairApex r₂ (logPrime v₀.p) (coeff v₀) (Fits W.w) (sector2 E A v) ∧
    BlocksMatch r₂ (logPrime v₀.p) (coeff v₀) (Fits W.w) (sector2 E A v) := by
  have := hg.spec v
  let Q := (M.ar n).rooms (M.shift n) v (tape F m W)
  have t := h.transmit v Q
  obtain ⟨ha,hb⟩ := FirstTests.thick hi hf h.mp h.wp v
  exact ⟨(blend₂ A v E).apex (fun _ => t.apex_full ((blend₁ Q).apex fun _ => ha)),
    (blend₂ A v E).blocks (fun _ => t.blocks_full ((blend₁ Q).blocks fun _ => hb))⟩

lemma preprice {E : Reed (T.K n) Y.Cut} {P : ScorePair (M.Slab (T.K n) m W) Y.Cut}
    (h : Relay E P A) (hg : A.Good) (hd : M.DistantGap) :
    Preprice A Y (P.ratio * m.r (T.K n)) W.w E.slot := by
  refine ⟨h.slots, h.weakCheap, ?_, ?_⟩
  · intro v hv d hd
    have := hg.spec v
    let Q := (M.ar n).rooms (M.shift n) v (tape (T.K n) m W)
    have t := h.transmit v Q
    obtain ⟨B,hB,hok⟩ := FirstTests.thin n h.medium h.mp h.wp v hv d hd
    exact ⟨B/2, half_pos hB, fun x => (blend₂ A v E).apex
      (fun _ => t.apex_thin hB ((blend₁ Q).apex fun _ => hok x))⟩
  · intro ℓ a b hl hs ha hb hw
    refine ⟨distantError ℓ b (P.ratio * m.r (T.K n)) (M.C (T.K n)) W.w, fun v hv => ?_⟩
    have := hg.spec v
    let Q := (M.ar n).rooms (M.shift n) v (tape (T.K n) m W)
    exact (blend₂ A v E).distant fun _ =>
      (h.transmit v Q).distant hd hv h.mp hl hs ha hb hw.le

end Relay

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
