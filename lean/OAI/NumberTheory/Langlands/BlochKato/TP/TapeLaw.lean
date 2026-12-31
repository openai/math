module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Transit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Deck.Ticket
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotCost

/-!
# Ticket book for sampling and mixed tests

Finite-stage interfaces for the arithmetic input.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ArithmeticIntersections FundamentalCurve Filter Topology
open scoped NNReal

variable {B : Base} {T : Tower B}

/-- The energy bill. Slot cost and Euler cost agree with
the tower's rates. -/
structure Tariffs (R : Rates T.K) : Prop where
  ticket {q : LieQuotient T.K} (X : Deck q) {f : Profile T.K} :
    GentleAt q f → f.mass < X.w → X.Ticket f (R.energy f)
  firm {q : LieQuotient T.K} (X : Deck q) {f : Profile T.K} :
    GentleAt q f → Jet.Firm X.label (drop q f)
  cost {q : LieQuotient T.K} (X : Deck q) {f : Profile T.K} :
    GentleAt q f → X.label.slotCost (drop q f) = R.energy f

/-- Vanishing H¹ at high widths. -/
structure LampLaw (R : Rates T.K) : Prop extends Tariffs R where
  mass {q : LieQuotient T.K} {f : Profile T.K} {r} :
    R.RatedAt q f r → f.mass ≤ r
  light {q : LieQuotient T.K} (X : Deck q) {f : Profile T.K} {r v} :
    R.RatedAt q f r → r < X.w → r < v → afterimage v (X.ink f) = 0

variable [B.Valid]

variable (T) in
/-- Joint displacement. All four residual widths are positive.
Rate shoots on a ray; its support must be small in the Lie quotient
(fixed after seeing both prior pairs and the tolerance). -/
structure Coin : Prop where
  joint {q : LieQuotient T.K} {a b a' b' : Pole T.K} :
    Pole.Valid q a → Pole.Valid q b → Pole.Valid q a' → Pole.Valid q b' →
    ∀ {u v : ℝ}, Pole.width a < u → Pole.width b < v →
      Pole.width a' < u → Pole.width b' < v → ∀ ε > 0,
    ∃ V ∈ 𝓝 (1 : TimeGroup q.G), ∀ (g : Profile T.K), GentleAt q g →
      Function.support (drop q g) ⊆ V →
    ∀ᶠ c in 𝓝[>] (0 : ℝ≥0),
      ∀ X Y : Deck q, X.w = u → Y.w = v →
        gap (X.box Y a b ⊔ X.box Y a' b') (X.J Y (c • g)) ≤
          (c • g).mass * (u + v - Pole.width ((a+b) ⊓ (a'+b')) + ε)

/-- Input for Eval (alongside `PriorAPI`). -/
structure TicketBook (R : Rates T.K) : Prop extends LampLaw R, Coin T, TransitLaw T

variable {R : Rates T.K} {q : LieQuotient T.K} {f : Profile T.K}
variable [T.Valid] [SecondCountableTopology T.K]

lemma Tariffs.rational [MasterAPI] (h : Tariffs R)
    (X : Deck q) (hx : 0 ≤ X.w) (hf : GentleAt q f) :
    X.source.Rational (X.ker f) :=
  X.rational_of_ticket hx hf.onLevel (h.ticket X hf)

lemma LampLaw.surface [MasterAPI] (h : LampLaw R) (X Y : Deck q)
    {r} (hf : R.RatedAt q f r) (hx : r < X.w) (hy : r < Y.w) :
    rk (X.J Y f) =
      (X.w - f.mass) * (Y.w - f.moment) - R.energy f := by
  have ht := h.ticket X hf.gentleAt (lt_of_le_of_lt (h.mass hf) hx)
  rw [ht.surface Y hf.gentleAt.continuous (hf.nonneg.trans hy.le), h.light X hf hx hy, add_zero]

variable [B.R.NeutralTensor] [PriorAPI]
variable (X Y : Deck q) {a b : Pole T.K}

lemma TransitLaw.bill (h : TransitLaw T)
    (hf : GentleAt q f) (ha : Pole.Valid q a) (hb : Pole.Valid q b)
    (hu : 0 ≤ X.free a) (hv : 0 ≤ Y.free b) :
    rk (X.Z Y f a b) =
      rk ((X.resize (X.free a)).J (Y.resize (Y.free b)) f) :=
  ((h.remove X Y ha hb hu hv).some.only hf).rank

namespace TicketBook

variable (h : TicketBook R)
include h

lemma upper (hf : GentleAt q f)
    (hx : 0 ≤ X.w) (hy : 0 ≤ Y.w)
    (ha : Pole.Valid q a) (hb : Pole.Valid q b) :
    rk (X.Z Y f a b) ≤ max (X.free a - f.mass) 0 * max (Y.free b - f.moment) 0 := by
  by_cases hi : X.free a ≤ 0 ∨ Y.free b ≤ 0
  · rw [X.Z_bot Y hx hy ha hb hi, Sb.rk_bot]
    exact mul_nonneg (le_max_right ..) (le_max_right ..)
  · push Not at hi
    rw [h.toTransitLaw.bill X Y hf ha hb hi.1.le hi.2.le]
    exact Deck.J_upper _ _ hi.1.le hi.2.le hf.onLevel hf.continuous

lemma lower (hf : GentleAt q f)
    (ha : Pole.Valid q a) (hb : Pole.Valid q b)
    (hu : f.mass < X.free a) (hv : 0 ≤ Y.free b) :
    (X.free a - f.mass) * (Y.free b - f.moment) - R.energy f ≤ rk (X.Z Y f a b) := by
  rw [h.toTransitLaw.bill X Y hf ha hb (f.mass_nonneg.trans hu.le) hv]
  exact (h.ticket (X.resize _) hf hu).lower (Y.resize _) hf.continuous hv

lemma exact_cost {r} (hf : R.RatedAt q f r)
    (ha : Pole.Valid q a) (hb : Pole.Valid q b)
    (hu : r < X.free a) (hv : r < Y.free b) :
    rk (X.Z Y f a b) = (X.free a - f.mass) * (Y.free b - f.moment) - R.energy f := by
  rw [h.toTransitLaw.bill X Y hf.gentleAt ha hb (hf.nonneg.trans hu.le) (hf.nonneg.trans hv.le)]
  exact h.surface _ _ hf hu hv

/-- The paired-test diagonal displacement estimate used at
a fixed stage, for positive residual widths `a, b`. -/
lemma move {M : Pole T.K} (hM : Pole.Fits q M)
    {δ : ℝ} (hδ : 0 < δ) (hlarge : δ • Pole.pin T.K Pin.H ≤ M)
    (hwx : X.w = Pole.width M) (hwy : Y.w = Pole.width M)
    (ha : Pole.Fits q a) (hb : Pole.Fits q b)
    (ham : a ≤ M) (hbm : b ≤ M) (hab : a + b ≤ M)
    (ha' : 0 < Pole.width a) (hb' : 0 < Pole.width b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 (1 : TimeGroup q.G), ∀ g : Profile T.K,
      GentleAt q g → Function.support (drop q g) ⊆ V →
    ∀ᶠ c in 𝓝[>] (0 : ℝ≥0), ∀ t : ℝ, t ≤ (c • g).mass →
      gap (X.box Y (M - a) (M - b) ⊔
          X.box Y (M - t • Pole.pin T.K Pin.H) (M - (a + b))) (X.J Y (c • g)) ≤
        (c • g).mass * (Pole.width (a + b) + ε) := by
  let H := Pole.pin T.K Pin.H
  have hH : Pole.Valid q H := Pole.valid_pin_H
  have hx : 0 ≤ X.w := by
    rw [hwx]
    exact ha'.le.trans (Pole.width_mono ham)
  let d := min δ (ε / 2)
  have hd : 0 < d := lt_min hδ (half_pos hε)
  have hm : d • H ≤ M :=
    (smul_le_smul_of_nonneg_right (min_le_left ..) hH.nonneg).trans hlarge

  have hwidth : Pole.width (d • H) = d := by simp [H]
  have hp := hM.diff (hH.fits.smul d) hm
  obtain ⟨V, hV, hgap⟩ := h.joint (hM.diff ha ham) (hM.diff hb hbm) hp
    (hM.diff (ha.add hb) hab)
    (u := Pole.width M) (v := Pole.width M) (by simpa) (by simpa)
    (by rw [map_sub, hwidth]; linarith) (by rw [map_sub, map_add]; linarith)
    (ε / 2) (half_pos hε)
  refine ⟨V, hV, fun g hg hV ↦ ?_⟩
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ≥0), (c • g).mass < d := by
    simp only [Profile.mass_smul]
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (NNReal.continuous_coe.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  filter_upwards [hsmall, hgap g hg hV] with c hc k t ht
  have hi := smul_le_smul_of_nonneg_right (ht.trans hc.le) hH.nonneg
  have ie := X.prior_anti hx hp (hM.diff (hH.fits.smul t) (hi.trans hm)) (by gcongr)
  refine le_trans (gap_mono_left (sup_le_sup_left (Sb.tensor_mono ie le_rfl) _) _)
    ((k X Y hwx hwy).trans ?_)
  rw [inf_eq_right.mpr (show _ ≤ M - a + (M - b) by
      rw [show M - a + (M - b) = M + (M - (a+b)) by abel]
      gcongr
      exact sub_le_self _ (smul_nonneg hd.le hH.nonneg))]
  apply mul_le_mul_of_nonneg_left _ (Profile.mass_nonneg _)
  rw [map_add, map_sub, map_sub, hwidth]
  linarith [show d ≤ ε/2 from min_le_right ..]

end TicketBook
end OAI.NumberTheory.Langlands.BlochKato.TP
