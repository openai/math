module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Balance
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Paper IV RC — maneuver

Transaction lemma: one combined K request both repairs a charge and
changes pin anchor.

Two passes. First enter the station with (i) a cheap enough bill and
(ii) a good enough anchor clip. Hold that clip — rigid booking — and
immediately add the bill item for minus chamber emission. We have
entered with enough headroom that this also doesn't rock our booking.

Now continue, able to keep gaining a factor while keeping the anchor
and tied minus packets, though by now we could no longer afford
to change the anchor. Our split estimates here importantly don't
require eligibility of the **whole column segment in booking**,
only of its endpoints.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField HarmonicTransfer Ports TwoRegionControl Repinning Set
open scoped FastCol

open Coupon

/-! ## Port-only bills

Reuse the Cleat calculus of charges: embed by zero diagnostic bill
and project by ignoring the diagnostic; reuse support and pin laws. -/

section

variable [Scale] [Params] {d : Dial} {a b : Pair} {x y : Pack} {A B : ℝ}

private lemma Tender.mono (h : Tender d a A) (w : A ≤ B) : Tender d a B :=
  ⟨h.h.mono w, h.j.mono w, h.mute, h.trimH, h.trimJ⟩

private lemma Change.mono (h : Change d x A) (w : A ≤ B) : Change d x B :=
  ⟨h.price.mono w, h.pin, h.support⟩

variable [Return.Baseline]

lemma Tender.cash (h : Tender d a A) : Cash d (cash a) A :=
  ⟨Prod.ext h.trimH (Prod.ext h.trimJ Clip.trim_zero), h.h, h.j, h.mute, .zero h.h.nonneg⟩

private lemma tender {b : Bill} (h : Charge d b A B) : Tender d (funds b) A :=
  ⟨h.h, h.j, h.mute, congrArg Prod.fst h.trim, congrArg (fun z => z.2.1) h.trim⟩

private lemma fee_change {P} (h : Fee d x P A B) (pin : Pin d x) : Change d x A :=
  ⟨tender h.bill, pin, h.r.repin⟩

private lemma Tender.smul (h : Tender d a A) (s : 𝓡) : Tender d (s • a) (‖s‖ * A) :=
  tender (h.cash.smul s)

private lemma Change.smul (h : Change d x A) (s : 𝓡) : Change d (s • x) (‖s‖ * A) :=
  ⟨h.price.smul s, h.pin.smul s, h.support.smul s⟩

variable [FarApart]

private lemma Tender.add (h : Tender d a A) (k : Tender d b B) (hd : d.OK) :
    Tender d (a + b) (max A B) :=
  tender (h.cash.add k.cash hd)

private lemma Change.add (h : Change d x A) (k : Change d y B) (hd : d.OK) :
    Change d (x + y) (max A B) :=
  ⟨h.price.add k.price hd, h.pin.add k.pin, h.support.add k.support⟩

end

/-! ## Stability under a step: the aperture law -/

theorem pillarStep : WStep (FarApart Voucher) (: Pillar) := by
  filter_upwards
  intros
  have hd := Voucher.dial_ok
  have nominal := fee_change Voucher.resident.cheap Voucher.resident.balanced.pin
  have column (c : Code) : Change dial (bid c) (tier 990) := by
    obtain ⟨_, -, h⟩ := Voucher.redeems c
    exact (fee_change (Voucher.fee c) h.pin).mono (by trop)
  refine ⟨hd, Voucher.pin, ?_, column, ?_, ?_⟩
  · rw [Stamp, sub_self]
    exact ⟨tender (Cash.zero (by trop)), .zero, .zero⟩
  · intro x hx
    rw [← sub_add_cancel x ideal]
    exact (Change.add hx nominal hd).mono (by trop)
  · intro x s c hx hs
    rw [Stamp, add_sub_right_comm]
    exact (Change.add hx ((column c).smul s) hd).mono (by trop [hs])

/-! ## Extended bills -/

section

variable [Scale] [Params]

private lemma Agrees.refl (a : Pair) : Agrees a a := ⟨eqOn_refl .., eqOn_refl ..⟩

private lemma Agrees.trans {a b c : Pair} (h : Agrees a b) (h' : Agrees b c) : Agrees a c :=
  ⟨h.left.trans h'.left, h.right.trans h'.right⟩

private lemma Agrees.add {a b c d : Pair} (h : Agrees a b) (h' : Agrees c d) :
    Agrees (a + c) (b + d) :=
  ⟨fun _ ht => congrArg₂ (· + ·) (h.left ht) (h'.left ht),
    fun _ ht => congrArg₂ (· + ·) (h.right ht) (h'.right ht)⟩

variable [Coupon]

private lemma Agrees.cost {a b : Pair} {A : ℝ} (h : Agrees a b) (hb : Cost b A) : Cost a A := by
  rcases hb with ⟨e, he, he'⟩
  exact ⟨e, h.trans he, he'⟩

private lemma Cost.mono {a : Pair} {A A' : ℝ} (h : Cost a A) (hA : A ≤ A') : Cost a A' := by
  rcases h with ⟨e, he, he'⟩
  exact ⟨e, he, he'.mono hA⟩

variable [Return.Baseline] [FarApart]

private lemma Cost.add {a b : Pair} {A B : ℝ} (ha : Cost a A) (hb : Cost b B) (hd : dial.OK) :
    Cost (a + b) (max A B) := by
  rcases ha with ⟨e, he, he'⟩
  rcases hb with ⟨f, hf, hf'⟩
  exact ⟨e + f, he.add hf, he'.add hf' hd⟩

end

/-! ## Stop at a crossing -/

/-- Factor we gain per pitch. -/
private abbrev gain [Params] := (tier 544.5)⁻¹

/-- Finite stepping suffices: stay within the upper bound while paying less
by a fixed factor per step; extract `Done` on the target crossing step. -/
private lemma finish [Params] {P : ℝ → Prop} {cap target : ℝ} {Done : Prop}
    (pos : 0 < target) (below : target ≤ cap) (start : P cap)
    (step : ∀ δ, target ≤ δ → δ ≤ cap → P δ →
      P (gain * δ) ∧ (gain * δ < target → Done)) :
    Done := by
  by_contra h
  have hp : 0 < gain := (inv_pos.mpr (Real.exp_pos _))
  have ho : gain < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (Params.B_pos ..))
  have hc := pos.trans_le below
  have loop (n : ℕ) : target ≤ gain ^ n * cap ∧ P (gain ^ n * cap) := by
    induction n with
    | zero => simpa using And.intro below start
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      obtain ⟨ok, stop⟩ := step _ ih.1
        (mul_le_of_le_one_left hc.le (pow_le_one₀ hp.le ho.le)) ih.2
      exact ⟨not_lt.mp fun low => h (stop low), ok⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos pos hc) ho
  exact (loop n).1.not_gt ((lt_div_iff₀ hc).mp hn)

/-! ## Ledger increment identity

With a successful normalized redemption on an extension of the old errors,
the new errors on checked times are just the column test errors
(if some extra contribution is held fixed). The new diagnostic
is the old one plus column prediction plus column test error. -/

section

wvariable Coins Return.Baseline Repinning.Base MainWind
variable [HarmCol]

private lemma due_shift (x : Address) (c : Code) {e : Pair} {s : 𝓡}
    (hs : s ≠ 0)
    (pay : request (bid c) = emit (estimate c) + cash (s⁻¹ • e)) :
    due (shift x c s) = due x - cash e + movement x c s := by
  have hcash : s • cash (s⁻¹ • e) = cash e := by
    have h : cash (s⁻¹ • e) = s⁻¹ • cash e := Prod.ext rfl (Prod.ext rfl (smul_zero _).symm)
    rw [h, smul_inv_smul₀ hs]
  have hpack : (shift x c s).1 = x.1 + s • bid c := rfl
  unfold due movement
  rw [hpack, request_add, request_smul, pay, smul_add, hcash]
  abel

private lemma book_shift (x : Address) (c : Code) {n e : Pair} {s : 𝓡}
    (hs : s ≠ 0)
    (pay : request (bid c) = emit (estimate c) + cash (s⁻¹ • e))
    (he : Agrees (balance x + n) e) :
    Agrees (balance (shift x c s) + n) (funds (movement x c s)) ∧
      readout (shift x c s) - readout x =
        (movement x c s).2.2 + s • (bid c).clip := by
  rw [readout, readout, balance, due_shift x c hs pay]
  constructor
  · let b := funds (movement x c s)
    change Agrees (balance x - e + b + n) b
    rw [show balance x - e + b + n = balance x + n + (b - e) by abel]
    simpa [add_comm e] using he.add (Agrees.refl (b - e))
  · change ((due x).2.2 - 0 + (movement x c s).2.2 + (x.1.clip + s • (bid c).clip))
      - ((due x).2.2 + x.1.clip) = _
    abel

end

/-! ## Transaction -/

section

wvariable FarApart Voucher Pillar Control

section
wvariable SmallCoins
variable [HarmCol]

/-- The combined pitch.

An arbitrary extra bill item `n` can be held fixed during the pitch.
We track not just affordability of the new bill but also how much
the diagnostic moved. If changing anchor we need sufficient stepping
budget for the repin; if keeping anchor we can step arbitrarily finely. -/
private lemma pitch {x : Address} {d d' : Clip} {n : Pair} {δ : ℝ}
    (ready : Ready x) (pin : x.1.r = Base.repin d)
    (ha : d' = d ∨
      Fit d ∧ Fit d' ∧ parkLimit ≤ δ ∧ Repinning.Small (d' - d) (toll * δ))
    (pos : 0 < δ) (top : δ ≤ first)
    (bill : Cost (balance x + n) δ) :
    ∃ y : Address, Ready y ∧ y.1.r = Base.repin d' ∧
      Repinning.Small (readout y - readout x) (tier 544 * δ) ∧
      Cost (balance y + n) (gain * δ) := by
  -- Normalize to a unit bill.
  obtain ⟨s, hs⟩ : ∃ s : 𝓡, ‖s‖ = δ := ⟨cpowN (Real.log δ), by
    rw [norm_cpowN, Real.exp_log pos]⟩
  subst δ
  have nz := norm_pos_iff.mp pos
  obtain ⟨e, he, he'⟩ := bill
  have hr : Adjust (reset d d' s) := by
    rcases ha with rfl | ⟨h, h', h₀, h₁⟩
    · rw [reset, sub_self, smul_zero]; exact Adjust.zero
    exact Adjust.move h h' h₀ h₁

  have hcash : Tender dial (s⁻¹ • e) 1 := (he'.smul s⁻¹).mono (by trop [pos])
  obtain ⟨c, hc, pay⟩ := Voucher.pay hr hcash
  -- Now go the whole step in that column direction.
  have act := ready.extend c top
  have loss := Control.move c ready top
  obtain ⟨reserve, diag⟩ := book_shift x c nz pay.request_eq he
  refine ⟨shift x c s, act, ?_, ?_, reserve.cost (loss.cost.mono (by trop))⟩
  · change x.1.r + s • (bid c).r = _
    rw [pin, hc, reset, smul_inv_smul₀ nz]; abel
  · rw [diag]
    exact (loss.small.add ((Voucher.fee c).bill.small.smul s)).mono (by trop)

end

/-! ## Changing-anchor phase -/

/-- Invariant for first maneuver. -/
private def Adrift (δ : ℝ) : Prop :=
  ∃ x d, Held x d (toll * δ) ∧ Cost (balance x) δ

private lemma entry : Adrift first := by
  have hb : Loss (due origin) first := by
    unfold due
    have hp : origin.1 = ideal := rfl
    rw [hp, Voucher.resident.balanced.request_eq,
      sub_sub_sub_cancel_right]
    exact Control.start
  refine ⟨origin, ideal.clip, ⟨Ready.start, ?_, Voucher.resident.pinned, ?_⟩, hb.cost⟩
  · exact Voucher.resident.cheap.bill.small.mono (by trop)
  · have hr : readout origin - ideal.clip = (due origin).2.2 := add_sub_cancel_right _ _
    rw [hr]
    exact hb.small.mono (by trop)

wvariable SmallCoins
variable [HarmCol]

/-- Re-anchor at the current readout, while improving the bill
so the anchor keeps up with the new readout. -/
private lemma adjust {δ} (pos : parkLimit ≤ δ) (top : δ ≤ first) {x d}
    (held : Held x d (toll * δ)) (bill : Cost (balance x) δ) :
    ∃ y, Held y (readout x) (toll * (gain * δ)) ∧ Cost (balance y) (gain * δ) := by
  have ok : Fit (readout x) := by
    rw [← sub_add_cancel (readout x) d]
    exact (held.drift.add held.fit).mono (by trop [top])
  obtain ⟨y, ready, pin, diag, cheap⟩ := pitch (n := 0) held.ready held.anchor
    (.inr ⟨held.fit, ok, pos, held.drift⟩) (by trop [pos]) top (by simpa)
  refine ⟨y, ⟨ready, ok, pin, ?_⟩, by simpa using cheap⟩
  -- New drift affordable, thanks to the strict diagnostic saving.
  exact diag.mono (by trop [pos])

private lemma settle : ∃ _ : Evening, Sunset := by
  apply finish (target := parkLimit) (by trop) (by trop) entry
  rintro δ low top ⟨x, d, held, bill⟩
  obtain ⟨y, hy, cheap⟩ := adjust low top held bill
  refine ⟨⟨_, _, hy, cheap⟩, fun crossed => ?_⟩
  -- Crossing step: old ticket for playback of stored clip,
  -- new ticket for continuing at the same booking.
  let : Evening := ⟨readout x⟩
  have released : Bookable y :=
    { hy with drift := hy.drift.mono (by trop [crossed]) }
  exact ⟨inferInstance, ⟨x, held.ready, rfl⟩, y, released, cheap.mono crossed.le⟩

/-! ## Fixed-anchor phase -/

wvariable Renewal

/-- Invariant for second maneuver. -/
private def Steady (δ : ℝ) : Prop :=
  ∃ x, Bookable x ∧ Cost (account x) δ

private lemma clear (δ : ℝ) (pos : finalBill ≤ δ) (top : δ ≤ secondRate) :
    Steady δ → Steady (gain * δ) := by
  rintro ⟨x, held, bill⟩
  obtain ⟨y, ready, pin, diag, cheap⟩ := pitch held.ready held.anchor (.inl rfl)
    (by trop [pos]) (by trop [top]) bill
  -- Crucially we certify booking from Main alone.
  have released : Bookable y := by
    refine ⟨ready, held.fit, pin, ?_⟩
    rw [← sub_add_sub_cancel (readout y) (readout x) _]
    exact (diag.add held.drift).mono (by trop [top])
  refine ⟨y, released, ?_⟩
  -- Only now compare the Minus errors.
  have refresh := Renewal.move held released (by trop [pos]) diag
  rw [show account y = balance y + extra x + (extra y - extra x) by unfold account; abel]
  exact (cheap.add refresh Voucher.dial_ok).mono (by trop [pos])

wvariable Sunset

private lemma fixed : ∃ _ : Home, Daybreak := by
  have ok : Steady secondRate := by
    obtain ⟨x, h, bill⟩ := Sunset.launch
    exact ⟨x, h, (bill.add (Renewal.abs h) Voucher.dial_ok).mono (by trop)⟩
  apply finish (target := finalBill) (by trop) (by trop) ok
  intro δ low top h
  have next := clear δ low top h
  refine ⟨next, fun crossed => ?_⟩
  obtain ⟨x, h, bill⟩ := next
  let : Home := ⟨x⟩
  exact ⟨inferInstance, h, bill.mono crossed.le⟩

end

/-! ## The two-step choice -/

theorem park [HarmCol] :
    WStep (FarApart Voucher Pillar Control SmallCoins) (Evening : Sunset) := by
  filter_upwards
  intros
  exact settle

theorem drive [HarmCol] :
    WStep (FarApart Voucher Pillar Control SmallCoins Renewal Sunset) (Home : Daybreak) := by
  filter_upwards
  intros
  exact fixed

theorem deriveReady : WStep (Daybreak) (: HomeReady) := by
  filter_upwards
  intros
  exact ⟨Daybreak.held.ready⟩

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
