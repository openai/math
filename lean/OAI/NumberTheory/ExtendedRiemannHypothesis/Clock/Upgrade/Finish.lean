module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitCircuit
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Statement
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobSuccess
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Contract

import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Merge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Saturation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Can
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Ops
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Basic

/-!
# Upgrading seeds in an extended tensor context

Use `Can` to run all the jobs. Nominal pricing ensures an error small enough to maintain
the birth and standalone saturation estimates. With the packet corrections this gives
a full digit jointly satisfying the tag, peel, width and pricing properties.

Here we abstract over the job theorem (one job!) and bit theorem; only their
interfaces matter.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {F : Profile} {C n : ℕ}

/-- Full digit exists (in a single instance). -/
def HasDigit (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (F : Profile) (n : ℕ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
    (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
    FullDigit Q H J C d F V lows o z

variable {s : Scale Q.q sa}

namespace Batch

variable (b : Batch Q s C n)

/-- Construct the corrections in all lanes. -/
lemma can (jobs : JobConclusion K b.p)
    (d : Digit s) (hd : ¬ d.low) :
    Can b.start (n * (1 / d.R)) fun T f (x : T.E → b.bank.W → Fin n → 𝓞 K) =>
      ∀ a j, Correct Q d b.sz.B T.view (b.lows f)
        (b.bank.w a j ∘ b.back f) (fun e => x e a j) := by
  have lane (a : b.bank.W) (j : Fin n) :
      Can b.start (∑ _k : b.bits.Bit, b.p.tol) fun T f =>
        Correct Q d b.sz.B T.view (b.lows f) (b.bank.w a j ∘ b.back f) := by
    have hη : 0 ≤ b.η := mul_nonneg (Nat.cast_nonneg _) Q.c_pos.le
    have hbits := Can.pi fun k => jobs _ b.η hη b.bits.eta_le b.start
      (b.job a j k) (b.held a j k) (b.small a j k)
    exact hbits.map (fun _ => b.combine d) (fun _ => b.correct d hd a j)
  refine (Can.pi fun a => Can.pi (lane a)).mono ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact b.sz.total_error _ _ d n _ _ b.valid.card_W b.bits.card_le

lemma budget (C : ℕ) (d : Digit s) (n : ℕ) :
    n * (1 / d.R) + n * (C / d.R) ≤ n * (D C / d.R) := by
  rw [← mul_add, ← add_div]
  have := d.R_pos
  gcongr
  exact_mod_cast show 1 + C ≤ D C by unfold D; omega

/-- The extra destinations for reading the lows, as a view. -/
noncomputable def reads : View Plane b.start.E :=
  View.join (fun i => View.copy (b.bits.low i).dest (b.bits.low i).res)

lemma birth
    (d : Digit s)
    (birth₀ : H.center b.base.view ≤ J.center b.base.view + n * (C / d.R))
    {T : State} {f : Hom b.start T} (hf : Born f (n * (1 / d.R))) :
    H.center T.view + charge (b.lows f) ≤
      J.center (T.view.withLows (b.lows f)) + n * (D C / d.R) := by
  have start : H.center b.start.view + charge (b.lows f) ≤
      J.center (b.start.view.withLows b.bits.low) + n * (C / d.R) := by
    change H.center (b.base.view.prod b.bits.fresh) + charge b.bits.low ≤ _
    rw [b.bits.withLows_eq, H.center_prod, J.center_prod, b.bits.price H J]
    linarith only [birth₀]
  obtain ⟨c, hc⟩ := hf.nominal
  have more :
      c ≤ J.center (T.view.withLows (b.lows f)) -
        J.center (b.start.view.withLows b.bits.low) :=
    (hc.interval_more b.reads J).1
  linarith only [start, more, (hc.interval H).2, budget C d n]

/-- The finite upgrade from a batch, given the job theorem. -/
lemma finish [FiniteRead] (jobs : JobConclusion K b.p)
    (d : Digit s) (hd : ¬ d.low) (hF : ApertureProfile F)
    (height : ∀ i e, WidthLE (b.o i e) ((Real.log d.R) ^ C))
    (birth₀ : H.center b.base.view ≤ J.center b.base.view + n * (C / d.R))
    (sat₀ : Saturation Q J C d F b.base.view b.o) :
    HasDigit Q H J (D C) d F n := by
  obtain ⟨T, f, hf, x, hx⟩ := b.can jobs d hd
  refine ⟨T.E, inferInstance, inferInstance, _, inferInstance, T.view, b.lows f,
    fun i => b.o i ∘ b.back f, ?_⟩
  have base_le : b.base.center.comap (b.back f) ≤ T.center :=
    fun _ _ _ h => ⟨b.base_le f h, fun hs => congrArg (b.back f) (h.2 hs)⟩
  refine merge b.sz d hd hF (fun i e => height i _) _
    (b.valid.pull base_le)
    (fun a j e => x e a j)
    (hx T (.id T))
    (b.bits.lowOK.pull (f := f) (fun _ _ _ h => (f.map h).1))
    (b.birth d birth₀ hf) ?_
  -- Standalone saturation: pass to product and then pull across the job constructions.
  -- The estimate via birth error still works in presence of the low residue copies.
  have sat : Saturation Q J C d F (b.start.view.withLows b.bits.low)
      (fun i => b.o i ∘ Prod.fst) := by
    rw [b.bits.withLows_eq]
    exact le_trans sat₀ (J.readCost_prod_fst b.base.view b.bits.freshPlus _ _).ge
  have := Saturation.pull (f := f.more b.reads) (hf.more b.reads) sat (budget C d n)
  exact this

end Batch

lemma HasDigit.mono {C' : ℕ} {d : Digit s}
    (h : HasDigit Q H J C d F n) (le : C ≤ C') : HasDigit Q H J C' d F n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hd⟩ := h
  exact ⟨_, inferInstance, inferInstance, _, inferInstance, _, _, _, _, hd.mono le⟩

/-- Except for up to two indices per momentum, there's a high wall. This is how
we feed the bounded-overlap condition to the bit decomposition theorem. -/
lemma walls {E : Type} {bank : SeedBank K n E} {V : View Plane E} {o : Sig n E (𝓞 K)}
    {q m : ℕ} {Z : ℝ}
    (h : bank.ValidAt q m C Z V o) (P : Plane) :
    ∃ t : Finset bank.X, t.card ≤ 2 ∧ ∀ a ∉ t, Z * ‖P‖ ≤ (bank.Ux a).support P := by
  classical
  refine ⟨Finset.univ.filter (fun a => (bank.Ix a).interior P), ?_, ?_⟩
  · simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using h.overlap P
  · exact fun a ha => h.x_wall a P (by simpa using ha)

/-- From high seeds to full digits. -/
public theorem digit [FiniteRead] (bits : BitsThm) (jobs : JobThm)
    (hq : 1000000 ≤ Q.q)
    (lo : CanLowDigit Q sa H J) (seeds : CanSeed Q sa H J) :
    HasDigitCircuits Q sa H J := by
  obtain ⟨B₁, bit⟩ := bits K Q
  obtain ⟨B₂, job⟩ := jobs K
  obtain ⟨L, hL⟩ := lo
  obtain ⟨C, hC⟩ := seeds
  refine ⟨max L (D C), ?_⟩
  filter_upwards [hL, hC, eventually_size Q hq sa C (max B₁ B₂)]
    with s lows highs sz0
  obtain ⟨sz, large⟩ := sz0
  obtain ⟨lb₁, lb₂⟩ := max_le_iff.mp large
  intro d F hF
  change ∀ᶠ n in Filter.atTop, HasDigit Q H J (max L (D C)) d F n
  by_cases hd : d.low
  · exact (lows d F hd hF).mono fun _ h => HasDigit.mono h (le_max_left _ _)
  refine (highs d hd F hF).mono fun n seed => HasDigit.mono ?_ (le_max_right _ _)
  obtain ⟨E, _, _, V, o, seed⟩ := seed
  obtain ⟨bank, valid⟩ := seed.bank
  -- Choose clock parameters, instantiate the bit theorem.
  let p := sz.params valid.M_lower valid.M_upper
  have small : p.B ^ 500 ≤ s.b := by
    rw [show p.B = sz.B from rfl]
    exact sz.B_small
  obtain ⟨bits⟩ := bit p lb₁ rfl C s.b small s.b_le_m valid.M_upper
    E V n bank.X valid.card_X bank.x bank.Ux
    (fun a j e => (valid.width_x a j e).mono sz.width_le)
    valid.holds_x (walls valid)
  let b : Batch Q s C n := ⟨sz, State.mk E V, bank, o, valid, bits⟩
  exact b.finish (job p lb₂) d hd hF seed.height seed.birth seed.standalone

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
