module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.EndpointStable
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.RigidSupport
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Tree
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.SpectralAlgebra
import OAI.NumberTheory.Transcendence.Arith.Scl
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Can
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Saturation

/-!
# Localize a high seed's first factors

Re-split each distinct shared first factor, separately in each lane.
For estimates we can simply fix a sufficiently large, polynomial, fan
parameter; the width after this step only has to be polylog in multiplicity
(note we don't change the observable, whose width must remain polylog
in **precision**).
-/

noncomputable section

/-!
## Fan for re-splitting a seed's first packet

Its middle bin isolates the open sector containing the original angle.
This serves the same purpose as the fan in "Localizing the bits" (line 8317);
the two sector cuts suffice since we also cut first along the vertical.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector

open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- Fan with one middle sector. -/
def fan (I : ClockSector) : Fan 1 where
  x := EuclideanSpace.single 0 1
  y := EuclideanSpace.single 1 1
  x_ne_zero := by
    intro h
    simpa using congrArg (fun p : Plane ↦ p 0) h
  diff_ne r := by
    intro h
    simpa using congrArg (fun p : Plane ↦ p 1) h
  cut := ![I.lo, I.hi]
  mono i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [I.sep.le]

theorem mem_inside_fan_mid {I : ClockSector} {p : Plane} :
    p ∈ I.fan.inside (.mid 0) ↔ I.interior p := by
  by_cases h : 0 < p 0
  · simp [fan, Fan.inside, EuclideanSpace.inner_single_left, interior, h,
      lt_div_iff₀ h, div_lt_iff₀ h]
  · simp [fan, Fan.inside, EuclideanSpace.inner_single_left, interior, h]

end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockSector

/-!
## Separating anchor and output

Purely planar obstruction to a contribution from the discard pieces when re-splitting a
seed's bit packet, as in the argument immediately after (a:bitanchor). We measure separation
by a multiple of the linear functional `Iy.lo * s - r`, avoiding slope division in the
addition step.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple
open OAI.NumberTheory.Transcendence.Tensor

variable {q M : ℝ} {Ix Iy Iw : ClockSector}

theorem gap (t : ClockTriple q M Ix Iy Iw)
    (hq : 1 ≤ q) (hM : 1000 * q ≤ M)
    {a : ℝ} (ha : a ∈ Set.Icc Iw.lo Iw.hi) :
    500 ≤ M ^ 2 * (Iy.lo - a) := by
  have mp : 0 < M := by linarith
  have gp : 0 < Iy.lo - Ix.hi := lt_of_lt_of_le (by positivity) t.mg
  have h : (1 / (2 * q)) * (Iy.lo - Ix.hi) ≤ Iy.lo - a := by
    linarith [(div_le_iff₀ gp).mp (t.fw a ha).2]
  scl only [hq, hM, h, t.mg]

theorem small (h : Iy.MBound M) (hm : 1000 ≤ M) (A : Plane) :
    M ^ 2 * (Iy.lo * A 0 - A 1) ≤ 2 * (M ^ 10 * ‖A‖) := by
  have ha (i : Fin 2) : |A i| ≤ ‖A‖ := by
    simpa using PiLp.norm_apply_le A i
  have hy : |Iy.lo| ≤ M := abs_le.mpr ⟨h.1, Iy.sep.le.trans h.2⟩
  scl only [hm, norm_nonneg A, hy, ha 0, ha 1]

/-- An endpoint in the open sector cannot be the sum of a momentum of norm at most
`M ^ (-10)` (discarded piece) and one which either has comparably small norm or lies in
the anchor's open sector. -/
theorem separate (t : ClockTriple q M Ix Iy Iw)
    (hq : 1 ≤ q) (hM : 1000 * q ≤ M)
    {A B : Plane} (hA : M ^ 10 * ‖A‖ ≤ 1)
    (hB : ¬ Iy.interior B → M ^ 10 * ‖B‖ ≤ 1)
    (hs : 0.9 ≤ (A + B) 0) :
    ¬ Iw.interior (A + B) := by
  intro hi
  have m1 : 1000 ≤ M := by linarith
  have ha : M ^ 2 * (Iy.lo * A 0 - A 1) ≤ 2 := by
    linarith only [small t.My m1 A, hA]
  have hb : M ^ 2 * (Iy.lo * B 0 - B 1) ≤ 2 := by
    by_cases hy : Iy.interior B
    · have : Iy.lo * B 0 - B 1 ≤ 0 := sub_nonpos.mpr ((lt_div_iff₀ hy.1).mp hy.2.1).le
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) this).trans (by norm_num)
    · linarith only [small t.My m1 B, hB hy]
  have gap := t.gap hq hM (Set.Ioo_subset_Icc_self hi.2)
  have : 450 ≤ M ^ 2 * (Iy.lo * (A + B) 0 - (A + B) 1) := calc
    450 = 500 * (0.9 : ℝ) := by norm_num
    _ ≤ _ * _ := mul_le_mul gap hs (by norm_num) ((by norm_num : (0 : ℝ) ≤ 500).trans gap)
    _ = _ := by rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hi.1.ne']
  simp only [PiLp.add_apply] at this
  linarith only [ha, hb, this]

end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple

/-!
## Re-splitting preserves the seed's geometric payload

The localized first factor uses only the middle piece. This is safe because the product
of any discarded piece with the anchor has spectrum missing all endpoints, by separation
(`pass_mul_y`). Cf. (a:bitanchor).
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

open NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ}
variable {E : Type} {V : View Plane E} {o : Sig n E (𝓞 K)} {S : SeedBank K n E}

theorem pass_mul_y
    (h : S.Raw q m C V o) (hq : 1 ≤ (q : ℝ)) {x : E → 𝓞 K}
    {U : Cell} (hx : V.center.HoldsOn U x)
    (hw : ∀ p : Plane, S.M ^ 10 * ‖p‖ ≤ U.support p)
    {k : Type} [Field k] {A : SpectralAlgebra k m} {t : CoreTest K A E} (ht : t.Available V)
    (i : S.W) (j : Fin n) {P : Momentum} (hp : (S.Iw i).Endpoint P) :
    A.Pass m (t.eval (x * S.y i j)) P := by
  rw [map_mul]
  intro hprod
  obtain ⟨X, Y, _, _, hs, hx', hy, _⟩ := A.product hprod
  obtain ⟨p, r, hu, hv, hi⟩ := hs.realize
    (ht.eventually_support_le hx hx')
    (ht.eventually_support_le (h.holds_y i j) hy)
    ((S.Iw i).stable_endpoint.eventually hp)
  obtain ⟨⟨h₀, _⟩, hinter⟩ := ClockSector.endpoint_of.mp hi
  have h₁ : (3 : ℝ) / 4 ≤ 1 := by norm_num
  exact (h.sectors i).separate hq h.M_lower
    ((hw p).trans (hu.trans h₁))
    (fun no ↦ (h.y_wall i r no).trans (hv.trans h₁)) h₀ hinter

theorem raw_le_split (hM : 1 ≤ S.M) (hm : 1 ≤ (m : ℝ)) :
    S.M ^ 10 ≤ splitZ m S.M := by
  calc
    S.M ^ 10 ≤ S.M ^ 60 := pow_le_pow_right₀ hM (by decide)
    _ ≤ _ := pow_le_pow_left₀ (by linarith)
      (le_mul_of_one_le_left (by linarith) hm) _

/-- Convert a raw payload to a localized one by re-splitting its first packets. -/
theorem resplit (h : S.Raw q m C V o) (hq : 1 ≤ (q : ℝ)) (hm : 1 ≤ (m : ℝ))
    (U : S.X → Fan.Bin 1 → Cell)
    (hU : ∀ i b (p : Plane), p ∉ (S.Ix i).fan.inside b →
      splitZ m S.M * ‖p‖ ≤ (U i b).support p)
    (z : S.X → Fin n → Fan.Bin 1 → E → 𝓞 K)
    (sum : ∀ i j, ∑ b, z i j b = S.x i j)
    (holds : ∀ i j b, V.center.HoldsOn (S.Ux i ⊔ U i b : Cell) (z i j b))
    (width : ∀ i j b e, WidthLE (z i j b e) (Real.log m ^ C)) :
    ∃ S' : SeedBank K n E, S'.Valid q m C V o := by
  classical
  let c : Fan.Bin 1 := .mid 0
  -- Every discarded piece has large support everywhere.
  have large (i : S.X) (b) (hb : b ≠ c) (p : Plane) :
      S.M ^ 10 * ‖p‖ ≤ (S.Ux i ⊔ U i b : Cell).support p := by
    by_cases hi : (S.Ix i).interior p
    · have hc : p ∈ (S.Ix i).fan.inside c := ClockSector.mem_inside_fan_mid.mpr hi
      have hZ := raw_le_split (show 1 ≤ S.M by linarith [h.M_lower]) hm
      apply (mul_le_mul_of_nonneg_right hZ (norm_nonneg p)).trans
      apply (hU i b p ?_).trans (Cell.support_mono le_sup_right p)
      exact fun h' ↦ hb (Fan.unique _ h' (Fan.inside_subset_cover _ _ hc))
    · exact (h.x_wall i p hi).trans (Cell.support_mono le_sup_left p)
  -- Keep only the middle sector.
  let S' : SeedBank K n E :=
    { S with
      x i j := z i j c
      Ux i := S.Ux i ⊔ U i c }
  refine ⟨S', { h with
    width_x i j := width i j c
    holds_x i j := holds i j c
    x_wall i p hp := ?_
    agree := ?_ }⟩
  · exact (hU i c p (hp <| ClockSector.mem_inside_fan_mid.mp ·)).trans
      (Cell.support_mono le_sup_right p)
  · intro k _ A t ht i j P hp
    have hd : ∑ b ∈ Finset.univ.erase c, z (S.key i) j b = S.x (S.key i) j - z (S.key i) j c := by
      rw [← sum]
      exact Finset.sum_erase_eq_sub (Finset.mem_univ _)
    have hw :
        S'.w i j - S'.x (S'.key i) j * S'.y i j =
        (S.w i j - S.x (S.key i) j * S.y i j) +
          ∑ b ∈ Finset.univ.erase c, z (S.key i) j b * S.y i j := by
      rw [← Finset.sum_mul, hd, sub_mul, ← add_sub_assoc, sub_add_cancel]
    rw [hw, map_add, map_sum]
    refine (h.agree t ht i j P hp).add (A.pass_sum (fun b hb ↦ ?_))
    exact pass_mul_y h hq (holds _ j b) (large _ b (Finset.mem_erase.mp hb).1) ht i j hp

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

/-!
## Precision for re-splitting

Numerical bounds used to strengthen a high seed's wall.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

open Filter

/-- For large `m`, one can choose the parameter `B` for all the re-splits so as to have
small enough error after summing (`m ^ C` calls per lane), strong enough new walls, and
width bounds still polylogarithmic. -/
theorem eventually_settings (C : ℕ) (threshold : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      1 ≤ m ∧ 1 ≤ Real.log m ∧
      ∃ B : ℝ,
        1 ≤ B ∧ threshold ≤ B ∧
        ((m : ℝ) * (m : ℝ) ^ C) ^ 60 ≤ B ∧
        Real.log m ^ C ≤ B ∧
        Real.log m ^ C + 10000 * Real.log B ^ 2 ≤ Real.log m ^ (C + 5) ∧
        (m : ℝ) ^ C * (1 / B) ≤ 1 / (m : ℝ) ^ 100 := by
  generic_point m =>
    refine ⟨?_, ?_, (m : ℝ) ^ 100 * ((m : ℝ) * (m : ℝ) ^ C) ^ 60, ?_⟩
    · scl only
    · scl only
    · scl only

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

/-! ## Production of localized seeds -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Birth NumberField Primes

variable {K : Type} [Field K] [NumberField K] {n C : ℕ}

namespace SeedBank

/-- Do the re-splits and keep the right sectors. -/
theorem exists_split {S : State} {q m : ℕ}
    {o : Sig n S.E (𝓞 K)} {bank : SeedBank K n S.E}
    (h : bank.Raw q m C S.view o)
    (hq : 1 ≤ (q : ℝ)) (hm : 1 ≤ m) (hl : 1 ≤ Real.log m)
    {B : ℝ} (sp : Fan.Splitting K B) (hB : 1 ≤ B)
    (hz : ((m : ℝ) * (m : ℝ) ^ C) ^ 60 ≤ B) (hw : Real.log m ^ C ≤ B)
    (hc : Real.log m ^ C + 10000 * Real.log B ^ 2 ≤ Real.log m ^ (C + 5)) :
    ∃ (T : State) (f : Hom S T), Born f (n * ((m : ℝ) ^ C * (1 / B))) ∧
      ∃ b : SeedBank K n T.E, b.Valid q m (C + 5) T.view (fun i ↦ o i ∘ f) := by
  have hl0 : 0 ≤ Real.log m ^ C := pow_nonneg (by linarith) _
  -- Choose fan walls independent of lane.
  choose U wall split using
    fun i : bank.X ↦ sp.split (bank.Ix i).fan (by simpa using hB)
  obtain ⟨T, f, hf, z, hsplit⟩ := Can.pi fun k : bank.X × Fin n ↦
    split k.1 S _ _ hl0 hw (h.width_x k.1 k.2) (h.holds_x k.1 k.2)
  specialize hsplit T (.id T)
  refine ⟨T, f, hf.mono ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    rw [mul_comm _ (n : ℝ), mul_assoc]
    have hb : 0 < B := by linarith
    gcongr
    exact_mod_cast h.card_X
  have hr : (bank.pull f).Raw q m (C + 5) T.view (fun i ↦ o i ∘ f) :=
    (h.mono hm hl (Nat.le_add_right ..)).pull f.map
  apply resplit hr hq (by exact_mod_cast hm) U _ (fun i j b e ↦ z e (i, j) b)
  · intro i j
    funext e
    rw [Finset.sum_apply]
    exact (hsplit (i, j)).1 e
  · exact fun i j ↦ (hsplit (i, j)).2.1
  · exact fun i j b e ↦ ((hsplit (i, j)).2.2 e b).mono hc
  · intro i b p hp
    apply le_trans _ (wall i b p hp)
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hz) (norm_nonneg _)
    change ((m : ℝ) * bank.M) ^ 60 ≤ _
    have : 0 ≤ bank.M := by linarith [h.M_lower]
    gcongr
    exact h.M_upper

end SeedBank

variable {Q : DigitPrime K} {sa : ScaleParams}
variable {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)}

/-- Produce localized seeds from raw seeds. -/
public theorem CanRawSeed.toCanSeed [FiniteRead]
    (h : CanRawSeed Q sa H J) (split : Fan.SplittingThm) :
    CanSeed Q sa H J := by
  obtain ⟨C, h⟩ := h
  obtain ⟨threshold, hsp⟩ := split K
  refine ⟨C + 5, ?_⟩
  filter_upwards [h, Scale.tendsto_m.eventually (SeedBank.eventually_settings C threshold)]
    with s hs hsettings
  obtain ⟨hm, hl, B, hB, hB', hz, hw, hc, herr⟩ := hsettings
  intro d hd F hF
  filter_upwards [hs d hd F hF] with n hn
  obtain ⟨E, _, _, V, o, ho⟩ := hn
  let S : State := ⟨E, V⟩
  obtain ⟨bank, hb⟩ := ho.bank
  have hq : 1 ≤ (Q.q : ℝ) := by exact_mod_cast Q.prime_q.one_lt.le
  obtain ⟨T, f, hf, bank', hb'⟩ := SeedBank.exists_split (S := S) hb hq hm hl
    (hsp B hB') hB hz hw hc
  have he : n * ((s.m : ℝ) ^ C * (1 / B)) + n * (C / d.R) ≤ n * (↑(C + 5 : ℕ) / d.R) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc
      _ ≤ 1 / d.R + C / d.R := by
        gcongr
        exact herr.trans (one_div_le_one_div_of_le d.R_pos d.R_upper)
      _ ≤ _ := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ d.R_pos.le
        push_cast
        linarith only
  refine ⟨T.E, inferInstance, inferInstance, T.view, (fun i ↦ o i ∘ f), ?_⟩
  refine ⟨?_, ho.standalone.pull hf he, ?_, bank', hb'⟩
  · obtain ⟨b, hb⟩ := hf.nominal
    linarith only [he, ho.birth, (hb.interval H).2, (hb.interval J).1]
  · intro i e
    exact (ho.height i (f e)).mono (pow_le_pow_right₀ d.one_le_log_R (Nat.le_add_right ..))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
