module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ReceiveComponent
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CoordTheory
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
public import OAI.NumberTheory.BSD.RADCOM.C02.SepKeep
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Keep
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Compact
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ReceiverLimit
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LimitCoords
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.DeltaAPI
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ECost
import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.API
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.HeckeWeil.AR.Angle

/-!
# Receivers in the limit after restriction

This assembles `Receive` from the component receiver service.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C04.Lift
open OAI.NumberTheory.HeckeWeil AR Coh Sheet Filter Topology
open scoped ENNReal

/-! ## Pullback through trim -/

namespace Receiver

variable {L : Type*} [RankLat L] {h : L → ℝ≥0∞}
  {V : Coh} [V.Core] (r : Receiver V h)

section
variable {W : Coh} [W.Core] [W.Dense] [W.Trimmed]
  (F : Strong W V) [F.Trim]

lemma trim :
    ∃ q : Receiver W h, ∀ v w, F.Places v w → ∀ δ, r.Matches w δ → q.Matches v δ := by
  obtain ⟨A, a, e⟩ := F.liftBundle r.neutral.bundle
  choose! f reg eq using fun x (hx : V.Reg r.obj (r.cut x)) =>
    F.liftReg (e.symm ▸ hx : V.Reg (F.c.ob A) (r.cut x))
  have R {x} (hx : h x ≠ ⊤) := reg x (r.reg hx)
  have E {x} (hx : h x ≠ ⊤) := eq x (r.reg hx)
  have d : F.g.Dom (W.η.ob A) := by simp
  have U {x u} (hu : W.Reg A u) (he : F.g.cut u = r.cut x) : f x = u := by
    have hx : V.Reg r.obj (r.cut x) := by rw [← e, ← he]; exact F.reg hu
    exact (F.g.cut_inj d (reg x hx).le hu.le).mp ((eq x hx).trans he.symm)
  refine ⟨⟨A, F.neutral_of (e.symm ▸ r.neutral), ?_, f, @R, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← F.r, e, r.rank]
  · intro x hx
    rw [← F.deg (R hx), e, E hx]
    exact r.cost hx
  · intro x hx
    rw [← F.len_cut (R hx).le, E hx]
    exact r.len_cut hx
  · intro x y hx hy
    apply U ((R hx).inf (R hy))
    rw [F.g.cut_inf d (R hx).le (R hy).le, E hx, E hy, r.cut_sup hx hy]
  · intro x y hx hy
    apply U ((R hx).sup (R hy))
    rw [F.g.cut_sup, E hx, E hy, r.cut_inf hx hy]
  · apply U a.reg_full
    rw [F.g.cut_full d, ← F.eta_ob, e, r.cut_bot]
  · apply U a.reg_bot
    rw [F.g.cut_bot, r.cut_top]
  · intro v w p δ m t x y ht hx hy
    have lx := ((R hx).dom v).spec_le ht.le
    have ly := ((R hy).dom v).spec_le ht.le
    dsimp only
    rw [← F.charge (sup_le lx ly), F.c.cut_sup,
      p.spec_reg ht.le (R hx), p.spec_reg ht.le (R hy),
      e, E hx, E hy, ← p.weight]
    exact m ht hx hy

end

variable {W : Coh} [W.Coords] [W.Dense] [W.Trimmed]
  (F : Strong W V) [F.Trim]

lemma trim_tuned (δ : SectorData L) (S : V.Lit ⊤) (l : F.PreservesLit W.lit S)
    (m : ∀ p K s, r.Matches (S.sectorPlace s) (δ p K s)) :
    ∃ q : Receiver W h, q.InTune δ := by
  obtain ⟨q, hq⟩ := r.trim F
  refine ⟨q, fun p K s => ?_⟩
  have rel : F.Places (W.lit.sectorPlace s) (S.sectorPlace s) := by
    refine ⟨fun t => ?_⟩
    rw [W.lit.sectorPlace_line s le_top, S.sectorPlace_line s le_top]
    exact l.line (by simp)
  unfold MatchesPart
  dsimp only
  intro t x y ht hx hy
  rw [W.charge_part_sector ht.le s (q.reg hx) (q.reg hy), ← W.lit.sectorPlace_weight s le_top]
  exact hq _ _ rel _ (m p K s) ht hx hy

end Receiver

/-! ## Receiver on each restriction -/

section
variable {K : NF} {B : Arith.{1} (Tape.weight K)}
  {W : Coh} [W.Core] {L : W.Lit K}
  {Λ ε : ℝ} (hΛ : 0 < Λ) {C : B.L} (hc : 0 < len C)
  (ht : B.ht C ≤ ↑(ε * Λ * len C : ℝ))

include hΛ hc ht

lemma restrictedCost_le :
    B.restrictedCost Λ C ⊤ ≤ ENNReal.ofReal ε := by
  have he := WithTop.coe_le_coe.mp (show (↑(0:ℝ) : WithTop ℝ) ≤ _ from (B.ht_nonneg C).trans ht)
  unfold Arith.restrictedCost
  refine (mul_le_mul_right ((B.eht_le_ofReal C he).mpr ht) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq (congrArg _ ?_)
  field_simp

omit hΛ in
lemma restrictedRx (hs : W.Scaled) (recHere : ReceivesHere B Λ L) :
    ∃ r : RawRx W (Set.Iic C),
      r.Good (len C)⁻¹ (B.restrictedCost Λ C) ∧
      ∀ (p : Nat.Primes) (F : NF) (s : Sector F (some p)), F ≤ K →
        r.Matches (len C)⁻¹ (B.restrictedCost Λ C) (L.sectorPlace s)
          (B.restrictedDelta Λ C p F s) := by
  obtain ⟨q, hq⟩ := recHere
  have cf : rxCost B Λ C ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((B.eht_ne_top C).mpr
      (ne_top_of_le_ne_top WithTop.coe_ne_top ht))
  have g := q.good_restrict cf
  have r := inv_pos.mpr hc
  obtain ⟨A, -, -, a, -, rk, -⟩ := hs.exists_scale _ r
  have e (x : Set.Iic C) :
      B.restrictedCost Λ C x = ENNReal.ofReal (len C)⁻¹ * rxCost B Λ x := by
    rw [Arith.restrictedCost, rxCost, mul_inv_rev, ENNReal.ofReal_mul r.le, mul_assoc]
  refine ⟨_, g.scale a rk r e, fun p F s hf => ?_⟩
  exact g.matches_scale a rk r e (q.matches_restrict cf (hq p F s hf))

omit hc ht
variable {p : Nat.Primes} {F : NF} (s : Sector F (some p)) (hf : F ≤ K)
  {t : ℝ} (ht' : 0 < t)

include hf ht'

lemma restricted_bounds (x y : Set.Iic C) :
    B.restrictedDelta Λ C p F s t x y ∈ Set.Icc 0 (t * len x) := by
  refine ⟨div_nonneg (B.delta_nonneg ..) hΛ.le, (div_le_iff₀ hΛ).mpr ?_⟩
  rw [mul_comm _ Λ, ← mul_assoc]
  exact B.delta_le s hf (mul_nonneg hΛ.le ht'.le) x y

lemma restricted_lip (x y x' y' : Set.Iic C) :
    |B.restrictedDelta Λ C p F s t x y - B.restrictedDelta Λ C p F s t x' y'| ≤
      t * (dist x x' + dist y y') := by
  unfold Arith.restrictedDelta
  rw [← sub_div, abs_div, abs_of_pos hΛ, div_le_iff₀ hΛ, mul_comm _ Λ, ← mul_assoc]
  exact B.abs_delta_sub_le s hf (mul_nonneg hΛ.le ht'.le) x y x' y'

end

/-! ## Trimmed limit -/

section

variable {ι : Type} {U : Ultrafilter ι} [FreeUl U]
  {K : ι → NF} {B : ∀ i, Arith.{1} (Tape.weight (K i))} {Λ : ι → ℝ}
  [UPTheory] {W : ι → Coh} [∀ i, (W i).Core] {L : ∀ i, (W i).Lit (K i)}
  {V : Coh} [V.Core] (D : Limit U W V) {S : V.Lit ⊤}
  {Z : Coh} [Z.Coords] [Z.Dense] [Z.Trimmed] (F : Strong Z V) [F.Trim]

lemma receives_trim
    (hg : Ultra.Exhaust U (fun i => (K i : Ground)))
    (hΛ : ∀ᶠ i in U, 0 < Λ i) (scale : ∀ i, (W i).Scaled)
    (hr : ∀ i, 0 < Λ i → ReceivesHere (B i) (Λ i) (L i))
    (t : D.Twists L S) (p : F.PreservesLit Z.lit S) :
    Receives Z U B Λ where
  receiver C rk ε hε ht R _ d hd := by
    choose! r g m using fun i (hi : 0 < Λ i) (hc : 0 < len (C i))
      (h : (B i).ht (C i) ≤ ↑(ε i * Λ i * len (C i) : ℝ)) =>
      restrictedRx hc h (scale i) (hr i hi)
    have s : RawRx.Series d r (fun i => (B i).restrictedCost (Λ i) (C i)) := by
      refine ⟨hd, ?_, .of_forall fun i x y => ?_, .of_forall fun i => ?_, ?_⟩
      · filter_upwards [hΛ, rk, ht] with i hi hc h using g i hi hc h
      · unfold Arith.restrictedCost
        rw [← mul_add, ← mul_add]
        exact mul_le_mul_right ((B i).eht_submod x y) _
      · simp [Arith.restrictedCost, Arith.eht_bot]
      · have h := ENNReal.tendsto_ofReal hε
        rw [ENNReal.ofReal_zero] at h
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
          (.of_forall fun _ => zero_le) ?_
        filter_upwards [hΛ, rk, ht] with i hi hc ht using restrictedCost_le hi hc ht
    obtain ⟨q, hq⟩ := s.receiver D
    refine q.trim_tuned F _ S p (fun v E z => ?_)
    have high : ∀ᶠ i in U, E ≤ K i := by simpa using hg E
    apply hq _ _ (t.sectorPlace hg z) (fun i => (B i).restrictedDelta (Λ i) (C i) v E z)
    · filter_upwards [hΛ, rk, ht, high] with i hi hc h hk using m i hi hc h v E z hk
    · intro τ hτ x y
      apply d.tendsto_delta
      · filter_upwards [hΛ, high] with i hi hk using restricted_bounds hi z hk hτ
      · filter_upwards [hΛ, high] with i hi hk using restricted_lip hi z hk hτ

end

public theorem receive_service [ReceiveComponent] [CoordTheory] [TrimTheory]
    [UPTheory] [Limit.Theory.{0}] [Sep.LimitKeep.{0}]
    [BookData.Compact.{0}] [BookData.Keep] : Receive where
  receive U _ D₀ K hK T href hprod hpaged Λ hΛ := by
    let l i := if 0 < Λ i then Λ i else 1
    have pos i : 0 < l i := by
      unfold l
      split
      · assumption
      · exact zero_lt_one
    choose W core lin L scale book sep rx using fun i =>
      ReceiveComponent.receive D₀ (K i) (T i) (href i) (hprod i) (hpaged i) (l i) (pos i)
    obtain ⟨V, _, ⟨D⟩⟩ := Limit.Theory.exists_limit U W
    have hg : Ultra.Exhaust U (fun i => (K i : Ground)) :=
      fun E => by simpa using hK.eventually (eventually_ge_atTop E)
    obtain ⟨Z, c, _, _, F, S, ready, _, t, p⟩ := inner_trim D scale book sep hg L
    refine ⟨Z, c, ready, fun A => receives_trim D F hg hΛ scale (fun i hi => ?_) t p⟩
    simpa only [l, ite_eq_left hi] using rx i (A i)

end OAI.NumberTheory.BSD.RADCOM.C04.Lift
