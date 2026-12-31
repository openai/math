module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.TreeAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Forest.Payload
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Tax
import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Fare
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.Angles

/-!
# Seeing the forest

Attach an exhibit with the two kinds of readings. In particular we
construct fat portraits: row taxes are paid via solution pressure,
while prefix taxes are paid by the cost bound for cutting.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Forest

open Gait Studio

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment} {J : Type} [Fintype J]
  {d : Desk K} {B : Braid D dye} {T : TanShift D.E} {r : Echo.Radar K J}
  {S : Finset (Place ℚ)}

variable (F : Forest d B T r S) {v u p : Pin}

def M : ℝ := F.k * F.V

def showpiece : Exhibit F.flight where
  row := F.rowReel
  leg := F.rowEval
  K := F.k
  M := F.M
  m := mass (F.M * d.S.card) F.M
  t := tax
  wr _ n := Amp.w n

open Filter Amp
open scoped NNReal ENNReal


private theorem fare_mk {E : Point} {X Y : Type} [AddCommGroup X] [Module E.R X]
    [AddCommGroup Y] [Module E.R Y] (A : ACloud E Y) (f : X →ₗ[E.R] Y)
    {s : Set X} {r : ℝ≥0} {c : ℝ}
    (nonneg : 0 ≤ c) (h : ∀ x ∈ s, A.fee (f x) r ≤ .ofReal c) :
    Fare E s (f ⁻¹' A.ball r) c := by
  have eqm := E.equivar_linearMap f
  refine Fare.mk nonneg ⟨Y, inferInstance, A.stone, f, eqm, _, A.compact r, rfl⟩ ?_
  refine E.h_le.mpr fun x hx => ?_
  have e : {m : E.M | m • x ∈ f ⁻¹' A.ball r} =
      {m | m • f x ∈ A.ball r} :=
    Set.ext fun m => show f (m • x) ∈ A.ball r ↔ m • f x ∈ A.ball r by rw [eqm]
  rw [e]
  exact h x hx

theorem origin : 0 < span 0 := by simp

abbrev rowCloud (i k) := F.stock (F.row i k 0)

theorem row_unit (i k) {z} (hz : z ∈ F.ball 0 1) :
    F.rowEval i k 0 z ∈ (F.rowCloud i k).ball (w k) := by
  have b := (F.ball_rows origin z 1).mp hz i k
  change F.rowEval i k 0 z ∈ (F.rowCloud i k).ball (1 * (w k : ℝ)).toNNReal at b
  rwa [one_mul, Real.toNNReal_coe] at b

private theorem row_fares (p : ℕ) :
    ∀ᶠ s : ℝ in atTop, ∀ i k, Fare T.target (F.ball 0 1)
      (F.rowEval i k 0 ⁻¹' (F.rowCloud i k).ball (s * w k / rowTax k ^ p).toNNReal)
      (2 * days k / rowTax k) := by
  refine eventually_all.mpr fun i => ?_
  have press := (F.result (F.plays origin)).pressure (η := 0.06) (by norm_num) F.many
    (1 : ℝ).toNNReal (F.eye i) (F.mem i)
  filter_upwards [slackRow p press] with s hs
  intro k
  rw [row_ratio, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  let f : F.sol 0 →ₗ[T.target.R] F.Pack (F.row i k 0) := F.rowEval i k 0
  refine fare_mk (F.rowCloud i k) f (by positivity) (fun z hz => ?_)
  rcases hs k with h|⟨pressure,h⟩
  · refine ((F.rowCloud i k).fee_anti _ h).trans ?_
    have b : f z ∈ (F.rowCloud i k).ball (w k) := F.row_unit i k hz
    rw [(F.rowCloud i k).fee_free b]
    exact bot_le
  · have d : (.ofReal ((2 : ℝ)^k)⁻¹ : ℝ≥0∞) = Concerto.debit k := by
      rw [Concerto.debit, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [d]
    exact ((F.rowCloud i k).fee_anti _ h).trans
      (pressure z.val ((F.ball_hall origin z 1).mp hz))

private theorem look_fee (i) {n : ℝ} {k} (nn : 0 ≤ n) (le : n ≤ days k)
    {H : ℝ} (high : 2 ≤ H) {z} (hz : z ∈ F.ball 0 1) (j) :
    (B.cloud T (F.beam i n 0)).fee (F.look 0 i n z j)
      (H ^ B.loudness * (B.loudness * w k)).toNNReal ≤
        .ofReal (B.loudness * (n * F.V) / H) := by
  rw [F.look_eq origin i nn le, ← (F.spins_beam i nn).2]
  have pl := F.plays origin
  have sp := pl.toValid.crop_split (F.infinite _) pl.b.symm (F.eye i) k nn
  have page := (F.roll 0).page_le_dome (F.eye i) k nn
  have ph := (F.spins_row i k).1.high
  have b : z.val (F.eye i) k j ∈ (B.cloud T (F.row i k 0)).ball (w k : ℝ).toNNReal := by
    rw [Real.toNNReal_coe]
    exact F.row_unit i k hz j
  exact (ACloud.bound_iff ..).mp (F.endorse.cut_bound sp high)
    (B.loudness * (w k : ℝ)) (by positivity) _
    (F.endorse.rise_ball ph page (w k).coe_nonneg b)

private def C : ℝ := Fintype.card J * (B.loudness * F.V)

private theorem look_fares (p : ℕ) :
    ∀ᶠ s : ℝ in atTop, ∀ i (n : ℕ), 0 < n → Fare T.target (F.ball 0 1)
      (F.look 0 i n ⁻¹'
        (F.stock (F.beam i n 0)).ball (s * gust n / bill n ^ p).toNNReal)
      (F.C * n / bill n) := by
  filter_upwards [slackPrefix p B.loudness B.loudness (by positivity)] with s hs
  intro i n pos
  obtain ⟨k,le,slack⟩ := hs n pos
  let r := (s * gust n / bill n ^ p).toNNReal
  let A := B.cloud T (F.beam i n 0)
  have high := bill_two pos
  have cost :
      F.C * n / bill n = ∑ _j : J, (B.loudness : ℝ) * (n * F.V) / bill n := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C]
    ring
  rw [cost]
  change Fare _ _ {z | ∀ j, F.look 0 i n z j ∈ A.ball r} _
  refine Fare.finite (fun j => fare_mk A (LinearMap.proj j ∘ₗ F.look 0 i n) ?_ ?_)
  · have := F.V_nonneg
    have : 0 < bill n := lt_of_lt_of_le (by norm_num) high
    positivity
  · exact fun z hz => (A.fee_anti _ (Real.toNNReal_le_toNNReal slack)).trans
      (F.look_fee i (by positivity) le high hz j)

theorem fat (p : ℕ) :
    ∃ s, 1 ≤ s ∧ T.target.h ((F.flight.S.T 0).B 1) (F.showpiece.Portrait 0 s p) ≠ ⊤ := by
  obtain ⟨s,ge,rows,looks⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((F.row_fares p).and (F.look_fares p))).exists
  have f : Fare T.target ((F.flight.S.T 0).B 1) (F.showpiece.Portrait 0 s p)
      (∑' i, mass 2 F.C i / tax i) := by
    refine Fare.all (mass_summable 2 F.C) ?_
    rintro ⟨i,k|n⟩
    · exact rows i k
    · exact looks i n.val n.property
  have stable : T.target.Stable ((F.flight.S.T 0).B 1) :=
    ((F.world 0).stable (1 : ℝ).toNNReal).preimage
      (T.target.equivar_linearMap (F.sol 0).subtype)
  exact ⟨s,ge, ((f.bound stable).trans_lt ENNReal.ofReal_lt_top).ne⟩

theorem x_spin : Spins.On F.flight.X F.showpiece.K F.showpiece.M :=
  F.rpm _ F.spins_trunk

theorem post_spin (n) :
    Spins.On (F.showpiece.showAt n) F.showpiece.K (F.showpiece.m n) := by
  rcases n with ⟨i,k|n⟩
  · have e : F.showpiece.m (i, .inl k) = F.k * boxVol D.b (F.row i k 0) := by
      rw [(F.spins_row i k).2]
      change F.k * F.V * d.S.card * days k = _
      ring
    rw [e]
    exact F.rpm _ (F.spins_row i k).1
  · have s := F.spins_beam i (Nat.cast_nonneg n.val)
    have e : F.showpiece.m (i, .inr n) = F.k * boxVol D.b (F.beam i n.val 0) := by
      rw [s.2]
      change F.k * F.V * n.val = _
      ring
    rw [e]
    exact F.rpm _ s.1

theorem base_mass : 0 ≤ F.M := mul_nonneg (by positivity) F.V_nonneg

theorem portrait_bound (s : ℝ) :
    F.showpiece.Portrait 0 s 0 ⊆ (F.flight.S.T 0).B s := by
  intro z h
  apply (F.ball_rows origin z s).mpr
  intro i k
  have b := h (i, .inl k)
  rw [pow_zero, div_one] at b
  exact b

theorem weather (flies : F.flight.Laws) : F.showpiece.Weather where
  flies := flies
  sol := F.sol_split
  x_price := F.x_spin.price
  x_split := F.x_spin.split
  bottle := F.x_spin.bottle
  price n := (F.post_spin n).price
  splits n := (F.post_spin n).split
  stamp n := (F.post_spin n).stamp
  nat := by
    rintro ⟨i,k|n⟩ u v pos le z
    · exact F.row_grow pos le i k z
    · exact F.look_grow pos le i (Nat.cast_nonneg n.val) z
  mass := mass_nn (mul_nonneg F.base_mass (Nat.cast_nonneg d.S.card)) F.base_mass
  tax := tax_two
  summable := mass_summable _ _
  weight := by
    rintro ⟨i,k|n⟩
    · exact_mod_cast w_pos k
    · exact gust_pos n.val
  x_mass := F.base_mass
  bound s _ := F.portrait_bound s
  separate z h := F.seen origin z h
  fat := F.fat
  x_cloud := F.x_spin.cloud
  cloud n := (F.post_spin n).cloud
  main := ⟨_,_,_,F.world 0,F.low origin,rfl⟩

theorem no_dark (air : Aviation) (flies : F.flight.Laws) :
    ∀ a ∈ ((d.orchestra B T r).auditorium F.eyes).tame,
      (∀ i j, d.Blind B T (F.eye i) (fun k => a (F.eye i) k j)) → a = 0 := by
  let goal (e : Desk K) : Prop :=
    ∀ a ∈ ((e.orchestra B T r).auditorium F.eyes).tame,
      (∀ i j, e.Blind B T (F.eye i) (fun k => a (F.eye i) k j)) → a = 0
  have small : Subsingleton (F.sol 0) := air _ _ _ (F.weather flies)
  have h : goal (F.roll 0) := by
    intro a ha h
    let z : F.sol 0 := ⟨a,F.tame.mpr ⟨ha,(F.dark_iff a).mpr h⟩⟩
    exact congrArg Subtype.val (Subsingleton.elim z 0)
  rw [F.roll_zero] at h
  exact h

theorem topples_of (pl : d.Plays D S) (rend : Rendered D.b)
    (inf_mem : Place.infinite default ∈ S)
    (he : B.Endorsed T)
    (result : ∀ {e : Desk K}, e.Plays D S → (e.tactus B T r).Result)
    (width : Width.Law B T S r)
    (spinner : Spinner B T J) (air : Aviation)
    (flies : ∀ G : Forest d B T r S, G.flight.Laws) :
    Topples d B T r := by
  intro y z yz hy hz
  obtain ⟨x,sp,b,v⟩ := d.fresh (by rwa [pl.b]) {y,z}
  obtain ⟨k,kpos,rpm⟩ := spinner
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at sp
  let G : Forest d B T r S := {
    eye := fun i => if i = 0 then y else z
    distinct := by
      intro i j h
      dsimp only at h
      split_ifs at h <;> omega
    one := by intro i; split <;> assumption
    x := x
    spare := by
      intro i
      split
      · exact Ne.symm sp.1
      · exact Ne.symm sp.2
    fresh := b, blank := v
    pl := pl, inf_mem := inf_mem
    width := width, result := result
    endorse := he, k := k, kpos := kpos, rpm := rpm x }
  have pair : G.eyes = {y,z} := by
    rw [eyes, show Finset.univ = ({0,1} : Finset (Fin 2)) by decide,
      Finset.image_insert, Finset.image_singleton]
    rfl
  rw [← pair]
  intro a ha hb hc
  refine G.no_dark air (flies G) a ha ?_
  intro i
  have e : G.eye i = y ∨ G.eye i = z := by
    simpa [pair] using G.mem i
  rcases e with h|h
  · rw [h]; exact hb
  · rw [h]; exact hc

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Tree.Forest
