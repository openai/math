module
public import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Cross
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Camp
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Test
import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Dawn

/-!
# Calibrating a ray pair at a venue

Directly from real Dusk crossings, by iterating neighborhood estimates
(temperature and trim). Eventual finiteness and the through-wire
subtraction are paid *before* passing to any real quantities.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rays
open OAI.NumberTheory.RankCircuits Filter Topology
open CT Fan Dusk Print Stamp OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- Input register. -/
abbrev row (A : Rows ℕ) := input (rackReg A)

namespace Vox
variable {p : Nat.Primes} (M : Tape.WeightPlan) (i : ℕ) {A B : Rows ℕ}

/-- Ray in normalized units. -/
def ship (x : Vox p A) (n : ℕ) (t : ℕ+) : Flight Plane (A n → Cp p) :=
  (x n t).push (fun s => (s / roomUnit M i n) • rad) (roomUnit M i n)⁻¹

/-- Raw printer input. -/
def slip (x : Vox p A) (j : Coord) : Gen (Cp p) (row A j) :=
  (x.ship M i j.n j.t).gene j.k

lemma slip_act (g : A.Gate B) (x : Vox p A) (j : Coord) :
    (x.act g).slip M i j = (x.slip M i j).rows (g j.n).symm := rfl

lemma slip_tensor (x : Vox p A) (y : Vox p B) (j : Coord) :
    (x.tensor y).slip M i j = (x.slip M i j).prod (y.slip M i j) := by
  simp only [tensor, Line.tensor, slip, ship, Flight.push_tensor, Flight.gene_tensor]

lemma slip_origin (j : Coord) :
    (origin p A).slip M i j = Gen.wire _ _ 0 := by
  simp only [slip, ship, origin, Line.wire, Flight.push_wire,
    zero_div, zero_smul, Flight.gene_wire]

lemma drops_ship (x : Vox p A) (D : TPM.Deck E) (n : ℕ) (ι : Tilt) (a : Base) :
    Flight.drops D (roomUnit M i n) ι a (x.ship M i n) = x.bill D n ι a := by
  have h := (roomUnit_pos M i n).ne'
  simp only [Flight.drops, ship, bill, Line.bill, Flight.push_push, Function.comp_def,
    smul_smul, mul_div_cancel₀ _ h, mul_inv_cancel₀ h, map_smul, r]

lemma Close.near {x : Vox p A} (hx : x.Close) : Near ui (x.slip M i) := by
  intro ε hε
  apply eventually_ui.mpr
  have t : Tendsto (fun n => (Tape.n n : ℝ)^5 / roomUnit M i n) Tape.limFilter (𝓝 0) := by
    simp_rw [roomUnit, unit, div_div_eq_mul_div, mul_div_right_comm _ (rate i)]
    simpa only [zero_mul] using (tends_support M).mul_const (rate i)
  filter_upwards [hx, t.eventually_le_const hε] with n h ht
  refine Eventually.of_forall fun t => Eventually.of_forall fun k w hw => ?_
  have : w ∈ (x.ship M i n t).loc.supp := Flight.gene_supp _ k hw
  rw [ship, Flight.push_supp] at this
  obtain ⟨z,hz,rfl⟩ := this
  rw [norm_smul, norm_rad, mul_one, Real.norm_eq_abs, abs_div, abs_of_pos (roomUnit_pos ..)]
  exact (div_le_div_of_nonneg_right (h t z hz) (roomUnit_pos ..).le).trans ht

end Vox

private lemma bill_sub {X : Type*} {u : Ultrafilter X} {x : X → WithBot ℝ} {m : X → ℝ}
    {q : ℝ}
    (h : ∀ A ∈ 𝓝 q, ∀ᶠ i in u, x i ≠ ⊥ ∧ (x i).unbotD 0 - m i ∈ A) :
    Money.bill u x + ↑(-Money.mk u m) = ↑(Money.cast u q) := by
  have : ∀ᶠ i in u, x i = ↑((x i).unbotD 0) :=
    (h _ univ_mem).mono fun i hi => by
      have := hi.1
      cases e : x i with
      | bot => contradiction
      | coe => rfl
  rw [Money.bill_of_coe this, ← WithBot.coe_add, ← sub_eq_add_neg, ← Money.mk_sub]
  exact congrArg _ (Money.mk_cast.mpr (tendsto_def.mpr fun A hA =>
    (h A hA).mono fun _ hi => hi.2))

open ScoreSector

private lemma cash_out {d m b : ℝ} (hd : 0 < d) {A : Set ℝ} (hA : A ∈ 𝓝 (b/d - m)) :
    ∃ B ∈ 𝓝 (b:EReal), ∀ z : WithBot ℝ, embedBot z * ↑d ∈ B →
      z ≠ ⊥ ∧ z.unbotD 0 - m ∈ A := by
  refine ⟨Real.toEReal '' {t : ℝ | t/d - m ∈ A}, ?_, ?_⟩
  · apply EReal.isOpenEmbedding_coe.isOpenMap.image_mem_nhds
    exact ((tendsto_id.div_const d).sub_const m) hA
  · rintro z ⟨t,ht,e⟩
    cases z
    · rw [embedBot_bot, EReal.bot_mul_of_pos (EReal.coe_pos.mpr hd)] at e
      exact (EReal.coe_ne_bot t e).elim
    · rw [embedBot_coe, ← EReal.coe_mul, EReal.coe_eq_coe_iff] at e
      rw [Set.mem_ofPred, e, mul_div_cancel_right₀ _ hd.ne'] at ht
      exact ⟨WithBot.coe_ne_bot,ht⟩

private lemma hasTilt : Nonempty Tilt := by
  have h : Module.finrank ℝ Plane ≤ Module.finrank ℝ Base := by
    rw [(WithLp.linearEquiv _ ℝ (ℝ × E)).finrank_eq]
    simp [Plane, E]
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp h
  exact ⟨f.range.subtypeₗᵢ.comp
    ((stdOrthonormalBasis ℝ Plane).equiv (stdOrthonormalBasis ℝ f.range)
      (finCongr (LinearMap.finrank_range_of_inj hf).symm)).toLinearIsometry⟩

namespace Vox
variable {F : NF} {M : Tape.WeightPlan} {S : Finset Nat.Primes}
  {τ : Type} {D : Decor τ} {A : Rows ℕ}

private lemma foldPin {K R : Type} [Field K] [Finite R]
    {C : Tariff K} (P : Price Site C) (x y : Flight Plane (R → K)) (k : ℕ) :
    (x.prod y).trace.quote P k = Gen.pin P (x.gene k) (y.gene k) := rfl

private def billpin (M : Tape.WeightPlan) (i : ℕ) (v : Tape.Local F S)
    (x y : Vox v.val.1 A) (J : ℝ) (q : (world F M S i v).setup.Pair) : WithBot ℝ :=
  Gen.pin q.2 ((x.slip M i q.1).move (· - J • zen)) (y.slip M i q.1)

private lemma calibrate_day (c : Camp F M S) (i : ℕ) (v : Tape.Local F S)
    (x y : Vox v.val.1 A) (J : ℝ) (n : ℕ) (b : ℝ) (V : Set ℝ)
    (e : ∀ d ι,
      price c.deck x y n d ι (J / rate i * U M n) =
        ↑(U M n * (J / rate i * logCard (A n) + b)))
    (hm : V ∈ 𝓝 (b * rate i)) (s : c.Sample v) :
    ∀ᶠ p in s.f.toFilter, ∀ᶠ k in uk.toFilter,
      billpin M i v x y J (c.pair i v n p k) ≠ ⊥ ∧
      (billpin M i v x y J (c.pair i v n p k)).unbotD 0 - J * logCard (A n) ∈ V := by
  have r := rate_pos i
  obtain ⟨ι⟩ := hasTilt
  let b' := U M n * (J / rate i * logCard (A n) + b)
  have : V ∈ 𝓝 (b' / roomUnit M i n - J * logCard (A n)) := by
    have hu := U_pos M n
    rw [show b' / roomUnit M i n - J * logCard (A n) = b * rate i by
      unfold b' roomUnit unit
      field_simp
      ring]
    exact hm
  obtain ⟨W,hW,hcash⟩ := cash_out (roomUnit_pos ..) this
  let g t := ((x.ship M i n t).move (· - J • zen)).prod (y.ship M i n t)
  have eq : cost s.day (Flight.drops c.deck (roomUnit M i n) ι 0 g) = ↑b' := by
    unfold g
    rw [Flight.drops_prod, Flight.drops_sub, drops_ship, drops_ship]
    have : 0 - ι (roomUnit M i n • J • zen) =
        -(J / rate i * U M n) • z ι := by
      rw [zero_sub, smul_smul, map_smul, neg_smul, roomUnit, unit, z,
        mul_comm (_ / _) J, ← mul_div_assoc, mul_div_right_comm]
    rw [this]
    exact e s.day ι
  rw [← eq] at hW
  refine (s.tendsto_quote _ (c.landing i v n) g ι W hW).mono fun p hp =>
    (hp.filter_mono uk_le).mono fun k hk => ?_
  unfold g at hk
  rw [foldPin, Flight.gene_move] at hk
  exact hcash _ hk

/-- Calibration on each local price sample. -/
lemma Cross.calibrate (dir : D.dir = zen) (c : Camp F M S) (i : ℕ) (v : Tape.Local F S)
    (j : c.rhythm.outer.Sample i v)
    {x y : Vox v.val.1 A} {w : ℝ} (h : x.Cross c.deck M 1 y w) {J : ℝ} (hJ : 0 < J) :
    simpleQ (c.outer i v j) D (row A) J (x.slip M i) (y.slip M i) =
      ↑(Money.cast (c.outer i v j).u (rate i ^ 2 * w / (2 * J))) := by
  have r := rate_pos i
  obtain ⟨b,t,e⟩ := h (J / rate i) (div_pos hJ r)
  simp only [Pi.one_apply, Nat.cast_one, one_mul] at t
  have tb : Tendsto (fun n => b n * rate i) Tape.limFilter (𝓝 (rate i ^ 2 * w / (2 * J))) := by
    rw [show rate i ^ 2 * w / (2 * J) = (w / (2 * (J / rate i))) * rate i by field_simp]
    exact t.mul_const ..
  unfold simpleQ
  simp only [dir]
  refine bill_sub (u := (c.outer i v j).u) (m := (fun t => J * logCard (A t.1.n))) ?_
  intro V hV
  apply c.eventually_outer
  filter_upwards [e, tb.eventually (eventually_mem_nhds_iff.mpr hV)] with n e hm s
  exact calibrate_day c i v x y J n (b n) V e hm s

end Vox
end OAI.NumberTheory.BSD.RADCOM.Rays
