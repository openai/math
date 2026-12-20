module

public import OAI.NumberTheory.BSD.C02.Courier.Forms
import OAI.NumberTheory.BSD.C02.Courier.Shell

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open RankCircuits MeasureTheory Momentum Filter Topology
open scoped RealInnerProductSpace
variable {p : Nat.Primes} {S : Set Plane}

/-! ## Two-site saturation -/

/-- A two-point integrable roof that can grow arbitrarily high
everywhere on the shell. Saturation with such roofs avoids growth
conditions other than integrability. -/
lemma Shell.saturate (hS : Shell p S) :
    ∃ x : ℕ → Plane, ∀ q ∈ S, Tendsto (fun n => |⟪x n, q⟫|) atTop atTop := by
  obtain ⟨a, ha, u, hu, h⟩ := hS.axis
  refine ⟨fun n => (n:ℝ) • u, fun q hq => ?_⟩
  have pos := ha.trans ((h q).1 hq).1
  simp only [real_inner_smul_left, abs_mul, Nat.abs_cast]
  exact tendsto_natCast_atTop_atTop.atTop_mul_const pos

lemma Shell.integrableOn_abs_inner (hS : Shell p S) (x : Plane) :
    IntegrableOn (fun q => |⟪x, q⟫|) S (Λ Plane) :=
  (hS.integrableOn_inner x).integrable.abs

lemma Shell.integral_abs_inner (hS : Shell p S) (x : Plane) :
    (∫ q in S, |⟪x, q⟫| ∂Λ Plane) = Real.log p.val * (2 * ‖x‖) := by
  have e (q) : |⟪x, q⟫| = ⟪x, q⟫⁺ + ⟪-x, q⟫⁺ := by
    rw [inner_neg_left, posPart_neg, posPart_add_negPart]
  simp_rw [e]
  have ip (y : Plane) : IntegrableOn (fun q => ⟪y, q⟫⁺) S (Λ Plane) :=
    (hS.integrableOn_inner y).integrable.pos_part
  rw [integral_add (ip x) (ip (-x)),
    hS.integral_inner_posPart, hS.integral_inner_posPart, norm_neg]
  ring

/-- Dominated convergence for tail costs. -/
lemma Courier.tail {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ)
    {w : ℕ → α → ℝ} (hw : ∀ n, AEStronglyMeasurable (w n) μ)
    (hn : ∀ n a, 0 ≤ w n a)
    (ht : ∀ᵐ a ∂μ, Tendsto (fun n => w n a) atTop atTop) :
    Tendsto (fun n => ∫ a, (f a - w n a)⁺ ∂μ) atTop (𝓝 0) := by
  rw [← integral_zero α ℝ (μ := μ)]
  apply tendsto_integral_of_dominated_convergence (fun a => |f a|) _ hf.abs
  · exact fun n => .of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _), posPart_def]
      exact max_le ((sub_le_self _ (hn n a)).trans (le_abs_self _)) (abs_nonneg _)
  · filter_upwards [ht] with a ha
    apply tendsto_const_nhds.congr'
    filter_upwards [ha.eventually (eventually_ge_atTop (f a))] with n h
    exact (posPart_eq_zero.mpr (sub_nonpos.mpr h)).symm
  · intro n
    exact (hf.aestronglyMeasurable.sub (hw n)).sup aestronglyMeasurable_const

namespace Mail
variable {P Q : Mail}

/-- Distinguished record included in any pattern. -/
@[expose]
def anchor : Mail → Plane
  | .hold x => x
  | .mark x _ => x
  | .join P _ => P.anchor

lemma low_le_high (P : Mail) (q : Plane) : P.low q ≤ P.high q := by
  induction P with
  | hold => simp [low, high]
  | mark => rw [low, high]; exact le_add_of_nonneg_right (posPart_nonneg _)
  | join _ _ l r => rw [low, high]; exact max_le_max l r

lemma anchor_low (P : Mail) (q : Plane) : ⟪P.anchor, q⟫ ≤ P.low q := by
  induction P with
  | hold | mark => simp [anchor, low]
  | join _ _ l => rw [anchor, low]; exact l.trans (le_max_left ..)

lemma anchor_high (P : Mail) (q : Plane) : ⟪P.anchor, q⟫ ≤ P.high q :=
  (P.anchor_low q).trans (P.low_le_high q)

/-! ### Admissibility -/

lemma on_hold (x : Plane) : (hold x).On S := by simp [On]

lemma on_mark (x : Plane) (g : Plane → ℝ) :
    (mark x g).On S ↔
      (∀ q ∉ S, g q ≤ 0) ∧ Integrable (fun q => (g q)⁺) (Λ Plane) := by
  rw [On]

lemma on_join : (P.join Q).On S ↔ P.On S ∧ Q.On S := by rw [On]

lemma On.join (hp : P.On S) (hq : Q.On S) : (P.join Q).On S :=
  on_join.mpr ⟨hp, hq⟩

lemma integrableOn_low (P : Mail) (hS : Shell p S) :
    IntegrableOn P.low S (Λ Plane) := by
  induction P with
  | hold x =>
    have e : (hold x).low = fun q => ⟪x, q⟫ := funext fun q => by rw [low]
    rw [e]; exact hS.integrableOn_inner x
  | mark x g =>
    have e : (mark x g).low = fun q => ⟪x, q⟫ := funext fun q => by rw [low]
    rw [e]; exact hS.integrableOn_inner x
  | join A B l r =>
    have e : (A.join B).low = A.low ⊔ B.low := funext fun q => by rw [low]; rfl
    rw [e]
    exact l.integrable.sup r.integrable

lemma On.integrableOn_high (hp : P.On S) (hS : Shell p S) :
    IntegrableOn P.high S (Λ Plane) := by
  induction P with
  | hold x =>
    have e : (hold x).high = fun q => ⟪x, q⟫ := funext fun q => by rw [high]
    rw [e]; exact hS.integrableOn_inner x
  | mark x g =>
    rw [on_mark] at hp
    have e : (mark x g).high = fun q => ⟪x, q⟫ + (g q)⁺ := funext fun q => by rw [high]
    rw [e]
    exact (hS.integrableOn_inner x).integrable.add hp.2.integrableOn.integrable
  | join A B l r =>
    have e : (A.join B).high = A.high ⊔ B.high := funext fun q => by rw [high]; rfl
    rw [e]; rw [on_join] at hp
    exact (l hp.1).integrable.sup (r hp.2).integrable

lemma On.integrableOn_bill (hp : P.On S) (hS : Shell p S) (γ : ℝ) (m : ℕ) :
    IntegrableOn (fun q => γ * P.low q + m * P.high q) S (Λ Plane) :=
  ((P.integrableOn_low hS).integrable.const_mul _).add
    ((hp.integrableOn_high hS).integrable.const_mul _)

/-! ### Increment identities -/

lemma bill_join_assoc (P Q R : Mail) (S : Set Plane) (γ : ℝ) (m : ℕ) :
    ((P.join Q).join R).bill S γ m = (P.join (Q.join R)).bill S γ m := by
  simp only [bill, low, high, max_assoc]

lemma bill_join_anchor (P : Mail) (S : Set Plane) (γ : ℝ) (m : ℕ) :
    ((hold P.anchor).join P).bill S γ m = P.bill S γ m := by
  simp only [bill, low, high, max_eq_right (P.anchor_low _), max_eq_right (P.anchor_high _)]

lemma bill_hold (hS : Shell p S) (x : Plane) (γ : ℝ) (m : ℕ) :
    (hold x).bill S γ m = 0 := by
  simp only [bill, low, high, ← add_mul, integral_const_mul, hS.integral_inner, mul_zero]

lemma bill_sub (hS : Shell p S) (hp : P.On S) (hq : Q.On S) (γ : ℝ) (m : ℕ) :
    P.bill S γ m - Q.bill S γ m =
      ∫ q in S, γ * (P.low q - Q.low q) + m * (P.high q - Q.high q) ∂Λ Plane := by
  rw [bill, bill, ← integral_sub (hp.integrableOn_bill hS γ m)
    (hq.integrableOn_bill hS γ m)]
  exact integral_congr_ae (.of_forall fun q => by ring)

lemma bill_join (hS : Shell p S) (hp : P.On S) (hq : Q.On S) (γ : ℝ) (m : ℕ) :
    (P.join Q).bill S γ m - P.bill S γ m =
      ∫ q in S, γ * (Q.low q - P.low q)⁺ + m * (Q.high q - P.high q)⁺ ∂Λ Plane := by
  have id (x y : ℝ) : max x y - x = (y - x)⁺ := by
    rw [← max_sub_sub_right, sub_self, posPart_def, max_comm]
  simp only [bill_sub hS (hp.join hq) hp, low, high, id]

lemma Between.bill (hS : Shell p S) (hp : P.On S) (hq : Q.On S)
    {x : Plane} (h : P.Between x Q S) (γ : ℝ) (m : ℕ) :
    (P.join Q).bill S γ m - P.bill S γ m =
      Q.billAt x S γ m - P.billAt x S γ m := by
  rw [bill_join hS hp hq, billAt, billAt, bill_sub hS
    (hq.join (on_hold _)) (hp.join (on_hold _))]
  have id {a b c : ℝ} (m : b ∈ Set.uIcc a c) :
      (c - b)⁺ = max c a - max b a := by
    have mb : min a c ≤ b := m.1
    have bm : b ≤ max a c := m.2
    rw [posPart_def]
    grind
  apply setIntegral_congr_fun hS.measurableSet
  intro q hq'
  simp only [low, high, id (h q hq').1, id (h q hq').2]

/-! ### Saturation -/

/-- Adding two records whose explicit pair bill agrees with the final total bill
up to arbitrarily small error. -/
lemma exists_saturated (hS : Shell p S) (hp : P.On S) (γ : ℝ) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Plane,
      (P.join ((hold x).join (hold (-x)))).bill S γ m ≤
        (γ + m) * (Real.log p.val * (2 * ‖x‖)) + ε := by
  obtain ⟨x, hx⟩ := hS.saturate
  let pair (n) := (hold (x n)).join (hold (-(x n)))
  have hp' (n) : (pair n).On S := (on_hold _).join (on_hold _)
  let w n q := |⟪x n, q⟫|
  have L n q : (pair n).low q = w n q := by simp [pair, low, inner_neg_left, w, abs_eq_max_neg]
  have H n q : (pair n).high q = w n q := by simp [pair, high, inner_neg_left, w, abs_eq_max_neg]
  have iw n : IntegrableOn (w n) S (Λ Plane) := hS.integrableOn_abs_inner _
  let debt (n : ℕ) (f : Plane → ℝ) := ∫ q in S, (f q - w n q)⁺ ∂Λ Plane
  have dt {f} (i : IntegrableOn f S (Λ Plane)) :
      Tendsto (fun n => debt n f) atTop (𝓝 0) :=
    Courier.tail i (fun n => (iw n).integrable.aestronglyMeasurable)
      (fun _ _ => abs_nonneg _) ((ae_restrict_mem hS.measurableSet).mono hx)
  have il := P.integrableOn_low hS
  have ih := hp.integrableOn_high hS
  have t : Tendsto (fun n => γ * debt n P.low + m * debt n P.high) atTop (𝓝 0) := by
    simpa using ((dt il).const_mul γ).add ((dt ih).const_mul (m:ℝ))
  obtain ⟨n, hn⟩ := (t.eventually (gt_mem_nhds hε)).exists
  have price : (pair n).bill S γ m = (γ + m) * (Real.log p.val * (2 * ‖x n‖)) := by
    simp only [bill, L, H, ← add_mul, integral_const_mul, w, hS.integral_abs_inner]
  refine ⟨x n, ?_⟩
  have comm : (P.join (pair n)).bill S γ m = ((pair n).join P).bill S γ m := by
    simp only [bill, low, high, max_comm]
  have i {f} (hf : IntegrableOn f S (Λ Plane)) (c : ℝ) :
      IntegrableOn (fun q => c * (f q - w n q)⁺) S (Λ Plane) :=
    (hf.integrable.sub (iw n)).pos_part.const_mul c
  rw [comm, ← price, add_comm, ← sub_le_iff_le_add, bill_join hS (hp' n) hp]
  simp only [L, H]
  rw [integral_add (i il γ) (i ih m), integral_const_mul, integral_const_mul]
  exact hn.le

end Mail
end OAI.NumberTheory.BSD.C02
