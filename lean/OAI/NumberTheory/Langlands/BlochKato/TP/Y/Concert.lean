module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Carol
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Carol.Aria
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Brazier
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.HearthFire

/-!
# Charged independence of the Y moves

The gauge condition allows a reference-scale summand w. Thus we can drop
the global corrections. At that point the actors in the passive bids
are precisely the beams for the orthonormal list. Apply the Hearth
iteration (multi-scale charge to reduce the input bins).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad ED Slot Filter
open scoped NNReal
open Cap hiding Cost

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [AddCommGroup V]
variable [Division] [TorsionData] [Code.Phases]
variable {h : V → ℝ} {w : Widths}
variable (W : World (Chart.little K) w h)
variable {S : Type} [SMul ℝ≥0 S] {c : Catalog S (Pole K)} {μ : Mix S V}

variable [Module ℚ V] [Quartic] [Package] [ActorLaws]

def summit (n : ℕ) : Peaks :=
  (Spire.exists n 64 (surcharge_ge n)).choose

variable {W} [W.B.Scalar] [SMulCommClass K0 W.E.R W.R] [RadAPI]
variable {z x M : ℕ} [NeZero M] {ι : Type} [Fintype ι]

theorem Carol.independent (car : Carol W M z) {p : ι → V}
    (ortho : ∀ q : ι → ℚ, h (∑ i, q i • p i) = ∑ i, (q i : ℝ)^2)
    (hx : Singing w z x) (v : Place ℚ) {g : ℕ} (hg : 2 ≤ g) :
    let pk := summit (Fintype.card ι)
    let b := pk.depth g
    let c := pk.gain g
    ∀ {a : ℕ}, 0 < a → c * (1+Real.log M)^pk.cost ≤ a →
    ∀ {B A : ℝ}, 1 ≤ B → B ≤ A → a*A ≤ M →
    ∀ {t : ι → dial W M}, (∀ i, W.B.Bounded 0 A (t i).val) →
    ∀ {w}, w ∈ W.B.slot W.E _ 0 →
      W.B.Gauge (perch K x v b) (a*B/c) ((∑ i, car.Z x (p i) a v b (t i)) - w) →
    W.E.Force (pk.cost * (1 + Real.log (A/B) / Real.log g))
      (fun m => ∀ i, W.B.Bounded 0 B (m • (t i).val)) := by

  intro pk b c a ha hak B A hB hBA hA t ht x₀ hw low
  have unit (i : ι) : h (p i) = 1 := by
    classical
    simpa [ite_smul,apply_ite] using ortho (fun j => if i = j then 1 else 0)
  simp only [Z,LinearMap.sub_apply,Finset.sum_sub_distrib] at low
  rw [sub_sub] at low
  have corr := add_mem (Submodule.sum_mem _ (t := Finset.univ)
    (fun i _ => car.echo_mem hx (unit i) a (t i))) hw

  have sp : Spire (Fintype.card ι) 64 (surcharge (Fintype.card ι)) pk :=
    (Spire.exists _ _ (surcharge_ge _)).choose_spec
  obtain ⟨o⟩ := sp.optic hg ι rfl
  have hb : 1 ≤ b := pk.depth_ge _
  have hL := tack_nonneg K z (dock false)
  have hearth := brazier_hearth W hx.2 p ortho M v hb hL (by simp [tack, hx.1.symm])
  refine Hearth.descend W.E hearth o hg sp.cost (pk.gain_ge _) car.paint.many ha hak
    (vision W.excellent.radial)
    (brazier_cheap W hx.2 p ortho o.s.ceiling_nonneg o.notch)
    hB hBA hA ht corr low ?_
  intro price hprice m i zz meas tiny color
  let r : Request W M := ⟨price,zz,hprice,meas,tiny⟩
  have bid := (car.aria_bid hx hb (p i) a v r).collect
    (horn_regular W (zero_le_one.trans hb)) hL (perch_nonneg K x v hb)
  rw [show r.inputKey = Point.R.gen m • t i from Subtype.ext color, map_smul] at bid

  have key : (brazier W hx.2 p ortho).beam i ((a:ℚ)/M) = hum W x (tone M (p i) a) := by
    change hum W x (((a:ℚ)/M) • p i) = _
    rw [div_eq_mul_inv, mul_smul, Nat.cast_smul_eq_nsmul]
    rfl
  simp_rw [key]
  exact bid

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
