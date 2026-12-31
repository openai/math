module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Packet
import OAI.ArithmeticGeometry.Langlands.Script.Generic.PadSquare
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Homogenize
import OAI.ArithmeticGeometry.Langlands.Script.Generic.Detect

/-!
# Harvesting a homogeneous packet
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion
open scoped Ac Scalar

variable [Division] [TorsionData] {d : Type} [Fintype d]
variable {C : Ac.{0}} [Scalar C] [Abel C] [Measured C] {Y : C}
variable {I T : Type} [Fintype I]
variable (A : Demand d Y I T) {l : Ultrafilter (Param d)}

open Filter

omit [Division] [TorsionData] [Fintype d] [Scalar C] in
private theorem simultaneous :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ c in (l : Filter _), ∀ i, A.Live l i →
      a ≤ (len C).sb ((proj Y i).push (A.sol c)) := by
  choose b bp hb using fun (i : {i // A.Live l i}) => i.2
  obtain ⟨a, ha⟩ := Finite.exists_ge (fun i => (⟨b i, bp i⟩ : Set.Ioi (0 : ℝ)))
  refine ⟨a, a.2, ?_⟩
  filter_upwards [eventually_all.mpr hb] with c hc
  intro i hi
  exact le_trans (ha ⟨i, hi⟩) (hc ⟨i, hi⟩)

theorem packet_exists [TorsionLaws] (uni : Uni l) (cut : Cut A.sol) :
    Nonempty (Packet A l) := by
  obtain ⟨a, ha, high⟩ := simultaneous A (l := l)
  obtain ⟨W, hw, Z, f, hf, eq⟩ := cut.at_width
  obtain ⟨N, hN⟩ := hf.nursery hw
  have hz : 0 < len C Z + 1 := add_pos_of_nonneg_of_pos ((len C).nonneg _) one_pos
  obtain ⟨δ, hδ, lt⟩ := exists_between (div_pos ha hz)
  obtain ⟨n, sl⟩ := slow N.space hδ
  rw [eq] at high
  obtain ⟨O, p, hp, ep, h⟩ := N.harvest sl hN uni _ high
  have pos : 0 < a - δ * len C Z := by
    rw [lt_div_iff₀ hz, mul_add] at lt
    linarith only [lt, hδ]
  have ev : ∀ᶠ c in (l : Filter _), ∀ i, A.Live l i →
      a - δ * len C Z ≤ (len C).rk (p c ≫ₐ proj Y i) :=
    eventually_all.mpr fun i => eventually_all.mpr fun hi =>
      h (proj Y i) a (fun _ hc => hc i hi) l uni
  obtain ⟨c₀, h₀⟩ := ev.exists
  obtain ⟨m, mp, g, hg, one⟩ := pad_square (n • W) c₀
  refine ⟨⟨m, mp, O, (fun c => g c • p c), ?_, ?_, c₀, _, pos, ?_⟩⟩
  · simpa using (hp.mono (pow_gamma N.sub n)).grow hg
  · intro c
    rw [eq, Mor.range_le_ker_iff, Scalar.smul_seq, ep, smul_zero]
  · simpa only [one, one_smul] using h₀

end OAI.ArithmeticGeometry.Langlands.Script.Generic
