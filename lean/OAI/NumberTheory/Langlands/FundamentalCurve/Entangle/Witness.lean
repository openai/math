module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.LimAll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.WitnessPost
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.TestCone

/-! # Nested recovery -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {I : Type*} {U : UFrame I}
  {L : I → Type*} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  {M : Type*} [CompleteLattice M] [Ranked M]
  {s : I → ℝ} {q : RankLimit U L s M}
  {ι : Type} [Fintype ι] {X Y : Test ι}

variable {c : ∀ i, Chart (L i) ι} {d : Chart M ι}
variable {a b : ∀ i, L i}

theorem LimAll.nest_lower (w : LimAll q c d)
    (ha : Got q c d a) (hb : Got q c d b) (h : q a ≤ q b) :
    Got q c d (a ⊓ b) := by
  have lo : q (a ⊓ b) = q a := by simp [inf_eq_left.mpr h]
  have hi : q (a ⊔ b) = q b := by simp [sup_eq_right.mpr h]
  have rl : ∀ᶠ i in U.f, (c i).reg ((a ⊓ b) i) :=
    ha.regular.mp (hb.regular.mono (fun i v u => (c i).reg_inf u v))
  refine ⟨rl, by rw [lo]; exact ha.reg, ?_⟩
  rw [lo]
  have key (X) (hx : X ∈ tests ι) :
      Tendsto (fun i => s i * (c i).d X ((a ⊓ b) i)) U.f (𝓝 (d.d X (q a))) := by
    have upper := w.upper X hx (a ⊓ b)
    have guard := w.upper X hx (a ⊔ b)
    rw [lo] at upper
    rw [hi] at guard
    rw [tendsto_order]
    refine ⟨?_, fun z g => rl.mp (upper ha.reg z g)⟩
    intro z g
    obtain ⟨v,k,m⟩ := exists_between g
    filter_upwards [guard hb.reg (d.d X (q b) + (v-z)) (by linarith),
      ((ha.tendsto X).add (hb.tendsto X)).eventually
        (lt_mem_nhds (add_lt_add_left m (d.d X (q b)))),
      ha.regular,hb.regular,q.nonneg] with i u p ra rb si
    specialize u ((c i).reg_sup ra rb)
    have e := mul_le_mul_of_nonneg_left ((c i).supermod X hx ra rb) si
    simp only [Chart.d,Pi.inf_apply,Pi.sup_apply] at *
    linarith only [p,u,e]
  intro Z
  obtain ⟨X,hx,Y,hy,rfl⟩ := (tests_cone ι).exists_sub Z
  simpa [Chart.d,mul_sub] using (key X hx).sub (key Y hy)

theorem LimAll.pair (w : LimAll q c d)
    {x y} (hx : d.reg x) (hy : d.reg y) (h : x ≤ y) :
    ∃ a b, q a = x ∧ q b = y ∧ Got q c d a ∧ Got q c d b ∧ a ≤ b := by
  obtain ⟨a,rfl,ha⟩ := w.attain x hx
  obtain ⟨b,rfl,hb⟩ := w.attain y hy
  exact ⟨a ⊓ b,b,by simp [inf_eq_left.mpr h], rfl, w.nest_lower ha hb h, hb, inf_le_right⟩

theorem WitnessPost.ofLimAll (w : LimAll q c d) : WitnessPost q c d where
  upper := w.upper
  intervalRec hx hy h := by
    obtain ⟨a,b,rfl,rfl,ha,hb,g⟩ := w.pair hx hy h
    exact ⟨a,b,rfl,rfl,ha,hb,g, fun _ hX => w.interval _ hX ha hb g h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
