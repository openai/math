module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Badge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Cove

/-! # The sequence criterion -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {y : Yard s}
open Topology

/-- A bad sequence. -/
structure Typhoon (x : Quay y) where
  d : ℕ → Duration
  thin : Tendsto (fun j => (d j).val) atTop (𝓝 0)
  t : ∀ j, Sight (x.captain (d j))

def Typhoon.Adverse {x : Quay y} (t : Typhoon x) (u : x.Fee) (A : x.Test)
    (q : Sirocco) (P : K) : Prop :=
  ∀ j, A _ (t.t j) ∧ (t.t j).Storm q P (u (t.d j))

/-- Sequence criterion for a badge. -/
theorem badge {x : Quay y} {u : x.Fee} {A : x.Test} (k : ℝ) (nn : 0 ≤ k)
    (good : ∀ (P : K) (q : Budget) (v : q.Valid), q.k = k →
      k * s.D.W.rank (s.root P) ≤ q.M → ∀ t : Typhoon x, ¬ t.Adverse u A (squall v) P) :
    x.Badge u A := by
  intro P lo hi δ left lt right δ0
  let M := max 0 (k * s.D.W.rank (s.root P))
  filter_upwards [Energy.resolution_small lt δ0 M] with α h
  let q : Budget := ⟨k, M, δ, α, lo, hi⟩
  have v : q.Valid := ⟨nn, le_max_left _ _, left, right, h⟩
  refine ⟨⟨h.1, h.2.1⟩, ?_⟩
  by_contra! bad
  choose d hd ex using fun j : ℕ => bad (1 / (j + 1 : ℝ)) (by positivity)
  choose t ht using ex
  have thin : Tendsto (fun j => (d j).val) atTop (𝓝 0) :=
    squeeze_zero (fun j => (d j).2.le) (fun j => (hd j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  exact good P q v rfl (le_max_right ..) ⟨d, thin, t⟩ ht

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
