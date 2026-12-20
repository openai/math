module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Shore
import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Tilt
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassBound
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutFiltration

/-! # Operations on shore bounds -/

public section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Filter

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open Scheme Scheme.TC

variable {k : Type} [Field k] {d : ℕ} {P : Panel k d} {A : P.X.TC} {b : ℤ}

lemma Calm.eventually_shore (ha : P.Calm A) : ∀ᶠ b in atTop, P.Shore A b := by
  filter_upwards [(ha Nat.zero_lt_one).eventually_bound (P.polarized_D 1)] with b hb
  exact ⟨ha,hb⟩

lemma Shore.tag (ha : P.Shore A b) (t : ℤ) : P.Shore (A * tag P.F.H t) (b + |t|) :=
  ⟨ha.calm.tag t,by rw [map_mul, tcD_tag]; exact ha.bound.tag t⟩

lemma eventually_prod_shore (P : Panel k d) :
    ∀ᶠ c in atTop,
      ∀ {α : Type} [Fintype α] [Nonempty α] {A : α → P.X.TC} {b : ℤ},
        (∀ i, P.Shore (A i) b) → P.Shore (∏ i, A i) (Fintype.card α * (b + c)) := by
  filter_upwards [eventually_prod_bound (P.polarized_D 1)] with c hc α _ _ A b h
  constructor
  · intro n hn
    rw [map_prod]
    exact neutral_prod (fun i _ => (h i).calm hn)
  · rw [map_prod]
    exact hc (fun i => (h i).bound)

lemma bound_thick (P : Panel k d) {n : ℕ} (hn : 0 < n) :
    ∃ c : ℤ, 0 ≤ c ∧ ∀ {A : P.X.TC} {b}, P.Shore A b →
      (P.tcD n A).Bound (P.HD n) (b+c) := by
  have := Tilt.thickIncl_surjective P hn Nat.zero_lt_one
  obtain ⟨c,hc,f⟩ := bound_nil (P.polarized_D n) (P.X.thickIncl P.F.x hn)
  have e : (P.X.thickIncl P.F.x hn).lineMap (P.HD n) = P.HD 1 := thickIncl_lineMap ..
  refine ⟨c,hc,fun ha => f (ha.calm hn) ?_⟩
  rw [tcD_thin, e]
  exact ha.bound

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
