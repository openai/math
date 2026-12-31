module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Polar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.GaugeIneq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-! Triangle inequality for replica distance. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith}
variable {l : R.C → ℝ} {M : R.C}

lemma deg_size (R : Arith) : IsTorsionSize R.deg :=
  (IsBoundedSize.degree R).toIsTorsionSize

lemma size_right (s : IsTorsionSize l) {X Y Z : R.C} [IsTorsion X] [IsTorsion Y]
    {u : Mor X Y} {v : Mor Y Z} (h : ExactA u v ∧ v.Epic) :
    l Y ≤ l X + l Z := by
  rw [s.add ⟨v.ker.incl_monic, v.exact_ker, h.2⟩, ← h.1.range]
  exact add_le_add (s.le_of_epic
    (u.ker.proj_epic.seq u.quotKerIsoRange.hom_epic)) le_rfl

lemma size_cover (s : IsTorsionSize l) {A : R.Bundle} {p : Mor A.obj M} (hp : p.Epic)
    (X : R.C) [IsTorsion X] : l (M ⊗ₒ X) ≤ A.rank * l X := by
  rw [← s.tensor]
  exact s.le_of_epic ((R.rightExact_right X).map_epic hp)

variable (f g : Gauge R)

lemma size_quot (s : IsTorsionSize l) (X : R.C) [IsTorsion X] :
    l (X ⊗ₒ f.U.quot) ≤ f.B.rank * l X := by
  rw [s.iso (tBraid ..)]
  exact size_cover s f.U.proj_epic X

instance (X : R.C) [IsTorsion X] : IsTorsion (f.probe X) :=
  inferInstanceAs (IsTorsion (X ◁ₐ f.U.proj).ker.obj)

lemma size_probe (s : IsTorsionSize l) (X : R.C) [IsTorsion X] :
    f.B.rank * l X = l (f.probe X) + l (X ⊗ₒ f.U.quot) := by
  rw [← s.tensor, s.iso (tBraid ..)]
  exact s.add (f.short X)

lemma probe_gap :
    R.deg (f.probe g.U.quot) = f.B.rank * g.B.rank * f.gap g := by
  rw [gap, pair_comm, pair, mass]
  have := f.pos
  have := g.pos
  field_simp
  linarith [f.size_probe (deg_size R) g.U.quot]

lemma bill_triangle {A : R.Bundle} {p : Mor A.obj M} (hp : p.Epic) :
    g.bill M ≤ f.bill M + A.rank * f.gap g := by
  have endgame : f.B.rank * R.deg (M ⊗ₒ g.U.quot) ≤
      A.rank * (f.B.rank * g.B.rank * f.gap g) + g.B.rank * R.deg (M ⊗ₒ f.U.quot) := by
    rw [f.B.rank_eq_rk, ← (deg_size R).tensor_right, ← f.B.rank_eq_rk,
      R.deg_iso (tAssoc ..), ← probe_gap]
    calc
      _ ≤ R.deg (M ⊗ₒ f.probe g.U.quot) + R.deg (M ⊗ₒ (g.U.quot ⊗ₒ f.U.quot)) :=
        size_right (deg_size R) (X := M ⊗ₒ f.probe g.U.quot)
          (Y := M ⊗ₒ (g.U.quot ⊗ₒ f.B.obj)) (R.rightExact_left M
          (f.short g.U.quot).exact (f.short g.U.quot).epic)
      _ ≤ _ := by
        refine add_le_add (size_cover (deg_size R) hp _) ?_
        let iso : IsoA (M ⊗ₒ (g.U.quot ⊗ₒ f.U.quot)) ((M ⊗ₒ f.U.quot) ⊗ₒ g.U.quot) :=
          ((tLeft M).iso (tBraid ..)).trans (tAssoc ..).symm
        rw [R.deg_iso iso]
        exact g.size_quot (deg_size R) _
  unfold bill
  have := f.pos
  have := g.pos
  field_simp
  linarith

lemma gap_triangle (k : Gauge R) : f.gap k ≤ f.gap g + g.gap k := by
  change k.mass - f.pair k ≤ f.gap g + (k.mass - g.pair k)
  rw [pair_comm f, pair_comm g, pair_bill k f, pair_bill k g]
  have := k.pos
  field_simp
  linarith [bill_triangle f g k.U.proj_epic]

lemma triangle (k : Gauge R) : f.delta k ≤ f.delta g + g.delta k := by
  rw [delta_gap, delta_gap, delta_gap]
  linarith [gap_triangle f g k, gap_triangle k g f]

section sequences

variable {a b c : ℕ → Gauge R}

lemma Equivalent.symm (h : Equivalent a b) : Equivalent b a := by
  unfold Equivalent
  exact h.congr (fun _ => delta_comm ..)

lemma glue {α} {l : Filter α} {a b c : α → Gauge R}
    (h : Tendsto (fun i => (a i).delta (b i)) l (𝓝 0))
    (k : Tendsto (fun i => (b i).delta (c i)) l (𝓝 0)) :
    Tendsto (fun i => (a i).delta (c i)) l (𝓝 0) :=
  squeeze_zero (fun _ => delta_nonneg ..) (fun _ => triangle ..) (by simpa using h.add k)

lemma Equivalent.trans (h : Equivalent a b) (k : Equivalent b c) : Equivalent a c :=
  glue h k

lemma diag_tendsto {α} {f : α × α → ℝ} [Preorder α] {t}
    (h : Tendsto f atTop (𝓝 t)) : Tendsto (fun i => f (i,i)) atTop (𝓝 t) :=
  h.comp tendsto_atTop_diagonal

lemma Effective.self (h : Effective a) : Equivalent a a := by
  have k := diag_tendsto h
  exact k

lemma fst_limit : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_fst

lemma snd_limit : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := by
  rw [← prod_atTop_atTop_eq]
  exact tendsto_snd

private lemma cauchy_congr {G : Type} (d : G → G → ℝ)
    (nn : ∀ x y, 0 ≤ d x y)
    (tr : ∀ x y z, d x z ≤ d x y + d y z)
    {a b : ℕ → G}
    (h : Tendsto (fun i : ℕ × ℕ => d (a i.1) (a i.2)) atTop (𝓝 0))
    (p : Tendsto (fun i => d (b i) (a i)) atTop (𝓝 0))
    (q : Tendsto (fun i => d (a i) (b i)) atTop (𝓝 0)) :
    Tendsto (fun i : ℕ × ℕ => d (b i.1) (b i.2)) atTop (𝓝 0) := by
  have j := (p.comp fst_limit).add (h.add (q.comp snd_limit))
  rw [add_zero, add_zero] at j
  exact squeeze_zero (fun _ => nn ..)
    (fun _ => (tr ..).trans (add_le_add le_rfl (tr ..))) j

lemma Effective.congr (h : Effective a) (k : Equivalent a b) : Effective b :=
  cauchy_congr delta delta_nonneg triangle h k.symm k

lemma Equivalent.tendsto_mass (h : Equivalent a b) {t : ℝ}
    (k : Tendsto (fun n => (b n).mass) atTop (𝓝 t)) :
    Tendsto (fun n => (a n).mass) atTop (𝓝 t) := by
  have d : Tendsto (fun n => (a n).mass - (b n).mass) atTop (𝓝 0) :=
    squeeze_zero_norm (fun _ => Real.norm_eq_abs _ ▸ abs_mass ..) h
  simpa using d.add k

/-- Convergence to an ideal. -/
def Lands (a : ℕ → Gauge R) (I : R.Ideal) :=
  Equivalent a (fun _ => ofIdeal I)

variable {I J : R.Ideal}

lemma Lands.mass (h : Lands a I) : Tendsto (fun n => (a n).mass) atTop (𝓝 I.mass) :=
  Equivalent.tendsto_mass h (ideal_mass I ▸ tendsto_const_nhds)

lemma Lands.effective (h : Lands a I) : Effective a := by
  refine Effective.congr ?_ (Equivalent.symm h)
  unfold Effective
  simp only [delta_self_ideal]
  exact tendsto_const_nhds

lemma Lands.unique (h : Lands a I) (k : Lands a J) : I = J := by
  have d := tendsto_nhds_unique tendsto_const_nhds
    (Equivalent.trans (Equivalent.symm h) k)
  have e : (ofIdeal J).delta (ofIdeal I) = 0 := (delta_comm ..).trans d
  apply le_antisymm
  · rw [← below_ideals, below_iff_gap]
    exact (gap_le_delta ..).trans d.le
  · rw [← below_ideals, below_iff_gap]
    exact (gap_le_delta ..).trans e.le

end sequences

/-- Completeness property for the ambient. -/
class CompleteReplica (R : Arith) : Prop where
  complete {a : ℕ → Gauge R} : Effective a → ∃ I, Lands a I

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
