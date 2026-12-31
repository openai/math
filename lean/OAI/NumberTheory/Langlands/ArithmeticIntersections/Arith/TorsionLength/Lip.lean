module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Compare
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-! Continuity and Lipschitz bounds for alternate lengths bounded by the total one. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

open scoped Ac
open Filter Topology

variable {R : Arith} {P Q : R.G} (ℓ : TorsionLength R)
    (h : ∀ (X : R.C) [IsTorsion X], ℓ X ≤ R.deg X)

include h

theorem pole_le_edist (L M : Form P) :
    ℓ.pole L M (aid P) ≤ edist L M :=
  (ℓ.pole_le_total h ..).trans (Form.pole_aid_le_edist ..)

theorem pole_lip (L L' : Form P) (M M' : Form Q) (f : Mor P Q) :
    ℓ.pole L M f ≤ ℓ.pole L' M' f + (edist L L' + edist M M') := by
  have a := ℓ.pole_seq L L' M (aid _) f
  have b := ℓ.pole_seq L' M' M f (aid _)
  rw [Mor.aid_seq] at a
  rw [Mor.seq_aid] at b
  rw [add_left_comm, edist_comm M M']
  exact a.trans (add_le_add (ℓ.pole_le_edist h ..)
    (b.trans (add_le_add le_rfl (ℓ.pole_le_edist h ..))))

theorem lipschitz_pole (f : Mor P Q) :
    LipschitzWith 2 (fun z : Form P × Form Q => (ℓ.pole z.1 z.2 f).toReal) := by
  let p (z : Form P × Form Q) := ℓ.pole z.1 z.2 f
  have aux (x y) : p x ≤ p y + 2 * edist x y := by
    apply (ℓ.pole_lip h x.1 y.1 x.2 y.2 f).trans
    rw [Prod.edist_eq, two_mul]
    exact add_le_add le_rfl (add_le_add (le_max_left ..) (le_max_right ..))
  intro x y
  change edist (p x).toReal (p y).toReal ≤ _
  rw [ENNReal.coe_ofNat]
  rcases (le_top (a := 2 * edist x y)).eq_or_lt with e | e
  · rw [e]; exact le_top
  have a := aux x y
  have b := aux y x
  rw [edist_comm y x] at b
  rcases (le_top (a := p x)).eq_or_lt with z | z
  · have : p y = ⊤ := by
      by_contra hy
      exact (a.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hy, e⟩)).ne z
    simp [z, this]
  · have w := b.trans_lt (ENNReal.add_lt_top.mpr ⟨z, e⟩)
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal e.ne]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add', ← ENNReal.toReal_add w.ne e.ne]
      exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨w, e⟩).ne a
    · rw [sub_le_iff_le_add', ← ENNReal.toReal_add z.ne e.ne]
      exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨z, e⟩).ne b

theorem continuous_pole (f : Mor P Q) :
    Continuous (fun z : Form P × Form Q => ℓ.pole z.1 z.2 f) := by
  let p (z : Form P × Form Q) := ℓ.pole z.1 z.2 f
  change Continuous p
  rw [continuous_iff_continuousAt]
  have aux (x y) (he : edist x y < ⊤) (py : p y < ⊤) : p x < ⊤ := by
    rw [Prod.edist_eq, max_lt_iff] at he
    exact (ℓ.pole_lip h x.1 y.1 x.2 y.2 f).trans_lt
      (ENNReal.add_lt_top.mpr ⟨py, ENNReal.add_lt_top.mpr he⟩)
  intro x
  have hv : ∀ᶠ y in 𝓝 x, edist y x < ⊤ :=
    Metric.eball_mem_nhds _ (by simp)
  rcases (le_top (a := p x)).eq_or_lt with e | e
  · apply continuousAt_const (y := (⊤ : ENNReal)) |>.congr_of_eventuallyEq
    filter_upwards [hv] with y hy
    exact not_lt_top_iff.mp (fun g => (aux x y ((edist_comm ..).trans_lt hy) g).ne e)
  · have k : Continuous (fun z => ENNReal.ofReal (p z).toReal) :=
      ENNReal.continuous_ofReal.comp (ℓ.lipschitz_pole h f).continuous
    apply k.continuousAt.congr_of_eventuallyEq
    filter_upwards [hv] with y hy
    exact (ENNReal.ofReal_toReal (aux y x hy e).ne).symm

theorem delta_le (L M : Form P) :
    ENNReal.ofReal (ℓ.delta L M) ≤ edist L M :=
  (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    (ENNReal.ofReal_toReal_le.trans (ℓ.pole_le_edist h L M))

theorem lipschitz_deg (L : Form P) :
    LipschitzWith 1 (fun X : L.Component => ℓ.deg X) := by
  intro X Y
  rw [ENNReal.coe_one, one_mul]
  rcases le_total (ℓ.deg Y) (ℓ.deg X) with t|t
  · rw [edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t), ℓ.deg_sub]
    exact ℓ.delta_le h X.val Y.val
  · rw [edist_comm, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t), ℓ.deg_sub,
      edist_comm]
    exact ℓ.delta_le h Y.val X.val

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
