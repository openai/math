module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Book
import OAI.NumberTheory.Langlands.BlochKato.Curve.Picone

/-! Pointwise variance suprema. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse
open Section Fam Model _root_.MeasureTheory _root_.Filter _root_.Topology
open scoped ENNReal RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
  {m : Mesh} {n : ℕ}

/-- Choice of strictly bent polygon. -/
abbrev Strike (m : Mesh) := {P : Curve m // ∀ i, 0 < P.curv i}

namespace Strike

def base (m : Mesh) : Strike m :=
  ⟨Curve.mk (fun _ => 1), fun _ => zero_lt_one⟩

def bid (V : m.Index → ℝ) (P : Strike m) :=
  ∑ s : m.Index, P.val.curv s / P.val.eval s.val * V s

def price (V : m.Index → ℝ) :=
  ‖Curve.canopy (fun s => Real.sqrt (V s))‖ ^ 2

private lemma here (P : Strike m) (s) :
    P.val.curv s * s.val ≤ P.val.eval s.val := by
  simpa only [Curve.eval, min_self] using Finset.single_le_sum
    (f := fun j => P.val.curv j * min j.val s.val)
    (fun j _ => mul_nonneg (P.property j).le (le_min j.pos.le s.pos.le))
    (Finset.mem_univ s)

private lemma pos (P : Strike m) (s : m.Index) : 0 < P.val.eval s.val :=
  (mul_pos (P.property s) s.pos).trans_le (here ..)

lemma cont (V : m.Index → ℝ) : Continuous (bid V) := by
  unfold bid
  refine continuous_finsetSum _ fun s _ => Continuous.mul (.div ?_ ?_ (fun P => (pos P s).ne'))
    continuous_const
  · exact (continuous_apply s).comp (Curve.continuous_curv continuous_subtype_val)
  · exact Curve.continuous_eval continuous_subtype_val continuous_const

variable {V : m.Index → ℝ} (h : ∀ s, 0 ≤ V s)
include h

lemma lub : IsLUB (Set.range (bid V)) (price V) := by
  have hh := Curve.canopy_isLUB (fun s => Real.sqrt (V s)) (fun s => Real.sqrt_nonneg _)
  simp only [Real.sq_sqrt (h _)] at hh
  constructor
  · rintro _ ⟨P,rfl⟩
    exact hh.1 ⟨P.val, P.property, rfl⟩
  · intro b hb
    apply hh.2
    rintro _ ⟨P,hP,rfl⟩
    exact hb ⟨⟨P,hP⟩,rfl⟩

lemma nonneg (P : Strike m) : 0 ≤ bid V P :=
  Finset.sum_nonneg fun s _ => mul_nonneg (div_nonneg (P.property s).le (pos P s).le) (h s)

lemma vertex (s) : V s / s.val ≤ price V := by
  simpa only [price, Real.sq_sqrt (h s)] using
    Curve.vertex_le_canopy (fun i => Real.sqrt (V i)) s (Real.sqrt_nonneg _)

lemma upper : price V ≤ ∑ s, V s / s.val := by
  apply (lub h).2
  rintro _ ⟨P,rfl⟩
  refine Finset.sum_le_sum fun s _ => ?_
  have hs : P.val.curv s / P.val.eval s.val ≤ 1 / s.val :=
    (div_le_div_iff₀ (pos P s) s.pos).mpr (by simpa only [one_mul] using here P s)
  refine (mul_le_mul_of_nonneg_right hs (h s)).trans ?_
  rw [div_mul_eq_mul_div, one_mul]

end Strike
end OAI.NumberTheory.Langlands.BlochKato.Transverse
