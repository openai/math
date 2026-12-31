module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Double
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone

/-!
# Lengths in duplicated transfer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Function Filter
open scoped ENNReal

variable {I : Type} {src : I → Point} {u : Ultrafilter I} {s : I → ℝ≥0∞}
 {κ : I → Cardinal.{0}} (T : Point.Transfer src u s κ)

open scoped Topology

variable (X : I → Type) [∀ i, AddCommGroup (X i)] [∀ i, Module (src i).R (X i)]

lemma double_stone (h : ∀ᶠ i in u, Cardinal.mk (X i) ≤ κ i) :
    T.target.Stone (Double T X) :=
  Point.Stone.pi fun _ => T.stone X h

lemma double_length :
    T.target.length (Double T X) = 2 * T.target.length (T.Obj X) := by
  unfold Double
  refine (T.target.length_pi (fun _ : Bool => T.Obj X)).trans ?_
  simp [two_mul]

lemma tendsto_double :
    Tendsto (fun i => (2*s i) * (src i).length (X i)) u (𝓝 (T.target.length (Double T X))) := by
  simp_rw [double_length,two_mul,add_mul]
  exact (T.tendsto_length X).add (T.tendsto_length X)

variable {X} {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module (src i).R (Y i)]

lemma twice_ker (f : ∀ i, X i →ₗ[(src i).R] Y i) :
    T.target.length (twice T f).ker = T.target.length (Double T (fun i => (f i).ker)) := by
  let g := fun i => (f i).ker.subtype
  have eq : (twice T f).ker = (twice T g).range :=
    LinearMap.exact_iff.mp (twice_exact T fun i => LinearMap.exact_iff.mpr (by simp [g]))
  rw [eq]
  exact T.target.length_range_of_injective _ (twice_inj T fun _ => Subtype.val_injective)

lemma twice_coker (f : ∀ i, X i →ₗ[(src i).R] Y i) :
    T.target.length (Double T Y ⧸ (twice T f).range) =
      T.target.length (Double T (fun i => Y i ⧸ (f i).range)) := by
  let g := fun i => (f i).range.mkQ
  have eq : (twice T g).ker = (twice T f).range :=
    LinearMap.exact_iff.mp (twice_exact T fun i => LinearMap.exact_iff.mpr (by simp [g]))
  rw [← eq,T.target.length_quotient,← T.target.length_range,
      LinearMap.range_eq_top.mpr (twice_epi T fun i => (f i).range.mkQ_surjective)]
  exact T.target.length_top

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
