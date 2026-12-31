module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HBar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Lane
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Seal

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale

open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E uf.ultra s κ}

/-- Row budget. Row indices need not be inhabited. -/
structure QBatch (I : ℕ → Type) : Prop where
  finite : ∀ n, Finite (I n)
  qp : QP' (fun n => (Nat.card (I n) : ℝ))

/-- Base modules to which we apply product transfer. -/
structure Raw (P : Packets K) (b : ℕ → ℝ) (T : Point.Transfer E uf.ultra s κ) where
  M : ℕ → Type
  [add : ∀ n, AddCommGroup (M n)]
  [moduleV : ∀ n, Module (E n).R (M n)]
  X : ∀ n, Paint K → Submodule (E n).R (M n)
  c : ℕ → ℝ

attribute [instance] Raw.add Raw.moduleV

variable (P b) in
/-- Normalized nonnegative volume. -/
def Raw.vol (d : Paint K) : ℝ :=
  ∏ᶠ j, max ((P.bed b).w d j) 0 / b j

namespace Raw

variable (U : Raw P b T)

/-- High sources and length model. Coefficient size including transfer weight is QP. -/
structure OK : Prop where
  pos : ∀ j, 0 < b j
  finite : ∀ n, s n ≠ ⊤
  nonneg : ∀ n, 0 ≤ U.c n
  qp : QP' (fun n => (s n).toReal * U.c n)
  source : ∀ n, (P.bar b).Source (U.X n)
  length (n : ℕ) (d : Paint K) : (P.bar b).High d →
    (E n).length (U.X n d) = ENNReal.ofReal (U.c n * vol P b d)

variable (I : ℕ → Type)

abbrev ambient := T.lanes (fun n (_ : I n) => U.M n)

/-- Base seal criterion for apart short seams, with hyper pin.
No QP assumption on thresholds. -/
def Air : Prop :=
  ∀ (r : Pair) (x y : HS I K), 0 ≤ x → 0 ≤ y → x.Short → y.Short → x.Apart y →
    ∀ j ∈ r.ends, ∃ h : HP I K, h.IsPin ∧ ∀ᶠ n in uf.f, ∀ i,
      (P.bar b).Seal (U.X n) (stitch r (reps x n i)) (stitch r (reps y n i))
        (mark j (reps h n i))

variable {I}

abbrev take (f : ∀ n, I n → Submodule (E n).R (U.M n)) :
    Submodule T.target.R (U.ambient I) :=
  T.lane (M := fun n _ => U.M n) f

/-- The raw hyper family. -/
def w (d : HD I K) : Submodule T.target.R (U.ambient I) :=
  U.take (fun n i => U.X n (reps d n i))

lemma w_eq {d : HD I K} {f} (h : Draw d f) :
    U.w d = U.take (fun n i => U.X n (f n i)) := by
  refine T.lane_congr ?_
  exact h.eventually.mono fun _ e i => congrArg _ (e i)

lemma mem_w {d : HD I K} {z : U.ambient I} :
    z ∈ U.w d ↔ ∀ᶠ ω in T.env, ∀ i, T.rep z ω i ∈ U.X _ (reps d _ i) :=
  T.mem_lane _

end Raw
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
