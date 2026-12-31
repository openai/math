module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Cable
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Throughput

/-!
# Transmission estimates across Zoom cables

These arguments handle the limit bookkeeping for the erasure at a queried
cutoff and for the final length bound into a finite test.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ENNReal
open TP
open Studio Scale
open scoped DC

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

variable {E : Point} (T : Zoom E) {X Y Z V : ℕ → DC E.R}

/--
Erasure at a stage goal `g`, up to the load of an auxiliary low-frequency
read `a`. The side tests are zero. The throughputs hypothesis is only
needed at the stage goal (in applications, it controls a fixed cutoff).
The uniform implication passed here is where the leg proof gets applied.
-/
theorem damp {ι : Type} [Finite ι] {U : ι → ℕ → DC E.R} {p : ℕ} (k : ℕ)
    {g : Cable X Y} {a : Cable X Z} {b : ∀ i, Cable X (U i)}
    {M : Submodule T.target.R (Wire T Y)} {r : ℝ≥0∞}
    (e : ∀ᶠ n in uf.f, ∀ z, (a n).H 1 z = 0 →
      (∀ i, (b i n).H 1 z = 0) → p ^ k • ((g n).H 1 z) = 0)
    (h : Meter T.target M p r) {x}
    (hx : send T g x ∈ M) (hb : ∀ i, send T (b i) x = 0) :
    load T.target (send T g x) ≤ load T.target (send T a x) := by
  apply load_le
  intro c hc
  apply h.erase_power (M.smul_mem c hx) k
  have ha : send T a (c • x) = 0 := by rwa [map_smul]
  have hb' (i) : send T (b i) (c • x) = 0 := by rw [map_smul,hb,smul_zero]
  rw [← map_smul]
  apply T.ext
  filter_upwards [T.eventually e, (send_null T).mp ha,
    eventually_all.mpr fun i => (send_null T).mp (hb' i),
    rep_nsmul T (send T g (c • x)) (p ^ k), send_live T g (c • x),
    T.rep_zero (X := fun n => (Y n).H 1)] with _ v w z t s u
  rw [t,s,u,v _ w z]

/-- Prepending an injective packer to the output loss. -/
theorem sideband {A B C : Type} [AddCommGroup A] [Module E.R A]
    [AddCommGroup B] [Module E.R B] [AddCommGroup C] [Module E.R C]
    (f : A →ₗ[E.R] B) (g : B →ₗ[E.R] C) (hf : Function.Injective f) :
    E.length (g.comp f).ker ≤ E.length g.ker := by
  let l : (g.comp f).ker →ₗ[E.R] g.ker := f.restrict (fun _ hx => hx)
  exact E.length_le_of_injective l (fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)))

theorem zoom_sub_length {D : ℕ → Type}
    [∀ n, AddCommGroup (D n)] [∀ n, Module E.R (D n)]
    (v : ∀ n, Submodule E.R (D n)) :
    T.target.length (T.submodule v) = T.target.length (T.Obj fun n => (v n : Type)) :=
  tendsto_nhds_unique (T.tendsto_submodule_length v) (T.tendsto_length _)

/-- Shrink the auxiliary postcard to afford a loss. -/
theorem loss_choice {c : ℝ≥0∞} (h : c ≠ ∞) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ c * ENNReal.ofReal r ≤ ENNReal.ofReal ε := by
  by_contra! hbad
  have k : ENNReal.ofReal ε = 0 := cheap zero_lt_one h (fun r hr => (hbad r hr.1 hr.2).le)
  exact (ENNReal.ofReal_pos.mpr he).ne' k

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
