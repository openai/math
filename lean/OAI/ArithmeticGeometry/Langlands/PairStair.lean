module

public import OAI.NumberTheory.Langlands.StairTotal
public import OAI.NumberTheory.Langlands.Panel.EvalAPI
import OAI.NumberTheory.Langlands.EvalBasic

/-!
# Pairing estimate for staircases

Support estimate for lines (or cohyperplanes) computed on individual layouts,
perturbed within a local-field frame, in a stripe varying on a common coarsening.
The total is expressed in stripe endpoints. We allow an optional fee on two prefix
readings of the stripe.

Use `[PairStair]`. The estimate is `PairStair.full`; see also the versions `.noFee`
(no fee) and `.const` (no fee and constant stripe; this also assumes `[Panel.EvalAPI]`).
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

section

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Local displacement error; `r` will be rate × number of copies × frame loss k. -/
def stairNoise (N r : ℝ) : ℝ :=
  √((2 * N * absDegree K * Real.log (resChar K).val) * r)

/-- Total error; `t` will be layout error η times amplitude bound per reading. -/
def stairError (N r t : ℝ) : ℝ :=
  Panel.evalConst * (N + 1) * (stairNoise K N r + N * t)

open Filter Topology

theorem tendsto_stairError (N : ℝ) {τ : Type*} {l : Filter τ} {r t : τ → ℝ}
    (hr : Tendsto r l (𝓝 0)) (ht : Tendsto t l (𝓝 0)) :
    Tendsto (fun i ↦ stairError K N (r i) (t i)) l (𝓝 0) := by
  simpa [stairError, stairNoise] using
    (((hr.const_mul (2 * N * absDegree K * Real.log (resChar K).val)).sqrt.add
      (ht.const_mul N)).const_mul (Panel.evalConst * (N+1)))

end

class PairStair : Prop where
  full {Ω K : Type} [Finite Ω] [Nonempty Ω]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    [Abel D] [Measured D] [LengthComplete D] {X : C}
    {ι κ : Type} [Fintype ι] [Nonempty ι] [Finite κ]
    {n k : ℕ} {η B : ℝ} {σ : ι → Type} [∀ i, Finite (σ i)] {α : Type} [Finite α]
    (P : Panel Ω C D) (dir : StairSide)
    (s : α → Stripe Ω (κ → ι → Word K n)) (r : ∀ i, σ i → ι → K)
    {L : Layout X α} {M : ∀ i, Layout X (σ i)} {a : ∀ i, σ i → α}
    (hη : 0 < η) (hL : L.Fine (η ^ 2)) (hM : ∀ i, (M i).Fine (η ^ 2))
    (hc : ∀ i, (M i).Refines (len C) L (a i) (η ^ 8))
    (hs : P.Calm (fun j ↦ (s j).full.point) B)
    {f : α → ι → ι → K} (hf : ∀ j, ApproxBasis (f j) k)
    (hr : ∀ i x, dist (r i x) (f (a i x) i) ≤ (((resChar K).val : ℝ) ^ (k+1))⁻¹)
    {p q : α → Reading Ω} (hp : ∀ j, p j ≤ q j) (hq : ∀ j, q j ≤ (s j).base)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (z : Score2 (Sb (P.J X))) :
    ∑ i, pairing (P.eval (M i) fun x ↦
      ((s (a i x)).along dir (Word.redVec n (r i x))).point.add
        (stairFee u v (p (a i x)) (q (a i x)))) z ≤
    pairing (P.eval L fun j ↦
      (dir.total (Fintype.card ι) (s j).base (s j).full).add
        ((stairFee u v (p j) (q j)).scale (Fintype.card ι))) z +
      stairError K (Fintype.card ι) (P.rate * Nat.card κ * k) (η * ((1+u+v) * B)) * dist z 0

namespace PairStair

variable [PairStair] {Ω K : Type} [Finite Ω] [Nonempty Ω]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
  [Abel D] [Measured D] [LengthComplete D] {X : C}
  {ι κ : Type} [Fintype ι] [Nonempty ι] [Finite κ]
  {n k : ℕ} {η B : ℝ} {σ : ι → Type} [∀ i, Finite (σ i)]

theorem noFee {α : Type} [Finite α]
    (P : Panel Ω C D) (dir : StairSide)
    (s : α → Stripe Ω (κ → ι → Word K n)) (r : ∀ i, σ i → ι → K)
    {L : Layout X α} {M : ∀ i, Layout X (σ i)} {a : ∀ i, σ i → α}
    (hη : 0 < η) (hL : L.Fine (η ^ 2)) (hM : ∀ i, (M i).Fine (η ^ 2))
    (hc : ∀ i, (M i).Refines (len C) L (a i) (η ^ 8))
    (hs : P.Calm (fun j ↦ (s j).full.point) B)
    {f : α → ι → ι → K} (hf : ∀ j, ApproxBasis (f j) k)
    (hr : ∀ i x, dist (r i x) (f (a i x) i) ≤ (((resChar K).val : ℝ) ^ (k+1))⁻¹)
    (z : Score2 (Sb (P.J X))) :
    ∑ i, pairing (P.eval (M i) fun x ↦
      ((s (a i x)).along dir (Word.redVec n (r i x))).point) z ≤
    pairing (P.eval L fun j ↦ dir.total (Fintype.card ι) (s j).base (s j).full) z +
      stairError K (Fintype.card ι) (P.rate * Nat.card κ * k) (η * B) * dist z 0 := by
  simpa only [stairFee, Reading.point_bot, BookPoint.zero_scale le_rfl,
    BookPoint.zero_scale (Nat.cast_nonneg _), BookPoint.add_zero, add_zero, one_mul] using
    full P dir s r hη hL hM hc hs hf hr (q := fun _ ↦ ⊥)
      (fun _ ↦ (bot_le : (⊥ : Reading Ω) ≤ ⊥)) (fun _ ↦ bot_le) le_rfl le_rfl z

theorem const [Panel.EvalAPI] (P : Panel Ω C D) (dir : StairSide)
    (s : Stripe Ω (κ → ι → Word K n)) (r : ∀ i, σ i → ι → K)
    {M : ∀ i, Layout X (σ i)} (hη : 0 < η) (hM : ∀ i, (M i).Fine (η ^ 2))
    (hs : P.amp s.full.point ≤ B)
    {f : ι → ι → K} (hf : ApproxBasis f k)
    (hr : ∀ i x, dist (r i x) (f i) ≤ (((resChar K).val : ℝ) ^ (k+1))⁻¹)
    (z : Score2 (Sb (P.J X))) :
    ∑ i, pairing (P.eval (M i) fun x ↦ (s.along dir (Word.redVec n (r i x))).point) z ≤
    pairing (P.book X (dir.total (Fintype.card ι) s.base s.full)) z +
      stairError K (Fintype.card ι) (P.rate * Nat.card κ * k) (η * B) * dist z 0 := by
  have h := hM (Classical.arbitrary _)
  have hL := Layout.Fine.trivial h.pos h.one h.size
  have hc (i : ι) : (M i).Refines (len C) (Layout.triv X) (fun _ ↦ ()) (η ^ 8) := by
    apply Layout.refines_triv
    simpa only [← pow_mul] using (hM i).defect
  simpa only [Layout.triv, P.evalSpec.split_const] using
    noFee P dir (fun _ ↦ s) r hη hL hM hc (P.calm_const hs) (fun _ ↦ hf) hr z

end PairStair
end OAI.ArithmeticGeometry.Langlands
