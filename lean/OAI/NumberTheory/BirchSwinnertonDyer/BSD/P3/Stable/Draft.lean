module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Peak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Measured

/-!
# Geometry for transfer with local depth bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open Stars Real Filter
variable {ι G : Type} [Group G] {p : Aster ι G → Prop}

/-- Monochrome, mass above bandwidth, short, with bounds. -/
structure Breeze (ℓ bw x U H : ℝ) (w : G → Window) : Prop where
  same : ∀ g g', w g = w g'
  mass : ∀ g, bw < (w g).mass
  short : ShortWind ℓ w
  fits : ∀ g, Fits x U H (w g)

/-- Insertions for one piece or overlap. -/
def Draft (ℓ : ℝ) (bw : ι → ℝ) (U H L : ℝ)
    {J : Finset ι} (e : Insertion p J) : Prop :=
  ∃ x ≥ L, ∀ i ∈ J, Breeze ℓ (bw i) x U H (e.w i)

variable [LinearOrder ι] {A B : Sample p}

/-- Late string join with local guidance. All piece/overlap windows at +x,
possibly different x. η is to be uniform across all L. -/
structure Drift (ℓ : ℝ) (bw : ι → ℝ) (U H η L : ℝ) (j : Join A B) : Prop where
  piece a k : Draft ℓ bw U H L ((j.tape a).piece k)
  overlap a k : Draft ℓ bw U H L ((j.tape a).overlap k)
  guides ⦃x y⦄ (le : x ≤ y) : Thread.Guides η (j.art x) (j.art y)

omit [Group G] [LinearOrder ι] in
lemma Draft.mono {ℓ bw U H L L'} {J : Finset ι} {e : Insertion p J}
    (h : Draft ℓ bw U H L e) (le : L' ≤ L) : Draft ℓ bw U H L' e :=
  let ⟨x,l,b⟩ := h; ⟨x,le.trans l,b⟩

lemma Drift.mono {ℓ bw U H η L L'} {j : Join A B}
    (h : Drift ℓ bw U H η L j) (le : L' ≤ L) : Drift ℓ bw U H η L' j :=
  ⟨fun a k => (h.piece a k).mono le, fun a k => (h.overlap a k).mono le, h.guides⟩

/-- Schedule for self-transfer at arbitrary lateness thresholds.
Same station, same projector. -/
structure Convoy (A : Sample p) (ℓ : ℝ) (bw : ι → ℝ) where
  station : Station A ℓ bw
  join : ℝ → Join A A
  U : ℝ
  H : ℝ
  η : ℝ
  pos : 0 < η
  likes L : station.likes (join L)
  drift L : Drift ℓ bw U H η L (join L)
  pair {L L' : ℝ} (le : L ≤ L') :
    ∃ j, Drift ℓ bw U H η L j ∧ j.Direct (join L) ∧ j.Direct (join L')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
