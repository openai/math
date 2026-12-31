module

public import OAI.NumberTheory.Langlands.BlochKato.Radar
public import OAI.NumberTheory.Langlands.BlochKato.Corner
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Stamp

/-!
# Survey

First stage of local jet laws. An overall invariant mean gap along widths
and its phase-local readings, compatible with larger workspaces
(each of which opens a single prime to the full phase sigma algebra).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Fam _root_.MeasureTheory Filter Topology
open scoped ENNReal

section
variable {α : Type*}

/-- A coordinate. -/
def eye : Bool → α × α → α
  | false => Prod.fst
  | true => Prod.snd

@[simp] lemma eye_false : eye (α := α) false = Prod.fst := rfl

@[simp] lemma eye_true : eye (α := α) true = Prod.snd := rfl

@[fun_prop] lemma measurable_eye [MeasurableSpace α] (i) : Measurable (eye (α := α) i) := by
  cases i
  · exact measurable_fst
  · exact measurable_snd
end

/-- Total gap, invariant average of lengths along growing widths. -/
structure Total {D : DivSys} {F : Fam D} (J : Gap F) : Prop where
  cut (p x y) : J (F.cut p x) (F.cut p y) = J x y
  aut (σ : F.Aut) (x y) : J (σ x) (σ y) = J x y
  limit {x y} {l : ℝ≥0∞}
    (h : ∀ v, Tendsto (fun t => F.ell (path v t) x y) atTop (𝓝 l)) : J x y = l

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

/-- Local gaps at a prime, either on base or in a corner. -/
structure Scan {p : Nat.Primes} (J : Gap F) (j : PhasePair G p → Gap F) : Prop where
  total : Total J
  cut (z d x y) : j z (F.cut d x) (F.cut d y) = j z x y
  meas (x y) : AEMeasurable (fun z => j z x y) (legMeasure G p)
  cost (x y) : ∫⁻ z, j z x y ∂(legMeasure G p) ≤ J x y
  off (i) {a} (ha : 0 ≤ a) :
    ∀ᵐ z ∂(legMeasure G p), B.depth p a (eye i z) = 0 →
      ∀ x, j z x (F.cut (B.ax i a) x) = 0

/-- Gaps on base with compatibility through raw extension. -/
structure Survey (c : Corners F) (sym : F.Aut → Prop)
    (J : Gap F) (j : (p : Nat.Primes) → PhasePair G p → Gap F) : Prop where
  total : Total J
  scan {p} (hp : p ∈ B.good) : Scan J (j p)
  aut {p} (hp : p ∈ B.good) (z) {σ} (h : sym σ) (x y) : j p z (σ x) (σ y) = j p z x y
  cost (x y) :
    (∑' p : B.good, ∫⁻ z, j p z x y ∂(legMeasure G p)) ≤ J x y
  corner (p : B.good) :
    ∃ J' j', Scan J' j' ∧ ∀ z x y,
      j' z ((c.atPrime p).inc.hom x) ((c.atPrime p).inc.hom y) = j p z x y
  rect {M : F.Model} (hM : M.FiniteChi) {x y} (h : F.Cell x y)
      {p} (hp : p ∈ B.good) (z) {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    j p z (M.sect x y) (F.rect p a b (M.sect x y)) =
      ENNReal.ofReal ((rk y - rk x) * a * b)

abbrev _root_.OAI.NumberTheory.Langlands.BlochKato.Radar.Surveyed (R : Radar F) (c : Corners F) :=
  Survey c R.symm R.J R.j

variable {p : Nat.Primes} {J : Gap F} {j : PhasePair G p → Gap F} {x y : F} {r : ℝ}

lemma Scan.cost_stamp (s : Scan J j) (h : Stamp x y 0 0 r) :
    ∫⁻ z, j z x y ∂(legMeasure G p) ≤ ENNReal.ofReal r :=
  (s.cost x y).trans_eq (s.total.limit h.tendsto)

lemma Scan.finite (s : Scan J j) (h : Stamp x y 0 0 r) :
    ∀ᵐ z ∂(legMeasure G p), j z x y < ⊤ :=
  ae_lt_top' (s.meas x y) ((s.cost_stamp h).trans_lt ENNReal.ofReal_lt_top).ne

end OAI.NumberTheory.Langlands.BlochKato.Transverse
