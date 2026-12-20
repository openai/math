module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Fiber
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Call
public import OAI.NumberTheory.BSD.RADCOM.C13.DefectLimit

/-!
# Rules of cut calculus used in conservation

Isolates dependencies on pencil exactness, saturation and slope
theory needed in the numerical degree calculations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet OAI.NumberTheory.HeckeWeil.AR

/-- Bundle-level interval call estimates. -/
structure IntervalRule (W : Coh) : Prop where
  sound {V l h} : W.Reg V l → W.Reg V h → l ≤ h →
    let d := W.deg V h - W.deg V l
    let r := len h - len l
    (∀ u, d + u * r ≤ iCall V l h u) ∧
    Filter.Tendsto (fun u => iCall V l h u - u * r) Filter.atTop (nhds d)
  grade {V l h x} : W.Reg V l → W.Reg V h → W.Reg V x → l ≤ h →
    ∀ u, W.deg V (h ⊓ x) - W.deg V (l ⊓ x) +
      u * (len (h ⊓ x) - len (l ⊓ x)) ≤ iCall V l h u
  ambient {V} : W.Bundle V → ∀ u,
    iCall V ⊥ (W.η.ob V).full u = (W.slope V).call (-u)
  put {V x} : W.Reg V x → (W.slope V).put 0 = 0 → W.deg V x ≤ W.d V

variable {T : Tower} {W : Coh} (F : Pen T W.C)

/-- Numerical data of a cut. -/
def cutMeter (X : HMat ℕ → W.G.Cut) : Meter (HMat ℕ) where
  r b := len (X b)
  d := F.cutDeg X
  c := call F ⊥ X

structure MixedRule [W.Linear KB] (m u : Finset ℕ) : Prop where
  bot : Flat F ⊥
  full : Flat F F.gen.full
  slice {b} : b ∈ F.dom → Mixed (F.slice u b) ∅ u 0
  rank {X} : Lex F X →
    ∀ ⦃b⦄, b ∈ F.dom → ∀ ⦃b'⦄, b' ∈ F.dom → b.onSet m = b'.onSet m →
      len (X b) = len (X b')

  rank_affine {X} : Flat F X →
    ∀ ⦃b⦄, b ∈ F.dom → ∀ ⦃x⦄, Step (m ∪ u) x →
      d2 (fun v => len (X v)) b x x = 0

  ambient_affine {b} : b ∈ F.dom → ∀ ⦃x⦄, Step (m ∪ u) x →
    d2 (F.cutDeg F.gen.full) b x x = 0

  mono {L H} : Pair F L H →
    ∀ ⦃b⦄, b ∈ F.dom → ∀ ⦃b'⦄, b' ∈ F.dom → b ≤ b' → ∀ s,
      call F L H s b ≤ call F L H s b'

  slow {L H} : Pair F L H →
    ∀ ⦃b⦄, b ∈ F.dom → ∀ ⦃x : HMat ℕ⦄, x.Width u → 0 ≤ x → ∀ s,
      diff (call F L H s) b x ≤ diff (F.cutDeg H) b x - diff (F.cutDeg L) b x

  convex {X} : Lex F X →
    ∀ ⦃b⦄, b ∈ F.dom → ∀ ⦃x⦄, Step (m ∪ u) x →
      ∀ s, 0 ≤ d2 (call F ⊥ X s) b x x

  /-- Comparison of call defects via factoring a row of products
  through a mixed pencil row. -/
  mixedStep {X} : Lex F X →
    ∀ ⦃c p v⦄, Row m c p → Row u c v →
      MixedStep F.dom p.sq v.sq (p.cross v) (cutMeter F X)

class RuleService : Prop where
  interval (W : Coh) [W.Strict] [W.Metric] : IntervalRule W
  mixed {T : Tower} [T.Laws] {W : Coh}
      [W.Strict] [W.Metric] [W.TensorCompat] [W.Linear KB]
      {F : Pen T W.C} {m u t} : Mixed F m u t → MixedRule F m u

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
