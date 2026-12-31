module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.ScatterBare
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.ScatterWeight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistBare
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamScene
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Fit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBasic

/-!
# Principal row law (Beam.6), after tuning

`ScatterLaw.link` is the main scattering comparison, through receipt.
Work at an installed row driving a link; no price hypotheses needed.
`BareLaw.sharp` applies on fundamental traces at caps supporting
the desired helicity shift; weighted comparison gives fixed power
accuracy, central comparison weaker accuracy but geometry known
before tuning. `BareLaw.screen` at smaller profile caps and single
screen mismatch gains χ/2 and gives pointwise screen comparisons.
Errors are always in split coordinates, hence no loss in reusing
such profiles. For cap propagation see `Beam` and `Twist`.

See `Scatter` for the theorem.

For single-color operations `BareLaw` offers further comparisons:
the terms with a wrong helicity input at **only the last leaf**
vanish, as does the wrong output on all-positive inputs.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth

set_option autoImplicit false

open Ep (K)

/-- Test leaf costs with aggregate lower bound `c` for a valid row.
`P` required at each input with its own (real, standard) cost.
The sum clause only matters on valid rows, as reflected by
its cardinality condition. -/
def RowCost (r : ℋ Far.Row) (c : ℝ) (P : (ℋ Addr) → ℝ → Prop) : Prop :=
  ∃ b : ℋ (Addr → ℝ),
    Ev ((r.inputs.card = 3 ∨ r.inputs.card = 4) → c ≤ ∑ i ∈ r.inputs, b i) ∧
    ∀ i : ℋ Addr, Ev (i ∈ r.inputs) → ∃ p : ℝ, Ev (b i = p) ∧ P i p

namespace RowCost

variable {r : ℋ Far.Row} {P Q : (ℋ Addr) → ℝ → Prop} {p c c' : ℝ}

theorem mono (h : RowCost r c P) (hc : c' ≤ c) : RowCost r c' P :=
  h.imp fun _ h => ⟨h.1.mono (fun e k => hc.trans (e k)), h.2⟩

theorem map (h : RowCost r c P) (f : ∀ i : ℋ Addr, Ev (i ∈ r.inputs) → ∀ q, P i q → Q i q) :
    RowCost r c Q :=
  h.imp fun _ h => ⟨h.1, fun i hi => (h.2 i hi).imp fun q k => ⟨k.1, f i hi q k.2⟩⟩

theorem common (h : ∀ i : ℋ Addr, Ev (i ∈ r.inputs) → P i p)
    (h₃ : c ≤ 3*p) (h₄ : c ≤ 4*p) : RowCost r c P := by
  refine ⟨fun _ => p, Ev.all ?_, fun i hi => ⟨p, Ev.all rfl, h i hi⟩⟩
  intro
  rintro (he | he)
  · simpa [he, nsmul_eq_mul] using h₃
  · simpa [he, nsmul_eq_mul] using h₄

theorem zero (h : ∀ i : ℋ Addr, Ev (i ∈ r.inputs) → P i 0) : RowCost r 0 P :=
  common h (mul_zero _).ge (mul_zero _).ge

theorem three (hp : 0 ≤ p) (h : ∀ i : ℋ Addr, Ev (i ∈ r.inputs) → P i p) :
    RowCost r (3 * p) P :=
  common h le_rfl (mul_le_mul_of_nonneg_right (by norm_num) hp)

theorem four (hp : p ≤ 0) (h : ∀ i : ℋ Addr, Ev (i ∈ r.inputs) → P i p) :
    RowCost r (4 * p) P :=
  common h (mul_le_mul_of_nonpos_right (by norm_num) hp) le_rfl

theorem one {s : ℋ Addr} (hs : Ev (s ∈ r.inputs))
    (h : ∀ i : ℋ Addr, Ev (i = s) → P i c)
    (h' : ∀ i : ℋ Addr, Ev (i ∈ r.inputs) → Ev (i ≠ s) → P i 0) :
    RowCost r c P := by
  refine ⟨fun i => if i = s then c else 0, hs.mono ?_, fun i hi => ?_⟩
  · intro _ hs _
    simp only [Finset.sum_ite_eq', hs, ite_true, le_refl]
  · have he : Ev (i = s) ∨ Ev (i ≠ s) := Ev.or_iff.mp (Ev.all (em _))
    rcases he with e | e
    · exact ⟨c, e.mono (fun e => ite_eq_left e), h i e⟩
    · exact ⟨0, e.mono (fun e => ite_eq_right e), h' i hi e⟩

end RowCost

namespace Gate

/-- Receiving socket on an output row. -/
abbrev receiver (g : Gate) (k : Addr) : Socket := g.sends (g.recipe.row k).out

def readPos [Epoch] [Cur] (g : Gate) (u : Addr → Profile) (i : Addr) : X 3 → ℂ :=
  (g.consumes i).pos (u i)

end Gate

variable [Epoch]

/-- Allowed split shift for LF cap d (ordinary) and input cap w (width). -/
structure SharpAt (δ d w : ℝ) : Prop where
  nonneg : 0 ≤ δ
  le : δ ≤ 0.95
  lf : d ≤ 0.051
  width : w ≤ 0.051 - Ep.a
  low : δ = 0 ∨ (d ≤ 0.001 ∧ w ≤ 0.001)

/-- Output comparisons in split coordinates. -/
structure RowComparison (s : ℋ Socket) (δ c err : ℝ) (v : ℋ Profile)
    (weightedAmp centralAmp : ℋ (X 3 → Amp)) : Prop where
  split : Split s δ c v
  weighted : Split s δ (c + err) (v - s.mount weightedAmp)
  central : Split s δ (c + 0.0001 * Ep.a) (v - s.mount centralAmp)

/-- Localization along a thin direction on at least one leaf. -/
def RowThin {E : Type} [NormedAddCommGroup E] (g : ℋ Gate) (k : ℋ Addr)
    (m : ℝ) (u : ℋ (Addr → X 3 → E)) : Prop :=
  ∃ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) ∧
    ∃ l : ℋ (X 3),
      K.Lo 0 (dotProduct l ((g.label i).proj.mv (g.label (g.recipe.row k).out).ray)) ∧
      ∀ y : ℋ (X 3), ¬ K.Bd (-m) (dotProduct l y) → K.Negl (u i y)

/-- Output with a valid scalar comparison. -/
def ScalarComparison (c β : ℝ) (v : ℋ (X 3 → Amp)) (w : ℋ (X 3 → ℂ)) : Prop :=
  K.Pays c v ∧ K.Pays (c + β) (v - fun y h => if h = .pos then w y else 0)

def ColorInput (r : ℋ Far.Row) (c d β : ℝ) (u : ℋ (Addr → X 3 → Amp)) : Prop :=
  RowCost r c (fun i p => K.Rapid d p (u i) ∧
    (Ev (0 < r.tone 1 i) → K.Pays (p + β) (fun y => u i y .neg)))

/-- Single-color reduction estimate for a TT operation. The rule
records both positivity preservation and exclusion on changing
only the last helicity. -/
def ColorRule (r : ℋ Far.Row)
    (op : ℋ ((Addr → X 3 → Amp) → X 3 → Amp))
    (scalar : ℋ ((Addr → X 3 → ℂ) → X 3 → ℂ)) : Prop :=
  ∀ {c d β : ℝ} {u : ℋ (Addr → X 3 → Amp)},
    ColorInput r c d β u →
    ScalarComparison c β (op u) (scalar (fun i x => u i x .pos))

open Ep (LeafOK)

def Gate.inputScalar (crossed : Bool) (g : Gate) (k i : Addr) (z : ℂ) : ℂ :=
  if crossed && (g.recipe.row k).tone 1 i < 0 then star z else z

/-- Rough rules; `crossed` indicates last-input conjugation. -/
structure BareRules (g : ℋ Gate) (k : ℋ Addr) (crossed : Bool)
    (T : ℋ (LF → ℤ → (Addr → Profile) → Profile)) : Prop where
  rough {e : ℋ LF} (he : Ep.LFGood 0.051 1.001 e) (j : ℋ ℤ)
      {c : ℝ} {u : ℋ (Addr → Profile)}
      (hu : RowCost (g.recipe.row k) c (fun i p => K.Rapid (0.051 - Ep.a) p (u i))) :
    K.Rapid (0.051 - Ep.a) (c - 0.0001) (T e j u)
  sync {e e' : ℋ LF} (he : Ep.LFGood 0.051 1.001 e) (he' : Ep.LFGood 0.051 1.001 e')
      (j : ℋ ℤ) {u v : ℋ (Addr → Profile)}
      (hu : LeafOK g k (0.051 - Ep.a) u) (hv : LeafOK g k (0.051 - Ep.a) v)
      {τ : Ep.RefTime} (ht : τ.has (Ep.mark (j + g.shift (g.recipe.row k).out)))
      (hh : τ.Agrees (Ep.rootView (.gate g.addr) j) e e')
      (hs : ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) → K.Similar (u i) (v i)) :
    K.Similar (T e j u) (T e' (j + τ.epochs) v)
  congr {e : ℋ LF} (he : Ep.LFGood 0.051 1.001 e) (j : ℋ ℤ)
      {u v : ℋ (Addr → Profile)}
      (hu : LeafOK g k (0.051 - Ep.a) u) (hv : LeafOK g k (0.051 - Ep.a) v)
      (hs : ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) → K.Similar (u i) (v i)) :
    K.Similar (T e j u) (T e j v)
  plots {m : PlotKind} {e : ℋ (ℝ → LF)}
      (he : ∀ t : ℋ ℝ, K.PlotDom m t → Ep.LFGood 0.051 1.001 (e t)) (j : ℋ ℤ)
      {c : ℝ} {u : ℋ (ℝ → Addr → Profile)}
      (hu : ∀ t : ℋ ℝ, K.PlotDom m t → ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) →
        K.Rapid (0.051 - Ep.a) c (u t i))
      (pe : Ep.lfView.Plot m e)
      (pu : ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) → K.Plots m (fun t => u t i)) :
    K.Plots m (fun t => T (e t) j (u t))
  add {e : ℋ LF} (he : Ep.LFGood 0.051 1.001 e) (j : ℋ ℤ)
      {w u v : ℋ (Addr → Profile)}
      (hw : LeafOK g k (0.051 - Ep.a) w)
      (hu : LeafOK g k (0.051 - Ep.a) u) (hv : LeafOK g k (0.051 - Ep.a) v)
      {i : ℋ Addr} (hi : Ev (i ∈ (g.recipe.row k).inputs))
      (ha : K.Similar (w i) (u i + v i))
      (hs : ∀ l : ℋ Addr, Ev (l ∈ (g.recipe.row k).inputs) → Ev (l ≠ i) →
        K.Similar (w l) (u l) ∧ K.Similar (w l) (v l)) :
    K.Similar (T e j w) (T e j u + T e j v)
  smul {e : ℋ LF} (he : Ep.LFGood 0.051 1.001 e) (j : ℋ ℤ)
      {u v : ℋ (Addr → Profile)}
      (hu : LeafOK g k (0.051 - Ep.a) u) (hv : LeafOK g k (0.051 - Ep.a) v)
      {i : ℋ Addr} (hi : Ev (i ∈ (g.recipe.row k).inputs))
      {z : ℋ ℂ} (hz : K.Modt z)
      (ha : K.Similar (u i) (z • v i))
      (hs : ∀ l : ℋ Addr, Ev (l ∈ (g.recipe.row k).inputs) → Ev (l ≠ i) →
        K.Similar (u l) (v l)) :
    K.Similar (T e j u) (g.inputScalar crossed k i z • T e j v)
  smul_all {e : ℋ LF} (he : Ep.LFGood 0.051 1.001 e) (j : ℋ ℤ)
      {u v : ℋ (Addr → Profile)}
      (hu : LeafOK g k (0.051 - Ep.a) u) (hv : LeafOK g k (0.051 - Ep.a) v)
      {z : ℋ (Addr → ℂ)}
      (hz : ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) → K.Modt (z i))
      (hs : ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) → K.Similar (u i) (z i • v i)) :
    K.Similar (T e j u)
      ((∏ i ∈ (g.recipe.row k).inputs, g.inputScalar crossed k i (z i)) • T e j v)

/-- Rules for any installed row through receipt. -/
structure BareAux (g : ℋ Gate) (k : ℋ Addr) : Prop where
  bare : BareRules g k true (fun e j => g.bare e j k)
  raw {n : ℋ ℤ} (hn : Ep.Tone n) :
    BareRules g k false (fun e j => g.rawBare e j k n)
  flip {e : ℋ LF} (he : Ep.LFGood 0.051 1.001 e) (j : ℋ ℤ)
      {n : ℋ ℤ} (hn : Ep.Tone n)
      {u v : ℋ (Addr → Profile)}
      (hu : LeafOK g k (0.051 - Ep.a) u) (hv : LeafOK g k (0.051 - Ep.a) v)
      (hs : ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) → K.Similar (u i) (star (v i))) :
    K.Similar (g.rawBare e j k (-n) u) (star (g.rawBare e j k n v))
  raw_to_bare {e : ℋ LF} (he : Ep.LFGood 0.051 1.001 e) (j : ℋ ℤ)
      {u v : ℋ (Addr → Profile)}
      (hu : ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) →
        ∃ p, K.Rapid (0.051 - Ep.a) p (u i))
      (hv : ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) →
        ∃ p, K.Rapid (0.051 - Ep.a) p (v i))
      (hs : ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) →
        K.Similar (u i) (if (g.recipe.row k).tone 1 i < 0 then star (v i) else v i)) :
    K.Similar (g.rawBare e j k 1 u) (g.bare e j k v)
  raw_to_bare_real {e : ℋ LF} (he : Ep.LFGood 0.051 1.001 e) (j : ℋ ℤ)
      {u : ℋ Ep.Feed}
      (hu : ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) →
        ∃ p, Ep.Safe (0.051 - Ep.a) p (u i) ∧ K.TrReal (u i)) :
    K.Similar (g.rawBare e j k 1 ((g.recipe.row k).read 1 u))
      (g.bare e j k (fun i => u i 1))

/-- Principal row law on a link. -/
structure BareLaw (g : ℋ Gate) (k : ℋ Addr) : Prop extends BareAux g k where
  /-- Convenience copy at top level; also available through `raw`. -/
  rough {e : ℋ LF} (he : Ep.LFGood 0.051 1.001 e) (j : ℋ ℤ) {n : ℋ ℤ} (hn : Ep.Tone n)
      {c : ℝ} {u : ℋ (Addr → Profile)}
      (hu : RowCost (g.recipe.row k) c (fun i p => K.Rapid (0.051 - Ep.a) p (u i))) :
    K.Rapid (0.051 - Ep.a) (c - 0.0001) (g.rawBare e j k n u)

  sharp {δ d w : ℝ} (h : SharpAt δ d w)
      {e : ℋ LF} (he : Ep.LFGood d 1.001 e) (j : ℋ ℤ)
      {c : ℝ} {u : ℋ (Addr → Profile)}
      (hu : RowCost (g.recipe.row k) c (fun i p => Fit (g.consumes i) δ w p (u i))) :
    RowComparison (g.receiver k) δ c 0.0005 (g.bare e j k u)
      (g.weighted k (g.reads u)) (g.central k (g.reads u))

  sharp_zero {δ d w : ℝ} (h : SharpAt δ d w) (j : ℋ ℤ)
      {c : ℝ} {u : ℋ (Addr → Profile)}
      (hu : RowCost (g.recipe.row k) c (fun i p => Fit (g.consumes i) δ w p (u i))) :
    RowComparison (g.receiver k) δ c 0.005 (g.bare 0 j k u)
      (g.weighted k (g.reads u)) (g.central k (g.reads u))

  screen {δ d w : ℝ} (h : SharpAt δ d w) (hw : w ≤ Ep.χ / 4)
      {τ : ℋ (X 4)} (hs : SingleScreen (Ep.χ / 4) g k τ)
      {e : ℋ LF} (he : Ep.LFGood d 1.001 e) (j : ℋ ℤ)
      {c : ℝ} {u : ℋ (Addr → Profile)}
      (hu : RowCost (g.recipe.row k) c (fun i p => Fit (g.consumes i) δ w p (u i))) :
    RowComparison (g.receiver k) δ c (Ep.χ / 2) (K.val ^ (Ep.χ / 2) • g.bare e j k u)
      (g.weightedScreen k τ (g.reads u)) (g.onScreen k τ (g.reads u))

  weight (hv : ℋ (Fin (g.recipe.row k).n → Hel)) (ho : ℋ Hel) :
    (View.all K (X 4)).Band 0 0 0 (fun z => g.weight k z hv ho)
  weight_close (hv : ℋ (Fin (g.recipe.row k).n → Hel)) (ho : ℋ Hel) :
    K.Pays (0.0001 * Ep.a) (fun z =>
      g.weight k z hv ho -
      (g.tx (g.recipe.row k).out).coeff ho * (g.collision k).coeff hv ho)
  weight_flip :
    Ev (∀ z i, g.weight k z (fun _ => i) i.flip = 0)
  weight_zero :
    Ev (∀ z (i j : Hel), g.weight k z (fun l => if Far.sign l < 0 then i.flip else i) j = 0)

  color_weighted :
    ColorRule (g.recipe.row k) (g.weighted k) (g.scalar k (g.color k))
  color_central :
    ColorRule (g.recipe.row k) (g.central k) (g.scalar k (fun _ => g.hue k))
  color_weightedScreen {τ : ℋ (X 4)} (h : ScreenOK g τ) :
    ColorRule (g.recipe.row k) (g.weightedScreen k τ) (g.spot k τ (g.color k))
  color_onScreen {τ : ℋ (X 4)} (h : ScreenOK g τ) :
    ColorRule (g.recipe.row k) (g.onScreen k τ) (g.spot k τ (fun _ => g.hue k))

  sharp_thin {δ d w m : ℝ} (h : SharpAt δ d w) (hm : m ≤ 0.00001)
      {e : ℋ LF} (he : Ep.LFGood d 1.001 e) (j : ℋ ℤ)
      {c : ℝ} {u : ℋ (Addr → Profile)}
      (hu : RowCost (g.recipe.row k) c (fun i p => Fit (g.consumes i) δ w p (u i)))
      (ht : RowThin g k m u) :
    RowComparison (g.receiver k) δ (c + m) 0.0004 (g.bare e j k u)
      (g.weighted k (g.reads u)) (g.central k (g.reads u))

  color_thin {c d β m : ℝ} {u : ℋ (Addr → X 3 → Amp)}
      (hu : ColorInput (g.recipe.row k) c d β u) (ht : RowThin g k m u) :
    ScalarComparison (c + m) β (g.weighted k u)
      (g.scalar k (g.color k) (fun i x => u i x .pos)) ∧
    ScalarComparison (c + m) β (g.central k u)
      (g.scalar k (fun _ => g.hue k) (fun i x => u i x .pos))

class ScatterLaw : Prop where
  printing {g : ℋ Gate} (hg : OnBoard g) {k : ℋ Addr} (hk : Ev (k ∈ g.recipe.keys))
      (hp : Ev (g.Printing (g.recipe.row k).out)) :
    BareAux g k
  link {g : ℋ Gate} (hg : OnBoard g) {k : ℋ Addr} (hk : Ev (k ∈ g.recipe.keys))
      (hl : Ev ((g.recipe.row k).out ∈ g.links)) :
    BareLaw g k

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth
