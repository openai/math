module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# Grids and canopies

Reflecting proof, ADS §qecho (rows and cells).

`Grid` assigns each site of the station its time center and scale
(independent of packet frequencies).
`Canopy` describes families of ray tubes for a single site. Each
`Clr` can describe a chirped species. Active species are grouped
in chambers (pairs of opposite rulings); nonzero combinations
within a chamber give rows.
`Echo.Plan` is the package used in the localization and solver
arguments; among its data are a Grid and a Tray of canopies.

These definitions do not include all geometric requirements:
we also need primary genericity and an appropriate strip width.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Wave.Loom]

namespace Wave

/-- Is the exponent for box frequency width in range? -/
def Tier (p : ℝ) : Prop := 0.9 ≤ p ∧ p ≤ 1.1

/-- Geometry of the station sites. If the scale `u` is zero,
there is no cell there. -/
@[ext (iff := false)] structure Grid where
  /-- Time center. -/
  q : Site → K
  /-- Time scale. -/
  u : Site → K

namespace Grid

instance : Inhabited Grid := ⟨⟨0, 0⟩⟩

instance : Prices Grid where
  price p g := Price p g.q ∧ Price p g.u
  mono h g := ⟨h.1.mono g, h.2.mono g⟩
  close h := ⟨Price.close (fun _ l => (h _ l).1), Price.close (fun _ l => (h _ l).2)⟩

theorem price_iff {p : ℝ} {g : Grid} : Price p g ↔ Price p g.q ∧ Price p g.u := Iff.rfl

instance : Arcs Grid where
  arc g := Arc (fun t => (g t).q) ∧ Arc (fun t => (g t).u)
  congr h e :=
    ⟨h.1.congr fun _ l => congrArg q (e l), h.2.congr fun _ l => congrArg u (e l)⟩
  const _ := ⟨.const _, .const _⟩

theorem arc_iff {g : K → Grid} :
    Arc g ↔ Arc (fun t => (g t).q) ∧ Arc (fun t => (g t).u) := Iff.rfl

/-- A jointly lifted family of Grids. -/
structure Joint {X R : Type} [Reps X R] (g : X → Grid) (U : Set X) : Prop where
  q : LiftsOn (fun p : X × Site => (g p.1).q p.2) {p | p.1 ∈ U}
  u : LiftsOn (fun p : X × Site => (g p.1).u p.2) {p | p.1 ∈ U}

/-- Size and separation conditions. -/
structure Reg (g : Grid) (k : ℝ) : Prop where
  lifts_q : Lifts g.q
  lifts_u : Lifts g.u
  q_price : Price 0 g.q
  nonneg (i : Site) : 0 ≤ g.u i
  small : Price (4 * Jj) g.u
  lower (i : Site) : Price (-k) (g.u i)⁻¹
  apart {i j : Site} : g.u i ≠ 0 → g.u j ≠ 0 → i ≠ j →
    K.sin (g.q i - g.q j) ≠ 0 ∧ Price (-2 * Jj) (K.sin (g.q i - g.q j))⁻¹

theorem Reg.mono {g : Grid} {k k' : ℝ} (h : g.Reg k) (hk : k ≤ k') :
    g.Reg k' := { h with lower := fun i => (h.lower i).mono (neg_le_neg hk) }

end Grid

/-- Rulings, grouped by chamber, for a single cell.

For the zero flag the color is inactive and data irrelevant.
Otherwise the absolute flag identifies the chamber and its sign
picks a ruling. After moving the reference frame by `frm`, `φ`
is the equatorial longitude of the heading. Lengths and times
are in cell units; `f` gives corresponding frequencies. -/
@[ext (iff := false)] structure Canopy where
  frm : KS3
  flag : Clr → K
  /-- Central time within cell. -/
  τ : Clr → K
  /-- Radius. -/
  b : Clr → K
  f : Clr → K → K

/-- Canopy per site. -/
abbrev Tray := Site → Canopy

namespace Canopy

instance : Inhabited Canopy := ⟨⟨1, 0, 0, 0, 0⟩⟩

variable (C : Canopy)

/-- Signed impact, so for one species
angular momentum = impact times frequency. -/
def impact (i : Clr) : K := C.b i * if C.flag i < 0 then -1 else 1

/-- Does a word hit this species and only use its chamber? -/
def Uses (w : Word) (i : Clr) : Prop :=
  w i ≠ 0 ∧ C.flag i ≠ 0 ∧ ∀ j, w j ≠ 0 → |C.flag j| = |C.flag i|

/-- Index of a row. -/
def Shot (w : Word) : Prop := Short w ∧ ∃ i, C.Uses w i

/-- Net frequency. -/
def F (w : Word) (φ : K) : K := ∑ i, w i * C.f i φ

/-- Net axial angular momentum. -/
def G (w : Word) (φ : K) : K := ∑ i, w i * C.impact i * C.f i φ

def span (w : Word) : K := ∑ i, |w i * C.f i 0|

def Positive (w : Word) : Prop := C.Shot w ∧ 0 < C.F w 0

/-- Read off chamber data (only used if constant on word support). -/
def avg (w : Word) (a : Clr → K) : K :=
  (∑ i, |w i| * a i) / ∑ i, |w i|

def time (w : Word) : K := avg w C.τ

def rad (w : Word) : K := avg w C.b

/-- Extension energy factor (for extension time use its inverse). -/
def extRatio (w : Word) : K :=
  (C.time w ^ 2 + (C.G w 0 / C.F w 0) ^ 2) / (C.time w ^ 2 + C.rad w ^ 2)

/-- Elementary canopy conditions. These include quantitative
noncancellation of energy and of angular momentum in all short rows. -/
structure Basic (primary : Bool) : Prop where
  flag_int (i : Clr) : IntK (C.flag i)
  b_pos {i : Clr} : C.flag i ≠ 0 → 0 < C.b i
  b_price {i : Clr} : C.flag i ≠ 0 → ExactPrice 0 (C.b i)
  τ_price {i : Clr} : C.flag i ≠ 0 → Price 0 (C.τ i)
  chamber {i j : Clr} : C.flag i ≠ 0 → |C.flag i| = |C.flag j| →
    C.τ i = C.τ j ∧ C.b i = C.b j
  f_pos {i : Clr} : C.flag i ≠ 0 → ∀ φ, 0 < C.f i φ
  f_period {i : Clr} : C.flag i ≠ 0 → ∀ φ, ∀ n : K, IntK n →
    C.f i (φ + K.pi * n) = C.f i φ
  f_ratio {i : Clr} : C.flag i ≠ 0 → ∀ φ, ExactPrice 0 (C.f i φ / C.f i 0)
  f_lip {i : Clr} : C.flag i ≠ 0 → ∀ φ ψ, Price 0
    ((C.f i φ - C.f i ψ) / (φ - ψ) / C.f i 0)
  F_ratio {w : Word} : C.Shot w → ∀ φ, 0 < C.F w φ / C.F w 0
  F_span {w : Word} : C.Shot w → ∀ φ, ExactPrice 0 (C.F w φ / C.span w)
  G_span {w : Word} : C.Shot w → ∀ φ, ExactPrice 0 (C.G w φ / C.span w)
  one_chamber : primary = false → ∀ i j, C.flag i ≠ 0 → C.flag j ≠ 0 →
    |C.flag i| = |C.flag j|
  f_const : primary = true → ∀ i, C.flag i ≠ 0 → ∀ φ, C.f i φ = C.f i 0
  same_scale : primary = true → ∀ i j, C.flag i ≠ 0 → C.flag j ≠ 0 →
    Price 0 (C.f i 0 / C.f j 0)
  single : primary = true → ∀ i j, C.flag i ≠ 0 → C.flag i = C.flag j → i = j
  τ_exact : primary = true → ∀ i, C.flag i ≠ 0 → ExactPrice 0 (C.τ i)
  τ_apart : primary = true → ∀ i j, C.flag i ≠ 0 → C.flag j ≠ 0 →
    |C.flag i| ≠ |C.flag j| → ExactPrice 0 (C.τ i - C.τ j)

/-- Energies up to d^(−2p); reciprocals up to d^1.5. -/
structure Fits (p : ℝ) : Prop where
  upper {i : Clr} : C.flag i ≠ 0 → Price (-2 * p) (C.f i 0)
  lower {i : Clr} : C.flag i ≠ 0 → Price 1.5 (C.f i 0)⁻¹

variable {C} {w : Word}

theorem Fits.mono {p p' : ℝ} (h : C.Fits p) (hp : p ≤ p') : C.Fits p' :=
  ⟨fun hi => (h.upper hi).mono (mul_le_mul_of_nonpos_left hp (by norm_num)), h.lower⟩

variable {i : Clr} {primary : Bool}

theorem Uses.neg (h : C.Uses w i) : C.Uses (-w) i :=
  ⟨neg_ne_zero.mpr h.1, h.2.1, fun j hj => h.2.2 j (neg_ne_zero.mp hj)⟩

theorem Uses.ne_zero (h : C.Uses w i) : w ≠ 0 :=
  fun e => h.1 (e ▸ rfl)

theorem Shot.uses (h : C.Shot w) (hi : w i ≠ 0) : C.Uses w i := by
  obtain ⟨j, _, hj, hj'⟩ := h.2
  have e := hj' i hi
  refine ⟨hi, abs_ne_zero.mp ?_, fun l hl => (hj' l hl).trans e.symm⟩
  rw [e]
  exact abs_ne_zero.mpr hj

theorem Shot.neg (h : C.Shot w) : C.Shot (-w) :=
  ⟨h.1.neg, h.2.imp fun _ hi => hi.neg⟩

theorem Shot.ne_zero (h : C.Shot w) : w ≠ 0 :=
  h.2.elim fun _ hi => hi.ne_zero

theorem avg_eq (a : Clr → K) (t : K) (hw : w ≠ 0)
    (h : ∀ i, w i ≠ 0 → a i = t) : avg w a = t := by
  have d : 0 < ∑ j, |w j| := by
    apply Finset.sum_pos' fun _ _ => abs_nonneg _
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 :=
      not_forall.mp fun h => hw (funext h)
    exact ⟨j, Finset.mem_univ _, abs_pos.mpr hj⟩
  rw [avg, div_eq_iff d.ne', mul_comm t, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : w i = 0
  · rw [hi, abs_zero, zero_mul, zero_mul]
  · rw [h i hi]

theorem Basic.time (h : C.Basic primary) (hi : C.Uses w i) :
    C.time w = C.τ i :=
  avg_eq _ _ hi.ne_zero fun j hj =>
    (h.chamber hi.2.1 (hi.2.2 j hj).symm).1.symm

theorem Basic.rad (h : C.Basic primary) (hi : C.Uses w i) :
    C.rad w = C.b i :=
  avg_eq _ _ hi.ne_zero fun j hj =>
    (h.chamber hi.2.1 (hi.2.2 j hj).symm).2.symm

variable (C) (w)

theorem avg_neg (a : Clr → K) : avg (-w) a = avg w a := by
  simp only [avg, Pi.neg_apply, abs_neg]

theorem neg_time : C.time (-w) = C.time w := avg_neg ..

theorem neg_rad : C.rad (-w) = C.rad w := avg_neg ..

theorem neg_F (φ : K) : C.F (-w) φ = - C.F w φ := by
  simp only [F, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem neg_G (φ : K) : C.G (-w) φ = - C.G w φ := by
  simp only [G, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem neg_extRatio : C.extRatio (-w) = C.extRatio w := by
  unfold extRatio
  rw [neg_time, neg_rad, neg_F, neg_G, neg_div_neg_eq]

end Canopy

end Wave

namespace Echo

open Wave

/-- Strip width function on null coordinates and gauge reparametrization.
Solver prescriptions do not need the canopy itself. -/
structure Strip where
  L : K → K
  r : K → K

/-- Configuration for localization. -/
structure Plan where
  s : Strip
  g : Grid
  c : Tray
  /-- Tier exponent. -/
  p : ℝ
  /-- Use extended rows as well. -/
  ext : Bool
  /-- Optional central spatial-frequency allowance. -/
  heat : Option ℝ

end Echo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
