module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Stem

/-!
# Palette of ordinary membranes

Reflecting proof (ADS hcell, connected path conclusion).

Vocabulary:
* `Port`: a request (widths, endpoint inclination) for making an excursion on the
  lattice. Only dyadic width ratios are needed. Restricting them discretely is convenient
  when lifting all the data including the integer windings as functions of the request.
* `Dye`: returned data.
* `Palette`: the recipes for such excursions. Usable also with mass adjustments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

variable [Request] [Design]

/-- Minimum separation cost between satellite width and host width. -/
abbrev satGap : ℝ := a₁ / (c 22 : ℝ)

variable [Block]

@[ext (iff := false)] structure Port where
  /-- Main membrane width scale. -/
  ell : K
  /-- Satellite ratio; zero if none. -/
  ts : K
  /-- Cosine at endpoint. -/
  c : K
  /-- Branch (1 for vertical, 0 horizontal). -/
  vert : K

namespace Port

instance : Inhabited Port := ⟨⟨0,0,0,0⟩⟩

def tuple : Port ≃ K × K × K × K where
  toFun x := (x.ell, x.ts, x.c, x.vert)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Reps Port (ℝ × ℝ × ℝ × ℝ) where
  Reads x := Reads (tuple x)
  exists_reads x := exists_reads (tuple x)
  unique hx hy := tuple.injective (hx.uniq hy)
  congr h := h.congr

theorem reads_iff {p : Port} {x : Hy (ℝ × ℝ × ℝ × ℝ)} :
    Reads p x ↔ Reads (tuple p) x := Iff.rfl

structure Admits (p : Port) : Prop where
  ell_pos : 0 < p.ell
  ell_price : Price 1 p.ell
  ell_inv : Price (-(1+a₁/8)) p.ell⁻¹
  ell_int : IntK (K.log (mon 1 / p.ell) / K.log 2)
  sat_ell : p.ts ≠ 0 → p.ell = mon 1
  ts_nonneg : 0 ≤ p.ts
  ts_price : Price satGap p.ts
  ts_inv : Price (-a₁) p.ts⁻¹
  ts_int : p.ts ≠ 0 → IntK (K.log p.ts / K.log 2)
  pitch : (p.vert = 1 ∧ p.c ∈ Set.Icc (1/2) 1) ∨
          (p.vert = 0 ∧ p.c ∈ Set.Icc (mon 5) (7/10))

end Port

variable [Loom]

@[ext (iff := false)] structure Dye where
  s : K
  c : K
  stem : Stem
  wind : Word
  beta : K
  /-- Two correcting directions (for torque and stress). -/
  corner : Fin 2 → Aux

namespace Dye

instance : Inhabited Dye := ⟨⟨0,0,default,0,0,0⟩⟩

def mark (x : Dye) :=
  (x.s, x.c, x.stem, x.wind, x.beta, x.corner)

instance : Prices Dye := Gauze.prices mark
instance : Arcs Dye := Gauze.arcs mark

theorem arc_iff {x : K → Dye} :
    Arc x ↔ Arc (fun t => (x t).s) ∧ Arc (fun t => (x t).c) ∧
      Arc (fun t => (x t).stem) ∧ Arc (fun t => (x t).wind) ∧
      Arc (fun t => (x t).beta) ∧ Arc (fun t => (x t).corner) := Iff.rfl

theorem price_iff {q : ℝ} {x : Dye} :
    Price q x ↔ Price q x.s ∧ Price q x.c ∧ Price q x.stem ∧ Price q x.wind ∧
      Price q x.beta ∧ Price q x.corner := Iff.rfl

structure Joint {P R : Type} [Reps P R] (x : P → Dye) (U : Set P) : Prop where
  s : LiftsOn (fun p => (x p).s) U
  c : LiftsOn (fun p => (x p).c) U
  stem : Stem.Joint (fun p => (x p).stem) U
  wind : LiftsOn (fun p => (x p).wind) U
  beta : LiftsOn (fun p => (x p).beta) U
  corner (i : Fin 2) : Aux.Joint (fun p => (x p).corner i) U

end Dye

class Palette where
  /-- Given a port, route parameter, mass and azimuth, return data including the stem.
  Route goes from vertical (at zero) to endpoint (at one). -/
  go : Port → K → K → K → Dye

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
