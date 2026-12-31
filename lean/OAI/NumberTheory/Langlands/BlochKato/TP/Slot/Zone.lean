module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Tracking
public import OAI.NumberTheory.Langlands.BlochKato.TP.SlotAPI.SlotAPI

/-!
# Setting up a plate for Edges
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Slot

open scoped NNReal
open Pad ED
variable {P D R V : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable [AddCommMonoid D] [Module ℝ≥0 D] [AddCommGroup V]
variable [CommRing R] [Algebra K0 R] [Division] [TorsionData]

section
variable (A : Chart P) (w : Widths) (B : Budget R (Cost P))
variable (E : Point) [Module E.R R] [B.Resonates E] [B.FiniteLength E]
variable (c : Catalog D P) (μ : Mix D V) (h : V → ℝ) (m : ℕ → V → Mark R) (g : Turn V)

/-- Full input for transfer. -/
structure Feed : Prop extends Transit A w B E c h g where
  scroll : Scroll A B E h m
  panels : c.Panels A w B E h m μ
  nonneg : 0 ≤ A.H

/-- Additionally, a flat plate with reference widths zero. -/
structure Zone (I : Band) (s p : Cost P) : Prop extends Feed A w B E c μ h m g where
  pos : I.Pos
  active : (Aspect.ribbon A w I s).Has g.axes
  origin : (Aspect.ribbon A w I s).Zeroed (row g.placed) p

end

def Turn.tag (g : Turn V) : Fin 3 → V := ![g.u,g.v,g.w]

namespace Zone

variable {A : Chart P} {w : Widths} {B : Budget R (Cost P)}
variable {E : Point} [Module E.R R] [B.Resonates E] [B.FiniteLength E]
variable {c : Catalog D P} {μ : Mix D V} {h : V → ℝ} {m : ℕ → V → Mark R} {g : Turn V}
variable {I : Band} {s p : Cost P}

variable (k : Zone A w B E c μ h m g I s p)
include k

open Aspect

theorem solid : (ribbon A w I s).Solid (E.gauge R) (B.ribbon I s) :=
  k.excellent.solid_ribbon k.pos s

/-- Box on the seated triple; other axes frozen. -/
def box : Edges.Box E R P where
  wall := g.wall m
  height i := h (g.tag i)
  width := A.width
  H := A.H
  rate := (ribbon A w I s).rest g.axes p
  W b := (k.solid.ok (p + seat g.placed b)).compact.asSubmodule

theorem mark (i : Fin 3) : k.box.mark i = m (g.placed i) (g.tag i) := by
  fin_cases i <;> rfl

variable (a : Fin 3 → P)

/-- Rim using the box's numerical data. -/
def rim : Rim :=
  ⟨k.box.x a, k.box.y a, k.box.z a,
    k.box.height 0, k.box.height 1, k.box.height 2, k.box.rate⟩

theorem rest :
    (ribbon A w I s).rest g.axes (p + seat g.placed a) = k.box.rate :=
  k.solid.toValid.add (by rw [g.axes_placed]; exact on_seat ..) _

theorem rim_assign :
    (ribbon A w I s).rim g h (p + seat g.placed a) = k.rim a := by
  have e := k.solid.toValid.side_eq k.origin a
  simp only [Aspect.rim,rim,Rim.mk.injEq]
  exact ⟨e 0, e 1, e 2, rfl, rfl, rfl, k.rest a⟩

theorem length :
    E.dime (B.ribbon I s (p + seat g.placed a)) = k.box.volume a :=
  (k.solid.length _).trans (by rw [k.solid.toValid.vol_rim h k.active,k.rim_assign]; rfl)

theorem rate_nn : 0 ≤ k.box.rate := k.solid.toValid.nonneg g.axes p

variable {d : D}

theorem tidy (hd : c.Good d) (q : Cost P) :
    E.Tidy (c.seam (B.ribbon I s) g.x g.y d q) := by
  rw [← k.gallery.strip_one _ _ hd]
  exact (k.gallery.sound g.x g.y hd).tidy_strip k.pos s q 0 1

variable {ρ : Rate}

/-- Slot Z given by a seam. -/
def socket (hr : Ready c μ h d g.u g.v ρ) : Edges.Slot E R P where
  Z b := (k.tidy hr.good (p + seat g.placed b)).compact.asSubmodule
  thresholdX := ρ.τ
  thresholdY := ρ.τ
  vx := ρ.ν
  vy := ρ.μ
  base := ρ.E - ρ.μ * ρ.ν
  q := ρ.q

theorem loss (hr : Ready c μ h d g.u g.v ρ) (hx : (k.rim a).Wide ρ.τ) :
    E.loss (B.ribbon I s (p + seat g.placed a))
      (c.seam (B.ribbon I s) g.x g.y d (p + seat g.placed a)) =
      k.box.slotVolume (k.socket hr) a := by
  let q := p + seat g.placed a
  have e := (k.clear k.pos s).full k.solid k.width k.active hr (p := q)
  rw [k.rim_assign] at e
  rw [← sub_eq_iff_eq_add.mpr ((k.solid.ok q).dime_eq (k.tidy hr.good q) (c.seam_le ..))]
  exact e hx

end Zone

end OAI.NumberTheory.Langlands.BlochKato.TP.Slot
