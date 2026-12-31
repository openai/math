module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Rounding
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HD
public import OAI.NumberTheory.Langlands.BlochKato.TP.BuoySlices

/-!
# Masks API

For checking arch movement on the X fabric after two vertices are marked at infinity.
We will lace the two marks (buoys), working on their grid of cell pairs.
A mask implements any QP array of real labels gridwise as an operator on that slot;
`Mask.OK` asks that this be symmetric in the two vertices and that labels placed
along just one coordinate give the same operator on common slots if we replace
the opposite vertex by another.

Part of P9 TP arch label construction.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Pixel Scale

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

variable (I K) in
/-- Two marks and a choice of resolution. -/
structure Duo where
  x : ℕ
  y : ℕ
  a : Buoy I K
  b : Buoy I K
  u : Mesh K
  xy : x ≠ y

namespace Duo
variable (p : Duo I K)

def swap : Duo I K := ⟨p.y,p.x,p.b,p.a,p.u,p.xy.symm⟩

@[simp] theorem swap_swap : p.swap.swap = p := rfl

/-- Opposite vertex replaced. -/
def withRight (z : ℕ) (c : Buoy I K) (h : p.x ≠ z) : Duo I K :=
  ⟨p.x,z,p.a,c,p.u,h⟩

def A : HD I K := mark p.x p.a.pole

def B : HD I K := mark p.y p.b.pole

theorem A_nonneg : 0 ≤ p.A := by
  apply mark_nonneg.mpr
  exact p.a.pole_nonneg

theorem B_nonneg : 0 ≤ p.B := p.swap.A_nonneg

/-- The pair of marks. -/
def cuts : Set (HD I K) := {p.A, p.B}

theorem cuts_swap : p.swap.cuts = p.cuts := Set.pair_comm _ _

/-- Cells for one buoy alone. -/
abbrev single (a : Buoy I K) (u : Mesh K) (n : ℕ) : Type :=
  Σ i : I n, (a.lace u n i).I

def label (a : Buoy I K) (u : Mesh K) {n} (j : single a u n) : TimeGroup K :=
  (a.lace u n j.1).tag j.2

/-- Cell pairs. -/
abbrev cells (n : ℕ) : Type :=
  Σ i : I n, (p.a.lace p.u n i).I × (p.b.lace p.u n i).I

def left {n} (j : p.cells n) : single p.a p.u n := ⟨j.1,j.2.1⟩

def right {n} (j : p.cells n) : single p.b p.u n := ⟨j.1,j.2.2⟩

def flip {n} (j : p.cells n) : p.swap.cells n := ⟨j.1,j.2.2,j.2.1⟩

@[simp] theorem flip_flip {n} (j : p.cells n) : p.swap.flip (p.flip j) = j := rfl

def tx {n} (j : p.cells n) : TimeGroup K := label p.a p.u (p.left j)

def ty {n} (j : p.cells n) : TimeGroup K := label p.b p.u (p.right j)

/-- Our label for x relative to y. -/
def ζ {n} (j : p.cells n) : TimeGroup K := p.tx j * (p.ty j)⁻¹

theorem ζ_flip {n} (j : p.cells n) : p.swap.ζ (p.flip j) = (p.ζ j)⁻¹ := by
  unfold ζ
  rw [mul_inv_rev, inv_inv]
  rfl

def ofLeft : Aqp (single p.a p.u) →+* Aqp p.cells := plug fun _ => p.left

def ofRight : Aqp (single p.b p.u) →+* Aqp p.cells := plug fun _ => p.right

def ofRow : Aqp I →+* Aqp p.cells := plug fun _ j => j.1

def flipTo : Aqp p.cells →+* Aqp p.swap.cells := plug fun _ => p.swap.flip

theorem flipTo_ofLeft (z : Aqp (single p.a p.u)) :
    p.flipTo (p.ofLeft z) = p.swap.ofRight z := rfl

theorem flipTo_ofRight (z : Aqp (single p.b p.u)) :
    p.flipTo (p.ofRight z) = p.swap.ofLeft z := rfl

theorem flipTo_flipTo (z : Aqp p.cells) : p.swap.flipTo (p.flipTo z) = z := rfl

end Duo

variable {R : Type} [Ring R] {F : Fabric R (HD I K)}

/-- Two-buoy mask. -/
structure Mask (F : Fabric R (HD I K)) where
  map (p : Duo I K) : Aqp p.cells →+* F.Op F p.cuts 0

namespace Mask

variable (m : Mask F)

structure OK : Prop where
  swap (p : Duo I K) (z : Aqp p.cells) :
    (m.map p.swap (p.flipTo z)).cut p.cuts_swap.subset = m.map p z
  left (p : Duo I K) (v : ℕ) (c : Buoy I K) (hx : p.x ≠ v) (hy : p.y ≠ v)
      (z : Aqp (Duo.single p.a p.u)) :
    let q := p.withRight v c hx
    ∀ ⦃L⦄ (ip : p.cuts ⊆ L) (iq : q.cuts ⊆ L),
      (m.map p (p.ofLeft z)).cut ip = (m.map q (q.ofLeft z)).cut iq

/-- Compatibility with row scalars. -/
def Pays (coef : Aqp I →+* F.Op F ∅ 0) : Prop :=
  ∀ p z, m.map p (p.ofRow z) = (coef z).cut (Set.empty_subset _)

/-- Commutes with another operator. -/
def Inter {r} (f : F.Op F ∅ r) : Prop :=
  ∀ p z, (f.cut (Set.empty_subset _)).comp (m.map p z) =
    ((m.map p z).comp (f.cut (Set.empty_subset _))).pay (add_comm ..).le

end Mask
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
