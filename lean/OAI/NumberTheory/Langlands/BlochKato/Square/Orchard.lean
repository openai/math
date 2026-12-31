module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Reader
public import OAI.NumberTheory.Langlands.BlochKato.Section.IntFam
public import Mathlib.Order.CompleteSublattice

/-!
# Harvesting a lattice of families

An orchard comprises the raw canopy with a reader, visible shifts, scalar
cuts and their cost and detection properties. A grove selects crowns into
a lattice of families; e.g., exactly those that are natural. We allow further
restriction for corner extendibility. The grove is realized by a Section.IntFam.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

structure Orchard (C : Canopy) (D : DivSys) where
  R : Reader C
  A : Palette C D
  rich : A.Rich R
  scalar : D → C.Crown
  natural (d) : R.Natural (scalar d)
  zero : scalar 0 = ⊤
  sup {d e} (hd : 0 ≤ d) (he : 0 ≤ e) :
    scalar (d ⊔ e) = scalar d ⊓ scalar e
  shift {p d} (hp : 0 ≤ p) (hd : 0 ≤ d) :
    C.shift (A.ink p) (scalar d) = scalar (p+d)
  cost {d} (hd : 0 ≤ d) : ∃ c : ℝ, ∀ w,
    vol (w-D.deg d) - c ≤ rk (scalar d w) ∧
    rk (scalar d w) ≤ vol (w-D.deg d)
  detect {x d} (hx : R.Natural x) (hd : 0 ≤ d) (h : ¬ x ≤ scalar d) :
    ∃ (i : Bool) (a c : ℝ), 0 < c ∧ ∀ B : ℝ, ∃ b ≥ B,
      c*b ≤ gap (x (wp i a b)) (scalar d (wp i a b))

attribute [simp] Orchard.zero

variable {C : Canopy} {D : DivSys}

structure Grove (O : Orchard C D) where
  sub : CompleteSublattice C.Crown
  nat {x} : x ∈ sub → O.R.Natural x
  shift (p x) : C.shift p x ∈ sub ↔ x ∈ sub
  scalar (d) : O.scalar d ∈ sub
  gen {u} (hu : Room u) {x} (hx : x ∈ sub) : O.A.gen u x ∈ sub

variable {O : Orchard C D}

structure Harvest (G : Grove O) (I : IntFam D) where
  emb : CompleteLatticeHom I C.Crown
  inj : Function.Injective emb
  range (z) : z ∈ G.sub ↔ ∃ x, emb x = z
  scalar (d) : emb (I.scalar d) = O.scalar d
  cut (p x) : emb (I.cut p x) = C.shift (O.A.ink p) (emb x)
  ell (w x y) : I.ell w x y = ENNReal.ofReal (gap (emb x w) (emb y w))

attribute [simp] Harvest.scalar Harvest.cut

namespace Harvest

variable {G : Grove O} {I : IntFam D} (H : Harvest G I)

@[simp] theorem mem (x) : H.emb x ∈ G.sub := (H.range _).mpr ⟨_,rfl⟩

theorem nat (x) : O.R.Natural (H.emb x) := G.nat (H.mem x)

@[simp] theorem le_iff (x y) : H.emb x ≤ H.emb y ↔ x ≤ y := by
  rw [← inf_eq_left, ← map_inf, H.inj.eq_iff, inf_eq_left]

theorem ell_zero (w x y) : I.ell w x y = 0 ↔ H.emb x w ≤ H.emb y w := by
  rw [H.ell, ENNReal.ofReal_eq_zero, gap_nonpos]

theorem length (w x) : I.ell w x ⊥ = ENNReal.ofReal (rk (H.emb x w)) := by
  simp [H.ell, gap]

/-- Descend from a member. -/
def get (z : C.Crown) (hz : z ∈ G.sub) : I :=
  ((H.range z).mp hz).choose

@[simp] theorem emb_get (z hz) : H.emb (H.get z hz) = z :=
  ((H.range z).mp hz).choose_spec

end Harvest

end OAI.NumberTheory.Langlands.BlochKato.Square
