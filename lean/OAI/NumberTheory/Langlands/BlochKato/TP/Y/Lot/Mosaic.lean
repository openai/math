module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Tile
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot.Double

/-!
# Cell pieces for pin pairs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot

open Pad Triangle Mark

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
variable {A : Chart P} {w : Widths}
variable {E : Point} {G : Type} [AddCommGroup G] [Module E.R G]
variable {W : Cost P → Submodule E.R G} {c : ℝ}
variable {L : Lot P}
variable {ι κ : Type}

/-- Rectangular mosaic. -/
structure Mosaic (L : Lot P) (A : Chart P) (w : Widths)
    [Fintype ι] [Fintype κ] (p : ι → P) (q : κ → P) : Prop
    extends L.Proper A w where
  fx : Fan p
  fy : Fan q
  pin : ∑ i, p i = L.p
  width : A.width (∑ j, q j) = A.width L.b
  disj : Apart (∑ j, q j) L.b

namespace Mosaic

variable [Fintype ι] [Fintype κ] {p : ι → P} {q : κ → P} (h : L.Mosaic A w p q)

include h

omit [IsOrderedAddMonoid P] [PosSMulMono ℝ P] in
lemma double : L.Double A w {L.d} (∑ j, q j) where
  toProper := h.toProper
  qb := h.disj
  match_y := h.width
  base := rfl
  dir := directedOn_singleton _
  passage he := Set.mem_singleton_iff.mp he ▸ Passage.refl h.pa.fst h.disj.fst

/-- Cell reads. -/
def piece (L : Lot P) (W : Cost P → Submodule E.R G) (p : ι → P) (q : κ → P)
    (i : ι × κ) (_ : Unit) : Mark (Cost P) (Submodule E.R G) :=
  (nick W L.x (p i.1)).triM (nick W L.y (q i.2))

lemma equalizer (H : Dock A w E W c) {s t : I} {z : G} (hz : z ∈ W L.d)
    (k : ∀ i j, z ∈ twin W L.d (poi L.x ((s : ℝ) • p i)) (poi L.y ((t : ℝ) • q j))) :
    z ∈ L.slot {L.d} W (nick W L.y (∑ j, q j)) s t := by
  rw [slot_nick, widen.singleton, ← h.pin, Finset.smul_sum, Finset.smul_sum]
  refine H.twin_equalizer h.ne (h.fx.smul (lo s)) (h.fy.smul (lo t)) ?_ ?_ hz k
  · rw [← Finset.smul_sum, h.pin, map_smul, smul_eq_mul, h.wx, ← h.match_x]
    exact mul_le_of_le_one_left (width_nonneg _ h.pa.fst) (hi s)
  · rw [← Finset.smul_sum, map_smul, smul_eq_mul, h.width, h.wy]
    exact mul_le_of_le_one_left (width_nonneg _ h.nn) (hi t)

omit h [Fintype ι] [Fintype κ] [Lattice P] [IsOrderedAddMonoid P] [PosSMulMono ℝ P] in
lemma cell {r : ℝ} {s t : I} (hst : (s : ℝ) + t < r) (i j) :
    (piece L W p q (i,j) ()).far {L.d} r ≤
      twin W L.d (poi L.x ((s : ℝ) • p i)) (poi L.y ((t : ℝ) • q j)) := by
  rw [far, widen.singleton, twin, ← nick_eq W _ _ _ (lo s), ← nick_eq W _ _ _ (lo t)]
  exact tri_le_split (lo s) (lo t) hst

theorem tile (H : Dock A w E W c) :
    L.Tile {L.d} W (nick W L.y (∑ j, q j)) (piece L W p q) where
  valid _ _ := (nick_valid H.mono _ (h.fx.nonneg _)).triangle
    (nick_valid H.mono _ (h.fy.nonneg _))
  covers i _ d s :=
    tri_mono (fun _ _ => nick_anti H.mono _ ((h.fx.le i.1).trans h.pin.le) d _)
      (fun _ _ => nick_anti H.mono _ (h.fy.le i.2) d _) le_rfl
  read _ _ hz fit _ _ hst :=
    h.equalizer H ((widen.singleton _ W).le hz) (fun i j => cell hst i j (fit _ _))
  solve x hx := by
    rw [widen.singleton] at hx ⊢
    have hx' : A.width (∑ i, p i) ≤ A.wide w (.inl L.x) L.d := by
      rw [h.pin, h.match_x, h.wx]
    have hy' : A.width (∑ j, q j) ≤ A.wide w (.inl L.y) L.d := by
      rw [h.width, h.wy]
    obtain ⟨y, hy, fit⟩ := H.twin_assemble h.fx h.fy hx' hy' (fun i j => hx (i,j))
    refine ⟨y, hy, ?_⟩
    rintro ⟨i,j⟩ _
    rw [far, widen.singleton]
    have hX := nick_valid H.mono L.x (h.fx.nonneg i)
    have hY := nick_valid H.mono L.y (h.fy.nonneg j)
    apply sup_le (hX.inl hY L.d 1) (hX.inr hY L.d 1)
    rw [nick_one, nick_one]
    exact fit i j

end Mosaic
end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Lot
