module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Rig
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solid

/-!
# Knot chains and guard triangles

If a pair of target chains run from a common prior to a prior plus an
increment (including axis decrements), it suffices for transfer to realize
each chain from knot depths by shapes. Then all split inclusions amount to
a single triangle inclusion.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

open Pad Fusion
open scoped NNReal

variable {D P L : Type} [CompleteLattice L]
variable [AddCommGroup P] [Module ℝ P]
variable (i : Bool ↪ ℕ)

/-- Cost combining two fees, to be used in a shape payment. -/
def charge (O U : Fee D P) (s : ℝ × ℝ) : Cost P :=
  s.1 • seat i O.2 + s.2 • seat i U.2

variable [Lattice P] {W : Cost P → L} {c : Catalog D P}
variable {Z : D → (Bool → P) → L}
variable {O U V C : Fee D P} {p : Bool → P}

/-- Target slot for a fee. -/
def bid (Z : D → (Bool → P) → L) (p : Bool → P) (U : Fee D P) :=
  Z U.1 (p-U.2)

variable [AddCommMonoid D] [Module ℝ≥0 D]
variable {Pair : D → P → P → Prop}

omit [Lattice P] in
theorem charge_pair (O U : Fee D P) (t : ℝ≥0) :
    charge i O U (1,t) = seat i (O + t • U).2 := by
  change (1:ℝ) • _ + _ = seat i (O.2 + (t:ℝ) • U.2)
  rw [one_smul,map_add,map_smul]

/-- On an active pair, the knot chain computes bids. -/
theorem Pairing.level_bid [IsOrderedAddMonoid P] [PosSMulMono ℝ P]
    {A : Chart P} {v : Aspect A} {l : Length L}
    (hp : c.Pairing Pair) (hc : c.Triangular)
    (hw : c.width = A.width) (h : v.Solid l W) (hi : v.Has (row i))
    (ho : c.Effective O) (hu : c.Effective U)
    (a : Cost P) (p : Bool → P) (t : ℝ≥0)
    (k : l.ok ((both Pair O.1 U.1).level W (i false) (i true)
      (a + seat i p - charge i O U (1,t)) (1,t))) :
    (both Pair O.1 U.1).level W (i false) (i true)
      (a + seat i p - charge i O U (1,t)) (1,t) =
    bid (c.z (fun p => W (a + seat i p))) p (O + t • U) := by
  rw [charge_pair, add_sub_assoc, ← map_sub] at k ⊢
  rw [bid, z_seat]
  have he := h.rectangle (hi _ (seat_mem_row i false)) (hi _ (seat_mem_row i true))
    (i.injective.ne (by decide)) (a + seat i (p - (O + t • U).2))
  have g := he.pairFusion A.mono k (by rw [map_zero,sub_zero]; exact Rig.le)
  change _ = c.seam _ _ _ (O.1 + t • U.1) _
  simpa only [one_smul, NNReal.coe_one] using
    hp.both_level (s := 1) (t := t) hc ho.1 hu.1 hw g

variable {F : (Bool → P) → L} {len : L → ℝ} {f r : ℝ}

/-- Knot chains and split guards give a triangle inclusion. -/
theorem Sharp.bid_le_tri (h : c.Sharp F Z len f) (hc : c.Triangular)
    (ho : c.Effective O) (hu : c.Effective U) (hv : c.Effective V)
    (hc' : c.Effective C)
    (hg : ∀ s t : ℝ≥0, s + t = 1 → c.Guard (O + s • U) (O + t • V) C r)
    (hx : r < c.width (p false)) (hy : r < c.width (p true))
    {X Y : ℝ → L}
    (ax : Antitone X)
    (ex : ∀ t : ℝ≥0, X t = bid Z p (O + t • U))
    (ey : ∀ t : ℝ≥0, Y t = bid Z p (O + t • V)) :
    bid Z p C ≤ tri X Y 1 := by
  have split (s t : ℝ≥0) (hst : s+t=1) : bid Z p C ≤ X s ⊔ Y t := by
    rw [ex, ey]
    exact h.guard (hg s t hst) (hc.add ho.1 (hc.scale hu.1 _))
      (hc.add ho.1 (hc.scale hv.1 _)) hc'.1 hx hy
  have zero : X 0 = Y 0 := by
    rw [← NNReal.coe_zero, ex, ey, zero_smul, zero_smul]
  have low := split 1 0 (add_zero _)
  rw [NNReal.coe_one, NNReal.coe_zero, ← zero,
    sup_eq_right.mpr (ax zero_le_one)] at low
  refine le_tri low (low.trans zero.le) (fun s t hs ht hst => ?_)
  have hs' := le_sub_iff_add_le.mpr hst.le
  exact (split ⟨1-t,hs.trans hs'⟩ ⟨t,ht⟩ (NNReal.eq (sub_add_cancel ..))).trans
    (sup_le_sup (ax hs') le_rfl)

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog
