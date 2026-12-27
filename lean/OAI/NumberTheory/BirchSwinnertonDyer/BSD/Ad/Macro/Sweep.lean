module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.GridDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Grid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Full
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Edge

/-!
# Sweep

Low energy forces equality of lengths on every band of bounded
macro span (by tangency to anchors at two different temperatures).
Hence the antidiagonal shift in any grid preserves the deficiency:
a new edge is made by joining one edge to the dilation (label scalar
≥1) of another edge, fitting within the same retained interval.
The lattice argument of Stitch then limits losses across the entire grid.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro

open Obj _root_.Filter Filter

variable {ι : Type} {e : Macro ι} {I : Span}

namespace Roll

/-! ## Deficiency calculus -/

section

variable {α : Type} [Fintype α] [DecidableEq α] {x y z w : e.Roll I α}
variable {t : ι → ℝ}

lemma deficiency_dual (x : e.Roll I α) (t : ι → ℝ) (y : e.Roll I α) :
    x.deficiency t y = ((x.dilate (-t)).full ⊓ y.full).len - x.full.len := by
  have d := D_dilate_sub y x t 0
  rw [dilate_zero, zero_sub, D_len_sup, D_len_inf, sup_comm, inf_comm] at d
  unfold deficiency
  dlinarith [d]

lemma deficiency_mono (hx : x.full ≤ y.full) (hz : z.full ≤ w.full) :
    y.deficiency t z ≤ x.deficiency t w := by
  apply le_trans (b := x.deficiency t z)
  · exact sub_le_sub_left (len_mono (sup_le_sup_right hx _)) _
  · rw [deficiency_dual, deficiency_dual]
    exact sub_le_sub_right (len_mono (inf_le_inf le_rfl hz)) _

variable (ht : ∀ᶠ i in e.filter, 0 ≤ t i)
include ht

lemma shrinks : Stitch.Shrinks (fun x : e.Roll I α => x.full)
    (fun x => (x.dilate t).full) Obj.len where
  strict := fun _x _y h => lt_of_not_ge fun g => h.ne (eq_of_len h.le g)
  valve := valuation
  small := fun x => x.dilate_le ht
  scale := fun x y => by rw [← D_len_sup, ← D_len_sup, D_dilate]

lemma deficiency_self (x : e.Roll I α) : x.deficiency t x = 0 :=
  (shrinks ht).self x

lemma deficiency_nonneg (h : x.full ≤ y.full) : 0 ≤ x.deficiency t y :=
  (deficiency_self ht x).ge.trans (deficiency_mono le_rfl h)

lemma deficiency_subadd (h : x.full ≤ y.full) (g : y.full ≤ z.full) :
    x.deficiency t z ≤ x.deficiency t y + y.deficiency t z :=
  (shrinks (I := I) (α := α) ht).subadd h g

end

/-! ## Length transport -/

variable {x y : e.Roll I (Fin 2)}

lemma Edge.len_peek (h : x.Edge y) (A : Strip (ι × ℕ) (Fin 2))
    (same : ∀ i m n, A i m = A i n)
    (small : (e.full.span A.L).Small) :
    (x.peek A).len = (y.peek A).len := by
  have sq (t : ℝ) := h.tangency A same t (.inl (d2_small _ _ small))
  have a := sq 0
  have b := sq (0 + 1)
  rw [← anchor_shift, d2_shift_right, d2_shift_right] at b
  dlinarith [a,b]

lemma Edge.len_test (h : x.Edge y) (n : ℕ) :
    (x.full.digits (e.test n).outer).len =
      (y.full.digits (e.test n).outer).len := by
  rw [digits_full _ (e.fits_film _), digits_full _ (e.fits_film _)]
  apply h.len_peek _ (fun _ _ _ => rfl)
  rw [span_test_outer]
  exact Dim.small_ofReal _

lemma Edge.len_retained (h : x.Edge y) {n : ℕ}
    {a b : e.full.Obj (film ι (Fin 2)).L}
    (sharp : Sharp (·.digits (e.test n).outer) a b)
    (hx : x.full ∈ Set.Icc a b) (hy : y.full ∈ Set.Icc a b) :
    x.full.len = y.full.len := by
  have q := (e.full_test n).length sharp hx hy
  rw [h.len_test, sub_self] at q
  exact sub_eq_zero.mp q.symm

variable {a b : e.full.Obj (film ι (Fin 2)).L}
variable {t : ι → ℝ}

private lemma fits (ht : ∀ᶠ i in e.filter, 0 ≤ t i)
    (hx : x.full ∈ Set.Icc a b) (hy : y.full ∈ Set.Icc a b) :
    (x.high (y.dilate t)).full ∈ Set.Icc a b := by
  rw [full_high]
  exact ⟨hx.1.trans le_sup_left, sup_le hx.2 ((y.dilate_le ht).trans hy.2)⟩

lemma Edge.sweep {x' y' : e.Roll I (Fin 2)} (h : x.Edge x') (g : y.Edge y')
    {n : ℕ} (sharp : Sharp (·.digits (e.test n).outer) a b)
    (hx : x.full ∈ Set.Icc a b) (hx' : x'.full ∈ Set.Icc a b)
    (hy : y.full ∈ Set.Icc a b) (hy' : y'.full ∈ Set.Icc a b)
    (ht : ∀ᶠ i in e.filter, 0 ≤ t i) :
    x.deficiency t y = x'.deficiency t y' := by
  have k : Edge (x.high (y.dilate t)) (x'.high (y'.dilate t)) :=
    h.high_pair (g.dilate t)
  rw [deficiency, deficiency, g.len_retained sharp hy hy',
    ← full_high, ← full_high, k.len_retained sharp (fits ht hx hy) (fits ht hx' hy')]

end Roll

namespace Grid

variable {N : ℤ} {C : ℝ} {W : ℤ → ℤ → e.Roll I (Fin 2)}
variable (h : Grid N C W) {t : ι → ℝ}
variable (ht : ∀ᶠ i in e.filter, 0 ≤ t i)

include h ht

lemma sweep {i j k l : ℤ}
    (hi : i ∈ Set.Ico (-N) N) (hj : j ∈ Set.Ico (-N) N)
    (hk : k ∈ Set.Ico (-N) N) (hl : l ∈ Set.Ico (-N) N) :
    (W i (j+1)).deficiency t (W k (l+1)) =
      (W (i+1) j).deficiency t (W (k+1) l) := by
  have inc {x : ℤ} (hx : x ∈ Set.Ico (-N) N) : x ∈ Set.Icc (-N) N :=
    ⟨hx.1, hx.2.le⟩
  have succ {x : ℤ} (hx : x ∈ Set.Ico (-N) N) : x+1 ∈ Set.Icc (-N) N :=
    ⟨hx.1.trans (le_add_of_nonneg_right zero_le_one), hx.2⟩
  exact (h.edge hi hj).sweep (h.edge hk hl) h.retain
    (h.mem (inc hi) (succ hj)) (h.mem (succ hi) (inc hj))
    (h.mem (inc hk) (succ hl)) (h.mem (succ hk) (inc hl)) ht

lemma corners :
    (W (-N) (-N)).deficiency t (W N N) ≤ (2*N) • (W 0 0).deficiency t (W 1 1) :=
  (Roll.shrinks ht).corners h.range W h.tiles fun _i _j _k _l i₁ i₂ j₁ j₂ k₁ k₂ l₁ l₂ =>
    h.sweep ht ⟨i₁,i₂⟩ ⟨j₁,j₂⟩ ⟨k₁,k₂⟩ ⟨l₁,l₂⟩

end Grid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro
