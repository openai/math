module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Loud
public import OAI.NumberTheory.Langlands.Mask.Tiny

/-!
# Requesting finite receipts

After a small budget is allotted to each point pair, the arithmetic
supplies finite sensor pairs capturing enough rank on sufficiently
small cells. There is also a deadline for booking each such sale.
We request all these sales at once and verify the resulting assay.

The sales can be chosen with the point pair; for Surveyed, we need
every sensor present for every point pair. Accordingly we will ask
that the kernel test be valid even for sales chosen at different
points, though then there's no numeric guarantee.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
open LatticeModifications Pair Filter
open scoped Ac

variable {d : ℕ} {M L : Type} [GeneralizedBooleanAlgebra M]

/-- Request for receipts on a fixed aperture mask. -/
structure Request (p : Plate d 0) (Ω : M) (L : Type) where
  part : Finpartition Ω
  pairs : p.Point → p.Point → part.parts → Finset (L × L)

namespace Request

open CategoryTheory.Langlands

variable {p : Plate d 0} {Ω : M} (r : Request p Ω L)

/-- Sensor labels (we allow repetition). -/
abbrev Seat :=
  Σ i, Σ j, Σ c, ↥(r.pairs i j c)

def left (s : r.Seat) : L := s.2.2.2.val.1
def right (s : r.Seat) : L := s.2.2.2.val.2
def cell (s : r.Seat) : ↥r.part.parts := s.2.2.1

/-- Relative tolerance chosen from an absolute budget and a fee/degree cap. -/
def tol (e cap : ℝ) := e / (|cap| + 1)

lemma tol_pos {e : ℝ} (h : 0 < e) (cap : ℝ) : 0 < tol e cap := by
  unfold tol
  positivity

lemma tol_le {e cap t : ℝ} (h : 0 < e) (bound : t ≤ cap) : tol e cap * t ≤ e := by
  have : t ≤ |cap| + 1 := by linarith [le_abs_self cap]
  exact (mul_le_mul_of_nonneg_left this (tol_pos h cap).le).trans_eq
    (div_mul_cancel₀ _ (by positivity))

/-- Choose one partition and a common deadline, with each pair list
guaranteed a sales property to the requested tolerance. -/
theorem reserve
    {ok : p.Point → p.Point → ℝ → M → Finset (L × L) → ℕ → Prop}
    (avail : ∀ i j ε, 0 < ε → ∀ᶠ c in Mask.tiny, ∃ l, ∀ᶠ k in atTop, ok i j ε c l k)
    (Ω : M) (cap : p.Point → p.Point → ℝ) {e} (he : 0 < e) :
    ∃ (r : Request p Ω L) (k : ℕ), ∀ i j (c : r.part.parts), ok i j (tol e (cap i j)) c.val (r.pairs i j c) k := by
  have : ∀ᶠ c in Mask.tiny, ∀ i j, ∃ l, ∀ᶠ k in atTop, ok i j (tol e (cap i j)) c l k :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => avail i j _ (tol_pos he _)
  obtain ⟨π,hπ⟩ := ((Mask.eventually_bits Ω).mp (Mask.eventually_tiny.mp this Ω)).exists
  choose pairs hp using fun i j (c : π.parts) => hπ c c.property i j
  exact ⟨⟨π,pairs⟩,(eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_all.mpr (hp i j)).exists⟩

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorExact S]
    {x y : Hall S}

/-- Receipt criterion. -/
theorem net {D : Deal x y M} {a : Caliper p x} {b : Caliper p y}
    {u : r.Seat → Sensor x.toBase}
    {cap : p.Point → p.Point → ℝ} {e} (he : 0 < e)
    (add : ∀ i j, Mask.Add (D.mass (a.tile i) (b.tile j)))
    (bound : ∀ i j, D.mass (a.tile i) (b.tile j) Ω ≤ cap i j)
    (X : ∀ i, L → Sb (x.wire (a.tile i))) (Y : ∀ j, L → Sb (y.wire (b.tile j)))
    (see : ∀ i s, (x.atom (a.tile i)).Sees (u s) (X i (r.left s)))
    (safe : ∀ i j s, D.ker (a.tile i) (b.tile j) (r.cell s).val ≤
      rectKer (X i (r.left s)) (Y j (r.right s)))
    (numeric : ∀ i j (c : r.part.parts),
      (1 - tol e (cap i j)) * D.mass (a.tile i) (b.tile j) c ≤
        len S ((r.pairs i j c).inf (fun s => rectKer (X i s.1) (Y j s.2))).quot) :
    Net D a b u r.part e := by
  classical
  let V j c s := if r.cell s = c then Y j (r.right s) else ⊤
  let U i s := X i (r.left s)
  refine ⟨U,V,see,fun i j => ⟨fun c => le_meet.mpr fun s => ?_, ?_⟩⟩
  · dsimp [V]
    split
    · subst c
      exact safe i j s
    · rw [reception.rect_test', AF.sub_top, Mor.pull_top]
      exact le_top
  · let m := D.mass (a.tile i) (b.tile j)
    have total : ∑ c : r.part.parts, m c = m Ω :=
      (Finset.sum_attach _ _).trans ((add i j).sum_parts _)
    have sub : m Ω - (1 - tol e (cap i j)) * m Ω ≤ e := by
      rw [sub_mul, one_mul, sub_sub_cancel]
      exact tol_le he (bound i j)
    refine le_trans (sub_le_sub_left ?_ _) sub
    rw [← total, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ =>
      (numeric i j c).trans ((len S).quot_anti (Finset.le_inf fun l hl => ?_))
    let s : r.Seat := ⟨i, j, c, l, hl⟩
    have v : V j c s = Y j l.2 := ite_eq_left rfl
    exact (meet_le (fun s => rectKer (U i s) (V j c s)) s).trans (by rw [v]; exact le_rfl)

end Request
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
