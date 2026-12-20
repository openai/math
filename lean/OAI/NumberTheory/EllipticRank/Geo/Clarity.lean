module

public import OAI.NumberTheory.EllipticRank.Geo.Sample

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Stage

def precision (p : Stage) := (p.A:ℝ)^4000

@[scoped lcash_rule lhs] theorem precision_eq (p : Stage) :
    p.precision = (p.A:ℝ)^4000 := rfl

end Stage

namespace Rise

open Apex
open scoped Classical Stage Shape

variable {p : Stage} (r : Rise p)

abbrev StateSpace (p : Stage) := Fin (4*p.A)

/-- Reading automaton state. -/
abbrev Stamp (p : Stage) := Option (StateSpace p)

theorem stamp_bound (p : Stage) :
    (Fintype.card (Stamp p) : ℝ) ≤ p.precision := by
  rw [Fintype.card_option,Fintype.card_fin]
  grows

abbrev Face (p : Stage) := Fin p.tests × Fin p.e.d × StateSpace p × Fin p.K × Bool

theorem face_bound (p : Stage) :
    (Fintype.card (Face p) : ℝ) ≤ (p.A:ℝ)^950 := by
  simp only [Face,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  grows

def faceLoc (S : Suite p) : Face p → ℝ
  | (t,i,s,k,b) => r.xmid (S t) i s k + (if b then r.side/2 else -(r.side/2))

/-- Away from x interval boundaries for all translations in the list and
all main states. -/
def Clear (S : Suite p) (x : Fin p.e.d → ℝ) :=
  ¬ ∃ f : Face p, |x f.2.1 - r.faceLoc S f| ≤ p.precision⁻¹

def Good (S : Suite p) (a : r.Pass) (x : Fin p.e.d → ℝ) :=
  (∀ i, |x i| ≤ 1/2) ∧ r.Clear S x ∧ r.Covered S a x

/-- Augment coordinate to convey bypass probe bit. -/
def boosted (a : r.Pass) (x : Fin p.e.d → ℝ) (i : Fin p.e.d) := x i + 4*(r.probe a i).val

variable {n : ℕ} {S : Suite p} {x y : Fin p.e.d → ℝ} {a b : r.Pass} {i : Fin p.e.d}

theorem unclear (h : Fine p n) (S : Suite p) :
    freq (fun g : Pad p.e.d n => ¬ r.Clear S (knots 1 g)) ≤ 1/(p.A:ℝ)^130 := by
  let : NeZero n := ⟨h.pos.ne'⟩
  have per (f : Face p) :
      freq (fun g : Pad p.e.d n => |knots 1 g f.2.1 - r.faceLoc S f| ≤ p.precision⁻¹) ≤
        1/(p.A:ℝ)^2000 := by
    rw [show p.precision⁻¹ = 2*p.precision⁻¹/2 by ring]
    apply (freq_eval f.2.1
      (fun j : Fin n => |knot 1 j - r.faceLoc S f| ≤ 2*p.precision⁻¹/2)).trans_le
    apply (knot_occ h.pos zero_lt_one (by grows) _).1.trans
    grows [h] unfold [Fine]
  simp only [Clear,not_not]
  exact (freq_exists_le _ per).trans (by grows [face_bound p])

/-- Fraction of points to be excluded for coverage and clarity combined,
at fixed bypass. -/
theorem loss (h : Fine p n) (hs : r.Regular n S) (a) :
    freq (fun g : Pad p.e.d n => ¬ r.Good S a (knots 1 g)) ≤ 1/(p.A:ℝ)^120 := by
  have m (g : Pad p.e.d n) : ¬ r.Good S a (knots 1 g) →
      ¬ r.Clear S (knots 1 g) ∨ ¬ r.Covered S a (knots 1 g) := by
    contrapose!
    exact fun h => ⟨fun _ => knot_bound zero_lt_one _,h⟩
  apply ((freq_mono m).trans (freq_or _ _)).trans
  exact (add_le_add (r.unclear h S) (r.uncovered h hs a)).trans (by grows)

theorem boosted_bound (a i) (hx : |x i| ≤ 1) : |r.boosted a x i| ≤ 5 := by
  cash only [hx,(r.probe a i).isLt] unfold [boosted]

theorem boosted_probe (hx : r.Good S a x) (hy : r.Good S b y)
    (h : |r.boosted a x i - r.boosted b y i| ≤ p.precision⁻¹) :
    r.probe a i = r.probe b i ∧ |x i - y i| ≤ p.precision⁻¹ := by
  have e : r.probe a i = r.probe b i := by
    apply Fin.ext
    cash only [hx.1 i,hy.1 i,h,show p.precision⁻¹ ≤ 1 by grows] unfold [boosted]
  rw [boosted,boosted,e,add_sub_add_right_eq_sub] at h
  exact ⟨e,h⟩

theorem robust (hx : r.Clear S x) {t s k} (hs : s < 4*p.A)
    (h : |x i-y i| ≤ p.precision⁻¹)
    (g : |x i - r.xmid (S t) i s k| ≤ r.side/2) :
    |y i - r.xmid (S t) i s k| ≤ r.side/2 := by
  have h' := not_exists.mp hx
  have f := h' (t,i,⟨s,hs⟩,k,false)
  have b := h' (t,i,⟨s,hs⟩,k,true)
  simp only [faceLoc, Bool.false_eq_true,↓reduceIte] at f b
  cash only [f,b,h,g]

end Rise
end OAI.NumberTheory.EllipticRank.Geo
